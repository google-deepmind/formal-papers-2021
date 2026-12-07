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

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Twisted Products and an Artin-Type Invariant Theorem for Jordan Algebras

Formalization of twisted products, the invariant subalgebra trace operator, the Artin-type
reconstruction theorem for finite group actions on commutative Jordan algebras, and the cyclic
trace kernel characterization from Section 2 of A. L. Agore and G. Militaru (`arXiv:2107.04970v4`):

1. **Twisted products**: `IsTwistedStruct`, explicit twisted product formula
   `JordanUnifiedProd.mul_of_isTwistedStruct`, transport along linear equivalences
   `IsTwistedStruct.mapEquiv`, and recovery of spin factors
   (`isTwistedStruct_spinFactorJordanStruct`).
2. **Invariant subalgebra and trace operator**: `invariantSubalgebra` (inheriting `IsCommJordan`
   from `NonUnitalSubalgebra`), `traceLinearMap`, retraction and `A^G`-module compatibility
   (`traceLinearMap_retraction`, `traceLinearMap_mul_invariant`), direct-sum decomposition
   (`isCompl_invariantSubalgebra_ker_trace`), and the canonical twisted structure on
   `LinearMap.ker (traceLinearMap φ hG)`.
3. **Artin-type invariant reconstruction**: `exists_twistedUnifiedProd_equiv_of_compl`,
   reconstructing any commutative Jordan algebra `A` as a twisted product `A^G #^• V` over any
   linear complement `V` of `A^G`.
4. **Cyclic trace kernel**: `ker_traceLinearMap_eq_range_id_sub` and
   `coe_ker_traceLinearMap_eq_image_sub`.

## Main declarations

- **Twisted products**: `IsTwistedStruct`, `isTwistedStruct_def`, `isTwistedStruct_iff`,
  `JordanUnifiedProd.mul_of_isTwistedStruct`, `IsTwistedStruct.mapEquiv`,
  `isTwistedStruct_spinFactorJordanStruct`, `spinFactorJordanStruct_mulV`
- **Invariants & trace**: `invariantSubalgebra`, `mem_invariantSubalgebra_iff`, `traceLinearMap`,
  `traceLinearMap_apply`, `traceLinearMap_retraction`, `traceLinearMap_mul_invariant`,
  `isCompl_invariantSubalgebra_ker_trace`, `isTwistedStruct_retractionJordanStruct_trace`,
  `retractionJordanStruct_trace_twisted_equiv`
- **Artin reconstruction & cyclic kernel**: `exists_twistedUnifiedProd_equiv_of_compl`,
  `ker_traceLinearMap_eq_range_id_sub`, `coe_ker_traceLinearMap_eq_image_sub`

## Source correspondence

- `main.tex` (Section 2, ``):
  - Twisted products (`A #^• V`, spin factor recovery) — `IsTwistedStruct`,
    `JordanUnifiedProd.mul_of_isTwistedStruct`, `IsTwistedStruct.mapEquiv`,
    `isTwistedStruct_spinFactorJordanStruct`, `spinFactorJordanStruct_mulV`
  - `` — `invariantSubalgebra`, `traceLinearMap`, `traceLinearMap_retraction`,
    `traceLinearMap_mul_invariant`, `isCompl_invariantSubalgebra_ker_trace`
  - `` — `isTwistedStruct_retractionJordanStruct_trace`,
    `retractionJordanStruct_trace_twisted_equiv`, `exists_twistedUnifiedProd_equiv_of_compl`
  - `` — `ker_traceLinearMap_eq_range_id_sub`,
    `coe_ker_traceLinearMap_eq_image_sub`

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan

/-! ### 1. Twisted products `A #^• V` -/

section TwistedProducts

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- A Jordan extending structure `Ω` of `A` through `V` is *twisted* (`A #^• V`) when its left
action `Ω.toDatum.leftAct` vanishes identically. -/
def IsTwistedStruct (Ω : JordanExtendingStruct k A V) : Prop :=
  Ω.toDatum.leftAct = 0

/-- Definitional unfolding of `IsTwistedStruct`. -/
theorem isTwistedStruct_def (Ω : JordanExtendingStruct k A V) :
    IsTwistedStruct Ω = (Ω.toDatum.leftAct = 0) := rfl

/-- Characterization of `IsTwistedStruct`. -/
@[simp, grind =]
theorem isTwistedStruct_iff {Ω : JordanExtendingStruct k A V} :
    IsTwistedStruct Ω ↔ Ω.toDatum.leftAct = 0 := Iff.rfl

/-- Pointwise characterization of `IsTwistedStruct`. -/
theorem isTwistedStruct_iff_forall {Ω : JordanExtendingStruct k A V} :
    IsTwistedStruct Ω ↔ ∀ (x : V) (a : A), Ω.toDatum.leftAct x a = 0 := by
  rw [isTwistedStruct_iff]
  exact ⟨fun h x a ↦ by simp [h], fun h ↦ LinearMap.ext fun x ↦ LinearMap.ext fun a ↦ h x a⟩

/-- Vanishing of `Ω.toDatum.leftAct` on arguments for a twisted Jordan extending structure. -/
theorem IsTwistedStruct.leftAct_apply {Ω : JordanExtendingStruct k A V}
    (hΩ : IsTwistedStruct Ω) (x : V) (a : A) : Ω.toDatum.leftAct x a = 0 :=
  (isTwistedStruct_iff_forall.mp hΩ) x a

/-- Explicit twisted multiplication formula on `JordanUnifiedProd Ω` when `IsTwistedStruct Ω`:
`(a, x) ∘ (b, y) = (a * b + f(x, y), x ◁ b + y ◁ a + x ·_V y)`. -/
theorem JordanUnifiedProd.mul_of_isTwistedStruct {Ω : JordanExtendingStruct k A V}
    (hΩ : IsTwistedStruct Ω) (u v : JordanUnifiedProd Ω) :
    u * v =
      mk' (u.fst * v.fst + Ω.toDatum.cocycle u.snd v.snd)
        (Ω.toDatum.rightAct u.snd v.fst + Ω.toDatum.rightAct v.snd u.fst +
          Ω.toDatum.mulV u.snd v.snd) := by
  refine ext_fst_snd ?_ ?_
  · simp [isTwistedStruct_iff.mp hΩ]
  · simp

/-- Explicit twisted multiplication formula on pairs `mk' a x * mk' b y`. -/
theorem JordanUnifiedProd.mk'_mul_mk'_of_isTwistedStruct {Ω : JordanExtendingStruct k A V}
    (hΩ : IsTwistedStruct Ω) (a b : A) (x y : V) :
    mk' (Ω := Ω) a x * mk' b y =
      mk' (a * b + Ω.toDatum.cocycle x y)
        (Ω.toDatum.rightAct x b + Ω.toDatum.rightAct y a + Ω.toDatum.mulV x y) := by
  simpa using JordanUnifiedProd.mul_of_isTwistedStruct hΩ (mk' a x) (mk' b y)

/-- Transporting a twisted Jordan extending structure along a `k`-linear equivalence preserves
`IsTwistedStruct`. -/
theorem IsTwistedStruct.mapEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] {Ω : JordanExtendingStruct k A V₁}
    (hΩ : IsTwistedStruct Ω) (e : V₁ ≃ₗ[k] V₂) :
    IsTwistedStruct (Ω.mapEquiv e) := by
  rw [isTwistedStruct_iff] at hΩ ⊢
  ext y a
  have hdat : (Ω.mapEquiv e).toDatum = Ω.toDatum.mapEquiv e := rfl
  rw [hdat, ExtendingDatum.mapEquiv_leftAct, hΩ]
  simp

/-- Transport along a `k`-linear equivalence preserves `IsTwistedStruct` iff the original
structure is twisted. -/
@[grind =]
theorem isTwistedStruct_mapEquiv_iff {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] (Ω : JordanExtendingStruct k A V₁) (e : V₁ ≃ₗ[k] V₂) :
    IsTwistedStruct (Ω.mapEquiv e) ↔ IsTwistedStruct Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  rw [isTwistedStruct_iff] at h ⊢
  ext x a
  have hdat : (Ω.mapEquiv e).toDatum = Ω.toDatum.mapEquiv e := rfl
  have h0 := DFunLike.congr_fun (DFunLike.congr_fun h (e x)) a
  rw [hdat, ExtendingDatum.mapEquiv_leftAct, LinearEquiv.symm_apply_apply] at h0
  exact h0

end TwistedProducts

section SpinFactorRecovery

/-- The canonical spin-factor Jordan extending structure `spinFactorJordanStruct B hB` is a
twisted extending structure. -/
theorem isTwistedStruct_spinFactorJordanStruct {k V : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] (B : LinearMap.BilinForm k V) (hB : B.IsSymm) :
    IsTwistedStruct (spinFactorJordanStruct B hB) := by
  rw [isTwistedStruct_iff]
  have hdat : (spinFactorJordanStruct B hB).toDatum = spinFactorExtendingDatum B := rfl
  rw [hdat, spinFactorExtendingDatum_leftAct]

/-- The canonical spin-factor Jordan extending structure has zero multiplication on `V`. -/
theorem spinFactorJordanStruct_mulV {k V : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] (B : LinearMap.BilinForm k V) (hB : B.IsSymm) :
    (spinFactorJordanStruct B hB).toDatum.mulV = 0 := by
  have hdat : (spinFactorJordanStruct B hB).toDatum = spinFactorExtendingDatum B := rfl
  rw [hdat, spinFactorExtendingDatum_mulV]

end SpinFactorRecovery

/-! ### 2. Subalgebra of invariants and trace operator -/

section InvariantSubalgebra

variable {k A G : Type*} [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A]
  [Monoid G]

/-- The subalgebra of `G`-invariants `A^G = { a : A | ∀ g : G, φ g a = a }` for a monoid
homomorphism `φ : G →* (A ≃ₙₐ[k] A)`. -/
def invariantSubalgebra (φ : G →* (A ≃ₙₐ[k] A)) : NonUnitalSubalgebra k A where
  carrier := { a : A | ∀ g : G, φ g a = a }
  zero_mem' g := map_zero (φ g)
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  mul_mem' ha hb g := by rw [map_mul, ha g, hb g]
  smul_mem' r a ha g := by rw [map_smul, ha g]

/-- Characterization of membership in `invariantSubalgebra`. -/
@[simp, grind =]
theorem mem_invariantSubalgebra_iff (φ : G →* (A ≃ₙₐ[k] A)) {a : A} :
    a ∈ invariantSubalgebra φ ↔ ∀ g : G, φ g a = a := Iff.rfl

/-- Underlying carrier set of `invariantSubalgebra`. -/
@[simp]
theorem coe_invariantSubalgebra (φ : G →* (A ≃ₙₐ[k] A)) :
    (invariantSubalgebra φ : Set A) = { a : A | ∀ g : G, φ g a = a } := rfl

end InvariantSubalgebra

section TraceOperator

variable {k A G : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
  [Group G]

/-- The trace operator `t : A →ₗ[k] A^G` defined by `t(x) = |G|⁻¹ • ∑ g : G, φ g x` when
`(Nat.card G : k) ≠ 0`. -/
noncomputable def traceLinearMap [Finite G] (φ : G →* (A ≃ₙₐ[k] A))
    (hG : (Nat.card G : k) ≠ 0) : A →ₗ[k] invariantSubalgebra φ :=
  let _ := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero hG
  { toFun := fun x ↦
      ⟨⅟(Nat.card G : k) • ∑ g : G, φ g x, fun h ↦ by
        rw [map_smul, map_sum]
        congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
        change φ h (φ g x) = φ (h * g) x
        rw [map_mul, NonUnitalAlgEquiv.mul_apply_eq]⟩
    map_add' := fun x y ↦ Subtype.ext <| by
      simp only [map_add, Finset.sum_add_distrib, smul_add, AddMemClass.coe_add]
    map_smul' := fun r x ↦ Subtype.ext <| by
      simp only [map_smul, ← Finset.smul_sum, smul_comm r (⅟(Nat.card G : k)),
        RingHom.id_apply, SetLike.val_smul] }

/-- Evaluation formula for `traceLinearMap` in terms of `Fintype` summation. -/
@[simp, grind =]
theorem traceLinearMap_apply [Fintype G] (φ : G →* (A ≃ₙₐ[k] A)) (hG : (Nat.card G : k) ≠ 0)
    (x : A) :
    (traceLinearMap φ hG x : A) = (Nat.card G : k)⁻¹ • ∑ g : G, φ g x := by
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero hG
  change ⅟(Nat.card G : k) • ∑ g ∈ @Finset.univ G (Fintype.ofFinite G), φ g x =
    (Nat.card G : k)⁻¹ • ∑ g : G, φ g x
  have hfin : Fintype.ofFinite G = ‹Fintype G› := Subsingleton.elim _ _
  rw [invOf_eq_inv, hfin]

/-- The trace operator is a linear retraction of the inclusion `invariantSubalgebra φ → A`. -/
@[simp, grind =]
theorem traceLinearMap_retraction [Finite G] (φ : G →* (A ≃ₙₐ[k] A))
    (hG : (Nat.card G : k) ≠ 0) (a : invariantSubalgebra φ) :
    traceLinearMap φ hG a.1 = a := by
  let _ := Fintype.ofFinite G
  refine Subtype.ext ?_
  rw [traceLinearMap_apply]
  have hsum : (∑ g : G, φ g a.1) = (Nat.card G : k) • a.1 := by
    calc ∑ g : G, φ g a.1 = ∑ _g : G, a.1 := Finset.sum_congr rfl fun g _ ↦ a.2 g
      _ = Fintype.card G • a.1 := by rw [Finset.sum_const, Finset.card_univ]
      _ = Nat.card G • a.1 := by rw [Nat.card_eq_fintype_card]
      _ = (Nat.card G : k) • a.1 := (Nat.cast_smul_eq_nsmul k (Nat.card G) a.1).symm
  rw [hsum, smul_smul, inv_mul_cancel₀ hG, one_smul]

/-- Applying an element of `G` before `traceLinearMap` leaves the trace unchanged. -/
@[simp, grind =]
theorem traceLinearMap_apply_aut [Finite G] (φ : G →* (A ≃ₙₐ[k] A))
    (hG : (Nat.card G : k) ≠ 0) (g : G) (x : A) :
    traceLinearMap φ hG (φ g x) = traceLinearMap φ hG x := by
  let _ := Fintype.ofFinite G
  refine Subtype.ext ?_
  simp only [traceLinearMap_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
  change φ h (φ g x) = φ (h * g) x
  rw [map_mul, NonUnitalAlgEquiv.mul_apply_eq]

/-- The trace operator is right `A^G`-linear: `t(x * a) = t(x) * a` for `a ∈ A^G`. -/
theorem traceLinearMap_mul_invariant [IsScalarTower k A A] [Finite G]
    (φ : G →* (A ≃ₙₐ[k] A)) (hG : (Nat.card G : k) ≠ 0) (x : A)
    (a : invariantSubalgebra φ) :
    traceLinearMap φ hG (x * a.1) = traceLinearMap φ hG x * a := by
  let _ := Fintype.ofFinite G
  refine Subtype.ext ?_
  change (traceLinearMap φ hG (x * a.1) : A) = (traceLinearMap φ hG x : A) * a.1
  rw [traceLinearMap_apply, traceLinearMap_apply, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_mul, a.2 g]

/-- The trace operator is left `A^G`-linear: `t(a * x) = a * t(x)` for `a ∈ A^G`. -/
theorem traceLinearMap_invariant_mul [IsScalarTower k A A] [Finite G]
    (φ : G →* (A ≃ₙₐ[k] A)) (hG : (Nat.card G : k) ≠ 0) (a : invariantSubalgebra φ)
    (x : A) :
    traceLinearMap φ hG (a.1 * x) = a * traceLinearMap φ hG x := by
  rw [mul_comm a.1 x, mul_comm a (traceLinearMap φ hG x)]
  exact traceLinearMap_mul_invariant φ hG x a

/-- The invariant subalgebra `A^G` and the trace kernel `ker t` are complementary subspaces
in `A`. -/
theorem isCompl_invariantSubalgebra_ker_trace [Finite G] (φ : G →* (A ≃ₙₐ[k] A))
    (hG : (Nat.card G : k) ≠ 0) :
    IsCompl (invariantSubalgebra φ).toSubmodule (LinearMap.ker (traceLinearMap φ hG)) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hxA, hxker⟩
    have h1 : traceLinearMap φ hG (⟨x, hxA⟩ : invariantSubalgebra φ).1 = 0 :=
      LinearMap.mem_ker.mp hxker
    rw [traceLinearMap_retraction] at h1
    have hx0 : x = 0 := congrArg Subtype.val h1
    simp [hx0]
  · rw [codisjoint_iff_le_sup]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨(traceLinearMap φ hG x : A), (traceLinearMap φ hG x).2,
      x - (traceLinearMap φ hG x : A), ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, traceLinearMap_retraction, sub_self]

/-- The retraction Jordan extending structure associated to `traceLinearMap` on
`LinearMap.ker (traceLinearMap φ hG)` is a twisted extending structure. -/
theorem isTwistedStruct_retractionJordanStruct_trace
    [SMulCommClass k A A] [IsScalarTower k A A] [IsCommJordan A]
    [Finite G] (φ : G →* (A ≃ₙₐ[k] A)) (hG : (Nat.card G : k) ≠ 0) :
    IsTwistedStruct
      (retractionJordanStruct
        (NonUnitalSubalgebraClass.subtype (invariantSubalgebra φ))
        (traceLinearMap φ hG) (fun a ↦ traceLinearMap_retraction φ hG a)) := by
  rw [isTwistedStruct_iff]
  ext x a
  have hact :
      (retractionJordanStruct
        (NonUnitalSubalgebraClass.subtype (invariantSubalgebra φ))
        (traceLinearMap φ hG) (fun a ↦ traceLinearMap_retraction φ hG a)).toDatum.leftAct x a =
      traceLinearMap φ hG (x.1 * a.1) := rfl
  rw [hact, traceLinearMap_mul_invariant, LinearMap.mem_ker.mp x.2, zero_mul]
  rfl

/-- Canonical trace-retraction reconstruction: `A` is isomorphic as an `A^G`-stabilizing Jordan
algebra to the twisted product `A^G #^• ker(t)` via `(a, x) ↦ a.1 + x.1`. -/
theorem retractionJordanStruct_trace_twisted_equiv
    [SMulCommClass k A A] [IsScalarTower k A A] [IsCommJordan A]
    [Finite G] (φ : G →* (A ≃ₙₐ[k] A)) (hG : (Nat.card G : k) ≠ 0) :
    let Ω := retractionJordanStruct
      (NonUnitalSubalgebraClass.subtype (invariantSubalgebra φ))
      (traceLinearMap φ hG) (fun a ↦ traceLinearMap_retraction φ hG a)
    IsTwistedStruct Ω ∧
      ∃ ψ : JordanUnifiedProd Ω ≃ₙₐ[k] A,
        (∀ u : JordanUnifiedProd Ω, ψ u = u.fst.1 + u.snd.1) ∧
        (∀ a : invariantSubalgebra φ, ψ (JordanUnifiedProd.iA Ω a) = a.1) := by
  refine ⟨isTwistedStruct_retractionJordanStruct_trace φ hG,
    retractionUnifiedProdEquiv _ _ _, fun _ ↦ rfl, fun a ↦ ?_⟩
  exact (retractionUnifiedProdEquiv_iA _ _ _ a).trans (NonUnitalSubalgebraClass.subtype_apply a)

end TraceOperator

/-! ### 3. Artin-type invariant theorem -/

section ArtinTheorem

/-- For any finite group `G` of invertible order in `k` acting on a commutative Jordan `k`-algebra
`A` via `φ : G →* (A ≃ₙₐ[k] A)` and any `k`-linear complement `V` of `A^G` in `A`, there exists
a twisted Jordan extending structure `Ω` of `A^G` through `V` and an `A^G`-stabilizing algebra
isomorphism `JordanUnifiedProd Ω ≃ₙₐ[k] A`. -/
theorem exists_twistedUnifiedProd_equiv_of_compl
    {k A G : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] [IsCommJordan A]
    [Group G] [Finite G] (hG : (Nat.card G : k) ≠ 0)
    (φ : G →* (A ≃ₙₐ[k] A))
    {V : Submodule k A} (hV : IsCompl (invariantSubalgebra φ).toSubmodule V) :
    ∃ Ω : JordanExtendingStruct k (invariantSubalgebra φ) V,
      IsTwistedStruct Ω ∧
        ∃ ψ : JordanUnifiedProd Ω ≃ₙₐ[k] A,
          ∀ a : invariantSubalgebra φ, ψ (JordanUnifiedProd.iA Ω a) = a.1 := by
  have hker := isCompl_invariantSubalgebra_ker_trace φ hG
  let e₁ : (A ⧸ (invariantSubalgebra φ).toSubmodule) ≃ₗ[k]
      LinearMap.ker (traceLinearMap φ hG) :=
    (invariantSubalgebra φ).toSubmodule.quotientEquivOfIsCompl
      (LinearMap.ker (traceLinearMap φ hG)) hker
  let e₂ : (A ⧸ (invariantSubalgebra φ).toSubmodule) ≃ₗ[k] V :=
    (invariantSubalgebra φ).toSubmodule.quotientEquivOfIsCompl V hV
  let e : LinearMap.ker (traceLinearMap φ hG) ≃ₗ[k] V := e₁.symm.trans e₂
  let Ω₀ := retractionJordanStruct
    (NonUnitalSubalgebraClass.subtype (invariantSubalgebra φ))
    (traceLinearMap φ hG) (fun a ↦ traceLinearMap_retraction φ hG a)
  refine ⟨Ω₀.mapEquiv e, (isTwistedStruct_retractionJordanStruct_trace φ hG).mapEquiv e,
    (JordanUnifiedProd.mapEquiv Ω₀ e).symm.trans (retractionUnifiedProdEquiv _ _ _), fun a ↦ ?_⟩
  have hmap : (JordanUnifiedProd.mapEquiv Ω₀ e).symm (JordanUnifiedProd.iA (Ω₀.mapEquiv e) a) =
      JordanUnifiedProd.iA Ω₀ a :=
    JordanUnifiedProd.ext_fst_snd rfl (map_zero e.symm)
  rw [NonUnitalAlgEquiv.trans_apply, hmap]
  exact (retractionUnifiedProdEquiv_iA _ _ _ a).trans (NonUnitalSubalgebraClass.subtype_apply a)

end ArtinTheorem

/-! ### 4. Cyclic trace kernel -/

section CyclicTraceKernel

/-- When `G` is a finite cyclic group generated by `g` with order invertible in `k`, the kernel of
`traceLinearMap φ hG` equals the range of `id - φ g`. -/
theorem ker_traceLinearMap_eq_range_id_sub
    {k A G : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
    [Group G] [Finite G] (hG : (Nat.card G : k) ≠ 0)
    (φ : G →* (A ≃ₙₐ[k] A)) {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g) :
    LinearMap.ker (traceLinearMap (k := k) φ hG) =
      LinearMap.range (LinearMap.id - (φ g).toLinearEquiv.toLinearMap) := by
  let _ := Fintype.ofFinite G
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    let eZ : Fin (orderOf g) ≃ G :=
      (finEquivZPowers hfin).trans
        ⟨Subtype.val, fun h ↦ ⟨h, hg h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hord : orderOf g = Nat.card G := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (orderOf g)]
      exact Fintype.card_congr eZ
    let n : ℕ := Nat.card G
    have hn_pos : 0 < n := Nat.card_pos
    have hsum_eq : (∑ h : G, φ h x) = ∑ j ∈ Finset.range n, φ (g ^ j) x := by
      have he1 : (∑ h : G, φ h x) = ∑ j : Fin (orderOf g), φ (g ^ (j : ℕ)) x := by
        refine (Fintype.sum_equiv eZ (fun j ↦ φ (g ^ (j : ℕ)) x) (fun h ↦ φ h x) fun _ ↦ ?_).symm
        rfl
      rw [he1, hord]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ φ (g ^ j) x) n
    have htrace0 : (∑ j ∈ Finset.range n, φ (g ^ j) x) = 0 := by
      have h0 : (traceLinearMap φ hG x : A) = 0 := congrArg Subtype.val hx
      rw [traceLinearMap_apply, hsum_eq] at h0
      have h1 := congrArg ((n : k) • ·) h0
      rwa [smul_smul, mul_inv_cancel₀ hG, one_smul, smul_zero] at h1
    let a : A := (n : k)⁻¹ • ∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : k) • φ (g ^ j) x
    refine ⟨a, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      NonUnitalAlgEquiv.toLinearEquiv_apply]
    have hφa : φ g a =
        (n : k)⁻¹ • ∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : k) • φ (g ^ (j + 1)) x := by
      simp only [a, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [← NonUnitalAlgEquiv.mul_apply_eq, ← map_mul, pow_succ']
    have ha_sum :
        (∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : k) • φ (g ^ j) x) =
        ((n - 1 : ℕ) : k) • x +
          ∑ j ∈ Finset.range (n - 1), ((n - 1 - (j + 1) : ℕ) : k) • φ (g ^ (j + 1)) x := by
      have hrange : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
      conv_lhs =>
        arg 1
        rw [hrange]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, map_one, NonUnitalAlgEquiv.one_apply_eq, Nat.sub_zero, add_comm]
    have ha_split : a = (n : k)⁻¹ • (((n - 1 : ℕ) : k) • x +
        ∑ j ∈ Finset.range (n - 1), ((n - 1 - (j + 1) : ℕ) : k) • φ (g ^ (j + 1)) x) := by
      dsimp only [a]
      rw [ha_sum]
    have hφa_sum :
        (∑ j ∈ Finset.range n, ((n - 1 - j : ℕ) : k) • φ (g ^ (j + 1)) x) =
        ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : k) • φ (g ^ (j + 1)) x := by
      have hrange : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
      conv_lhs =>
        arg 1
        rw [hrange]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
    have hφa_split : φ g a = (n : k)⁻¹ •
        ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : k) • φ (g ^ (j + 1)) x := by
      rw [hφa, hφa_sum]
    have hdiff_sum :
        (∑ j ∈ Finset.range (n - 1), ((n - 1 - (j + 1) : ℕ) : k) • φ (g ^ (j + 1)) x) -
          (∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : k) • φ (g ^ (j + 1)) x) =
        -(∑ j ∈ Finset.range (n - 1), φ (g ^ (j + 1)) x) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n - 1 := Finset.mem_range.mp hj
      have hnat : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one, ← sub_smul, sub_add_cancel_left, neg_one_smul]
    have hdiff_full :
        (((n - 1 : ℕ) : k) • x +
            ∑ j ∈ Finset.range (n - 1), ((n - 1 - (j + 1) : ℕ) : k) • φ (g ^ (j + 1)) x) -
          (∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : k) • φ (g ^ (j + 1)) x) =
        (n : k) • x := by
      have hcast : ((n - 1 : ℕ) : k) = (n : k) - 1 := by
        rw [Nat.cast_sub hn_pos, Nat.cast_one]
      have hsum_n : ∑ j ∈ Finset.range (n - 1), φ (g ^ (j + 1)) x = -x := by
        have hs := htrace0
        have hrange : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
        conv_lhs at hs =>
          arg 1
          rw [hrange]
        rw [Finset.sum_range_succ', pow_zero, map_one, NonUnitalAlgEquiv.one_apply_eq] at hs
        exact eq_neg_of_add_eq_zero_left hs
      rw [add_sub_assoc, hdiff_sum, hsum_n, neg_neg, hcast, sub_smul, one_smul, sub_add_cancel]
    calc a - φ g a
        = (n : k)⁻¹ •
            ((((n - 1 : ℕ) : k) • x +
              ∑ j ∈ Finset.range (n - 1), ((n - 1 - (j + 1) : ℕ) : k) • φ (g ^ (j + 1)) x) -
            (∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : k) • φ (g ^ (j + 1)) x)) := by
          conv_lhs =>
            lhs
            rw [ha_split]
          rw [hφa_split, ← smul_sub]
      _ = (n : k)⁻¹ • ((n : k) • x) := by rw [hdiff_full]
      _ = x := by rw [smul_smul, inv_mul_cancel₀ hG, one_smul]
  · rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      NonUnitalAlgEquiv.toLinearEquiv_apply, map_sub, traceLinearMap_apply_aut, sub_self]

/-- Set-level characterization of the trace kernel for a finite cyclic group action generated by
`g`: `(ker t : Set A) = { x : A | ∃ a : A, a - φ g a = x }`. -/
theorem coe_ker_traceLinearMap_eq_image_sub
    {k A G : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
    [Group G] [Finite G] (hG : (Nat.card G : k) ≠ 0)
    (φ : G →* (A ≃ₙₐ[k] A)) {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g) :
    (LinearMap.ker (traceLinearMap (k := k) φ hG) : Set A) =
      { x : A | ∃ a : A, a - φ g a = x } := by
  rw [ker_traceLinearMap_eq_range_id_sub hG φ hg]
  ext x
  simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, NonUnitalAlgEquiv.toLinearEquiv_apply, Set.mem_ofPred_eq]

end CyclicTraceKernel

end Papers.arxiv_2107_04970
