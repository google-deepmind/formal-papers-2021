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

public import Papers.arxiv_2107_04970.UnifiedProduct

/-!
# Reconstruction and Classification of Jordan Extending Structures

Formalization of the reconstruction and classification theorems from Section 2 of A. L. Agore and
G. Militaru, *Unified products for Jordan algebras. Applications* (`arXiv:2107.04970v4`):

1. **Reconstruction via linear retraction**: `retractionExtendingDatum`, `retractionJordanStruct`,
   `retractionUnifiedProdEquiv`, `exists_unifiedProd_equiv_of_compl`, and
   `exists_unifiedProd_equiv_of_subalgebra`.
2. **Stabilizing morphisms and classification**: `StabilizingHomPair`, `stabilizingHomEquiv`,
   `stabilizingHom_bijective_iff`, `stabilizingHom_costabilizes_iff`,
   `JordanExtendingStruct.Equiv`, `JClass`, and `jClassEquivJext`.

## Main declarations

- **Reconstruction**: `retractionExtendingDatum`, `retractionJordanStruct`,
  `retractionUnifiedProdEquiv`, `ExtendingDatum.mapEquiv`, `JordanExtendingStruct.mapEquiv`,
  `JordanUnifiedProd.mapEquiv`, `retractionOfCompl`, `exists_unifiedProd_equiv_of_compl`,
  `exists_unifiedProd_equiv_of_subalgebra`
- **Classification**: `StabilizingHomPair`, `stabilizingHom`, `stabilizingHomEquiv`,
  `stabilizingEquiv`, `stabilizingHom_bijective_iff`, `stabilizingHom_costabilizes_iff`,
  `JordanExtendingStruct.Equiv`, `JordanExtendingStruct.equiv_iff_exists_stabilizing_iso`,
  `JordanExtendingStruct.equivalence_equiv`, `JordanExtendingStruct.setoid`, `JClass`,
  `jClassEquivJext`

## Source correspondence

- `main.tex` (Section 2, ``):
  - ``, ``–`` — `retractionExtendingDatum`,
    `retractionJordanStruct`, `retractionUnifiedProdEquiv`, `exists_unifiedProd_equiv_of_compl`,
    `exists_unifiedProd_equiv_of_subalgebra`
  - ``, ``, `` — `StabilizingHomPair`,
    `stabilizingHomEquiv`, `JordanExtendingStruct.Equiv`, `JClass`, `jClassEquivJext`

## Formalization Notes

None.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan

/-! ### 1. Reconstruction via linear retraction -/

section Retraction
variable {k A E : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
  (ι : A →ₙₐ[k] E) (p : E →ₗ[k] A) (hp : ∀ a : A, p (ι a) = a)

/-- Projection `e ↦ e - ι (p e)` onto `LinearMap.ker p` for a retraction `p` of `ι`. -/
def retractionKerProj : E →ₗ[k] LinearMap.ker p :=
  { toFun := fun e ↦ ⟨e - ι (p e), by rw [LinearMap.mem_ker, map_sub, hp, sub_self]⟩
    map_add' := fun _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add]; abel)
    map_smul' := fun _ _ ↦ Subtype.ext (by
      simp only [SetLike.val_smul, map_smul, RingHom.id_apply, smul_sub]) }

/-- Bilinear map `(x, m) ↦ f (x.1 * g m)` used to define the retraction extending datum. -/
def retractionBilin {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : E →ₗ[k] N) (g : M →ₗ[k] E) (p : E →ₗ[k] A) : LinearMap.ker p →ₗ[k] M →ₗ[k] N :=
  { toFun := fun x ↦ f.comp ((LinearMap.mul k E x.1).comp g)
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.comp_apply, Submodule.coe_add, LinearMap.mul_apply', map_add,
        LinearMap.add_apply]
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.comp_apply, SetLike.val_smul, LinearMap.mul_apply', map_smul,
        LinearMap.smul_apply, RingHom.id_apply] }

/-- Extending datum `(◁_p, ▷_p, f_p, (·_V)_p)` on `LinearMap.ker p` induced by a linear retraction
`p : E →ₗ[k] A` of `ι : A →ₙₐ[k] E`. -/
def retractionExtendingDatum : ExtendingDatum k A (LinearMap.ker p) :=
  ⟨retractionBilin (retractionKerProj ι p hp) (ι : A →ₗ[k] E) p,
   retractionBilin p (ι : A →ₗ[k] E) p,
   retractionBilin p (LinearMap.ker p).subtype p,
   retractionBilin (retractionKerProj ι p hp) (LinearMap.ker p).subtype p⟩

@[simp, grind =] theorem retractionExtendingDatum_rightAct (x : LinearMap.ker p) (a : A) :
    ((retractionExtendingDatum ι p hp).rightAct x a).1 = x.1 * ι a - ι (p (x.1 * ι a)) := rfl
@[simp, grind =] theorem retractionExtendingDatum_leftAct (x : LinearMap.ker p) (a : A) :
    (retractionExtendingDatum ι p hp).leftAct x a = p (x.1 * ι a) := rfl
@[simp, grind =] theorem retractionExtendingDatum_cocycle (x y : LinearMap.ker p) :
    (retractionExtendingDatum ι p hp).cocycle x y = p (x.1 * y.1) := rfl
@[simp, grind =] theorem retractionExtendingDatum_mulV (x y : LinearMap.ker p) :
    ((retractionExtendingDatum ι p hp).mulV x y).1 = x.1 * y.1 - ι (p (x.1 * y.1)) := rfl

/-- Multiplicativity of `(a, x) ↦ ι a + x.1` on `UnifiedProd (retractionExtendingDatum ι p hp)`. -/
theorem retraction_add_mul (u v : UnifiedProd (retractionExtendingDatum ι p hp)) :
    ι (u * v).fst + (u * v).snd.1 = (ι u.fst + u.snd.1) * (ι v.fst + v.snd.1) := by
  simp only [UnifiedProd.mul_fst, UnifiedProd.mul_snd, Submodule.coe_add,
    retractionExtendingDatum_leftAct, retractionExtendingDatum_cocycle,
    retractionExtendingDatum_rightAct, retractionExtendingDatum_mulV, map_add, map_mul,
    add_mul, mul_add, mul_comm (ι u.fst) v.snd.1]; abel

/-- When `E` is a commutative Jordan `k`-algebra, `retractionExtendingDatum ι p hp` is a Jordan
extending structure of `A` through `LinearMap.ker p`. -/
def retractionJordanStruct [IsCommJordan E] : JordanExtendingStruct k A (LinearMap.ker p) where
  toDatum := retractionExtendingDatum ι p hp
  isJordan := by
    let φ : UnifiedProd (retractionExtendingDatum ι p hp) → E := fun u ↦ ι u.fst + u.snd.1
    have hφ_inj : Function.Injective φ := fun u v h ↦ by
      have hfst : u.fst = v.fst := by
        simpa [φ, map_add, hp, LinearMap.mem_ker.mp u.snd.2, LinearMap.mem_ker.mp v.snd.2] using
          congrArg p h
      have h' : ι u.fst + u.snd.1 = ι u.fst + v.snd.1 := by simpa [φ, hfst] using h
      exact UnifiedProd.ext hfst (Subtype.ext (add_left_cancel h'))
    have hφ_mul : ∀ u v, φ (u * v) = φ u * φ v := retraction_add_mul ι p hp
    exact ⟨fun u v ↦ hφ_inj (by rw [hφ_mul, hφ_mul, mul_comm]),
      fun u v ↦ hφ_inj (by simp only [hφ_mul]; exact jordan_eq_of_isCommJordan (φ u) (φ v))⟩

/-- Canonical `A`-stabilizing isomorphism
`JordanUnifiedProd (retractionJordanStruct ι p hp) ≃ₙₐ[k] E` sending `(a, x) ↦ ι a + x.1`. -/
def retractionUnifiedProdEquiv [IsCommJordan E] :
    JordanUnifiedProd (retractionJordanStruct ι p hp) ≃ₙₐ[k] E :=
  { toFun := fun u ↦ ι u.fst + u.snd.1
    invFun := fun e ↦ .mk' (p e) ⟨e - ι (p e), by rw [LinearMap.mem_ker, map_sub, hp, sub_self]⟩
    left_inv := fun u ↦ JordanUnifiedProd.ext_fst_snd
      (by simp [map_add, hp, LinearMap.mem_ker.mp u.snd.2])
      (Subtype.ext <| by simp [map_add, hp, LinearMap.mem_ker.mp u.snd.2])
    right_inv := fun _ ↦ by simp
    map_mul' := fun u v ↦ retraction_add_mul ι p hp u.toUnified v.toUnified
    map_add' := fun _ _ ↦ by
      simp only [JordanUnifiedProd.add_fst, JordanUnifiedProd.add_snd, Submodule.coe_add, map_add]
      abel
    map_smul' := fun _ _ ↦ by
      simp only [JordanUnifiedProd.smul_fst, JordanUnifiedProd.smul_snd, SetLike.val_smul, map_smul,
        smul_add] }
@[simp, grind =] theorem retractionUnifiedProdEquiv_apply [IsCommJordan E]
    (u : JordanUnifiedProd (retractionJordanStruct ι p hp)) :
    retractionUnifiedProdEquiv ι p hp u = ι u.fst + u.snd.1 := rfl
@[grind =] theorem retractionUnifiedProdEquiv_iA [IsCommJordan E] (a : A) :
    retractionUnifiedProdEquiv ι p hp (JordanUnifiedProd.iA _ a) = ι a := by simp
end Retraction

section FieldReconstruction

section MapEquiv
variable {k A V₁ V₂ : Type*} [CommRing k] [AddCommGroup A] [Module k A]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

/-- Transport an extending datum along a `k`-linear equivalence `e : V₁ ≃ₗ[k] V₂`. -/
def ExtendingDatum.mapEquiv (Ω : ExtendingDatum k A V₁) (e : V₁ ≃ₗ[k] V₂) :
    ExtendingDatum k A V₂ where
  rightAct :=
    ⟨⟨fun y ↦ e.toLinearMap.comp (Ω.rightAct (e.symm y)), fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩,
     fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩
  leftAct := Ω.leftAct.comp e.symm.toLinearMap
  cocycle :=
    ⟨⟨fun y ↦ (Ω.cocycle (e.symm y)).comp e.symm.toLinearMap,
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩, fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩
  mulV :=
    ⟨⟨fun y ↦ e.toLinearMap.comp ((Ω.mulV (e.symm y)).comp e.symm.toLinearMap),
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩, fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩

@[simp, grind =] theorem ExtendingDatum.mapEquiv_rightAct (Ω : ExtendingDatum k A V₁)
    (e : V₁ ≃ₗ[k] V₂) (y : V₂) (a : A) :
    (Ω.mapEquiv e).rightAct y a = e (Ω.rightAct (e.symm y) a) := rfl
@[simp, grind =] theorem ExtendingDatum.mapEquiv_leftAct (Ω : ExtendingDatum k A V₁)
    (e : V₁ ≃ₗ[k] V₂) (y : V₂) (a : A) :
    (Ω.mapEquiv e).leftAct y a = Ω.leftAct (e.symm y) a := rfl
@[simp, grind =] theorem ExtendingDatum.mapEquiv_cocycle (Ω : ExtendingDatum k A V₁)
    (e : V₁ ≃ₗ[k] V₂) (y z : V₂) :
    (Ω.mapEquiv e).cocycle y z = Ω.cocycle (e.symm y) (e.symm z) := rfl
@[simp, grind =] theorem ExtendingDatum.mapEquiv_mulV (Ω : ExtendingDatum k A V₁)
    (e : V₁ ≃ₗ[k] V₂) (y z : V₂) :
    (Ω.mapEquiv e).mulV y z = e (Ω.mulV (e.symm y) (e.symm z)) := rfl

end MapEquiv

section JordanMapEquiv
variable {k A V₁ V₂ : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

/-- Transport a Jordan extending structure along a `k`-linear equivalence `e : V₁ ≃ₗ[k] V₂`. -/
def JordanExtendingStruct.mapEquiv (Ω : JordanExtendingStruct k A V₁) (e : V₁ ≃ₗ[k] V₂) :
    JordanExtendingStruct k A V₂ where
  toDatum := Ω.toDatum.mapEquiv e
  isJordan := by
    let ψ : UnifiedProd Ω.toDatum → UnifiedProd (Ω.toDatum.mapEquiv e) := fun u ↦ ⟨u.fst, e u.snd⟩
    have hψ_surj : Function.Surjective ψ := fun w ↦
      ⟨⟨w.fst, e.symm w.snd⟩, UnifiedProd.ext rfl (e.apply_symm_apply w.snd)⟩
    have hψ_mul : ∀ u v, ψ (u * v) = ψ u * ψ v := fun _ _ ↦
      UnifiedProd.ext (by simp [ψ]) (by simp [ψ])
    refine ⟨fun w₁ w₂ ↦ ?_, fun w₁ w₂ ↦ ?_⟩
    · obtain ⟨u₁, rfl⟩ := hψ_surj w₁; obtain ⟨u₂, rfl⟩ := hψ_surj w₂
      rw [← hψ_mul, ← hψ_mul, Ω.isJordan.1 u₁ u₂]
    · obtain ⟨u₁, rfl⟩ := hψ_surj w₁; obtain ⟨u₂, rfl⟩ := hψ_surj w₂
      simp only [← hψ_mul]; rw [Ω.isJordan.2 u₁ u₂]

@[simp, grind =] theorem JordanExtendingStruct.mapEquiv_toDatum
    (Ω : JordanExtendingStruct k A V₁) (e : V₁ ≃ₗ[k] V₂) :
    (Ω.mapEquiv e).toDatum = Ω.toDatum.mapEquiv e := rfl

/-- Canonical `A`-stabilizing isomorphism
`JordanUnifiedProd Ω ≃ₙₐ[k] JordanUnifiedProd (Ω.mapEquiv e)` induced by `e : V₁ ≃ₗ[k] V₂`. -/
def JordanUnifiedProd.mapEquiv (Ω : JordanExtendingStruct k A V₁) (e : V₁ ≃ₗ[k] V₂) :
    JordanUnifiedProd Ω ≃ₙₐ[k] JordanUnifiedProd (Ω.mapEquiv e) where
  toFun u := mk' u.fst (e u.snd)
  invFun w := mk' w.fst (e.symm w.snd)
  left_inv u := ext_fst_snd rfl (e.symm_apply_apply u.snd)
  right_inv w := ext_fst_snd rfl (e.apply_symm_apply w.snd)
  map_mul' u v := ext_fst_snd
    (by rw [mk'_fst, mul_fst, mul_fst, mk'_fst, mk'_fst, mk'_snd, mk'_snd]
        simp [JordanExtendingStruct.mapEquiv])
    (by rw [mk'_snd, mul_snd, mul_snd, mk'_fst, mk'_fst, mk'_snd, mk'_snd]
        simp [JordanExtendingStruct.mapEquiv])
  map_add' u v := ext_fst_snd rfl (map_add e u.snd v.snd)
  map_smul' r u := ext_fst_snd rfl (map_smul e r u.snd)

end JordanMapEquiv

/-- Unique linear retraction `p : E →ₗ[k] A` with `p (ι a) = a` and `LinearMap.ker p = V` for an
injective `ι : A →ₗ[k] E` and complement `V` of `LinearMap.range ι`. -/
noncomputable def retractionOfCompl {k A E : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup E] [Module k E] (ι : A →ₗ[k] E) (hι : Function.Injective ι)
    {V : Submodule k E} (hV : IsCompl (LinearMap.range ι) V) :
    { p : E →ₗ[k] A // (∀ a : A, p (ι a) = a) ∧ LinearMap.ker p = V } := by
  let eA : A ≃ₗ[k] LinearMap.range ι := LinearEquiv.ofInjective ι hι
  let proj : E →ₗ[k] LinearMap.range ι := Submodule.projectionOnto (LinearMap.range ι) V hV
  let p : E →ₗ[k] A := eA.symm.toLinearMap.comp proj
  refine ⟨p, fun a ↦ ?_, ?_⟩
  · change eA.symm (proj (ι a)) = a
    rw [Submodule.projectionOnto_apply_left hV ⟨ι a, ⟨a, rfl⟩⟩]
    exact eA.symm_apply_apply a
  · ext x
    simp only [LinearMap.mem_ker, p, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      EmbeddingLike.map_eq_zero_iff]
    exact Submodule.projectionOnto_apply_eq_zero_iff hV

variable {k A E : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
  [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
  [IsCommJordan E]

/-- Fixed-complement reconstruction: for any commutative Jordan algebra `E`, injective
`ι : A →ₙₐ[k] E`, and complement `V` of `LinearMap.range ι`, there exist
`Ω : JordanExtendingStruct k A V` and `φ : JordanUnifiedProd Ω ≃ₙₐ[k] E` with
`φ (a, x) = ι a + x.1`. -/
theorem exists_unifiedProd_equiv_of_compl (ι : A →ₙₐ[k] E) (hι : Function.Injective ι)
    {V : Submodule k E} (hV : IsCompl (LinearMap.range (ι : A →ₗ[k] E)) V) :
    ∃ (Ω : JordanExtendingStruct k A V) (φ : JordanUnifiedProd Ω ≃ₙₐ[k] E),
      ∀ u : JordanUnifiedProd Ω, φ u = ι u.fst + u.snd.1 := by
  obtain ⟨p, hp, hker⟩ := retractionOfCompl (ι : A →ₗ[k] E) hι hV
  let eV : LinearMap.ker p ≃ₗ[k] V := LinearEquiv.ofEq (LinearMap.ker p) V hker
  let Ω₀ := retractionJordanStruct ι p hp
  refine ⟨Ω₀.mapEquiv eV,
    (JordanUnifiedProd.mapEquiv Ω₀ eV).symm.trans (retractionUnifiedProdEquiv ι p hp), fun u ↦ ?_⟩
  simp only [NonUnitalAlgEquiv.trans_apply]; rfl

/-- Every commutative Jordan algebra `E` containing `A` is isomorphic via an `A`-stabilizing
isomorphism to a unified product `JordanUnifiedProd Ω` over a complement subspace
`V : Submodule k E`. -/
theorem exists_unifiedProd_equiv_of_subalgebra (ι : A →ₙₐ[k] E) (hι : Function.Injective ι) :
    ∃ (V : Submodule k E) (Ω : JordanExtendingStruct k A V) (φ : JordanUnifiedProd Ω ≃ₙₐ[k] E),
      IsCompl (LinearMap.range (ι : A →ₗ[k] E)) V ∧
        ∀ a : A, φ (JordanUnifiedProd.iA Ω a) = ι a := by
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (LinearMap.range (ι : A →ₗ[k] E))
  obtain ⟨Ω, φ, hφ⟩ := exists_unifiedProd_equiv_of_compl ι hι hV
  exact ⟨V, Ω, φ, hV, fun a ↦ by rw [hφ]; simp⟩
end FieldReconstruction

/-! ### 2. Stabilizing morphisms and classification -/

section StabilizingMorphisms
variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V] {Ω Ω' : JordanExtendingStruct k A V}

/-- A pair `(r, v)` of `k`-linear maps `r : V →ₗ[k] A` and `v : V →ₗ[k] V` satisfying `(M1)`–`(M4)`
between Jordan extending structures `Ω` and `Ω'`. -/
@[ext]
structure StabilizingHomPair (Ω Ω' : JordanExtendingStruct k A V) where
  /-- Linear map `r : V →ₗ[k] A`. -/
  r : V →ₗ[k] A
  /-- Linear map `v : V →ₗ[k] V`. -/
  v : V →ₗ[k] V
  /-- `(M1)`: `v(x) ◁' a = v(x ◁ a)`. -/
  m1 : ∀ (a : A) (x : V), Ω'.toDatum.rightAct (v x) a = v (Ω.toDatum.rightAct x a)
  /-- `(M2)`: `v(x) ▷' a = r(x ◁ a) + x ▷ a - a * r(x)`. -/
  m2 : ∀ (a : A) (x : V),
    Ω'.toDatum.leftAct (v x) a = r (Ω.toDatum.rightAct x a) + Ω.toDatum.leftAct x a - a * r x
  /-- `(M3)`: `v(x ·_V y) = v(x) ·_V' v(y) + v(x) ◁' r(y) + v(y) ◁' r(x)`. -/
  m3 : ∀ x y : V,
    v (Ω.toDatum.mulV x y) =
      Ω'.toDatum.mulV (v x) (v y) + Ω'.toDatum.rightAct (v x) (r y) +
        Ω'.toDatum.rightAct (v y) (r x)
  /-- `(M4)`: `r(x ·_V y) = r(x) * r(y) + v(x) ▷' r(y) + v(y) ▷' r(x) + f'(v x, v y) - f(x, y)`. -/
  m4 : ∀ x y : V,
    r (Ω.toDatum.mulV x y) =
      r x * r y + Ω'.toDatum.leftAct (v x) (r y) + Ω'.toDatum.leftAct (v y) (r x) +
        Ω'.toDatum.cocycle (v x) (v y) - Ω.toDatum.cocycle x y

/-- The `A`-stabilizing Jordan algebra homomorphism `ψ_(r, v)` sending `(a, x) ↦ (a + r x, v x)`. -/
def stabilizingHom (p : StabilizingHomPair Ω Ω') :
    JordanUnifiedProd Ω →ₙₐ[k] JordanUnifiedProd Ω' where
  toFun u := JordanUnifiedProd.mk' (u.fst + p.r u.snd) (p.v u.snd)
  map_smul' _ _ := JordanUnifiedProd.ext_fst_snd (by simp) (by simp)
  map_zero' := JordanUnifiedProd.ext_fst_snd (by simp) (by simp)
  map_add' _ _ := JordanUnifiedProd.ext_fst_snd (by simp; abel) (by simp)
  map_mul' u w := JordanUnifiedProd.ext_fst_snd
    (by simp only [JordanUnifiedProd.mul_fst, JordanUnifiedProd.mul_snd, JordanUnifiedProd.mk'_fst,
          JordanUnifiedProd.mk'_snd, map_add, add_mul, mul_add]
        rw [p.m2 w.fst u.snd, p.m2 u.fst w.snd, p.m4 u.snd w.snd, mul_comm (p.r u.snd) w.fst]; abel)
    (by simp only [JordanUnifiedProd.mul_snd, JordanUnifiedProd.mk'_fst,
          JordanUnifiedProd.mk'_snd, map_add]
        rw [← p.m1 w.fst u.snd, ← p.m1 u.fst w.snd, p.m3 u.snd w.snd]; abel)

@[simp, grind =] theorem stabilizingHom_fst (p : StabilizingHomPair Ω Ω')
    (u : JordanUnifiedProd Ω) : (stabilizingHom p u).fst = u.fst + p.r u.snd := rfl
@[simp, grind =] theorem stabilizingHom_snd (p : StabilizingHomPair Ω Ω')
    (u : JordanUnifiedProd Ω) : (stabilizingHom p u).snd = p.v u.snd := rfl
@[simp, grind =] theorem stabilizingHom_iA (p : StabilizingHomPair Ω Ω') (a : A) :
    stabilizingHom p (JordanUnifiedProd.iA Ω a) = JordanUnifiedProd.iA Ω' a :=
  JordanUnifiedProd.ext_fst_snd (by simp) (by simp)

/-- Bijection between `StabilizingHomPair Ω Ω'` and `A`-stabilizing morphisms
`JordanUnifiedProd Ω →ₙₐ[k] JordanUnifiedProd Ω'`. -/
def stabilizingHomEquiv :
    StabilizingHomPair Ω Ω' ≃
      { ψ : JordanUnifiedProd Ω →ₙₐ[k] JordanUnifiedProd Ω' //
          ∀ a : A, ψ (JordanUnifiedProd.iA Ω a) = JordanUnifiedProd.iA Ω' a } where
  toFun p := ⟨stabilizingHom p, stabilizingHom_iA p⟩
  invFun ψ :=
    let inr' : V →ₗ[k] JordanUnifiedProd Ω :=
      { toFun := fun x ↦ .mk' 0 x
        map_add' := fun _ _ ↦ JordanUnifiedProd.ext_fst_snd (add_zero 0).symm rfl
        map_smul' := fun c _ ↦ JordanUnifiedProd.ext_fst_snd (smul_zero c).symm rfl }
    let r : V →ₗ[k] A :=
      { toFun := fun x ↦ (ψ.1 (inr' x)).fst
        map_add' := fun _ _ ↦ by rw [map_add, map_add, JordanUnifiedProd.add_fst]
        map_smul' := fun _ _ ↦ by
          rw [map_smul, map_smul, JordanUnifiedProd.smul_fst, RingHom.id_apply] }
    let v : V →ₗ[k] V :=
      { toFun := fun x ↦ (ψ.1 (inr' x)).snd
        map_add' := fun _ _ ↦ by rw [map_add, map_add, JordanUnifiedProd.add_snd]
        map_smul' := fun _ _ ↦ by
          rw [map_smul, map_smul, JordanUnifiedProd.smul_snd, RingHom.id_apply] }
    have hψ_apply : ∀ (a : A) (x : V), ψ.1 (.mk' a x) = .mk' (a + r x) (v x) := fun a x ↦ by
      have hsplit : JordanUnifiedProd.mk' (Ω := Ω) a x = .iA Ω a + inr' x :=
        JordanUnifiedProd.ext_fst_snd (add_zero a).symm (zero_add x).symm
      rw [hsplit, map_add, ψ.2 a]; exact JordanUnifiedProd.ext_fst_snd rfl (zero_add (v x))
    have hmul_ax : ∀ (a : A) (x : V), JordanUnifiedProd.iA Ω a * inr' x =
        .mk' (Ω.toDatum.leftAct x a) (Ω.toDatum.rightAct x a) := fun _ _ ↦
      JordanUnifiedProd.ext_fst_snd (by simp [inr']) (by simp [inr'])
    have hmul_xy : ∀ x y : V, inr' x * inr' y =
        .mk' (Ω.toDatum.cocycle x y) (Ω.toDatum.mulV x y) := fun _ _ ↦
      JordanUnifiedProd.ext_fst_snd (by simp [inr']) (by simp [inr'])
    { r := r, v := v
      m1 := fun a x ↦ by
        have hm := congrArg JordanUnifiedProd.snd (map_mul ψ.1 (.iA Ω a) (inr' x))
        rw [hmul_ax, hψ_apply, ψ.2 a, show inr' x = .mk' 0 x from rfl, hψ_apply 0 x] at hm
        simpa [JordanUnifiedProd.mul_snd] using hm.symm
      m2 := fun a x ↦ by
        have hm := congrArg JordanUnifiedProd.fst (map_mul ψ.1 (.iA Ω a) (inr' x))
        rw [hmul_ax, hψ_apply, ψ.2 a, show inr' x = .mk' 0 x from rfl, hψ_apply 0 x] at hm
        simp only [JordanUnifiedProd.mul_fst, JordanUnifiedProd.iA_fst, JordanUnifiedProd.iA_snd,
          JordanUnifiedProd.mk'_fst, JordanUnifiedProd.mk'_snd, map_zero, LinearMap.zero_apply,
          add_zero, zero_add] at hm
        exact eq_sub_of_add_eq' (hm.symm.trans (add_comm _ _))
      m3 := fun x y ↦ by
        have hm := congrArg JordanUnifiedProd.snd (map_mul ψ.1 (inr' x) (inr' y))
        rw [hmul_xy, hψ_apply, show inr' x = .mk' 0 x from rfl, show inr' y = .mk' 0 y from rfl,
          hψ_apply 0 x, hψ_apply 0 y] at hm
        simp only [JordanUnifiedProd.mul_snd, JordanUnifiedProd.mk'_fst,
          JordanUnifiedProd.mk'_snd, zero_add] at hm
        rw [hm]; abel
      m4 := fun x y ↦ by
        have hm := congrArg JordanUnifiedProd.fst (map_mul ψ.1 (inr' x) (inr' y))
        rw [hmul_xy, hψ_apply, show inr' x = .mk' 0 x from rfl, show inr' y = .mk' 0 y from rfl,
          hψ_apply 0 x, hψ_apply 0 y] at hm
        simp only [JordanUnifiedProd.mul_fst, JordanUnifiedProd.mk'_fst,
          JordanUnifiedProd.mk'_snd, zero_add] at hm
        exact eq_sub_of_add_eq' hm }
  left_inv p := by ext x <;> simp [stabilizingHom]
  right_inv ψ := Subtype.ext <| NonUnitalAlgHom.ext fun u ↦ by
    have hsplit : u = JordanUnifiedProd.iA Ω u.fst + .mk' 0 u.snd :=
      JordanUnifiedProd.ext_fst_snd (add_zero u.fst).symm (zero_add u.snd).symm
    refine JordanUnifiedProd.ext_fst_snd ?_ ?_
    · change u.fst + (ψ.1 (.mk' 0 u.snd)).fst = (ψ.1 u).fst
      conv_rhs => rw [hsplit]; rw [map_add, ψ.2 u.fst]
      rfl
    · change (ψ.1 (.mk' 0 u.snd)).snd = (ψ.1 u).snd
      conv_rhs => rw [hsplit]; rw [map_add, ψ.2 u.fst]
      simp

/-- Explicit isomorphism `JordanUnifiedProd Ω ≃ₙₐ[k] JordanUnifiedProd Ω'` with inverse
`(b, y) ↦ (b - p.r (e.symm y), e.symm y)` when `p.v = e`. -/
def stabilizingEquiv (p : StabilizingHomPair Ω Ω') (e : V ≃ₗ[k] V) (he : ∀ x, p.v x = e x) :
    JordanUnifiedProd Ω ≃ₙₐ[k] JordanUnifiedProd Ω' :=
  { toFun := stabilizingHom p, invFun := fun u ↦ .mk' (u.fst - p.r (e.symm u.snd)) (e.symm u.snd),
    left_inv := fun _ ↦ JordanUnifiedProd.ext_fst_snd (by simp [he]) (by simp [he]),
    right_inv := fun _ ↦ JordanUnifiedProd.ext_fst_snd (by simp) (by simp [he]),
    map_mul' := map_mul (stabilizingHom p), map_add' := map_add (stabilizingHom p),
    map_smul' := map_smul (stabilizingHom p) }
@[simp, grind =] theorem stabilizingEquiv_apply (p : StabilizingHomPair Ω Ω') (e : V ≃ₗ[k] V)
    (he : ∀ x, p.v x = e x) (u : JordanUnifiedProd Ω) :
    stabilizingEquiv p e he u = stabilizingHom p u := rfl
@[simp, grind =] theorem stabilizingEquiv_symm_apply (p : StabilizingHomPair Ω Ω') (e : V ≃ₗ[k] V)
    (he : ∀ x, p.v x = e x) (u : JordanUnifiedProd Ω') :
    (stabilizingEquiv p e he).symm u =
      JordanUnifiedProd.mk' (u.fst - p.r (e.symm u.snd)) (e.symm u.snd) := rfl

/-- `stabilizingHom p` is bijective if and only if `p.v` is bijective. -/
theorem stabilizingHom_bijective_iff (p : StabilizingHomPair Ω Ω') :
    Function.Bijective (stabilizingHom p) ↔ Function.Bijective p.v := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x y hxy ↦ congrArg JordanUnifiedProd.snd (hinj (JordanUnifiedProd.ext_fst_snd
        (by simp) hxy : stabilizingHom p (JordanUnifiedProd.mk' (-p.r x) x) =
          stabilizingHom p (JordanUnifiedProd.mk' (-p.r y) y))),
      fun y ↦ let ⟨u, hu⟩ := hsurj (JordanUnifiedProd.mk' 0 y)
        ⟨u.snd, congrArg JordanUnifiedProd.snd hu⟩⟩
  · intro hv; exact (stabilizingEquiv p (LinearEquiv.ofBijective p.v hv) fun _ ↦ rfl).bijective

/-- `stabilizingHom p` co-stabilizes `V` if and only if `p.v = LinearMap.id`. -/
theorem stabilizingHom_costabilizes_iff (p : StabilizingHomPair Ω Ω') :
    (∀ u : JordanUnifiedProd Ω, (stabilizingHom p u).snd = u.snd) ↔ p.v = LinearMap.id :=
  ⟨fun h ↦ LinearMap.ext fun x ↦ h (JordanUnifiedProd.mk' 0 x), fun h u ↦ by simp [h]⟩

end StabilizingMorphisms

section EquivalenceAndMainTheorem

namespace JordanExtendingStruct

variable {k A V : Type*} [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- Two Jordan extending structures `Ω, Ω'` of `A` through `V` are *equivalent* if there exist
`r : V →ₗ[k] A` and `v : V ≃ₗ[k] V` expressing `Ω'` in terms of `Ω` via the four transformation
formulas. -/
def Equiv (Ω Ω' : JordanExtendingStruct k A V) : Prop :=
  ∃ (r : V →ₗ[k] A) (v : V ≃ₗ[k] V),
    (∀ (a : A) (x : V), Ω'.toDatum.rightAct x a = v (Ω.toDatum.rightAct (v.symm x) a)) ∧
    (∀ (a : A) (x : V), Ω'.toDatum.leftAct x a =
      r (Ω.toDatum.rightAct (v.symm x) a) + Ω.toDatum.leftAct (v.symm x) a - a * r (v.symm x)) ∧
    (∀ x y : V, Ω'.toDatum.cocycle x y =
      Ω.toDatum.cocycle (v.symm x) (v.symm y) + r (Ω.toDatum.mulV (v.symm x) (v.symm y)) +
        r (v.symm x) * r (v.symm y) - r (Ω.toDatum.rightAct (v.symm x) (r (v.symm y))) -
        Ω.toDatum.leftAct (v.symm x) (r (v.symm y)) -
        r (Ω.toDatum.rightAct (v.symm y) (r (v.symm x))) -
        Ω.toDatum.leftAct (v.symm y) (r (v.symm x))) ∧
    (∀ x y : V, Ω'.toDatum.mulV x y = v (Ω.toDatum.mulV (v.symm x) (v.symm y)) -
      v (Ω.toDatum.rightAct (v.symm x) (r (v.symm y))) -
      v (Ω.toDatum.rightAct (v.symm y) (r (v.symm x))))

/-- Definitional unfolding of `JordanExtendingStruct.Equiv`. -/
theorem equiv_def (Ω Ω' : JordanExtendingStruct k A V) :
    Equiv Ω Ω' = ∃ (r : V →ₗ[k] A) (v : V ≃ₗ[k] V),
      (∀ (a : A) (x : V), Ω'.toDatum.rightAct x a = v (Ω.toDatum.rightAct (v.symm x) a)) ∧
      (∀ (a : A) (x : V), Ω'.toDatum.leftAct x a =
        r (Ω.toDatum.rightAct (v.symm x) a) + Ω.toDatum.leftAct (v.symm x) a - a * r (v.symm x)) ∧
      (∀ x y : V, Ω'.toDatum.cocycle x y =
        Ω.toDatum.cocycle (v.symm x) (v.symm y) + r (Ω.toDatum.mulV (v.symm x) (v.symm y)) +
          r (v.symm x) * r (v.symm y) - r (Ω.toDatum.rightAct (v.symm x) (r (v.symm y))) -
          Ω.toDatum.leftAct (v.symm x) (r (v.symm y)) -
          r (Ω.toDatum.rightAct (v.symm y) (r (v.symm x))) -
          Ω.toDatum.leftAct (v.symm y) (r (v.symm x))) ∧
      (∀ x y : V, Ω'.toDatum.mulV x y = v (Ω.toDatum.mulV (v.symm x) (v.symm y)) -
        v (Ω.toDatum.rightAct (v.symm x) (r (v.symm y))) -
        v (Ω.toDatum.rightAct (v.symm y) (r (v.symm x)))) := rfl

/-- Equivalence of Jordan extending structures holds if and only if there exists an
`A`-stabilizing isomorphism `JordanUnifiedProd Ω ≃ₙₐ[k] JordanUnifiedProd Ω'`. -/
theorem equiv_iff_exists_stabilizing_iso (Ω Ω' : JordanExtendingStruct k A V) :
    Ω.Equiv Ω' ↔ ∃ ψ : JordanUnifiedProd Ω ≃ₙₐ[k] JordanUnifiedProd Ω',
      ∀ a : A, ψ (JordanUnifiedProd.iA Ω a) = JordanUnifiedProd.iA Ω' a := by
  constructor
  · rintro ⟨r, v, h1, h2, h3, h4⟩
    let p : StabilizingHomPair Ω Ω' :=
      { r := r, v := v.toLinearMap, m1 := fun a x ↦ by simpa using h1 a (v x)
        m2 := fun a x ↦ by simpa using h2 a (v x)
        m3 := fun x y ↦ by
          have h1x := h1 (r y) (v x); have h1y := h1 (r x) (v y); have hm4 := h4 (v x) (v y)
          simp only [LinearEquiv.symm_apply_apply] at h1x h1y hm4
          simp only [LinearEquiv.coe_toLinearMap]; rw [hm4, h1x, h1y]; abel
        m4 := fun x y ↦ by
          have h2x := h2 (r y) (v x); have h2y := h2 (r x) (v y); have hm3 := h3 (v x) (v y)
          simp only [LinearEquiv.symm_apply_apply] at h2x h2y hm3
          simp only [LinearEquiv.coe_toLinearMap]; rw [hm3, h2x, h2y, mul_comm (r y) (r x)]; abel }
    exact ⟨stabilizingEquiv p v fun _ ↦ rfl, fun a ↦ stabilizingHom_iA p a⟩
  · rintro ⟨ψ, hψ⟩
    let p := stabilizingHomEquiv.symm ⟨ψ.toNonUnitalAlgHom, hψ⟩
    have hp_eq : stabilizingHom p = ψ.toNonUnitalAlgHom :=
      congrArg Subtype.val (stabilizingHomEquiv.apply_symm_apply ⟨ψ.toNonUnitalAlgHom, hψ⟩)
    let v : V ≃ₗ[k] V :=
      LinearEquiv.ofBijective p.v ((stabilizingHom_bijective_iff p).mp (hp_eq ▸ ψ.bijective))
    have hv_symm : ∀ x : V, p.v (v.symm x) = x := v.apply_symm_apply
    refine ⟨p.r, v, fun a x ↦ ?_, fun a x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h := p.m1 a (v.symm x); rwa [hv_symm] at h
    · have h := p.m2 a (v.symm x); rwa [hv_symm] at h
    · have h2x := p.m2 (p.r (v.symm y)) (v.symm x); have h2y := p.m2 (p.r (v.symm x)) (v.symm y)
      have h4 := p.m4 (v.symm x) (v.symm y)
      rw [hv_symm, hv_symm] at h4; rw [hv_symm] at h2x h2y
      rw [h2x, h2y, mul_comm (p.r (v.symm y)) (p.r (v.symm x))] at h4
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr h4]; abel)
    · have h1x := p.m1 (p.r (v.symm y)) (v.symm x); have h1y := p.m1 (p.r (v.symm x)) (v.symm y)
      have h3 := p.m3 (v.symm x) (v.symm y)
      rw [hv_symm, hv_symm] at h3; rw [hv_symm] at h1x h1y; rw [h1x, h1y] at h3
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr h3]; abel)
/-- `JordanExtendingStruct.Equiv` is an equivalence relation on `JordanExtendingStruct k A V`. -/
theorem equivalence_equiv : Equivalence (Equiv (k := k) (A := A) (V := V)) :=
  ⟨fun Ω ↦ (equiv_iff_exists_stabilizing_iso Ω Ω).mpr ⟨NonUnitalAlgEquiv.refl k _, fun _ ↦ rfl⟩,
   fun {Ω₁ Ω₂} h ↦ let ⟨ψ, hψ⟩ := (equiv_iff_exists_stabilizing_iso Ω₁ Ω₂).mp h
     (equiv_iff_exists_stabilizing_iso Ω₂ Ω₁).mpr
       ⟨ψ.symm, fun a ↦ by rw [← hψ a, ψ.symm_apply_apply]⟩,
   fun {Ω₁ Ω₂ Ω₃} h₁₂ h₂₃ ↦
     let ⟨ψ₁, h₁⟩ := (equiv_iff_exists_stabilizing_iso Ω₁ Ω₂).mp h₁₂
     let ⟨ψ₂, h₂⟩ := (equiv_iff_exists_stabilizing_iso Ω₂ Ω₃).mp h₂₃
     (equiv_iff_exists_stabilizing_iso Ω₁ Ω₃).mpr
       ⟨ψ₁.trans ψ₂, fun a ↦ by simp only [NonUnitalAlgEquiv.trans_apply, h₁, h₂]⟩⟩
variable (k A V) in
/-- Setoid of equivalent Jordan extending structures of `A` through `V`. -/
def setoid : Setoid (JordanExtendingStruct k A V) := ⟨Equiv, equivalence_equiv⟩
end JordanExtendingStruct

/-- The classifying quotient `J_A(V, A) = JES(A, V) / ≡`. -/
def JClass (k A V : Type*) [CommRing k] [NonUnitalNonAssocCommRing A] [Module k A]
    [AddCommGroup V] [Module k V] : Type _ := Quotient (JordanExtendingStruct.setoid k A V)

/-- Linear equivalence `E ≃ₗ[K] JordanUnifiedProd Ω` determined by an injective `ι : A →ₗ[K] E`
and a complement `V : Submodule K E` of `LinearMap.range ι`. -/
noncomputable def linearEquivJordanUnifiedProdOfCompl {K A E : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [AddCommGroup E] [Module K E]
    (ι : A →ₗ[K] E) (hι : Function.Injective ι) {V : Submodule K E}
    (hV : IsCompl (LinearMap.range ι) V) (Ω : JordanExtendingStruct K A V) :
    E ≃ₗ[K] JordanUnifiedProd Ω :=
  let pr := retractionOfCompl ι hι hV
  let p := pr.1
  have hp : ∀ a : A, p (ι a) = a := pr.2.1
  have hker : LinearMap.ker p = V := pr.2.2
  { toFun := fun e ↦
      .mk' (p e) ⟨e - ι (p e), hker ▸ by rw [LinearMap.mem_ker, map_sub, hp, sub_self]⟩
    invFun := fun u ↦ ι u.fst + u.snd.1
    left_inv := fun e ↦ by simp
    right_inv := fun u ↦
      have hu : p u.snd.1 = 0 := LinearMap.mem_ker.mp (hker.symm ▸ u.snd.2)
      JordanUnifiedProd.ext_fst_snd (by simp [map_add, hp, hu])
        (Subtype.ext <| by simp [map_add, hp, hu])
    map_add' := fun e₁ e₂ ↦ JordanUnifiedProd.ext_fst_snd (map_add p e₁ e₂) (Subtype.ext <| by
      change (e₁ + e₂) - ι (p (e₁ + e₂)) = (e₁ - ι (p e₁)) + (e₂ - ι (p e₂))
      rw [map_add, map_add]; abel)
    map_smul' := fun r e ↦ JordanUnifiedProd.ext_fst_snd (map_smul p r e) (Subtype.ext <| by
      change r • e - ι (p (r • e)) = r • (e - ι (p e)); rw [map_smul, map_smul, smul_sub]) }

@[simp, grind =] theorem linearEquivJordanUnifiedProdOfCompl_apply {K A E : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [AddCommGroup E] [Module K E]
    (ι : A →ₗ[K] E) (hι : Function.Injective ι) {V : Submodule K E}
    (hV : IsCompl (LinearMap.range ι) V) (Ω : JordanExtendingStruct K A V) (e : E) :
    linearEquivJordanUnifiedProdOfCompl ι hι hV Ω e =
      JordanUnifiedProd.mk' ((retractionOfCompl ι hι hV).1 e)
        ⟨e - ι ((retractionOfCompl ι hι hV).1 e),
          (SetLike.ext_iff.mp (retractionOfCompl ι hι hV).2.2 _).mp
            (LinearMap.mem_ker.mpr (by rw [map_sub, (retractionOfCompl ι hι hV).2.1, sub_self]))⟩ :=
  rfl

@[simp, grind =] theorem linearEquivJordanUnifiedProdOfCompl_symm_apply {K A E : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [AddCommGroup E] [Module K E]
    (ι : A →ₗ[K] E) (hι : Function.Injective ι) {V : Submodule K E}
    (hV : IsCompl (LinearMap.range ι) V) (Ω : JordanExtendingStruct K A V)
    (u : JordanUnifiedProd Ω) :
    (linearEquivJordanUnifiedProdOfCompl ι hι hV Ω).symm u = ι u.fst + u.snd.1 := rfl

/-- Transporting complementary submodules along a `K`-linear equivalence preserves `IsCompl`. -/
theorem isCompl_map_linearEquiv {K E₁ E₂ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    {P Q : Submodule K E₁} (h : IsCompl P Q) (e : E₁ ≃ₗ[K] E₂) :
    IsCompl (P.map e.toLinearMap) (Q.map e.toLinearMap) := by
  refine ⟨Submodule.disjoint_def.mpr fun _ ⟨x, hxP, hxe⟩ ⟨y, hyQ, hye⟩ ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun y _ ↦ ?_)⟩
  · subst hxe; simp [Submodule.disjoint_def.mp h.1 x hxP (e.injective hye.symm ▸ hyQ)]
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h.2.eq_top ▸ Submodule.mem_top :
      e.symm y ∈ P ⊔ Q)
    have hy : y = e a + e b := by
      simpa only [map_add, LinearEquiv.apply_symm_apply] using (congrArg e hab).symm
    exact hy ▸ Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

/-- For a commutative Jordan algebra `A`, a vector space `E` containing `A` via injective
`ι : A →ₗ[K] E`, and a complement `V` of `LinearMap.range ι`, the map sending `⟦Ω⟧` to the induced
Jordan structure on `E` is a bijection `JClass K A V ≃ Jext ι`. -/
noncomputable def jClassEquivJext {K A E : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [AddCommGroup E] [Module K E] (ι : A →ₗ[K] E) (hι : Function.Injective ι) {V : Submodule K E}
    (hV : IsCompl (LinearMap.range ι) V) : JClass K A V ≃ Jext ι := by
  let toStruct (Ω : JordanExtendingStruct K A V) : JordanStructOn ι :=
    JordanStructOn.ofLinearEquiv (linearEquivJordanUnifiedProdOfCompl ι hι hV Ω)
      (JordanUnifiedProd.iA Ω) fun a ↦ by
        rw [linearEquivJordanUnifiedProdOfCompl_apply]
        have hp := (retractionOfCompl ι hι hV).2.1 a
        exact JordanUnifiedProd.ext_fst_snd hp (Subtype.ext <| by simp [hp])
  have htoStruct_iso : ∀ Ω : JordanExtendingStruct K A V,
      ∃ φ : (toStruct Ω).Alg ≃ₙₐ[K] JordanUnifiedProd Ω,
        ∀ a : A, φ ((toStruct Ω).incl a) = JordanUnifiedProd.iA Ω a := fun Ω ↦
    ⟨JordanStructOn.ofLinearEquivAlgEquiv _ _ _, JordanStructOn.ofLinearEquivAlgEquiv_incl _ _ _⟩
  let toFun : JClass K A V → Jext ι :=
    Quotient.lift (fun Ω ↦ Quotient.mk (JordanStructOn.setoid ι) (toStruct Ω)) fun Ω₁ Ω₂ hΩ ↦
      Quotient.sound <| by
        obtain ⟨ψ, hψ⟩ := (JordanExtendingStruct.equiv_iff_exists_stabilizing_iso Ω₁ Ω₂).mp hΩ
        obtain ⟨φ₁, hφ₁⟩ := htoStruct_iso Ω₁; obtain ⟨φ₂, hφ₂⟩ := htoStruct_iso Ω₂
        exact ⟨(φ₁.trans ψ).trans φ₂.symm, fun a ↦ by
          simp only [NonUnitalAlgEquiv.trans_apply, hφ₁, hψ]; rw [← hφ₂ a, φ₂.symm_apply_apply]⟩
  refine Equiv.ofBijective toFun ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · refine Quotient.inductionOn₂ q₁ q₂ (fun Ω₁ Ω₂ h ↦ Quotient.sound ?_) hq
    obtain ⟨e, he⟩ := (Quotient.exact h : JordanStructOn.Equiv (toStruct Ω₁) (toStruct Ω₂))
    obtain ⟨φ₁, hφ₁⟩ := htoStruct_iso Ω₁; obtain ⟨φ₂, hφ₂⟩ := htoStruct_iso Ω₂
    exact (JordanExtendingStruct.equiv_iff_exists_stabilizing_iso Ω₁ Ω₂).mpr
      ⟨(φ₁.symm.trans e).trans φ₂, fun a ↦ by
        simp only [NonUnitalAlgEquiv.trans_apply]; rw [← hφ₁ a, φ₁.symm_apply_apply, he a, hφ₂ a]⟩
  · refine Quotient.inductionOn q fun s ↦ ?_
    have hs_inj : Function.Injective s.incl := fun _ _ hab ↦
      hι (congrArg JordanStructOn.Alg.val hab)
    let V' : Submodule K s.Alg := V.map s.toAlg.toLinearMap
    have hV' : IsCompl (LinearMap.range (s.incl : A →ₗ[K] s.Alg)) V' := by
      have hrange : LinearMap.range (s.incl : A →ₗ[K] s.Alg) =
          (LinearMap.range ι).map s.toAlg.toLinearMap := by
        ext x; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨ι a, ⟨a, rfl⟩, ha⟩, fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha⟩⟩
      exact hrange ▸ isCompl_map_linearEquiv hV s.toAlg
    obtain ⟨Ω', φ', hφ'⟩ := exists_unifiedProd_equiv_of_compl s.incl hs_inj hV'
    let eV : V' ≃ₗ[K] V :=
      { toFun := fun y ↦ ⟨y.1.val, by
          rcases y.2 with ⟨v, hv, hvy⟩; exact (congrArg JordanStructOn.Alg.val hvy) ▸ hv⟩
        invFun := fun v ↦ ⟨s.toAlg v.1, ⟨v.1, v.2, rfl⟩⟩
        left_inv := fun _ ↦ Subtype.ext (JordanStructOn.Alg.ext (LinearMap.BilinAlg.ext rfl))
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let Ω : JordanExtendingStruct K A V := Ω'.mapEquiv eV
    refine ⟨Quotient.mk (JordanExtendingStruct.setoid K A V) Ω, Quotient.sound ?_⟩
    obtain ⟨φΩ, hφΩ⟩ := htoStruct_iso Ω
    refine ⟨(φΩ.trans (JordanUnifiedProd.mapEquiv Ω' eV).symm).trans φ', fun a ↦ ?_⟩
    simp only [NonUnitalAlgEquiv.trans_apply, hφΩ]
    have hmap : (JordanUnifiedProd.mapEquiv Ω' eV).symm (JordanUnifiedProd.iA Ω a) =
        JordanUnifiedProd.iA Ω' a := JordanUnifiedProd.ext_fst_snd rfl (map_zero eV.symm)
    rw [hmap, hφ']; simp

end EquivalenceAndMainTheorem
end Papers.arxiv_2107_04970
