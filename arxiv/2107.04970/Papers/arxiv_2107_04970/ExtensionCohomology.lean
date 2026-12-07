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

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Papers.arxiv_2107_04970.CrossedProduct
public import Papers.arxiv_2107_04970.JordanQuotient

/-!
# Iterated Crossed Products, Extensions, and Non-Abelian Jordan Cohomology

Formalization of quotient-form ideal reconstruction, finite-dimensional iterated crossed product
decompositions, and the non-abelian cohomological classification of Jordan algebra extensions from
Section 3 of A. L. Agore and G. Militaru, *Unified products for Jordan algebras. Applications*
(`arXiv:2107.04970v4`), proved under standard Lean axioms:

1. **Quotient-form ideal reconstruction**: linear section construction on exact sequences of
   commutative Jordan algebras, yielding `exists_crossedProd_jordanQuotient_equiv_of_ideal` and
   `exists_crossedProd_equiv_of_jordanIdeal`.
2. **Iterated crossed products**: left-associated towers `IteratedCrossedProd`, refutation of the
   strictly simple decomposition for nontrivial abelian Jordan algebras
   (`not_iteratedCrossedProd_simple_of_mul_eq_zero`), and the sharp finite-dimensional
   decomposition into ideal-simple factors (`exists_iteratedCrossedProd_idealSimple`,
   `isIdealSimpleJordanAlgebra_iff`), together with the equivalence
   `isSimpleJordanAlgebra_iff_nonAssocSimple` to canonical `NonAssocAlgebra.IsSimple`.
3. **Extensions and non-abelian second cohomology**: crossed-product representatives for extensions
   (`exists_crossedProd_cohomologous`), equivalence of crossed-system and extension cohomology
   (`CrossedSystem.cohomologous_iff_jordanExtension_cohomologous`), the bijection
   `jordanH2NabEquivExt : JordanH2Nab k V A ≃ JordanExt k V A`, and null extensions
   (`CrossedSystem.cohomologous_iff_of_mul_eq_zero`).

## Main declarations

- **Quotient reconstruction**: `exists_crossedProd_jordanQuotient_equiv_of_ideal`,
  `exists_crossedProd_equiv_of_jordanIdeal`
- **Iterated crossed products**: `IsSimpleJordanAlgebra`,
  `isSimpleJordanAlgebra_iff_nonAssocSimple`, `IsIdealSimpleJordanAlgebra`,
  `isIdealSimpleJordanAlgebra_iff`, `IteratedCrossedProd`,
  `not_iteratedCrossedProd_simple_of_mul_eq_zero`,
  `not_exists_iteratedCrossedProd_simple_oneDimJordan_zero`,
  `exists_iteratedCrossedProd_idealSimple`
- **Extension cohomology**: `CrossedProd.toJordanExtension`, `exists_crossedProd_cohomologous`,
  `CrossedSystem.Cohomologous`, `CrossedSystem.cohomologous_iff_jordanExtension_cohomologous`,
  `CrossedSystem.equivalence_cohomologous`, `CrossedSystem.setoid`, `JordanH2Nab`,
  `jordanH2NabEquivExt`, `CrossedSystem.cohomologous_iff_of_mul_eq_zero`

## Source correspondence

- `main.tex` (Section 3, ``):
  - `` — `exists_crossedProd_jordanQuotient_equiv_of_ideal`,
    `exists_crossedProd_equiv_of_jordanIdeal`
  - `` — `IsSimpleJordanAlgebra`, `IsIdealSimpleJordanAlgebra`,
    `isIdealSimpleJordanAlgebra_iff`, `IteratedCrossedProd`,
    `not_iteratedCrossedProd_simple_of_mul_eq_zero`, `exists_iteratedCrossedProd_idealSimple`
  - ``, `` — `CrossedProd.toJordanExtension`,
    `exists_crossedProd_cohomologous`
  - ``, ``, `` —
    `CrossedSystem.Cohomologous`, `CrossedSystem.cohomologous_iff_jordanExtension_cohomologous`
  - `` — `CrossedSystem.equivalence_cohomologous`, `JordanH2Nab`,
    `jordanH2NabEquivExt`, `CrossedSystem.cohomologous_iff_of_mul_eq_zero`

## Formalization Notes

- In `` (`arXiv:2107.04970v4`), the base step of the induction treats every
  `1`-dimensional Jordan algebra over a field `k` as simple. Under the standard definition
  (`IsSimpleJordanAlgebra`: `∃ x y, x * y ≠ 0` and no proper nonzero Jordan ideals), the leftmost
  factor `S₁` of any iterated crossed product `((S₁ # S₂) # ⋯ # S_t)` embeds injectively, forcing
  nonzero multiplication; hence no nontrivial abelian Jordan algebra (such as `OneDimJordan k 0`) is
  isomorphic to an iterated crossed product of strictly simple factors
  (`not_iteratedCrossedProd_simple_of_mul_eq_zero`). Replacing strict simplicity by ideal-simplicity
  (`IsIdealSimpleJordanAlgebra`: nontrivial with no proper nonzero Jordan ideals, i.e. strictly
  simple or isomorphic to `OneDimJordan k 0` by `isIdealSimpleJordanAlgebra_iff`) yields the sharp
  decomposition (`exists_iteratedCrossedProd_idealSimple`).
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2107_04970

open CommJordan

/-! ### 1. Section-based quotient and extension reconstruction -/

section QuotientReconstruction

private lemma linearMap_exists_section {k E V : Type*} [Field k]
    [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    (π : E →ₗ[k] V) (hπ : Function.Surjective π) :
    ∃ s : V →ₗ[k] E, ∀ x : V, π (s x) = x := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker π)
  have hbij : Function.Bijective (π.domRestrict W) := by
    refine ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
    · have hker : (x - y).1 ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, Submodule.coe_sub, map_sub]
        exact sub_eq_zero.mpr hxy
      exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hW.1 (x - y).1 hker (x - y).2))
    · obtain ⟨e, rfl⟩ := hπ v
      obtain ⟨k₀, hk₀, w, hw, rfl⟩ := Submodule.mem_sup.mp
        (hW.2.eq_top ▸ Submodule.mem_top : e ∈ LinearMap.ker π ⊔ W)
      refine ⟨⟨w, hw⟩, ?_⟩
      change π w = π (k₀ + w)
      rw [map_add, LinearMap.mem_ker.mp hk₀, zero_add]
  let eW := LinearEquiv.ofBijective (π.domRestrict W) hbij
  exact ⟨W.subtype.comp eW.symm.toLinearMap, fun x ↦ eW.apply_symm_apply x⟩

private noncomputable def sectionCrossedData {k A E V : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
    [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
    [IsCommJordan E]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V]
    (ι : A →ₙₐ[k] E) (hι : Function.Injective ι) (π : E →ₙₐ[k] V)
    (hex : ∀ e : E, π e = 0 ↔ e ∈ Set.range ι)
    (s : V →ₗ[k] E) (hs : ∀ x : V, π (s x) = x) :
    { C : CrossedSystem k A V //
      ∃ φ : CrossedProd C ≃ₙₐ[k] E,
        (∀ a : A, φ (CrossedProd.iA C a) = ι a) ∧
        (∀ u : CrossedProd C, π (φ u) = CrossedProd.piV C u) } := by
  let eA : A ≃ₗ[k] LinearMap.range (ι : A →ₗ[k] E) :=
    LinearEquiv.ofInjective (ι : A →ₗ[k] E) hι
  have hmem : ∀ y : E, y - s (π y) ∈ LinearMap.range (ι : A →ₗ[k] E) := fun y ↦ by
    change y - s (π y) ∈ Set.range ι
    rw [← hex, map_sub, hs (π y), sub_self]
  let p : E →ₗ[k] A :=
    { toFun := fun y ↦ eA.symm ⟨y - s (π y), hmem y⟩
      map_add' := fun y₁ y₂ ↦ by
        apply eA.injective; ext
        simp only [map_add, Submodule.coe_add, LinearEquiv.apply_symm_apply]; abel
      map_smul' := fun r y ↦ by
        apply eA.injective; ext
        simp only [map_smul, SetLike.val_smul, LinearEquiv.apply_symm_apply, RingHom.id_apply,
          smul_sub] }
  have hp_spec : ∀ y : E, ι (p y) = y - s (π y) := fun y ↦
    congrArg Subtype.val (eA.apply_symm_apply ⟨y - s (π y), hmem y⟩)
  have hπ_ι : ∀ a : A, π (ι a) = 0 := fun a ↦ (hex (ι a)).mpr ⟨a, rfl⟩
  let P : PreCrossedSystem k A V :=
    { leftAct :=
        { toFun := fun x ↦ p.comp ((LinearMap.mul k E (s x)).comp (ι : A →ₗ[k] E))
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.mul_apply', map_add, LinearMap.add_apply]
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.mul_apply', map_smul, LinearMap.smul_apply,
              RingHom.id_apply] }
      cocycle :=
        { toFun := fun x ↦
            p.comp ((LinearMap.mul k E (s x)).comp s - s.comp (LinearMap.mul k V x))
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mul_apply', map_add,
              map_sub, LinearMap.add_apply]; abel
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mul_apply', map_smul,
              map_sub, smul_sub, LinearMap.smul_apply, RingHom.id_apply] } }
  have hact_eq : ∀ (x : V) (a : A), ι (P.leftAct x a) = s x * ι a := fun x a ↦ by
    change ι (p (s x * ι a)) = s x * ι a
    rw [hp_spec, map_mul, hπ_ι a, mul_zero, map_zero, sub_zero]
  have hcoc_eq : ∀ x y : V, ι (P.cocycle x y) = s x * s y - s (x * y) := fun x y ↦ by
    change ι (p (s x * s y - s (x * y))) = s x * s y - s (x * y)
    rw [hp_spec, map_sub π, map_mul π, hs x, hs y, hs (x * y), sub_self, map_zero, sub_zero]
  let ψ : UnifiedProd P.toExtendingDatum → E := fun u ↦ ι u.fst + s u.snd
  have hψ_inv : ∀ y : E, ψ ⟨p y, π y⟩ = y := fun y ↦ by
    change ι (p y) + s (π y) = y; rw [hp_spec y, sub_add_cancel]
  have hψ_left : ∀ u : UnifiedProd P.toExtendingDatum, (⟨p (ψ u), π (ψ u)⟩ : UnifiedProd _) = u :=
    fun u ↦ by
      have hπu : π (ψ u) = u.snd := by
        change π (ι u.fst + s u.snd) = u.snd; rw [map_add, hπ_ι u.fst, hs u.snd, zero_add]
      refine UnifiedProd.ext ?_ hπu
      apply hι; rw [hp_spec (ψ u), hπu]
      change (ι u.fst + s u.snd) - s u.snd = ι u.fst; abel
  have hψ_inj : Function.Injective ψ := fun u v h ↦ by rw [← hψ_left u, ← hψ_left v, h]
  have hψ_mul : ∀ u v : UnifiedProd P.toExtendingDatum, ψ (u * v) = ψ u * ψ v := fun u v ↦ by
    simp only [ψ, UnifiedProd.mul_fst, UnifiedProd.mul_snd,
      PreCrossedSystem.toExtendingDatum_leftAct, PreCrossedSystem.toExtendingDatum_cocycle,
      PreCrossedSystem.toExtendingDatum_rightAct, PreCrossedSystem.toExtendingDatum_mulV,
      LinearMap.zero_apply, zero_add]
    rw [map_add, map_add, map_add, map_mul, hact_eq, hact_eq, hcoc_eq]
    simp only [add_mul, mul_add, mul_comm (ι u.fst) (s v.snd)]; abel
  let C : CrossedSystem k A V :=
    { toPreCrossedSystem := P
      isCrossed := ⟨fun u v ↦ hψ_inj (by rw [hψ_mul, hψ_mul, mul_comm]),
        fun u v ↦ hψ_inj (by simp only [hψ_mul]; exact jordan_eq_of_isCommJordan (ψ u) (ψ v))⟩ }
  let φ : CrossedProd C ≃ₙₐ[k] E :=
    { toFun := fun u ↦ ψ u.toUnified
      invFun := fun y ↦ CrossedProd.mk' (p y) (π y)
      left_inv := fun u ↦ JordanUnifiedProd.ext (hψ_left u.toUnified)
      right_inv := hψ_inv
      map_mul' := fun u v ↦ hψ_mul u.toUnified v.toUnified
      map_add' := fun u v ↦ by
        change ι (u.fst + v.fst) + s (u.snd + v.snd) = (ι u.fst + s u.snd) + (ι v.fst + s v.snd)
        rw [map_add, map_add]; abel
      map_smul' := fun r u ↦ by
        change ι (r • u.fst) + s (r • u.snd) = r • (ι u.fst + s u.snd)
        rw [map_smul, map_smul, smul_add] }
  refine ⟨C, φ, fun a ↦ ?_, fun u ↦ ?_⟩
  · change ι a + s 0 = ι a; rw [map_zero, add_zero]
  · change π (ι u.fst + s u.snd) = u.snd; rw [map_add, hπ_ι u.fst, hs u.snd, zero_add]

/-- Quotient-form ideal reconstruction: if `ι : A →ₙₐ[k] E` is injective and its range is a Jordan
ideal `I`, then there exist a crossed system `C : CrossedSystem k A (JordanQuotient I)` and an
`A`-stabilizing, `JordanQuotient I`-co-stabilizing isomorphism `CrossedProd C ≃ₙₐ[k] E`. -/
theorem exists_crossedProd_jordanQuotient_equiv_of_ideal {k A E : Type*} [Field k]
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
    [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
    [IsCommJordan E]
    (ι : A →ₙₐ[k] E) (hι : Function.Injective ι)
    (hIdeal : IsJordanIdeal (LinearMap.range (ι : A →ₗ[k] E))) :
    let I : JordanIdeal k E := ⟨LinearMap.range (ι : A →ₗ[k] E), hIdeal⟩
    ∃ (C : CrossedSystem k A (JordanQuotient I)) (φ : CrossedProd C ≃ₙₐ[k] E),
      (∀ a : A, φ (CrossedProd.iA C a) = ι a) ∧
      (∀ u : CrossedProd C, JordanQuotient.mkQ I (φ u) = CrossedProd.piV C u) := by
  intro I
  obtain ⟨s, hs⟩ := linearMap_exists_section (JordanQuotient.mkQ I : E →ₗ[k] JordanQuotient I)
    JordanQuotient.mkQ_surjective
  have hex : ∀ e : E, JordanQuotient.mkQ I e = 0 ↔ e ∈ Set.range ι := fun e ↦
    JordanQuotient.mkQ_eq_zero_iff e
  obtain ⟨C, φ, h1, h2⟩ := sectionCrossedData ι hι (JordanQuotient.mkQ I) hex s hs
  exact ⟨C, φ, h1, h2⟩

/-- Bundled-ideal quotient reconstruction: for any Jordan ideal `I : JordanIdeal k E` of a
commutative Jordan `k`-algebra `E` over a field `k`, `E` is isomorphic to a crossed product
`CrossedProd C` of `jordanIdealSubalgebra I` and `JordanQuotient I` via an isomorphism stabilizing
`I` and co-stabilizing `JordanQuotient I`. -/
theorem exists_crossedProd_equiv_of_jordanIdeal {k E : Type*} [Field k]
    [NonUnitalNonAssocCommRing E] [Module k E] [SMulCommClass k E E] [IsScalarTower k E E]
    [IsCommJordan E] (I : JordanIdeal k E) :
    ∃ (C : CrossedSystem k (jordanIdealSubalgebra I) (JordanQuotient I))
      (φ : CrossedProd C ≃ₙₐ[k] E),
        (∀ a : jordanIdealSubalgebra I, φ (CrossedProd.iA C a) = a.1) ∧
        (∀ u : CrossedProd C, JordanQuotient.mkQ I (φ u) = CrossedProd.piV C u) := by
  let ι : jordanIdealSubalgebra I →ₙₐ[k] E :=
    { toFun := Subtype.val, map_smul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hι : Function.Injective ι := Subtype.val_injective
  obtain ⟨s, hs⟩ := linearMap_exists_section (JordanQuotient.mkQ I : E →ₗ[k] JordanQuotient I)
    JordanQuotient.mkQ_surjective
  have hex : ∀ e : E, JordanQuotient.mkQ I e = 0 ↔ e ∈ Set.range ι := fun e ↦ by
    rw [JordanQuotient.mkQ_eq_zero_iff]
    exact ⟨fun he ↦ ⟨⟨e, he⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  obtain ⟨C, φ, h1, h2⟩ := sectionCrossedData ι hι (JordanQuotient.mkQ I) hex s hs
  exact ⟨C, φ, h1, h2⟩

end QuotientReconstruction

/-! ### 2. Iterated crossed products of finite-dimensional Jordan algebras -/

section IteratedCrossedProducts

universe w u

/-- A commutative Jordan `k`-algebra `S` is *simple* in the standard nonassociative sense if its
multiplication is not identically zero and `JordanIdeal k S` is a simple order (`⊥ ≠ ⊤` and every
Jordan ideal is `⊥` or `⊤`). -/
def IsSimpleJordanAlgebra (k S : Type*) [CommRing k] [NonUnitalNonAssocCommRing S] [Module k S] :
    Prop :=
  (∃ x y : S, x * y ≠ 0) ∧ IsSimpleOrder (JordanIdeal k S)

theorem isSimpleJordanAlgebra_def (k S : Type*) [CommRing k] [NonUnitalNonAssocCommRing S]
    [Module k S] :
    IsSimpleJordanAlgebra k S = ((∃ x y : S, x * y ≠ 0) ∧ IsSimpleOrder (JordanIdeal k S)) := rfl

@[simp, grind =]
theorem isSimpleJordanAlgebra_iff {k S : Type*} [CommRing k] [NonUnitalNonAssocCommRing S]
    [Module k S] :
    IsSimpleJordanAlgebra k S ↔ (∃ x y : S, x * y ≠ 0) ∧ IsSimpleOrder (JordanIdeal k S) :=
  Iff.rfl

/-- Over a commutative nonassociative algebra, `IsSimpleJordanAlgebra k S` coincides with
canonical `NonAssocAlgebra.IsSimple k S`. -/
theorem isSimpleJordanAlgebra_iff_nonAssocSimple {k S : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing S] [Module k S] :
    IsSimpleJordanAlgebra k S ↔ NonAssocAlgebra.IsSimple k S := by
  have hId (I : Submodule k S) :
      NonAssocAlgebra.IsTwoSidedIdealSubmodule k I ↔ IsJordanIdeal I := by
    rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff,
      NonAssocAlgebra.isLeftIdealSubmodule_iff,
      NonAssocAlgebra.isRightIdealSubmodule_iff, isJordanIdeal_iff]
    exact ⟨fun ⟨hl, _⟩ x y hy ↦ hl x y hy,
      fun h ↦ ⟨fun x y hy ↦ h x hy, fun x hx y ↦ mul_comm x y ▸ h y hx⟩⟩
  constructor
  · rintro ⟨hmul, hord⟩
    refine ⟨hmul, fun I hI ↦ ?_⟩
    rcases hord.eq_bot_or_eq_top ⟨I, (hId I).mp hI⟩ with hbot | htop
    · exact Or.inl (congrArg Subtype.val hbot)
    · exact Or.inr (congrArg Subtype.val htop)
  · rintro ⟨hmul, hno⟩
    obtain ⟨x, y, hxy⟩ := hmul
    refine ⟨⟨x, y, hxy⟩, ?_⟩
    have hbot_ne_top : (⊥ : JordanIdeal k S) ≠ ⊤ := fun h ↦ by
      have hx : x ∈ (⊥ : JordanIdeal k S) := h ▸ JordanIdeal.mem_top x
      rw [JordanIdeal.mem_bot.mp hx, zero_mul] at hxy
      exact hxy rfl
    refine { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩, eq_bot_or_eq_top := fun I ↦ ?_ }
    rcases hno I.1 ((hId I.1).mpr I.isJordanIdeal) with hbot | htop
    · exact Or.inl (JordanIdeal.val_inj.mp hbot)
    · exact Or.inr (JordanIdeal.val_inj.mp htop)

/-- A commutative Jordan `k`-algebra `S` is *ideal-simple* if `S` is nontrivial and has no proper
nonzero Jordan ideals. -/
def IsIdealSimpleJordanAlgebra (k S : Type*) [CommRing k] [NonUnitalNonAssocCommRing S]
    [Module k S] : Prop :=
  Nontrivial S ∧ ∀ I : JordanIdeal k S, I = ⊥ ∨ I = ⊤

theorem isIdealSimpleJordanAlgebra_def (k S : Type*) [CommRing k] [NonUnitalNonAssocCommRing S]
    [Module k S] :
    IsIdealSimpleJordanAlgebra k S = (Nontrivial S ∧ ∀ I : JordanIdeal k S, I = ⊥ ∨ I = ⊤) := rfl

/-- Ideal-simplicity is equivalent to `IsSimpleOrder (JordanIdeal k S)`. -/
theorem isIdealSimpleJordanAlgebra_iff_isSimpleOrder {k S : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing S] [Module k S] :
    IsIdealSimpleJordanAlgebra k S ↔ IsSimpleOrder (JordanIdeal k S) := by
  constructor
  · rintro ⟨hnt, hI⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ hx ?_⟩, eq_bot_or_eq_top := hI }
    exact JordanIdeal.mem_bot.mp (h ▸ JordanIdeal.mem_top x)
  · intro hS
    refine ⟨?_, hS.eq_bot_or_eq_top⟩
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hS.bot_ne_top; ext x; simp [Subsingleton.elim x 0]

/-- Over a field `k`, a commutative `k`-algebra `S` is ideal-simple if and only if either `S` is
strictly simple (`∃ x y, x * y ≠ 0` and no proper nonzero Jordan ideals) or `S` is isomorphic to
the `1`-dimensional zero-multiplication algebra `OneDimJordan k 0`. -/
theorem isIdealSimpleJordanAlgebra_iff {k S : Type*} [Field k]
    [NonUnitalNonAssocCommRing S] [Module k S] [SMulCommClass k S S] [IsScalarTower k S S] :
    IsIdealSimpleJordanAlgebra k S ↔
      IsSimpleJordanAlgebra k S ∨ Nonempty (S ≃ₙₐ[k] OneDimJordan k 0) := by
  constructor
  · intro h
    by_cases hmul : ∃ x y : S, x * y ≠ 0
    · exact Or.inl ⟨hmul, isIdealSimpleJordanAlgebra_iff_isSimpleOrder.mp h⟩
    · push Not at hmul
      have := h.1
      exact Or.inr (ideal_simple_abelian_equiv_oneDimJordan_zero h.2 hmul)
  · intro h
    rcases h with ⟨hmul, hord⟩ | hne
    · exact isIdealSimpleJordanAlgebra_iff_isSimpleOrder.mpr hord
    · obtain ⟨e⟩ := hne
      have hnt : Nontrivial S := by
        obtain ⟨u, v, huv⟩ := exists_pair_ne (OneDimJordan k 0)
        exact ⟨⟨e.symm u, e.symm v, fun h ↦ huv (e.symm.injective h)⟩⟩
      refine ⟨hnt, fun I ↦ ?_⟩
      by_cases hI : I = ⊥
      · exact Or.inl hI
      · right
        have hneI : ∃ x ∈ I, x ≠ 0 := by
          by_contra hall; push Not at hall; apply hI; ext x
          simp only [JordanIdeal.mem_bot]
          exact ⟨hall x, fun hx ↦ hx ▸ I.1.zero_mem⟩
        obtain ⟨x, hxI, hx0⟩ := hneI
        have hex0 : (e x).val ≠ 0 := fun hv ↦
          hx0 (e.injective (OneDimJordan.ext (hv.trans (OneDimJordan.val_zero).symm) |>.trans
            (map_zero e).symm))
        ext y; simp only [JordanIdeal.mem_top, iff_true]
        have hy : y = ((e y).val * (e x).val⁻¹) • x := by
          apply e.toLinearEquiv.injective; rw [map_smul]; ext
          simp [NonUnitalAlgEquiv.toLinearEquiv_apply, mul_assoc, inv_mul_cancel₀ hex0]
        rw [hy]; exact I.1.smul_mem _ hxI

/-- Indexed inductive left-associated crossed-product tower `((S₁ # S₂) # ⋯ # S_t)` whose factors
are finite-dimensional commutative Jordan `k`-algebras satisfying `P`. -/
inductive IteratedCrossedProdAux (k : Type w) [Field k]
    (P : ∀ (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
      [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S], Prop) :
    ∀ (E : Type u) [NonUnitalNonAssocCommRing E] [Module k E]
      [SMulCommClass k E E] [IsScalarTower k E E] [IsCommJordan E], Type (max (u + 1) w)
  | base (S₁ : Type u) [NonUnitalNonAssocCommRing S₁] [Module k S₁]
      [SMulCommClass k S₁ S₁] [IsScalarTower k S₁ S₁] [IsCommJordan S₁]
      (hfin : Module.Finite k S₁) (hP : P S₁) :
      IteratedCrossedProdAux k P S₁
  | step {E : Type u} [NonUnitalNonAssocCommRing E] [Module k E]
      [SMulCommClass k E E] [IsScalarTower k E E] [IsCommJordan E]
      (T : IteratedCrossedProdAux k P E)
      (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
      [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S]
      (hfin : Module.Finite k S) (hP : P S) (C : CrossedSystem k E S) :
      IteratedCrossedProdAux k P (CrossedProd C)

private lemma iteratedCrossedProdAux_exists_mul_ne_zero {k : Type w} [Field k]
    {E : Type u} [NonUnitalNonAssocCommRing E] [Module k E]
    [SMulCommClass k E E] [IsScalarTower k E E] [IsCommJordan E]
    (tower : IteratedCrossedProdAux k (fun S ↦ IsSimpleJordanAlgebra k S) E) :
    ∃ x y : E, x * y ≠ 0 := by
  induction tower with
  | base S₁ _ hP => exact hP.1
  | step _ _ _ _ C ih =>
    obtain ⟨x, y, hxy⟩ := ih
    refine ⟨CrossedProd.iA C x, CrossedProd.iA C y, ?_⟩
    rw [← map_mul]; intro h0
    exact hxy (CrossedProd.iA_injective C (h0.trans (map_zero _).symm))

/-- Bundled left-associated iterated crossed product `((S₁ # S₂) # ⋯ # S_t)` of finite-dimensional
commutative Jordan `k`-algebras satisfying `P`. -/
structure IteratedCrossedProd (k : Type w) [Field k]
    (P : ∀ (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
      [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S], Prop) :
    Type (max (u + 1) w) where
  /-- Ambient commutative Jordan algebra carrier of the iterated crossed product. -/
  carrier : Type u
  /-- Commutative nonassociative ring structure on `carrier`. -/
  [ring : NonUnitalNonAssocCommRing carrier]
  /-- `Module k` structure on `carrier`. -/
  [mod : Module k carrier]
  /-- Right scalar commutativity on `carrier`. -/
  [smulComm : SMulCommClass k carrier carrier]
  /-- Left scalar tower compatibility on `carrier`. -/
  [scalarTower : IsScalarTower k carrier carrier]
  /-- Commutative Jordan identity on `carrier`. -/
  [jordan : IsCommJordan carrier]
  /-- Witness that `carrier` is constructed as a left-associated tower of crossed products. -/
  tower : IteratedCrossedProdAux k P carrier

attribute [instance] IteratedCrossedProd.ring IteratedCrossedProd.mod
  IteratedCrossedProd.smulComm IteratedCrossedProd.scalarTower IteratedCrossedProd.jordan

namespace IteratedCrossedProd

/-- Single-factor iterated crossed product `S₁`. -/
def base {k : Type w} [Field k]
    {P : ∀ (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
      [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S], Prop}
    (S₁ : Type u) [NonUnitalNonAssocCommRing S₁] [Module k S₁]
    [SMulCommClass k S₁ S₁] [IsScalarTower k S₁ S₁] [IsCommJordan S₁]
    (hfin : Module.Finite k S₁) (hP : P S₁) : IteratedCrossedProd k P :=
  { carrier := S₁, tower := .base S₁ hfin hP }

/-- Inductive crossed-product step `T.carrier # S` extending `T` on the right by `S`. -/
def step {k : Type w} [Field k]
    {P : ∀ (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
      [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S], Prop}
    (T : IteratedCrossedProd k P)
    (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
    [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S]
    (hfin : Module.Finite k S) (hP : P S) (C : CrossedSystem k T.carrier S) :
    IteratedCrossedProd k P :=
  { carrier := CrossedProd C, tower := .step T.tower S hfin hP C }

@[simp, grind =] theorem base_carrier {k : Type w} [Field k]
    {P : ∀ (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
      [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S], Prop}
    (S₁ : Type u) [NonUnitalNonAssocCommRing S₁] [Module k S₁]
    [SMulCommClass k S₁ S₁] [IsScalarTower k S₁ S₁] [IsCommJordan S₁]
    (hfin : Module.Finite k S₁) (hP : P S₁) :
    (base (P := P) S₁ hfin hP).carrier = S₁ := rfl

@[simp, grind =] theorem step_carrier {k : Type w} [Field k]
    {P : ∀ (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
      [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S], Prop}
    (T : IteratedCrossedProd k P)
    (S : Type u) [NonUnitalNonAssocCommRing S] [Module k S]
    [SMulCommClass k S S] [IsScalarTower k S S] [IsCommJordan S]
    (hfin : Module.Finite k S) (hP : P S) (C : CrossedSystem k T.carrier S) :
    (step T S hfin hP C).carrier = CrossedProd C := rfl

/-- Every iterated crossed product of strictly simple Jordan algebras has nonzero multiplication,
since its leftmost simple factor embeds injectively as a subalgebra. -/
theorem exists_mul_ne_zero_of_simple {k : Type w} [Field k]
    (T : IteratedCrossedProd.{w, u} k (fun S ↦ IsSimpleJordanAlgebra k S)) :
    ∃ x y : T.carrier, x * y ≠ 0 :=
  iteratedCrossedProdAux_exists_mul_ne_zero T.tower

end IteratedCrossedProd

/-- No commutative algebra with identically zero multiplication is isomorphic to an iterated
crossed product of strictly simple Jordan algebras. -/
theorem not_iteratedCrossedProd_simple_of_mul_eq_zero {k : Type w} [Field k]
    (A : Type u) [NonUnitalNonAssocCommRing A] [Module k A]
    (hzero : ∀ a b : A, a * b = 0) :
    ¬ ∃ T : IteratedCrossedProd.{w, u} k (fun S ↦ IsSimpleJordanAlgebra k S),
        Nonempty (A ≃ₙₐ[k] T.carrier) := by
  rintro ⟨T, ⟨e⟩⟩
  obtain ⟨x, y, hxy⟩ := T.exists_mul_ne_zero_of_simple
  apply hxy
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, hzero, map_zero]

/-- Concrete finite-dimensional counterexample: over any field `k`, `OneDimJordan k 0` is a
`1`-dimensional commutative Jordan algebra that is not isomorphic to any iterated crossed product of
strictly simple Jordan algebras. -/
theorem not_exists_iteratedCrossedProd_simple_oneDimJordan_zero (k : Type u) [Field k] :
    Module.finrank k (OneDimJordan k 0) = 1 ∧
      ¬ ∃ T : IteratedCrossedProd.{u, u} k (fun S ↦ IsSimpleJordanAlgebra k S),
          Nonempty (OneDimJordan k 0 ≃ₙₐ[k] T.carrier) := by
  refine ⟨?_, not_iteratedCrossedProd_simple_of_mul_eq_zero (OneDimJordan k 0) fun a b ↦
    OneDimJordan.ext (by simp)⟩
  rw [← LinearEquiv.finrank_eq (toOneDimJordan k 0), Module.finrank_self]

/-- Every nontrivial finite-dimensional commutative Jordan algebra over a field `k` is isomorphic
to a left-associated iterated crossed product `((S₁ # S₂) # ⋯ # S_t)` of finite-dimensional
ideal-simple Jordan algebras (each either strictly simple or isomorphic to `OneDimJordan k 0`). -/
theorem exists_iteratedCrossedProd_idealSimple {k : Type w} [Field k]
    (A : Type u) [NonUnitalNonAssocCommRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] [IsCommJordan A]
    [Module.Finite k A] [Nontrivial A] :
    ∃ T : IteratedCrossedProd.{w, u} k (fun S ↦ IsIdealSimpleJordanAlgebra k S),
      Nonempty (A ≃ₙₐ[k] T.carrier) := by
  suffices h : ∀ (n : ℕ) (B : Type u) [NonUnitalNonAssocCommRing B] [Module k B]
      [SMulCommClass k B B] [IsScalarTower k B B] [IsCommJordan B]
      [Module.Finite k B] [Nontrivial B],
      Module.finrank k B = n →
        ∃ T : IteratedCrossedProd.{w, u} k (fun S ↦ IsIdealSimpleJordanAlgebra k S),
          Nonempty (B ≃ₙₐ[k] T.carrier) from
    h (Module.finrank k A) A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ _ _ _ _ _ _ hn
    by_cases hIdealSimple : ∀ I : JordanIdeal k B, I = ⊥ ∨ I = ⊤
    · exact ⟨IteratedCrossedProd.base B inferInstance ⟨inferInstance, hIdealSimple⟩,
        ⟨NonUnitalAlgEquiv.refl k B⟩⟩
    · classical
      push Not at hIdealSimple
      obtain ⟨I₀, hI₀_bot, hI₀_top⟩ := hIdealSimple
      have hproper_lt : ∀ J : JordanIdeal k B, J ≠ ⊤ → Module.finrank k J.1 < n := by
        intro J hJ
        have hle : Module.finrank k J.1 ≤ n := hn ▸ Submodule.finrank_le J.1
        have hne : Module.finrank k J.1 ≠ n := fun heq ↦
          hJ (JordanIdeal.val_inj.mp (Submodule.eq_top_of_finrank_eq (heq.trans hn.symm)))
        omega
      let S : Finset ℕ :=
        (Finset.range n).filter fun m ↦ ∃ J : JordanIdeal k B, J ≠ ⊤ ∧ Module.finrank k J.1 = m
      have hI₀_mem : Module.finrank k I₀.1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hproper_lt I₀ hI₀_top), ⟨I₀, hI₀_top, rfl⟩⟩
      let m := S.max' ⟨_, hI₀_mem⟩
      have hm_mem : m ∈ S := Finset.max'_mem S ⟨_, hI₀_mem⟩
      have hm_lt : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      obtain ⟨I, hI_top, hI_dim⟩ := (Finset.mem_filter.mp hm_mem).2
      have hm_pos : 0 < m := by
        have hm0_le : Module.finrank k I₀.1 ≤ m := Finset.le_max' S _ hI₀_mem
        have hne0 : ∃ x ∈ I₀.1, x ≠ 0 := by
          by_contra hall; push Not at hall; apply hI₀_bot; ext x
          simp only [JordanIdeal.mem_bot]
          exact ⟨hall x, fun hx ↦ hx ▸ I₀.1.zero_mem⟩
        obtain ⟨x, hxI₀, hx0⟩ := hne0
        have h1 : 1 ≤ Module.finrank k I₀.1 := by
          rw [← finrank_span_singleton (K := k) hx0]
          exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxI₀))
        omega
      have hCoatom : IsCoatom I := by
        refine ⟨hI_top, fun J hIJ ↦ ?_⟩
        by_contra hJ_top
        have hJ_mem : Module.finrank k J.1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hproper_lt J hJ_top), ⟨J, hJ_top, rfl⟩⟩
        have hJ_le_m : Module.finrank k J.1 ≤ m := Finset.le_max' S _ hJ_mem
        have hIJ_lt : I.1 < J.1 := hIJ
        have hfin_lt : Module.finrank k I.1 < Module.finrank k J.1 :=
          Submodule.finrank_lt_finrank_of_lt hIJ_lt
        omega
      have hQ_simple : IsIdealSimpleJordanAlgebra k (JordanQuotient I) :=
        JordanQuotient.no_proper_nonzero_ideal_of_isCoatom hCoatom
      have hQ_fin : Module.Finite k (JordanQuotient I) :=
        Module.Finite.equiv (JordanQuotient.toSubmoduleQuotient I).symm
      let eSub := jordanIdealSubalgebraLinearEquiv I
      have hSub_fin : Module.Finite k (jordanIdealSubalgebra I) :=
        Module.Finite.equiv eSub.symm
      have hSub_dim : Module.finrank k (jordanIdealSubalgebra I) = m :=
        (LinearEquiv.finrank_eq eSub).trans hI_dim
      have hSub_nt : Nontrivial (jordanIdealSubalgebra I) :=
        Module.nontrivial_of_finrank_pos (hSub_dim.symm ▸ hm_pos)
      obtain ⟨T₀, ⟨e₀⟩⟩ := ih m hm_lt (jordanIdealSubalgebra I) hSub_dim
      obtain ⟨C, φ, -, -⟩ := exists_crossedProd_equiv_of_jordanIdeal I
      let C' : CrossedSystem k T₀.carrier (JordanQuotient I) := C.mapLeftEquiv e₀.symm
      let T := IteratedCrossedProd.step T₀ (JordanQuotient I) hQ_fin hQ_simple C'
      exact ⟨T, ⟨φ.symm.trans (CrossedProd.mapLeftEquiv C e₀.symm).symm⟩⟩

end IteratedCrossedProducts

/-! ### 3. The extension problem and non-abelian Jordan cohomology -/

section ExtensionCohomology

universe w u

/-- Canonical extension `0 → A → CrossedProd C → V → 0` associated to `C : CrossedSystem k A V`. -/
def CrossedProd.toJordanExtension {k : Type w} [Field k] {A V : Type u}
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] (C : CrossedSystem k A V) : JordanExtension k A V where
  carrier := CrossedProd C
  ring := inferInstance
  mod := inferInstance
  smulComm := inferInstance
  scalarTower := inferInstance
  jordan := inferInstance
  inl := CrossedProd.iA C
  proj := CrossedProd.piV C
  inl_injective := CrossedProd.iA_injective C
  proj_surjective := CrossedProd.piV_surjective C
  exact := CrossedProd.piV_eq_zero_iff C

/-- Every extension `0 → A → E → V → 0` of commutative Jordan algebras over a field `k` is
cohomologous to a crossed product extension `CrossedProd.toJordanExtension C`. -/
theorem exists_crossedProd_cohomologous {k : Type w} [Field k] {A V : Type u}
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] (E : JordanExtension k A V) :
    ∃ C : CrossedSystem k A V, E.Cohomologous (CrossedProd.toJordanExtension C) := by
  obtain ⟨s, hs⟩ := linearMap_exists_section (E.proj : E.carrier →ₗ[k] V) E.proj_surjective
  obtain ⟨C, φ, h1, h2⟩ := sectionCrossedData E.inl E.inl_injective E.proj E.exact s hs
  refine ⟨C, JordanExtension.cohomologous_symm ⟨φ.toNonUnitalAlgHom, h1, h2⟩⟩

namespace CrossedSystem

section GeneralRing

variable {k A V : Type*} [CommRing k]
  [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
  [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
  [IsCommJordan V]

/-- Two crossed systems `C, C' : CrossedSystem k A V` are *cohomologous* (`C ≈ C'`) if there exists
a `k`-linear map `r : V →ₗ[k] A` relating `(▷', f')` to `(▷, f)` by
`x ▷' a = x ▷ a - a * r x` and
`f'(x, y) = f(x, y) + r(x * y) + r x * r y - x ▷ r y - y ▷ r x`. -/
def Cohomologous (C C' : CrossedSystem k A V) : Prop :=
  ∃ r : V →ₗ[k] A,
    (∀ (a : A) (x : V), C'.leftAct x a = C.leftAct x a - a * r x) ∧
    (∀ x y : V, C'.cocycle x y =
      C.cocycle x y + r (x * y) + r x * r y - C.leftAct x (r y) - C.leftAct y (r x))

theorem cohomologous_def (C C' : CrossedSystem k A V) :
    Cohomologous C C' = ∃ r : V →ₗ[k] A,
      (∀ (a : A) (x : V), C'.leftAct x a = C.leftAct x a - a * r x) ∧
      (∀ x y : V, C'.cocycle x y =
        C.cocycle x y + r (x * y) + r x * r y - C.leftAct x (r y) - C.leftAct y (r x)) := rfl

@[simp, grind =]
theorem cohomologous_iff (C C' : CrossedSystem k A V) :
    Cohomologous C C' ↔ ∃ r : V →ₗ[k] A,
      (∀ (a : A) (x : V), C'.leftAct x a = C.leftAct x a - a * r x) ∧
      (∀ x y : V, C'.cocycle x y =
        C.cocycle x y + r (x * y) + r x * r y - C.leftAct x (r y) - C.leftAct y (r x)) := Iff.rfl

/-- Two crossed systems `C` and `C'` are cohomologous if and only if there exists a Jordan algebra
homomorphism `ψ : CrossedProd C →ₙₐ[k] CrossedProd C'` stabilizing `A` and co-stabilizing `V`. -/
theorem cohomologous_iff_exists_hom (C C' : CrossedSystem k A V) :
    C.Cohomologous C' ↔
      ∃ ψ : CrossedProd C →ₙₐ[k] CrossedProd C',
        (∀ a : A, ψ (CrossedProd.iA C a) = CrossedProd.iA C' a) ∧
        (∀ u : CrossedProd C, CrossedProd.piV C' (ψ u) = CrossedProd.piV C u) := by
  constructor
  · rintro ⟨r, h1, h2⟩
    let p : StabilizingHomPair C.toJordanExtendingStruct C'.toJordanExtendingStruct :=
      { r := r, v := LinearMap.id, m1 := fun _ _ ↦ rfl
        m2 := fun a x ↦ by simp [h1 a x]
        m3 := fun x y ↦ by simp
        m4 := fun x y ↦ by
          simp only [toJordanExtendingStruct_toDatum, PreCrossedSystem.toExtendingDatum_mulV,
            PreCrossedSystem.toExtendingDatum_leftAct, PreCrossedSystem.toExtendingDatum_cocycle,
            LinearMap.id_apply]
          rw [h1 (r y) x, h1 (r x) y, h2 x y, mul_comm (r y) (r x)]; abel }
    refine ⟨stabilizingHom p, stabilizingHom_iA p, fun u ↦ ?_⟩
    simp [CrossedProd.piV_apply, p]
  · rintro ⟨ψ, hleft, hright⟩
    let p := stabilizingHomEquiv.symm ⟨ψ, hleft⟩
    have hp_eq : stabilizingHom p = ψ :=
      congrArg Subtype.val (stabilizingHomEquiv.apply_symm_apply ⟨ψ, hleft⟩)
    have hv_id : p.v = LinearMap.id :=
      (stabilizingHom_costabilizes_iff p).mp fun u ↦ by rw [hp_eq]; exact hright u
    refine ⟨p.r, fun a x ↦ ?_, fun x y ↦ ?_⟩
    · have hm2 := p.m2 a x; rw [hv_id] at hm2; simpa using hm2
    · have hm2x := p.m2 (p.r y) x; have hm2y := p.m2 (p.r x) y; have hm4 := p.m4 x y
      rw [hv_id] at hm2x hm2y hm4
      simp only [toJordanExtendingStruct_toDatum, PreCrossedSystem.toExtendingDatum_rightAct,
        PreCrossedSystem.toExtendingDatum_leftAct, PreCrossedSystem.toExtendingDatum_cocycle,
        PreCrossedSystem.toExtendingDatum_mulV, LinearMap.zero_apply, map_zero, zero_add,
        LinearMap.id_apply] at hm2x hm2y hm4
      rw [hm2x, hm2y, mul_comm (p.r y) (p.r x)] at hm4
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr hm4]; abel)

/-- `CrossedSystem.Cohomologous` is reflexive. -/
theorem cohomologous_refl (C : CrossedSystem k A V) : C.Cohomologous C :=
  ⟨0, fun a x ↦ by simp, fun x y ↦ by simp⟩

/-- `CrossedSystem.Cohomologous` is symmetric. -/
theorem cohomologous_symm {C C' : CrossedSystem k A V} (h : C.Cohomologous C') :
    C'.Cohomologous C := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨-r, fun a x ↦ by simp [h1 a x], fun x y ↦ ?_⟩
  simp only [LinearMap.neg_apply, neg_mul, mul_neg, neg_neg, map_neg]
  rw [h1 (r y) x, h1 (r x) y, h2 x y, mul_comm (r y) (r x)]; abel

/-- `CrossedSystem.Cohomologous` is transitive. -/
theorem cohomologous_trans {C₁ C₂ C₃ : CrossedSystem k A V}
    (h₁₂ : C₁.Cohomologous C₂) (h₂₃ : C₂.Cohomologous C₃) : C₁.Cohomologous C₃ := by
  rw [cohomologous_iff_exists_hom] at h₁₂ h₂₃ ⊢
  obtain ⟨ψ₁, hl₁, hr₁⟩ := h₁₂; obtain ⟨ψ₂, hl₂, hr₂⟩ := h₂₃
  exact ⟨ψ₂.comp ψ₁, fun a ↦ by simp [hl₁, hl₂], fun u ↦ by simp [hr₂, hr₁]⟩

/-- `CrossedSystem.Cohomologous` is an equivalence relation on `CrossedSystem k A V`. -/
theorem equivalence_cohomologous :
    Equivalence (Cohomologous (k := k) (A := A) (V := V)) :=
  ⟨cohomologous_refl, cohomologous_symm, cohomologous_trans⟩

variable (k A V) in
/-- Setoid of cohomologous crossed systems on `CrossedSystem k A V`. -/
def setoid : Setoid (CrossedSystem k A V) where
  r := Cohomologous
  iseqv := equivalence_cohomologous

/-- Null-extension simplification: when `A` has zero multiplication (`∀ a b : A, a * b = 0`), two
crossed systems `C` and `C'` are cohomologous if and only if `C.leftAct = C'.leftAct` and their
cocycles differ by a coboundary `r(x * y) - x ▷ r y - y ▷ r x`. -/
theorem cohomologous_iff_of_mul_eq_zero (hmul : ∀ a b : A, a * b = 0)
    (C C' : CrossedSystem k A V) :
    C.Cohomologous C' ↔
      C.leftAct = C'.leftAct ∧
        ∃ r : V →ₗ[k] A, ∀ x y : V,
          C'.cocycle x y = C.cocycle x y + r (x * y) - C.leftAct x (r y) - C.leftAct y (r x) := by
  rw [cohomologous_iff]
  constructor
  · rintro ⟨r, h1, h2⟩
    refine ⟨LinearMap.ext fun x ↦ LinearMap.ext fun a ↦ ?_, r, fun x y ↦ ?_⟩
    · simpa [hmul] using (h1 a x).symm
    · simpa [hmul] using h2 x y
  · rintro ⟨hact, r, h2⟩
    exact ⟨r, fun a x ↦ by simp [← hact, hmul], fun x y ↦ by simpa [hmul] using h2 x y⟩

end GeneralRing

/-- Over a field `k`, two crossed systems `C` and `C'` are cohomologous if and only if their
associated extensions `CrossedProd.toJordanExtension C` and `CrossedProd.toJordanExtension C'` are
cohomologous. -/
theorem cohomologous_iff_jordanExtension_cohomologous {k : Type w} [Field k] {A V : Type u}
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] (C C' : CrossedSystem k A V) :
    C.Cohomologous C' ↔
      (CrossedProd.toJordanExtension C).Cohomologous (CrossedProd.toJordanExtension C') :=
  cohomologous_iff_exists_hom C C'

end CrossedSystem

section JordanH2NabUniverse

universe v

/-- The second non-abelian Jordan cohomology set `\mathrm{H}^2_{\mathrm{nab}}(V, A)` of a
commutative Jordan `k`-algebra `V` with coefficients in `A`, defined as the quotient of
`CrossedSystem k A V` by `CrossedSystem.Cohomologous`. -/
def JordanH2Nab (k : Type w) [Field k] (V : Type v) (A : Type u)
    [NonUnitalNonAssocCommRing A] [Module k A] [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] : Type (max v u) :=
  Quotient (CrossedSystem.setoid k A V)

end JordanH2NabUniverse

/-- Canonical bijection `\mathrm{H}^2_{\mathrm{nab}}(V, A) ≃ \mathrm{Ext}(V, A)` sending the
cohomology class of a crossed system `C` to the equivalence class of its crossed product extension
`CrossedProd.toJordanExtension C`. -/
noncomputable def jordanH2NabEquivExt {k : Type w} [Field k] {V A : Type u}
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] : JordanH2Nab k V A ≃ JordanExt k V A := by
  let toFun : JordanH2Nab k V A → JordanExt k V A :=
    Quotient.lift (fun C ↦ Quotient.mk (JordanExtension.setoid k A V)
      (CrossedProd.toJordanExtension C)) fun C₁ C₂ h ↦
        Quotient.sound ((CrossedSystem.cohomologous_iff_jordanExtension_cohomologous C₁ C₂).mp h)
  refine Equiv.ofBijective toFun ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ Quotient.sound ?_) hq
    exact (CrossedSystem.cohomologous_iff_jordanExtension_cohomologous C₁ C₂).mpr (Quotient.exact h)
  · refine Quotient.inductionOn q fun E ↦ ?_
    obtain ⟨C, hEC⟩ := exists_crossedProd_cohomologous E
    exact ⟨Quotient.mk (CrossedSystem.setoid k A V) C,
      Quotient.sound (JordanExtension.cohomologous_symm hEC)⟩

@[simp, grind =]
theorem jordanH2NabEquivExt_mk {k : Type w} [Field k] {V A : Type u}
    [NonUnitalNonAssocCommRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [IsCommJordan A]
    [NonUnitalNonAssocCommRing V] [Module k V] [SMulCommClass k V V] [IsScalarTower k V V]
    [IsCommJordan V] (C : CrossedSystem k A V) :
    jordanH2NabEquivExt (Quotient.mk (CrossedSystem.setoid k A V) C) =
      Quotient.mk (JordanExtension.setoid k A V) (CrossedProd.toJordanExtension C) := rfl

end ExtensionCohomology

end Papers.arxiv_2107_04970
