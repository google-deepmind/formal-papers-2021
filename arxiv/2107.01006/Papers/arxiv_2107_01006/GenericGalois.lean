module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Sutherland, "G.N. Chebotarev's
   "On the Problem of Resolvents"", arXiv:2107.01006 (v2), https://arxiv.org/abs/2107.01006.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2107_01006.Defs
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic

import PaperLib.FieldTheory.Galois.Compositum
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.FieldTheory.GaloisGroups.Orbits

/-!
# Galois Group of the Generic Equation and Alternating Invariance

This module proves the Galois-theoretic foundation of Chebotarev's 1954 paper "On the Problem of
Resolvents" (`arXiv:2107.01006v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. `genericPoly_hasFullSymmetricGaloisGroup`: the general degree-$n$ monic equation over
   $k(a_1, \dots, a_n)$ has full symmetric Galois group $S_n$.
2. `HasAlternatingGaloisAction` and `hasAlternatingGaloisAction_adjoin_root`: for $n \ge 5$,
   adjoining a root of any monic polynomial of degree $< n$ preserves an alternating Galois
   action on the roots of $f$.
3. `tschirnhausAdmissible_and_irreducible_of_alternating`: in characteristic zero, for monic $f$
   of degree $n \ge 5$ with alternating Galois action, every nonzero Tschirnhaus transformation
   with $C_1 = 0$ is admissible, produces an irreducible transform, and satisfies $C_n \neq 0$.

## Source correspondence

- `main.tex` (`arXiv:2107.01006v2`), lines 230–276 and 349–383.
-/

public section

namespace Papers.arxiv_2107_01006

open Polynomial

section GenericPolyGalois

private def GenericSplitField (k : Type*) [Field k] (n : ℕ) : Type _ :=
  Equiv.Perm Unit × FractionRing (MvPolynomial (Fin n) k)

private noncomputable def genericSplitFieldEquiv (k : Type*) [Field k] (n : ℕ) :
    GenericSplitField k n ≃ FractionRing (MvPolynomial (Fin n) k) :=
  Equiv.uniqueProd _ _

private noncomputable local instance instFieldGenericSplitField (k : Type*) [Field k] (n : ℕ) :
    Field (GenericSplitField k n) :=
  (genericSplitFieldEquiv k n).field

private noncomputable def signTwist (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k :=
  let f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun j : Fin n ↦
      (-1 : MvPolynomial (Fin n) k) ^ ((j : ℕ) + 1) * MvPolynomial.X j
  have hf_comp : f.comp f = AlgHom.id k (MvPolynomial (Fin n) k) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    have hneg : f (-1 : MvPolynomial (Fin n) k) = -1 := by rw [map_neg, map_one]
    have h1 : f (MvPolynomial.X j) =
        (-1 : MvPolynomial (Fin n) k) ^ ((j : ℕ) + 1) * MvPolynomial.X j := by simp [f]
    simp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq]
    rw [h1, map_mul, map_pow, hneg, h1, ← mul_assoc, ← pow_add, ← two_mul]; simp
  AlgEquiv.ofAlgHom f f hf_comp hf_comp

private noncomputable def vietaMap (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  ((MvPolynomial.symmetricSubalgebra (Fin n) k).val.comp
    (MvPolynomial.esymmAlgHom (Fin n) k n)).comp (signTwist k n).toAlgHom

private lemma vietaMap_X (k : Type*) [Field k] (n : ℕ) (j : Fin n) :
    vietaMap k n (MvPolynomial.X j) =
      (-1 : MvPolynomial (Fin n) k) ^ ((j : ℕ) + 1) *
        MvPolynomial.esymm (Fin n) k ((j : ℕ) + 1) := by
  have hst : signTwist k n (MvPolynomial.X j) =
      (-1 : MvPolynomial (Fin n) k) ^ ((j : ℕ) + 1) * MvPolynomial.X j := by simp [signTwist]
  simp only [vietaMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hst, map_mul, map_pow,
    map_neg, map_one, Subalgebra.coe_val, MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_X]

private lemma vietaMap_injective (k : Type*) [Field k] (n : ℕ) :
    Function.Injective (vietaMap k n) :=
  Subtype.val_injective.comp <|
    (MvPolynomial.esymmAlgHom_injective k (by simp : n ≤ Fintype.card (Fin n))).comp
      (signTwist k n).injective

private lemma vietaMap_isSymmetric (k : Type*) [Field k] (n : ℕ) (p : MvPolynomial (Fin n) k) :
    (vietaMap k n p).IsSymmetric :=
  (MvPolynomial.esymmAlgHom (Fin n) k n (signTwist k n p)).2

/-- The generic degree-`n` monic polynomial `genericPoly k n` over $k(a_1, \dots, a_n)$ has
full symmetric Galois group (`Polynomial.HasFullSymmetricGaloisGroup`) over every field `k`. -/
theorem genericPoly_hasFullSymmetricGaloisGroup (k : Type*) [Field k] (n : ℕ) :
    (genericPoly k n).HasFullSymmetricGaloisGroup := by
  let F := FractionRing (MvPolynomial (Fin n) k)
  let eG : GenericSplitField k n ≃+* F := (genericSplitFieldEquiv k n).ringEquiv
  let al : MvPolynomial (Fin n) k →+* GenericSplitField k n :=
    eG.symm.toRingHom.comp (algebraMap (MvPolynomial (Fin n) k) F)
  have hal_inj : Function.Injective al :=
    eG.symm.injective.comp (IsFractionRing.injective (MvPolynomial (Fin n) k) F)
  let g : MvPolynomial (Fin n) k →+* GenericSplitField k n := al.comp (vietaMap k n).toRingHom
  have hg_inj : Function.Injective g := hal_inj.comp (vietaMap_injective k n)
  let φ : GenCoeffField k n →+* GenericSplitField k n := IsFractionRing.lift hg_inj
  let _ : Algebra (GenCoeffField k n) (GenericSplitField k n) := φ.toAlgebra
  let r : Fin n → GenericSplitField k n := fun i ↦ al (MvPolynomial.X i)
  have hr_inj : Function.Injective r := hal_inj.comp MvPolynomial.X_injective
  have hesymm (j : ℕ) :
      (Finset.univ.val.map r).esymm j = al (MvPolynomial.esymm (Fin n) k j) := by
    rw [Finset.esymm_map_val, MvPolynomial.esymm, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_prod]
  have hmap : (genericPoly k n).map φ = ∏ i : Fin n, (X - C (r i)) := by
    let s : Multiset (GenericSplitField k n) := Finset.univ.val.map r
    have hvieta := Multiset.prod_X_sub_X_eq_sum_esymm s
    rw [show Multiset.card s = n by simp [s], Finset.sum_range_succ'] at hvieta
    have hprod_eq : ∏ i : Fin n, (X - C (r i)) = (s.map fun t ↦ X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hprod_eq, hvieta]
    simp only [pow_zero, one_mul, Nat.sub_zero, Multiset.esymm_zero, map_one]
    rw [genericPoly_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, add_comm]
    congr 1
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦
      (-1 : (GenericSplitField k n)[X]) ^ (j + 1) * (C (s.esymm (j + 1)) * X ^ (n - (j + 1))))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [genericCoeff_def]
    have hφ_x : φ (algebraMap (MvPolynomial (Fin n) k) (GenCoeffField k n)
        (MvPolynomial.X j)) = (-1 : GenericSplitField k n) ^ ((j : ℕ) + 1) *
          al (MvPolynomial.esymm (Fin n) k ((j : ℕ) + 1)) := by
      change IsFractionRing.lift hg_inj _ = _
      rw [IsFractionRing.lift_algebraMap]
      change al (vietaMap k n (MvPolynomial.X j)) = _
      rw [vietaMap_X, map_mul, map_pow, map_neg, map_one]
    rw [hφ_x, ← hesymm ((j : ℕ) + 1), show n - ((j : ℕ) + 1) = n - 1 - (j : ℕ) by omega,
      map_mul, map_pow, map_neg, map_one]; ring
  have hsep : (genericPoly k n).Separable := by
    rw [← Polynomial.separable_map φ, hmap]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hr_inj
  have hsplit : Fact (((genericPoly k n).map
      (algebraMap (GenCoeffField k n) (GenericSplitField k n))).Splits) :=
    ⟨by change ((genericPoly k n).map φ).Splits; rw [hmap]
        exact Splits.prod fun i _ ↦ Splits.X_sub_C (r i)⟩
  have hroot_mem (i : Fin n) : r i ∈ (genericPoly k n).rootSet (GenericSplitField k n) := by
    rw [mem_rootSet', aeval_def, eval₂_eq_eval_map]
    refine ⟨Polynomial.map_ne_zero (genericPoly_ne_zero k n), ?_⟩
    change ((genericPoly k n).map φ).eval (r i) = 0
    rw [hmap, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have heBij : Function.Bijective (fun i : Fin n ↦ (⟨r i, hroot_mem i⟩ :
      (genericPoly k n).rootSet (GenericSplitField k n))) := by
    refine ⟨fun _ _ hij ↦ hr_inj (congrArg Subtype.val hij), fun ⟨x, hx⟩ ↦ ?_⟩
    have hx0 := (mem_rootSet'.mp hx).2
    rw [aeval_def, eval₂_eq_eval_map] at hx0
    change ((genericPoly k n).map φ).eval x = 0 at hx0
    rw [hmap, eval_prod, Finset.prod_eq_zero_iff] at hx0
    obtain ⟨i, _, hi⟩ := hx0
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    exact ⟨i, Subtype.ext hi.symm⟩
  let e : Fin n ≃ (genericPoly k n).rootSet (GenericSplitField k n) := Equiv.ofBijective _ heBij
  refine (Polynomial.hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom
    (GenericSplitField k n)).mpr ⟨hsep, fun τ ↦ ?_⟩
  let σ : Equiv.Perm (Fin n) := Equiv.permCongr e.symm τ
  let χ₀ : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv (K := F) (L := F)
    (MvPolynomial.renameEquiv k σ).toRingEquiv
  let χ : GenericSplitField k n ≃+* GenericSplitField k n := eG.trans (χ₀.trans eG.symm)
  have hχ_al (p : MvPolynomial (Fin n) k) : χ (al p) = al (MvPolynomial.rename σ p) := by
    simp only [χ, al, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
      RingEquiv.coe_trans, Function.comp_apply, eG.apply_symm_apply]
    exact congrArg eG.symm (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p)
  have hχ_comm (z : GenCoeffField k n) : χ (φ z) = φ z := by
    have heq : (χ.toRingHom.comp φ) = φ := by
      apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin n) k); intro p
      change χ (φ (algebraMap (MvPolynomial (Fin n) k) (GenCoeffField k n) p)) =
        φ (algebraMap (MvPolynomial (Fin n) k) (GenCoeffField k n) p)
      rw [show φ (algebraMap (MvPolynomial (Fin n) k) (GenCoeffField k n) p) =
          al (vietaMap k n p) from IsFractionRing.lift_algebraMap hg_inj p, hχ_al,
        vietaMap_isSymmetric k n p σ]
    exact congrFun (congrArg DFunLike.coe heq) z
  refine ⟨Gal.restrict (genericPoly k n) (GenericSplitField k n)
    { χ with commutes' := hχ_comm }, ?_⟩
  ext x; rw [Gal.galActionHom_restrict]; obtain ⟨i, rfl⟩ := e.surjective x
  change χ (al (MvPolynomial.X i)) = (τ (e i) : GenericSplitField k n)
  rw [hχ_al, MvPolynomial.rename_X]
  change (e (σ i) : GenericSplitField k n) = (τ (e i) : GenericSplitField k n); simp [σ]

end GenericPolyGalois

section AlternatingAction

/-- A polynomial `f : M[X]` over an intermediate field `M : IntermediateField k Ω` has
**alternating Galois action** in `Ω` if `f` is separable, `f` splits in `Ω`, and every even
permutation of `f.rootSet Ω` is realized by an `M`-automorphism of
`IntermediateField.adjoin M (f.rootSet Ω)`. -/
@[nolint defsWithUnderscore]
def HasAlternatingGaloisAction {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (M : IntermediateField k Ω) (f : M[X]) : Prop :=
  let _ : DecidableEq (f.rootSet Ω) := Classical.decEq _
  f.Separable ∧ (f.map (algebraMap M Ω)).Splits ∧
    ∀ σ ∈ alternatingGroup (f.rootSet Ω),
      ∃ ψ : IntermediateField.adjoin M (f.rootSet Ω) ≃ₐ[M]
          IntermediateField.adjoin M (f.rootSet Ω),
        ∀ r : f.rootSet Ω,
          (ψ ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ : Ω) = (σ r : Ω)

lemma hasAlternatingGaloisAction_def {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (M : IntermediateField k Ω) (f : M[X]) :
    HasAlternatingGaloisAction M f ↔
      let _ : DecidableEq (f.rootSet Ω) := Classical.decEq _
      f.Separable ∧ (f.map (algebraMap M Ω)).Splits ∧
        ∀ σ ∈ alternatingGroup (f.rootSet Ω),
          ∃ ψ : IntermediateField.adjoin M (f.rootSet Ω) ≃ₐ[M]
              IntermediateField.adjoin M (f.rootSet Ω),
            ∀ r : f.rootSet Ω,
              (ψ ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ : Ω) = (σ r : Ω) :=
  Iff.rfl

/-- A polynomial with alternating Galois action is separable. -/
theorem HasAlternatingGaloisAction.separable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f : M[X]} (h : HasAlternatingGaloisAction M f) :
    f.Separable := h.1

/-- A polynomial with alternating Galois action splits in `Ω`. -/
theorem HasAlternatingGaloisAction.splits {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f : M[X]} (h : HasAlternatingGaloisAction M f) :
    (f.map (algebraMap M Ω)).Splits := h.2.1

/-- Every even permutation of `f.rootSet Ω` is realized by an `M`-automorphism of
`IntermediateField.adjoin M (f.rootSet Ω)`. -/
theorem HasAlternatingGaloisAction.exists_algEquiv {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]} (h : HasAlternatingGaloisAction M f)
    [DecidableEq (f.rootSet Ω)] {σ : Equiv.Perm (f.rootSet Ω)}
    (hσ : σ ∈ alternatingGroup (f.rootSet Ω)) :
    ∃ ψ : IntermediateField.adjoin M (f.rootSet Ω) ≃ₐ[M]
        IntermediateField.adjoin M (f.rootSet Ω),
      ∀ r : f.rootSet Ω,
        (ψ ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ : Ω) = (σ r : Ω) := by
  classical exact h.2.2 σ (by convert hσ)

private lemma hasAlternatingGaloisAction_of_exists_rootEquiv {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]} (hsep : f.Separable)
    (hsplits : (f.map (algebraMap M Ω)).Splits)
    (hact : ∀ [DecidableEq (f.rootSet Ω)], ∀ σ ∈ alternatingGroup (f.rootSet Ω),
      ∃ ψ : IntermediateField.adjoin M (f.rootSet Ω) ≃ₐ[M]
          IntermediateField.adjoin M (f.rootSet Ω),
        ∀ r : f.rootSet Ω,
          (ψ ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ : Ω) = (σ r : Ω)) :
    HasAlternatingGaloisAction M f :=
  ⟨hsep, hsplits, fun σ hσ ↦ @hact (Classical.decEq _) σ hσ⟩

private lemma algEquiv_adjoin_rootSet_mem {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f : M[X]}
    (ψ : IntermediateField.adjoin M (f.rootSet Ω) ≃ₐ[M]
      IntermediateField.adjoin M (f.rootSet Ω))
    (r : f.rootSet Ω) :
    (ψ ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ : Ω) ∈ f.rootSet Ω := by
  have hr := mem_rootSet.mp r.2
  let E := IntermediateField.adjoin M (f.rootSet Ω)
  have hx : aeval (⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ : E) f = 0 :=
    E.val.injective ((aeval_algHom_apply E.val _ f).symm.trans (hr.2.trans (map_zero E.val).symm))
  refine mem_rootSet.mpr ⟨hr.1, ?_⟩
  change aeval (E.val (ψ ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩)) f = 0
  rw [aeval_algHom_apply, aeval_algHom_apply, hx, map_zero, map_zero]

private noncomputable def rootActionHom {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f : M[X]} :
    (IntermediateField.adjoin M (f.rootSet Ω) ≃ₐ[M]
      IntermediateField.adjoin M (f.rootSet Ω)) →* Equiv.Perm (f.rootSet Ω) where
  toFun ψ :=
    { toFun := fun r ↦ ⟨_, algEquiv_adjoin_rootSet_mem ψ r⟩
      invFun := fun r ↦ ⟨_, algEquiv_adjoin_rootSet_mem ψ.symm r⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

private lemma rootActionHom_injective {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f : M[X]} :
    Function.Injective (rootActionHom (M := M) (f := f)) := by
  intro ψ₁ ψ₂ h
  let E := IntermediateField.adjoin M (f.rootSet Ω)
  let eqSub : IntermediateField M E :=
    { ψ₁.toAlgHom.equalizer ψ₂.toAlgHom with
      inv_mem' := fun x hx ↦ by
        have hx' : ψ₁ x = ψ₂ x := hx
        change ψ₁ x⁻¹ = ψ₂ x⁻¹; rw [map_inv₀, map_inv₀, hx'] }
  have hle : E ≤ eqSub.map E.val := IntermediateField.adjoin_le_iff.mpr fun r hr ↦
    ⟨⟨r, IntermediateField.subset_adjoin _ _ hr⟩,
      Subtype.ext (congrArg (fun σ ↦ ((σ ⟨r, hr⟩ : f.rootSet Ω) : Ω)) h), rfl⟩
  ext x; obtain ⟨y, hy, hyx⟩ := hle x.2; obtain rfl : y = x := Subtype.ext hyx
  exact congrArg Subtype.val (show ψ₁ y = ψ₂ y from hy)

private noncomputable def rootSetAdjoinEquiv {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (M : IntermediateField k Ω) (f : M[X]) :
    f.rootSet Ω ≃ f.rootSet (IntermediateField.adjoin M (f.rootSet Ω)) where
  toFun r := ⟨⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩, by
    have hr := mem_rootSet.mp r.2
    let E := IntermediateField.adjoin M (f.rootSet Ω)
    exact mem_rootSet.mpr ⟨hr.1,
      E.val.injective ((aeval_algHom_apply E.val _ f).symm.trans
        (hr.2.trans (map_zero E.val).symm))⟩⟩
  invFun r := ⟨(r.1 : Ω), by
    have hr := mem_rootSet.mp r.2
    refine mem_rootSet.mpr ⟨hr.1, ?_⟩
    change aeval ((IntermediateField.adjoin M (f.rootSet Ω)).val r.1) f = 0
    rw [aeval_algHom_apply, hr.2, map_zero]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Any polynomial of degree at least `3` with alternating Galois action is irreducible. -/
theorem HasAlternatingGaloisAction.irreducible {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f : M[X]} (hdeg : 3 ≤ f.natDegree)
    (h : HasAlternatingGaloisAction M f) : Irreducible f := by
  classical
  let E := IntermediateField.adjoin M (f.rootSet Ω)
  have : IsSplittingField M E f := IntermediateField.adjoin_rootSet_isSplittingField h.splits
  let _ : Fact ((f.map (algebraMap M E)).Splits) := ⟨IsSplittingField.splits E f⟩
  have hcard : 3 ≤ Nat.card (f.rootSet Ω) := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree h.separable h.splits]; exact hdeg
  have htrans_alt : MulAction.IsPretransitive (alternatingGroup (f.rootSet Ω)) (f.rootSet Ω) :=
    alternatingGroup.isPretransitive_of_three_le_card (f.rootSet Ω) hcard
  let eRoot := rootSetAdjoinEquiv M f
  have htrans_E : MulAction.IsPretransitive (E ≃ₐ[M] E) (f.rootSet E) := ⟨fun x y ↦ by
    obtain ⟨σ, hσ⟩ := htrans_alt.exists_smul_eq (eRoot.symm x) (eRoot.symm y)
    obtain ⟨ψ, hψ⟩ := h.exists_algEquiv σ.2
    exact ⟨ψ, Subtype.ext (Subtype.ext ((hψ (eRoot.symm x)).trans (congrArg Subtype.val hσ)))⟩⟩
  exact (TauCeti.isPretransitive_iff_irreducible E h.separable (by omega)).mp
    (TauCeti.isPretransitive_gal_rootSet_of_isPretransitive_algEquiv E htrans_E)

private def SplitCopy (E : Type*) : Type _ := E

private noncomputable def splitCopyEquiv (E : Type*) : SplitCopy E ≃ E := Equiv.refl E

private noncomputable local instance instFieldSplitCopy (E : Type*) [Field E] :
    Field (SplitCopy E) :=
  (splitCopyEquiv E).field

/-- Transporting a polynomial with full symmetric Galois group along a ring isomorphism `K ≃+* M`
into `M : IntermediateField k Ω` yields alternating Galois action in `Ω`. -/
theorem hasAlternatingGaloisAction_of_hasFullSymmetricGaloisGroup
    {k K Ω : Type*} [Field k] [Field K] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} (e : K ≃+* M) {f₀ : K[X]}
    (hfull : f₀.HasFullSymmetricGaloisGroup)
    (hsplits : ((f₀.map e.toRingHom).map (algebraMap M Ω)).Splits) :
    HasAlternatingGaloisAction M (f₀.map e.toRingHom) := by
  let f := f₀.map e.toRingHom
  refine hasAlternatingGaloisAction_of_exists_rootEquiv hfull.separable.map hsplits ?_
  intro _ σ _
  let E := IntermediateField.adjoin M (f.rootSet Ω)
  have hspE : IsSplittingField M E f := IntermediateField.adjoin_rootSet_isSplittingField hsplits
  let W := SplitCopy E
  let rWE : W ≃+* E := (splitCopyEquiv E).ringEquiv
  let _ : Algebra K W := (rWE.symm.toRingHom.comp ((algebraMap M E).comp e.toRingHom)).toAlgebra
  have halgW (a : K) : algebraMap K W a = rWE.symm (algebraMap M E (e a)) := rfl
  have hmap_W : (f₀.map (algebraMap K W)).map rWE.toRingHom = f.map (algebraMap M E) := by
    rw [Polynomial.map_map, show rWE.toRingHom.comp (algebraMap K W) =
      (algebraMap M E).comp e.toRingHom from RingHom.ext fun _ ↦ rWE.apply_symm_apply _,
      ← Polynomial.map_map]
  have hsplitW : Fact ((f₀.map (algebraMap K W)).Splits) :=
    ⟨by have h1 : ((f.map (algebraMap M E)).map rWE.symm.toRingHom).Splits :=
          hspE.splits'.map rWE.symm.toRingHom
        rwa [← hmap_W, Polynomial.map_map,
          show rWE.symm.toRingHom.comp rWE.toRingHom = RingHom.id W from
            RingHom.ext fun x ↦ rWE.symm_apply_apply x, Polynomial.map_id] at h1⟩
  have hsurj : Function.Surjective (Gal.galActionHom f₀ W) :=
    ((Polynomial.hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom W).mp
      hfull).2
  let eRootW : f₀.rootSet W ≃ f.rootSet Ω :=
    { toFun := fun x ↦ ⟨((rWE x.1 : E) : Ω), by
        have hx := mem_rootSet.mp x.2
        refine mem_rootSet.mpr ⟨(Polynomial.map_ne_zero_iff e.toRingHom.injective).mpr hx.1, ?_⟩
        have haevE : aeval (rWE x.1) f = 0 := by
          rw [aeval_def, eval₂_eq_eval_map, ← hmap_W]
          change ((f₀.map (algebraMap K W)).map rWE.toRingHom).eval (rWE.toRingHom x.1) = 0
          rw [eval_map_apply]
          have hx0 := hx.2; rw [aeval_def, eval₂_eq_eval_map] at hx0; rw [hx0, map_zero]
        change aeval (E.val (rWE x.1)) f = 0; rw [aeval_algHom_apply, haevE, map_zero]⟩
      invFun := fun r ↦ ⟨rWE.symm ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩, by
        have hr := mem_rootSet.mp r.2
        refine mem_rootSet.mpr ⟨fun h0 ↦ hr.1 (by simp [f, h0]), ?_⟩
        rw [aeval_def, eval₂_eq_eval_map]; apply rWE.injective
        let u : W := rWE.symm ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩
        change rWE.toRingHom ((f₀.map (algebraMap K W)).eval u) = 0
        rw [← eval_map_apply rWE.toRingHom u, hmap_W,
          show rWE.toRingHom u = ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ from
            rWE.apply_symm_apply _]
        have hrE : aeval (⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ : E) f = 0 :=
          E.val.injective ((aeval_algHom_apply E.val _ f).symm.trans
            (hr.2.trans (map_zero E.val).symm))
        rwa [aeval_def, eval₂_eq_eval_map] at hrE⟩
      left_inv := fun x ↦ Subtype.ext (rWE.symm_apply_apply x.1)
      right_inv := fun r ↦ Subtype.ext <| by
        change ((rWE (rWE.symm ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩) : E) : Ω) = r.1
        rw [rWE.apply_symm_apply] }
  obtain ⟨g, hg⟩ := hsurj (Equiv.permCongr eRootW.symm σ)
  let j : f₀.SplittingField →+* E := rWE.toRingHom.comp (algebraMap f₀.SplittingField W)
  have hj_comm (m : M) : j (algebraMap K f₀.SplittingField (e.symm m)) = algebraMap M E m := by
    have halg_sp : algebraMap f₀.SplittingField W (algebraMap K f₀.SplittingField (e.symm m)) =
        algebraMap K W (e.symm m) := (IsScalarTower.algebraMap_apply K f₀.SplittingField W _).symm
    change rWE (algebraMap f₀.SplittingField W (algebraMap K f₀.SplittingField (e.symm m))) = _
    rw [halg_sp, halgW, rWE.apply_symm_apply, e.apply_symm_apply]
  have hj_surj : Function.Surjective j := fun y ↦ by
    have hy : y ∈ Algebra.adjoin M (f.rootSet E) := by
      rw [hspE.adjoin_rootSet']; exact Algebra.mem_top
    let S : Subalgebra M E :=
      { j.rangeS with
        algebraMap_mem' := fun m ↦ ⟨algebraMap K f₀.SplittingField (e.symm m), hj_comm m⟩ }
    refine (Algebra.adjoin_le_iff (s := f.rootSet E) (S := S) |>.mpr fun r hr ↦ ?_) hy
    let w : f₀.rootSet W := eRootW.symm ((rootSetAdjoinEquiv M f).symm ⟨r, hr⟩)
    let z : f₀.rootSet f₀.SplittingField := (Gal.rootsEquivRootsAux f₀ W).symm w
    refine ⟨z.1, ?_⟩
    have hz : algebraMap f₀.SplittingField W z.1 = w.1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (Gal.rootsEquivRootsAux f₀ W) w)
    change rWE (algebraMap f₀.SplittingField W z.1) = r; rw [hz]; exact rWE.apply_symm_apply r
  let φ : f₀.SplittingField ≃+* E := RingEquiv.ofBijective j ⟨j.injective, hj_surj⟩
  let ψ : E ≃ₐ[M] E :=
    { φ.symm.trans (g.toRingEquiv.trans φ) with
      commutes' := fun m ↦ by
        change φ (g (φ.symm (algebraMap M E m))) = algebraMap M E m
        have hm : φ (algebraMap K f₀.SplittingField (e.symm m)) = algebraMap M E m := hj_comm m
        rw [← hm, φ.symm_apply_apply]; exact congrArg φ (g.commutes (e.symm m)) }
  refine ⟨ψ, fun r ↦ ?_⟩
  let w : f₀.rootSet W := eRootW.symm r
  let z : f₀.rootSet f₀.SplittingField := (Gal.rootsEquivRootsAux f₀ W).symm w
  have hz_w : algebraMap f₀.SplittingField W z.1 = w.1 :=
    congrArg Subtype.val (Equiv.apply_symm_apply (Gal.rootsEquivRootsAux f₀ W) w)
  have hφ_z : φ z.1 = ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ := by
    change rWE (algebraMap f₀.SplittingField W z.1) = _; rw [hz_w]; exact rWE.apply_symm_apply _
  have hgal_val : ((Gal.galActionHom f₀ W g w : f₀.rootSet W) : W) =
      algebraMap f₀.SplittingField W (g z.1) := rfl
  calc
    (ψ ⟨r.1, IntermediateField.subset_adjoin _ _ r.2⟩ : Ω)
        = (φ (g z.1) : Ω) := by
          change (φ (g (φ.symm _)) : Ω) = _; rw [← hφ_z, φ.symm_apply_apply]
    _ = ((rWE (Gal.galActionHom f₀ W g w : f₀.rootSet W) : E) : Ω) :=
        congrArg Subtype.val (congrArg rWE hgal_val.symm)
    _ = ((eRootW (Equiv.permCongr eRootW.symm σ w) : f.rootSet Ω) : Ω) := by rw [hg]; rfl
    _ = (σ r : Ω) := by
        simp only [w, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- A polynomial over `M : IntermediateField k Ω` that splits in `Ω` and has full symmetric
Galois group has alternating Galois action in `Ω`. -/
theorem hasAlternatingGaloisAction_of_hasFullSymmetricGaloisGroup_self
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f : M[X]} (hfull : f.HasFullSymmetricGaloisGroup)
    (hsplits : (f.map (algebraMap M Ω)).Splits) :
    HasAlternatingGaloisAction M f := by
  simpa using hasAlternatingGaloisAction_of_hasFullSymmetricGaloisGroup (RingEquiv.refl M)
    hfull (by simpa using hsplits)

/-- A polynomial over `k` with full symmetric Galois group that splits in `Ω` has alternating
Galois action over `(⊥ : IntermediateField k Ω)`. -/
theorem hasAlternatingGaloisAction_bot_of_hasFullSymmetricGaloisGroup
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {f₀ : k[X]}
    (hfull : f₀.HasFullSymmetricGaloisGroup) (hsplits : (f₀.map (algebraMap k Ω)).Splits) :
    HasAlternatingGaloisAction (⊥ : IntermediateField k Ω)
      (f₀.map (algebraMap k (⊥ : IntermediateField k Ω))) := by
  let e : k ≃+* (⊥ : IntermediateField k Ω) := (IntermediateField.botEquiv k Ω).symm.toRingEquiv
  have he : e.toRingHom = algebraMap k (⊥ : IntermediateField k Ω) := by ext; rfl
  have hsplits' : ((f₀.map e.toRingHom).map
      (algebraMap (⊥ : IntermediateField k Ω) Ω)).Splits := by
    rw [he, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; exact hsplits
  simpa only [he] using hasAlternatingGaloisAction_of_hasFullSymmetricGaloisGroup e hfull hsplits'

/-- In any algebraically closed extension `Ω` of `GenCoeffField k n`, `genericPoly k n` has
alternating Galois action over `(⊥ : IntermediateField (GenCoeffField k n) Ω)`. -/
theorem hasAlternatingGaloisAction_genericPoly (k : Type*) [Field k] (n : ℕ)
    {Ω : Type*} [Field Ω] [Algebra (GenCoeffField k n) Ω] [IsAlgClosed Ω] :
    HasAlternatingGaloisAction (⊥ : IntermediateField (GenCoeffField k n) Ω)
      ((genericPoly k n).map (algebraMap (GenCoeffField k n)
        (⊥ : IntermediateField (GenCoeffField k n) Ω))) :=
  hasAlternatingGaloisAction_bot_of_hasFullSymmetricGaloisGroup
    (genericPoly_hasFullSymmetricGaloisGroup k n) (IsAlgClosed.splits _)

private lemma alternatingGroup_eq_top_of_index_lt {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Nat.card α) {H : Subgroup (alternatingGroup α)} (hH : H.index < Nat.card α) :
    H = ⊤ := by
  have : Nontrivial α := by rw [← Finite.one_lt_card_iff_nontrivial]; omega
  have : H.normalCore.Normal := H.normalCore_normal
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top h5 (N := H.normalCore) with hbot | htop
  · exfalso
    have hle := H.index_normalCore_le_factorial_index
    rw [hbot, Subgroup.index_bot, nat_card_alternatingGroup] at hle
    have h2 : (Nat.card α).factorial / 2 ≤ (Nat.card α - 1).factorial :=
      hle.trans (Nat.factorial_le (Nat.le_sub_one_of_lt hH))
    have hmul : (Nat.card α).factorial = Nat.card α * (Nat.card α - 1).factorial := by
      cases hn : Nat.card α with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hdvd : 2 ∣ (Nat.card α).factorial := Nat.dvd_factorial (by decide) (by omega)
    have h2' : (Nat.card α).factorial ≤ 2 * (Nat.card α - 1).factorial :=
      (Nat.mul_div_cancel' hdvd).symm ▸ Nat.mul_le_mul_left 2 h2
    rw [hmul] at h2'
    have hle_n : Nat.card α ≤ 2 := Nat.le_of_mul_le_mul_right h2' (Nat.factorial_pos _)
    omega
  · exact top_unique (htop ▸ H.normalCore_le)

/-- **Alternating Galois invariance under bounded-degree extensions**:
if `5 ≤ f.natDegree`, `f` has alternating Galois action over `M`, and `β : Ω` is a root of a
monic polynomial `g : M[X]` of degree strictly less than `f.natDegree`, then `f` retains
alternating Galois action over `M ⊔ IntermediateField.adjoin k {β}`. -/
theorem hasAlternatingGaloisAction_adjoin_root {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f g : M[X]} (hf_deg : 5 ≤ f.natDegree)
    (hf_alt : HasAlternatingGaloisAction M f) (hg_mon : g.Monic)
    (hg_deg : g.natDegree < f.natDegree) {β : Ω} (hβ : Polynomial.aeval β g = 0) :
    HasAlternatingGaloisAction (M ⊔ IntermediateField.adjoin k {β})
      (f.map (IntermediateField.inclusion le_sup_left).toRingHom) := by
  classical
  let M' : IntermediateField k Ω := M ⊔ IntermediateField.adjoin k {β}
  let f' : M'[X] := f.map (IntermediateField.inclusion le_sup_left).toRingHom
  have hsep : f.Separable := hf_alt.separable
  have hsplit : (f.map (algebraMap M Ω)).Splits := hf_alt.splits
  have hmap_eq : f'.map (algebraMap M' Ω) = f.map (algebraMap M Ω) := by
    rw [Polynomial.map_map]; rfl
  have hroots_eq : f'.rootSet Ω = f.rootSet Ω := by
    ext x; rw [mem_rootSet', mem_rootSet', hmap_eq, aeval_def, aeval_def, ← eval_map,
      ← eval_map, hmap_eq]
  refine hasAlternatingGaloisAction_of_exists_rootEquiv hsep.map (hmap_eq ▸ hsplit) ?_
  intro _ σ' hσ'
  let eRoot : f.rootSet Ω ≃ f'.rootSet Ω := Equiv.subtypeEquivProp (by rw [hroots_eq])
  let σ : Equiv.Perm (f.rootSet Ω) := Equiv.permCongr eRoot.symm σ'
  have hσ : σ ∈ alternatingGroup (f.rootSet Ω) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp (by convert hσ')
  let N₁ : IntermediateField M Ω := IntermediateField.adjoin M (f.rootSet Ω)
  let M₁ : IntermediateField M Ω := IntermediateField.adjoin M ({β} : Set Ω)
  have : IsSplittingField M N₁ f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional M N₁ := IsSplittingField.finiteDimensional N₁ f
  have : IsGalois M N₁ := IsGalois.of_separable_splitting_field hsep
  have hβ_int : IsIntegral M β := ⟨g, hg_mon, hβ⟩
  have : FiniteDimensional M M₁ := IntermediateField.adjoin.finiteDimensional hβ_int
  let P₁ : IntermediateField M₁ Ω := IntermediateField.adjoin M₁ (N₁ : Set Ω)
  have : IsGalois M₁ P₁ := IntermediateField.isGalois_adjoin_intermediateField N₁ M₁
  have hP₁_res : P₁.restrictScalars M = N₁ ⊔ M₁ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup (F := M), IntermediateField.adjoin_self,
      sup_comm]
  have hM₁_res : M₁.restrictScalars k = M' :=
    IntermediateField.restrictScalars_adjoin_eq_sup (F := k) M ({β} : Set Ω)
  let E₂ : IntermediateField M' Ω := IntermediateField.adjoin M' (f'.rootSet Ω)
  have hP₁_k : (P₁.restrictScalars M).restrictScalars k = E₂.restrictScalars k := by
    rw [hP₁_res, ← IntermediateField.restrictScalars_sup, hM₁_res,
      IntermediateField.restrictScalars_adjoin_eq_sup (F := k),
      IntermediateField.restrictScalars_adjoin_eq_sup (F := k), hroots_eq]
    exact le_antisymm
      (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) le_sup_left)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  let hMN : M₁ ⊓ N₁ ≤ N₁ := inf_le_right
  let I : IntermediateField M N₁ := IntermediateField.restrict hMN
  have hK_idx : I.fixingSubgroup.index < Nat.card (f.rootSet Ω) := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index ↥N₁ I,
      ← (IntermediateField.restrictAlgEquiv hMN).toLinearEquiv.finrank_eq,
      Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep hsplit]
    have hle1 : Module.finrank M ↥(M₁ ⊓ N₁) ≤ Module.finrank M M₁ :=
      IntermediateField.finrank_le_of_le_right inf_le_left
    have hle2 : Module.finrank M M₁ ≤ g.natDegree := by
      rw [IntermediateField.adjoin.finrank hβ_int]
      exact Polynomial.natDegree_le_of_dvd (minpoly.dvd M β hβ) hg_mon.ne_zero
    exact (hle1.trans hle2).trans_lt hg_deg
  have hK_ne0 : I.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index ↥N₁ I]; exact Module.finrank_pos.ne'
  let actHom : (N₁ ≃ₐ[M] N₁) →* Equiv.Perm (f.rootSet Ω) := rootActionHom
  let A : Subgroup (N₁ ≃ₐ[M] N₁) := (alternatingGroup (f.rootSet Ω)).comap actHom
  let φA : A →* alternatingGroup (f.rootSet Ω) :=
    (actHom.comp A.subtype).codRestrict _ fun x ↦ x.2
  have hφA_surj : Function.Surjective φA := fun τ ↦ by
    obtain ⟨ψ, hψ⟩ := hf_alt.exists_algEquiv τ.2
    have hψ_act : actHom ψ = (τ : Equiv.Perm (f.rootSet Ω)) := by ext r; exact hψ r
    exact ⟨⟨ψ, by simp [A, hψ_act]⟩, Subtype.ext hψ_act⟩
  let eA : A ≃* alternatingGroup (f.rootSet Ω) := MulEquiv.ofBijective φA
    ⟨fun _ _ hxy ↦ Subtype.ext (rootActionHom_injective (congrArg Subtype.val hxy)), hφA_surj⟩
  let H : Subgroup (alternatingGroup (f.rootSet Ω)) := (I.fixingSubgroup.subgroupOf A).map φA
  have hH_idx : H.index < Nat.card (f.rootSet Ω) := by
    rw [show H.index = (I.fixingSubgroup.subgroupOf A).index from
      Subgroup.index_map_of_bijective eA.bijective _]
    change I.fixingSubgroup.relIndex A < Nat.card (f.rootSet Ω)
    have hrel_le : I.fixingSubgroup.relIndex A ≤ I.fixingSubgroup.relIndex ⊤ :=
      Subgroup.relIndex_le_of_le_right le_top (by rwa [Subgroup.relIndex_top_right])
    rw [Subgroup.relIndex_top_right] at hrel_le
    exact hrel_le.trans_lt hK_idx
  have h5_card : 5 ≤ Nat.card (f.rootSet Ω) := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep hsplit]; exact hf_deg
  have hH_top : H = ⊤ := alternatingGroup_eq_top_of_index_lt h5_card hH_idx
  obtain ⟨⟨ψ, _⟩, hψK, hψ_eq⟩ := show ⟨σ, hσ⟩ ∈ H from hH_top ▸ Subgroup.mem_top _
  have hψ_act : actHom ψ = σ := congrArg Subtype.val hψ_eq
  have hψ_range : ψ ∈ (IntermediateField.adjoinGalRestrictHom N₁ M₁).range := by
    have : FiniteDimensional M₁ P₁ :=
      IntermediateField.finiteDimensional_adjoin_intermediateField N₁ M₁
    have hfix : IntermediateField.fixedField
        (IntermediateField.adjoinGalRestrictHom N₁ M₁).range ≤ I := fun x hx ↦ by
      rw [IntermediateField.mem_restrict, IntermediateField.mem_inf]
      have hxP : (⟨x.1, IntermediateField.subset_adjoin M₁ (N₁ : Set Ω) x.2⟩ : P₁) ∈
          (⊥ : IntermediateField M₁ P₁) :=
        (IsGalois.mem_bot_iff_fixed _).mpr fun φ ↦ Subtype.ext <|
          (IntermediateField.adjoinGalRestrictHom_apply N₁ M₁ φ x).symm.trans <|
            congrArg Subtype.val ((IntermediateField.mem_fixedField_iff _ _).mp hx _ ⟨φ, rfl⟩)
      obtain ⟨⟨m, hm⟩, hmx⟩ := IntermediateField.mem_bot.mp hxP
      exact ⟨congrArg Subtype.val hmx ▸ hm, x.2⟩
    have hle := IntermediateField.fixingSubgroup_le hfix
    rw [IntermediateField.fixingSubgroup_fixedField] at hle
    exact hle hψK
  obtain ⟨φ₁, hφ₁⟩ := hψ_range
  have hmem_M (x : Ω) : x ∈ M' ↔ x ∈ M₁ := by
    rw [← IntermediateField.mem_restrictScalars k (E := M₁), hM₁_res]
  have hmem_E (x : Ω) : x ∈ E₂ ↔ x ∈ P₁ := by
    rw [← IntermediateField.mem_restrictScalars k (E := E₂), ← hP₁_k,
      IntermediateField.mem_restrictScalars, IntermediateField.mem_restrictScalars]
  let eEP : E₂ ≃+* P₁ :=
    { toFun := fun x ↦ ⟨x.1, (hmem_E x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hmem_E x.1).mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  refine ⟨{ eEP.trans (φ₁.toRingEquiv.trans eEP.symm) with
      commutes' := fun a ↦ Subtype.ext <| by
        change (φ₁ (algebraMap ↥M₁ ↥P₁ ⟨a.1, (hmem_M a.1).mp a.2⟩) : Ω) = a.1
        exact congrArg Subtype.val (φ₁.commutes ⟨a.1, (hmem_M a.1).mp a.2⟩) }, fun r ↦ ?_⟩
  let r₀ : f.rootSet Ω := eRoot.symm r
  let xN : N₁ := ⟨r₀.1, IntermediateField.subset_adjoin _ _ r₀.2⟩
  calc
    (φ₁ ⟨r.1, (hmem_E r.1).mp (IntermediateField.subset_adjoin _ _ r.2)⟩ : Ω)
        = (φ₁ ⟨xN.1, IntermediateField.subset_adjoin M₁ (N₁ : Set Ω) xN.2⟩ : Ω) := rfl
    _ = (IntermediateField.adjoinGalRestrictHom N₁ M₁ φ₁ xN : Ω) :=
        (IntermediateField.adjoinGalRestrictHom_apply N₁ M₁ φ₁ xN).symm
    _ = (ψ xN : Ω) := by rw [hφ₁]
    _ = ((σ r₀ : f.rootSet Ω) : Ω) := by rw [← hψ_act]; rfl
    _ = (σ' r : Ω) := by simp only [σ, r₀, Equiv.permCongr_apply]; rfl

end AlternatingAction

section TschirnhausAdmissibility

private lemma coeff_X_sub_C_pow_pred {F : Type*} [Field F] (c : F) :
    ∀ n : ℕ, 1 ≤ n → ((X - C c) ^ n).coeff (n - 1) = -(n : F) * c := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [pow_succ, mul_sub]; simp only [Nat.succ_sub_one, coeff_sub, coeff_mul_X, coeff_mul_C]
      let p : F[X] := (X - C c) ^ (k + 1)
      have htop : p.coeff (k + 1) = 1 := by
        have hdeg : p.natDegree = k + 1 := by
          dsimp only [p]; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        rw [← hdeg]; exact ((monic_X_sub_C c).pow (k + 1)).leadingCoeff
      have ih' := ih (by omega); rw [Nat.add_sub_cancel] at ih'
      change p.coeff k - p.coeff (k + 1) * c = -↑(k + 1 + 1) * c
      rw [ih', htop]; push_cast; ring

/-- **Automatic Tschirnhaus admissibility and irreducibility (`C₁ = 0`)**:
over a field extension `M / k` with `[CharZero k]`, if `f : M[X]` is monic of degree `n ≥ 5` with
alternating Galois action in `Ω`, then for every nonzero coordinate vector `t : Fin n → M`
satisfying `tschirnhausCoeff f t 0 = 0` (`C₁ = 0`):
1. `tschirnhausPoly t` is Tschirnhaus-admissible for `f`;
2. `f.tschirnhausPolynomial (tschirnhausPoly t)` is irreducible over `M`;
3. `(f.tschirnhausPolynomial (tschirnhausPoly t)).coeff 0 ≠ 0` (`Cₙ ≠ 0`). -/
theorem tschirnhausAdmissible_and_irreducible_of_alternating {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] [CharZero k] {M : IntermediateField k Ω} {f : M[X]} (hf_deg : 5 ≤ f.natDegree)
    (hf_mon : f.Monic) (hf_alt : HasAlternatingGaloisAction M f)
    {t : Fin f.natDegree → M} (ht : t ≠ 0) (hc1 : tschirnhausCoeff f t ⟨0, by omega⟩ = 0) :
    Polynomial.TschirnhausAdmissible f (tschirnhausPoly t) ∧
      Irreducible (f.tschirnhausPolynomial (tschirnhausPoly t)) ∧
      (f.tschirnhausPolynomial (tschirnhausPoly t)).coeff 0 ≠ 0 := by
  classical
  let T : M[X] := tschirnhausPoly t
  have hsep : f.Separable := hf_alt.separable
  have hsplit : (f.map (algebraMap M Ω)).Splits := hf_alt.splits
  have hcard : Nat.card (f.rootSet Ω) = f.natDegree := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep hsplit]
  have hadm : Polynomial.TschirnhausAdmissible f T := by
    rw [Polynomial.tschirnhausAdmissible_iff_injOn hsplit]
    by_contra hnot
    simp only [Set.InjOn, not_forall, exists_prop] at hnot
    obtain ⟨r₁, hr₁, r₂, hr₂, hev, hne⟩ := hnot
    let x₁ : f.rootSet Ω := ⟨r₁, hr₁⟩
    let x₂ : f.rootSet Ω := ⟨r₂, hr₂⟩
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
    have h2trans : MulAction.IsMultiplyPretransitive (alternatingGroup (f.rootSet Ω))
        (f.rootSet Ω) 2 := by
      have := alternatingGroup.isMultiplyPretransitive (f.rootSet Ω)
      exact MulAction.isMultiplyPretransitive_of_le (n := Nat.card (f.rootSet Ω) - 2)
        (by rw [hcard]; omega) (by rw [hcard]; omega)
    let E := IntermediateField.adjoin M (f.rootSet Ω)
    let y₁ : E := ⟨r₁, IntermediateField.subset_adjoin _ _ hr₁⟩
    let y₂ : E := ⟨r₂, IntermediateField.subset_adjoin _ _ hr₂⟩
    have hy_eq : aeval y₂ T = aeval y₁ T := E.val.injective <| by
      change E.val (aeval y₂ T) = E.val (aeval y₁ T)
      rw [← aeval_algHom_apply E.val, ← aeval_algHom_apply E.val]; exact hev.symm
    have hconst : ∀ r : f.rootSet Ω, aeval (r : Ω) T = aeval r₁ T := fun r ↦ by
      by_cases hr : r = x₁
      · rw [hr]
      · obtain ⟨σ, hσ1, hσ2⟩ :=
          (MulAction.is_two_pretransitive_iff.mp h2trans) hx_ne (fun h ↦ hr h.symm)
        obtain ⟨ψ, hψ⟩ := hf_alt.exists_algEquiv σ.2
        have hψ1 : ψ y₁ = y₁ := Subtype.ext ((hψ x₁).trans (congrArg Subtype.val hσ1))
        have hψ2 : (ψ y₂ : Ω) = (r : Ω) := (hψ x₂).trans (congrArg Subtype.val hσ2)
        calc
          aeval (r : Ω) T = E.val (aeval (ψ y₂) T) := by
            rw [← hψ2]; exact aeval_algHom_apply E.val (ψ y₂) T
          _ = E.val (ψ (aeval y₁ T)) := by rw [aeval_algHom_apply, hy_eq]
          _ = E.val (aeval y₁ T) := by rw [← aeval_algHom_apply, hψ1]
          _ = aeval r₁ T := (aeval_algHom_apply E.val y₁ T).symm
    let c : Ω := aeval r₁ T
    have hT_roots : (f.map (algebraMap M Ω)).roots.map (T.map (algebraMap M Ω)).eval =
        Multiset.replicate f.natDegree c := Multiset.eq_replicate.mpr
      ⟨by rw [Multiset.card_map, ← hsplit.natDegree_eq_card_roots, hf_mon.natDegree_map],
        fun b hb ↦ by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hb
          have hr_set : r ∈ f.rootSet Ω := by
            rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def]; exact hr
          rw [eval_map_algebraMap]; exact hconst ⟨r, hr_set⟩⟩
    have hts_map : (f.tschirnhausPolynomial T).map (algebraMap M Ω) =
        (X - C c) ^ f.natDegree := by
      rw [Polynomial.map_tschirnhausPolynomial hf_mon,
        Polynomial.tschirnhausPolynomial_eq_prod_roots (hf_mon.map _) hsplit, hT_roots]
      simp [Multiset.map_replicate, Multiset.prod_replicate]
    have hc1_omega : ((f.tschirnhausPolynomial T).map (algebraMap M Ω)).coeff
        (f.natDegree - 1) = 0 := by
      rw [Polynomial.coeff_map, show (f.tschirnhausPolynomial T).coeff (f.natDegree - 1) = 0 by
        simpa [tschirnhausCoeff_def, T] using hc1, map_zero]
    rw [hts_map, coeff_X_sub_C_pow_pred c f.natDegree (by omega)] at hc1_omega
    have hn_ne : (f.natDegree : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap k Ω)]
      exact (map_ne_zero (algebraMap k Ω)).mpr (Nat.cast_ne_zero.mpr (by omega))
    have hc0 : c = 0 := by simpa [hn_ne] using hc1_omega
    have hsub : f.rootSet Ω ⊆ T.rootSet Ω := fun r hr ↦ mem_rootSet'.mpr
      ⟨(Polynomial.map_ne_zero_iff (algebraMap M Ω).injective).mpr
        ((tschirnhausPoly_eq_zero_iff t).not.mpr ht), (hconst ⟨r, hr⟩).trans hc0⟩
    have hcard_le := Set.ncard_le_ncard hsub (Polynomial.rootSet_finite _ _)
    have hcard_f : Set.ncard (f.rootSet Ω) = f.natDegree := by rw [← Nat.card_coe_set_eq, hcard]
    have hcard_T : Set.ncard (T.rootSet Ω) < f.natDegree :=
      (Polynomial.ncard_rootSet_le _ Ω).trans_lt (natDegree_tschirnhausPoly_lt (by omega) t)
    omega
  have hirr_f : Irreducible f := hf_alt.irreducible (by omega)
  obtain ⟨r⟩ : Nonempty (f.rootSet Ω) := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, hcard]; omega
  have hmin : f = minpoly M (r : Ω) :=
    minpoly.eq_of_irreducible_of_monic hirr_f (mem_rootSet.mp r.2).2 hf_mon
  have hsep_r : IsSeparable M (r : Ω) := by rw [IsSeparable, ← hmin]; exact hsep
  have hirr_T : Irreducible (f.tschirnhausPolynomial T) := by
    rw [hmin, minpoly.irreducible_tschirnhausPolynomial_iff_adjoin_eq hsep_r.isIntegral T,
      ← hsep_r.tschirnhausAdmissible_minpoly_iff_adjoin_eq T, ← hmin]
    exact hadm
  have hc_nz : (f.tschirnhausPolynomial T).coeff 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
    rcases hirr_T.isUnit_or_isUnit hq with hX | hqu
    · exact Polynomial.not_isUnit_X hX
    · obtain ⟨u, _, rfl⟩ := Polynomial.isUnit_iff.mp hqu
      have hdeg_le : (f.tschirnhausPolynomial T).natDegree ≤ 1 :=
        hq ▸ (Polynomial.natDegree_mul_le).trans (by simp)
      rw [Polynomial.natDegree_tschirnhausPolynomial hf_mon T] at hdeg_le; omega
  exact ⟨hadm, hirr_T, hc_nz⟩

end TschirnhausAdmissibility

end Papers.arxiv_2107_01006

end
