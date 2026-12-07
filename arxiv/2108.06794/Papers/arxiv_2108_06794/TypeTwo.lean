module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Aleksandr A. Pypka,
   Igor Ya. Subbotin, "On the automorphism groups of some Leibniz algebras", arXiv:2108.06794,
   https://arxiv.org/abs/2108.06794. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06794.ModulesAndSemidirect
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# Automorphism Group of a Cyclic Leibniz Algebra of Type (II) (Section 4)

This module formalizes Section 4 of Kurdachenko, Pypka, and Subbotin (`arXiv:2108.06794`):
1. `typeIICentralizerEnd`, `typeIICentralizerAut`, `typeIICentralizerAut_normal` (Lemma 4.1),
   `typeIIRightCenterCoeffHom`, and `typeIICentralizerAut_eq_ker`: the centralizer `D` of `F c` in
   `End_{[,]}(L)` is a submonoid, `C = D ∩ Aut_{[,]}(L)` is a normal subgroup of `Aut_{[,]}(L)`,
   and `Aut_{[,]}(L) ⧸ C` embeds into `Fˣ`.
2. `typeIIPoly`, `typeIIQuotRing`, and `lemma_3_2` (Lemma 4.2): `D` is isomorphic as a
   multiplicative monoid to `F[X] ⧸ (a(X))` where `a(X) = ∑_{k=0}^{n-2} α_{k+2} X^k - X^{n-1}`.
3. `theorem_B_normal_subgroup` and `theorem_B_quotient` (Theorem 4.3 / Theorem B):
   `C ≃* (F[X] ⧸ (a(X)))ˣ` and `Aut_{[,]}(L) ⧸ C` is isomorphic to a subgroup of `Fˣ`.
-/

public section

namespace Papers.arxiv_2108_06794

open LeftLeibnizAlgebra LeftLeibnizIdeal Polynomial

universe u v

/-- The characteristic polynomial `a(X) = α₂ + α₃ X + ... + αₙ X^{n-2} - X^{n-1}` of a cyclic
Leibniz algebra of type (II) (Lemma 4.2). -/
noncomputable def typeIIPoly (F : Type u) [Field F] {n : ℕ} (hn : 2 ≤ n) (α : Fin n → F) :
    Polynomial F :=
  (∑ k : Fin (n - 1), Polynomial.C (α ⟨k.1 + 1, by omega⟩) * Polynomial.X ^ (k : ℕ)) -
    Polynomial.X ^ (n - 1)

/-- The quotient ring `F[X] ⧸ (a(X))` governing `D` and `C` in type (II) (Lemma 4.2). -/
abbrev typeIIQuotRing (F : Type u) [Field F] {n : ℕ} (hn : 2 ≤ n) (α : Fin n → F) : Type u :=
  Polynomial F ⧸ Ideal.span {typeIIPoly F hn α}

lemma typeII_sum_natDegree_lt (F : Type u) [Field F] {n : ℕ} (hn : 2 ≤ n) (c : Fin (n - 1) → F) :
    (∑ k : Fin (n - 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).natDegree < n - 1 := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  change (Finset.univ.sup fun k : Fin (n - 1) ↦
    (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).natDegree) < n - 1
  rw [Finset.sup_lt_iff (show (⊥ : ℕ) < n - 1 by change 0 < n - 1; omega)]
  intro k _
  refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_X_pow]
  exact k.2

lemma typeIIPoly_neg_monic (F : Type u) [Field F] {n : ℕ} (hn : 2 ≤ n) (α : Fin n → F) :
    (-typeIIPoly F hn α).Monic := by
  have hneg : -typeIIPoly F hn α = Polynomial.X ^ (n - 1) -
      ∑ k : Fin (n - 1), Polynomial.C (α ⟨k.1 + 1, by omega⟩) * Polynomial.X ^ (k : ℕ) :=
    neg_sub _ _
  rw [hneg]
  refine Polynomial.monic_X_pow_sub ?_
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (typeII_sum_natDegree_lt F hn _) hm)

lemma typeIIPoly_natDegree (F : Type u) [Field F] {n : ℕ} (hn : 2 ≤ n) (α : Fin n → F) :
    (-typeIIPoly F hn α).natDegree = n - 1 := by
  have hneg : -typeIIPoly F hn α = Polynomial.X ^ (n - 1) -
      ∑ k : Fin (n - 1), Polynomial.C (α ⟨k.1 + 1, by omega⟩) * Polynomial.X ^ (k : ℕ) :=
    neg_sub _ _
  rw [hneg, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow (n - 1)
  · rw [Polynomial.natDegree_X_pow]
    exact typeII_sum_natDegree_lt F hn _

section TypeTwo

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

/-- The centralizer `D = {f ∈ End_{[,]}(L) | f c = c}` of `F c` in `End_{[,]}(L)`
(Lemma 4.1). -/
def typeIICentralizerEnd (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    Submonoid (LeibnizHom F L L) where
  carrier := {f : LeibnizHom F L L | f (typeIIElement h hII) = typeIIElement h hII}
  one_mem' := rfl
  mul_mem' {f g} hf hg := by
    change f (g (typeIIElement h hII)) = typeIIElement h hII
    rw [hg, hf]

/-- The centralizer `C = D ∩ Aut_{[,]}(L)` of `F c` in `Aut_{[,]}(L)` (Lemma 4.1). -/
def typeIICentralizerAut (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    Subgroup (LeibnizEquiv F L L) where
  carrier := {f : LeibnizEquiv F L L | f (typeIIElement h hII) = typeIIElement h hII}
  one_mem' := rfl
  mul_mem' {f g} hf hg := by
    change f (g (typeIIElement h hII)) = typeIIElement h hII
    rw [hg, hf]
  inv_mem' {f} hf := by
    change f.symm (typeIIElement h hII) = typeIIElement h hII
    apply f.injective
    change f (f.symm (typeIIElement h hII)) = f (typeIIElement h hII)
    rw [f.apply_symm_apply, hf]

lemma typeIIElement_ne_zero (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    typeIIElement h hII ≠ 0 := by
  intro hc0
  have hsub := typeIIElement_sub_fst_mem_derivedIdeal h hII
  rw [hc0, zero_sub, neg_mem_iff, IsCyclicLeibnizBasis.mem_derivedIdeal_iff h,
    Module.Basis.repr_self, Finsupp.single_eq_same] at hsub
  exact one_ne_zero hsub

/-- Every automorphism `g ∈ Aut_{[,]}(L)` in type (II) scales `c` by a unique unit `γ : Fˣ`. -/
lemma typeII_aut_scale_typeIIElement (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    (g : LeibnizEquiv F L L) :
    ∃! γ : Fˣ, g (typeIIElement h hII) = (γ : F) • typeIIElement h hII := by
  have hc_mem : typeIIElement h hII ∈ rightCenter F L := by
    rw [← LeftLeibnizSubalgebra.mem_toSubmodule, rightCenter_eq_span_typeIIElement h hII]
    exact Submodule.subset_span rfl
  have hgc_mem : g (typeIIElement h hII) ∈ rightCenter F L := by
    rw [← aut_map_rightCenter g]
    exact ⟨typeIIElement h hII, hc_mem, rfl⟩
  rw [← LeftLeibnizSubalgebra.mem_toSubmodule, rightCenter_eq_span_typeIIElement h hII,
    Submodule.mem_span_singleton] at hgc_mem
  obtain ⟨r, hr⟩ := hgc_mem
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr
    exact typeIIElement_ne_zero h hII (g.injective (hr.symm.trans (map_zero g).symm))
  refine ⟨Units.mk0 r hr0, hr.symm, ?_⟩
  rintro γ hγ
  ext
  have hsmul : ((γ : F) - r) • typeIIElement h hII = 0 := by
    rw [sub_smul, ← hγ, hr, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right (typeIIElement_ne_zero h hII))

/-- **Lemma 4.1** (`main.tex:536-538`): The centralizer `C = D ∩ Aut_{[,]}(L)` of `F c` in
`Aut_{[,]}(L)` is a normal subgroup of `Aut_{[,]}(L)`. -/
theorem typeIICentralizerAut_normal (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    (typeIICentralizerAut h hII).Normal where
  conj_mem f hf g := by
    obtain ⟨γ, hγ, _⟩ := typeII_aut_scale_typeIIElement h hII g
    have hginv : g.symm (typeIIElement h hII) = ((γ : F)⁻¹) • typeIIElement h hII := by
      apply g.injective
      change g (g.symm (typeIIElement h hII)) = g (((γ : F)⁻¹) • typeIIElement h hII)
      rw [g.apply_symm_apply, map_smul, hγ, smul_smul, inv_mul_cancel₀ γ.ne_zero,
        one_smul]
    change g (f (g.symm (typeIIElement h hII))) = typeIIElement h hII
    rw [hginv, map_smul, hf, map_smul, hγ, smul_smul, inv_mul_cancel₀ γ.ne_zero, one_smul]

/-- The group homomorphism `Aut_{[,]}(L) →* Fˣ` recording the scalar action of `g` on the
one-dimensional right center `ζʳ(L) = F c` in type (II). -/
noncomputable def typeIIRightCenterCoeffHom (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    LeibnizEquiv F L L →* Fˣ where
  toFun g := (typeII_aut_scale_typeIIElement h hII g).choose
  map_one' := by
    refine ((typeII_aut_scale_typeIIElement h hII 1).choose_spec.2 1 ?_).symm
    simp
  map_mul' g₁ g₂ := by
    have h1 := (typeII_aut_scale_typeIIElement h hII g₁).choose_spec.1
    have h2 := (typeII_aut_scale_typeIIElement h hII g₂).choose_spec.1
    refine ((typeII_aut_scale_typeIIElement h hII (g₁ * g₂)).choose_spec.2
      ((typeII_aut_scale_typeIIElement h hII g₁).choose *
        (typeII_aut_scale_typeIIElement h hII g₂).choose) ?_).symm
    calc (g₁ * g₂) (typeIIElement h hII)
        = g₁ (g₂ (typeIIElement h hII)) := rfl
      _ = g₁ (((typeII_aut_scale_typeIIElement h hII g₂).choose : F) • typeIIElement h hII) :=
          congrArg g₁ h2
      _ = ((typeII_aut_scale_typeIIElement h hII g₂).choose : F) • g₁ (typeIIElement h hII) :=
          map_smul g₁ _ _
      _ = ((typeII_aut_scale_typeIIElement h hII g₂).choose : F) •
            (((typeII_aut_scale_typeIIElement h hII g₁).choose : F) • typeIIElement h hII) :=
          congrArg (((typeII_aut_scale_typeIIElement h hII g₂).choose : F) • ·) h1
      _ = (((typeII_aut_scale_typeIIElement h hII g₁).choose *
            (typeII_aut_scale_typeIIElement h hII g₂).choose : Fˣ) : F) • typeIIElement h hII := by
          rw [smul_smul, Units.val_mul, mul_comm]

theorem typeIICentralizerAut_eq_ker (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    typeIICentralizerAut h hII = (typeIIRightCenterCoeffHom h hII).ker := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    change g (typeIIElement h hII) = typeIIElement h hII at hg
    exact ((typeII_aut_scale_typeIIElement h hII g).choose_spec.2 1
      (by simpa using hg)).symm
  · intro hker
    have h1 := (typeII_aut_scale_typeIIElement h hII g).choose_spec.1
    dsimp [typeIIRightCenterCoeffHom] at hker
    rw [hker, Units.val_one, one_smul] at h1
    exact h1

/-- Linear equivalence `[L, L] × F ≃ₗ[F] L` sending `(a, γ) ↦ a + γ • c` in type (II). -/
noncomputable def typeIIDecompEquiv (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    (derivedIdeal F L × F) ≃ₗ[F] L :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ (p.1 : L) + p.2 • typeIIElement h hII
      map_add' := fun p q ↦ by
        change ((p.1 + q.1 : derivedIdeal F L) : L) + (p.2 + q.2) • typeIIElement h hII =
          ((p.1 : L) + p.2 • typeIIElement h hII) + ((q.1 : L) + q.2 • typeIIElement h hII)
        rw [Submodule.coe_add, add_smul]
        abel
      map_smul' := fun r p ↦ by
        change ((r • p.1 : derivedIdeal F L) : L) + (r * p.2) • typeIIElement h hII =
          r • ((p.1 : L) + p.2 • typeIIElement h hII)
        rw [Submodule.coe_smul_of_tower, smul_add, smul_smul] }
    ⟨fun p q hpq ↦ by
      obtain ⟨u, _, hu⟩ := existsUnique_derivedIdeal_add_smul_typeIIElement h hII
        ((p.1 : L) + p.2 • typeIIElement h hII)
      exact (hu p rfl).trans (hu q hpq.symm).symm,
     fun x ↦ by
      obtain ⟨p, hp, _⟩ := existsUnique_derivedIdeal_add_smul_typeIIElement h hII x
      exact ⟨p, hp⟩⟩

@[simp]
lemma typeIIDecompEquiv_apply (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    (p : derivedIdeal F L × F) :
    typeIIDecompEquiv h hII p = (p.1 : L) + p.2 • typeIIElement h hII :=
  show typeIIDecompEquiv h hII p = (p.1 : L) + p.2 • typeIIElement h hII from
    LinearEquiv.ofBijective_apply _ _

lemma typeIIDecompEquiv_symm_typeIIElement (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    (typeIIDecompEquiv h hII).symm (typeIIElement h hII) = (0, 1) := by
  apply (typeIIDecompEquiv h hII).injective
  rw [(typeIIDecompEquiv h hII).apply_symm_apply]
  simp

lemma typeIIDecompEquiv_symm_derived (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    (a : derivedIdeal F L) :
    (typeIIDecompEquiv h hII).symm (a : L) = (a, 0) := by
  apply (typeIIDecompEquiv h hII).injective
  rw [(typeIIDecompEquiv h hII).apply_symm_apply]
  simp

lemma typeII_bracket_decomp (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) (x y : L) :
    ⁅x, y⁆ = ((typeIIDecompEquiv h hII).symm x).2 •
      (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)
        ((typeIIDecompEquiv h hII).symm y).1 : L) := by
  have hx : x = (((typeIIDecompEquiv h hII).symm x).1 : L) +
      ((typeIIDecompEquiv h hII).symm x).2 • typeIIElement h hII := by
    simpa only [typeIIDecompEquiv_apply] using ((typeIIDecompEquiv h hII).apply_symm_apply x).symm
  have hy : y = (((typeIIDecompEquiv h hII).symm y).1 : L) +
      ((typeIIDecompEquiv h hII).symm y).2 • typeIIElement h hII := by
    simpa only [typeIIDecompEquiv_apply] using ((typeIIDecompEquiv h hII).apply_symm_apply y).symm
  have hc_rc : ∀ z : L, ⁅z, typeIIElement h hII⁆ = 0 := by
    intro z
    have hmem : typeIIElement h hII ∈ rightCenter F L := by
      rw [← LeftLeibnizSubalgebra.mem_toSubmodule, rightCenter_eq_span_typeIIElement h hII]
      exact Submodule.subset_span rfl
    exact (mem_rightCenter_iff.mp hmem) z
  conv_lhs => rw [hx, hy]
  rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add,
    h.derivedIdeal_lie_eq_zero ((typeIIDecompEquiv h hII).symm x).1.2
      (((typeIIDecompEquiv h hII).symm y).1 : L),
    LeftLeibnizAlgebra.lie_smul, hc_rc, smul_zero, add_zero, zero_add,
    LeftLeibnizAlgebra.lie_smul, hc_rc, smul_zero, add_zero,
    LeftLeibnizAlgebra.smul_lie]
  rfl

/-- Lift an `F`-linear endomorphism `ψ` of `[L, L]` commuting with `l_c` to an element of `D`
(`h^↑` in Lemma 4.2). -/
noncomputable def typeIILiftEnd (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    (ψ : Module.End F (derivedIdeal F L))
    (hcomm : ∀ a : derivedIdeal F L,
      ψ (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) a) =
        abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) (ψ a)) :
    typeIICentralizerEnd h hII :=
  ⟨{ toLinearMap := (typeIIDecompEquiv h hII).toLinearMap.comp
      ((ψ.prodMap LinearMap.id).comp (typeIIDecompEquiv h hII).symm.toLinearMap)
     map_lie' := fun {x y} ↦ by
       set e := typeIIDecompEquiv h hII
       have hval : ∀ z : L,
           (e.toLinearMap.comp ((ψ.prodMap LinearMap.id).comp e.symm.toLinearMap)) z =
             (ψ (e.symm z).1 : L) + (e.symm z).2 • typeIIElement h hII := by
         intro z
         simp [e]
       dsimp only [LinearMap.toFun_eq_coe]
       rw [hval ⁅x, y⁆, hval x, hval y, typeII_bracket_decomp h hII x y,
         typeII_bracket_decomp h hII
           ((ψ (e.symm x).1 : L) + (e.symm x).2 • typeIIElement h hII)
           ((ψ (e.symm y).1 : L) + (e.symm y).2 • typeIIElement h hII)]
       have h1 : e.symm (((e.symm x).2 •
           (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) (e.symm y).1 : L))) =
           ((e.symm x).2 • abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)
             (e.symm y).1, 0) := by
         rw [← Submodule.coe_smul_of_tower]
         exact typeIIDecompEquiv_symm_derived h hII _
       have h2 : e.symm ((ψ (e.symm x).1 : L) + (e.symm x).2 • typeIIElement h hII) =
           (ψ (e.symm x).1, (e.symm x).2) := by
         apply e.injective
         rw [e.apply_symm_apply]
         simp [e]
       have h3 : e.symm ((ψ (e.symm y).1 : L) + (e.symm y).2 • typeIIElement h hII) =
           (ψ (e.symm y).1, (e.symm y).2) := by
         apply e.injective
         rw [e.apply_symm_apply]
         simp [e]
       rw [h1, h2, h3, map_smul, hcomm, Submodule.coe_smul_of_tower, zero_smul, add_zero] },
   by
     change ((typeIIDecompEquiv h hII).toLinearMap.comp
       ((ψ.prodMap LinearMap.id).comp (typeIIDecompEquiv h hII).symm.toLinearMap))
       (typeIIElement h hII) = typeIIElement h hII
     dsimp [LinearMap.comp_apply, LinearEquiv.coe_coe]
     rw [typeIIDecompEquiv_symm_typeIIElement h hII]
     simp⟩

lemma typeIILiftEnd_apply_derived (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    (ψ : Module.End F (derivedIdeal F L))
    (hcomm : ∀ a : derivedIdeal F L,
      ψ (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) a) =
        abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) (ψ a))
    (a : derivedIdeal F L) :
    (typeIILiftEnd h hII ψ hcomm).1 (a : L) = (ψ a : L) := by
  dsimp only [typeIILiftEnd]
  change (typeIIDecompEquiv h hII) ((ψ.prodMap LinearMap.id)
    ((typeIIDecompEquiv h hII).symm (a : L))) = (ψ a : L)
  rw [typeIIDecompEquiv_symm_derived h hII a]
  simp

lemma typeIILiftEnd_one (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    typeIILiftEnd h hII 1 (fun _ ↦ rfl) = 1 := by
  ext x
  dsimp only [typeIILiftEnd]
  change (typeIIDecompEquiv h hII) (((1 : Module.End F (derivedIdeal F L)).prodMap LinearMap.id)
    ((typeIIDecompEquiv h hII).symm x)) = x
  simp

lemma typeIILiftEnd_mul (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    (ψ₁ ψ₂ : Module.End F (derivedIdeal F L))
    (hc₁ : ∀ a, ψ₁ (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) a) =
      abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) (ψ₁ a))
    (hc₂ : ∀ a, ψ₂ (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) a) =
      abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII) (ψ₂ a)) :
    typeIILiftEnd h hII (ψ₁ * ψ₂) (fun a ↦ by
      simp only [mul_apply_eq_comp, hc₂, hc₁]) =
      typeIILiftEnd h hII ψ₁ hc₁ * typeIILiftEnd h hII ψ₂ hc₂ := by
  ext x
  dsimp only [typeIILiftEnd]
  change (typeIIDecompEquiv h hII) (((ψ₁ * ψ₂).prodMap LinearMap.id)
    ((typeIIDecompEquiv h hII).symm x)) =
    (typeIIDecompEquiv h hII) ((ψ₁.prodMap LinearMap.id) ((typeIIDecompEquiv h hII).symm
      ((typeIIDecompEquiv h hII) ((ψ₂.prodMap LinearMap.id)
        ((typeIIDecompEquiv h hII).symm x)))))
  rw [(typeIIDecompEquiv h hII).symm_apply_apply]
  rfl

/-- Iterated action `(l_c ^ k)(b 1) = b (k + 1)` for `k ≤ n - 2` in type (II). -/
lemma typeII_lc_pow_basis1 (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    (k : ℕ) (hk : k + 1 < n) :
    (((abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)) ^ k)
      ⟨b ⟨1, hII.1⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ : L) =
      b ⟨k + 1, hk⟩ := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ⁅typeIIElement h hII,
      (((abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)) ^ m)
        ⟨b ⟨1, hII.1⟩, _⟩ : L)⁆ = b ⟨m + 2, hk⟩
    rw [typeIIElement_lie_of_mem_derivedIdeal h hII (Submodule.coe_mem _), ih (by omega)]
    exact h.step (m + 1) (by omega)

/-- `(l_c ^ (n - 1))(b 1) = ∑_{k=0}^{n-2} α_{k+2} • (l_c ^ k)(b 1)`, so `a(l_c)(b 1) = 0`
(Lemma 4.2). -/
lemma typeII_lc_pow_last (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    (((abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)) ^ (n - 1))
      ⟨b ⟨1, hII.1⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ : L) =
      ∑ k : Fin (n - 1), α ⟨k.1 + 1, by omega⟩ •
        (((abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)) ^ (k : ℕ))
          ⟨b ⟨1, hII.1⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ : L) := by
  have hn2 : 2 ≤ n := hII.1
  have hsub : n - 1 = (n - 2) + 1 := by omega
  conv_lhs => rw [hsub, pow_succ', mul_apply_eq_comp]
  change ⁅typeIIElement h hII,
    (((abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)) ^ (n - 2))
      ⟨b ⟨1, hII.1⟩, _⟩ : L)⁆ = _
  have hn1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
    Fin.ext (by dsimp; omega)
  rw [typeIIElement_lie_of_mem_derivedIdeal h hII (Submodule.coe_mem _),
    typeII_lc_pow_basis1 h hII (n - 2) (by omega), hn1, h.last]
  have hsplit : (∑ j : Fin n, α j • b j) =
      α ⟨0, h.hn⟩ • b ⟨0, h.hn⟩ +
        ∑ k : Fin (n - 1), α ⟨k.1 + 1, by omega⟩ • b ⟨k.1 + 1, by omega⟩ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.hn
    exact Fin.sum_univ_succ (f := fun j : Fin (m + 1) ↦ α j • b j)
  rw [hsplit, h.hα0, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [typeII_lc_pow_basis1 h hII k.1 (by omega)]

lemma typeII_aeval_poly_eq_zero (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    Polynomial.aeval (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII))
      (typeIIPoly F hII.1 α)
      ⟨b ⟨1, hII.1⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ = 0 := by
  ext
  dsimp [typeIIPoly]
  rw [map_sub, map_sum, map_pow, Polynomial.aeval_X, LinearMap.sub_apply, LinearMap.sum_apply,
    Submodule.coe_sub, Submodule.coe_sum, sub_eq_zero]
  have hterm : ∀ k : Fin (n - 1),
      ((Polynomial.aeval (abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII))
        (Polynomial.C (α ⟨k.1 + 1, by omega⟩) * Polynomial.X ^ (k : ℕ)))
        ⟨b ⟨1, hII.1⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ : L) =
        α ⟨k.1 + 1, by omega⟩ •
          (((abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)) ^ (k : ℕ))
            ⟨b ⟨1, hII.1⟩,
              IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ : L) := by
    intro k
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Submodule.coe_smul_of_tower]
  simp_rw [hterm]
  exact (typeII_lc_pow_last h hII).symm

lemma typeII_derivedIdeal_linMap_ext (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h)
    (f₁ f₂ : Module.End F (derivedIdeal F L))
    (hbasis : ∀ k : Fin (n - 1),
      f₁ ⟨b ⟨k.1 + 1, by omega⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ =
      f₂ ⟨b ⟨k.1 + 1, by omega⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩) :
    f₁ = f₂ := by
  refine LinearMap.ext fun a ↦ ?_
  have ha_decomp : a = ∑ k : Fin (n - 1),
      b.repr (a : L) ⟨k.1 + 1, by omega⟩ •
        (⟨b ⟨k.1 + 1, by omega⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ :
          derivedIdeal F L) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have h0 : b.repr (a : L) ⟨0, h.hn⟩ = 0 :=
      (IsCyclicLeibnizBasis.mem_derivedIdeal_iff h).mp a.2
    have hsum : (a : L) = ∑ j : Fin n, b.repr (a : L) j • b j := (b.sum_repr (a : L)).symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.hn
    rw [Fin.sum_univ_succ, show (0 : Fin (m + 1)) = ⟨0, h.hn⟩ from rfl, h0, zero_smul,
      zero_add] at hsum
    exact hsum
  conv_lhs => rw [ha_decomp, map_sum]
  conv_rhs => rw [ha_decomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, hbasis k]

/-- **Lemma 4.2** (`main.tex:555-557`): The centralizer `D` of `F c` in `End_{[,]}(L)` is isomorphic
as a multiplicative monoid to the quotient ring `F[X] ⧸ (a(X))`. -/
noncomputable def lemma_3_2 (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    typeIICentralizerEnd h hII ≃* typeIIQuotRing F hII.1 α := by
  let lc := abelianIdealLeftMul (derivedIdeal F L) (typeIIElement h hII)
  let b1 : derivedIdeal F L :=
    ⟨b ⟨1, hII.1⟩, IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩
  have haeval_comm : ∀ (p : Polynomial F) (a : derivedIdeal F L),
      Polynomial.aeval lc p (lc a) = lc (Polynomial.aeval lc p a) := by
    intro p a
    induction p using Polynomial.induction_on' generalizing a with
    | add p₁ p₂ ih₁ ih₂ =>
      simp [map_add, ih₁, ih₂]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self, map_smul]
      congr 1
      induction k generalizing a with
      | zero => rfl
      | succ k ih => exact ih (lc a)
  let θ : Polynomial F →* typeIICentralizerEnd h hII :=
    { toFun := fun p ↦ typeIILiftEnd h hII (Polynomial.aeval lc p) (haeval_comm p)
      map_one' := by
        convert typeIILiftEnd_one h hII
        exact map_one (Polynomial.aeval lc)
      map_mul' := fun p q ↦ by
        convert typeIILiftEnd_mul h hII (Polynomial.aeval lc p) (Polynomial.aeval lc q)
          (haeval_comm p) (haeval_comm q)
        exact map_mul (Polynomial.aeval lc) p q }
  let I : Ideal (Polynomial F) := Ideal.span {typeIIPoly F hII.1 α}
  have hker_iff : ∀ p q : Polynomial F,
      θ p = θ q ↔ Ideal.Quotient.mk I p = Ideal.Quotient.mk I q := by
    intro p q
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    constructor
    · intro hpq
      have hdiff0 : Polynomial.aeval lc (p - q) b1 = 0 := by
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        apply Subtype.ext
        have h1 := congrArg (fun f : typeIICentralizerEnd h hII ↦ f.1 (b1 : L)) hpq
        dsimp [θ] at h1
        rw [typeIILiftEnd_apply_derived, typeIILiftEnd_apply_derived] at h1
        exact h1
      let aMonic := -typeIIPoly F hII.1 α
      have hmon : aMonic.Monic := typeIIPoly_neg_monic F hII.1 α
      let rem := (p - q) %ₘ aMonic
      have hdiv_eq : p - q = rem + aMonic * ((p - q) /ₘ aMonic) :=
        (Polynomial.modByMonic_add_div (p - q) aMonic).symm
      have hrem0 : Polynomial.aeval lc rem b1 = 0 := by
        have hmul0 : Polynomial.aeval lc (aMonic * ((p - q) /ₘ aMonic)) b1 = 0 := by
          rw [mul_comm aMonic _, map_mul, mul_apply_eq_comp, map_neg, LinearMap.neg_apply,
            typeII_aeval_poly_eq_zero h hII, neg_zero, map_zero]
        have hsum0 := congrArg (Polynomial.aeval lc · b1) hdiv_eq
        rw [hdiff0, map_add, LinearMap.add_apply, hmul0, add_zero] at hsum0
        exact hsum0.symm
      have hrem_zero : rem = 0 := by
        by_contra hne
        have hdeg : rem.natDegree < n - 1 := by
          rw [← typeIIPoly_natDegree F hII.1 α]
          refine Polynomial.natDegree_modByMonic_lt (p - q) hmon ?_
          intro h1
          have hd := congrArg Polynomial.natDegree h1
          rw [typeIIPoly_natDegree F hII.1 α, Polynomial.natDegree_one] at hd
          have := hII.1
          omega
        have hrem_expand : Polynomial.aeval lc rem b1 =
            ∑ k : Fin (n - 1), rem.coeff (k : ℕ) • ((lc ^ (k : ℕ)) b1) := by
          rw [Polynomial.aeval_def,
            Polynomial.eval₂_eq_sum_range' (algebraMap F (Module.End F (derivedIdeal F L))) hdeg,
            LinearMap.sum_apply, Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp [hk, Algebra.algebraMap_eq_smul_one]
        have hcomb : (∑ k : Fin (n - 1), rem.coeff (k : ℕ) • b ⟨k.1 + 1, by omega⟩) = 0 := by
          have hv := congrArg Subtype.val hrem0
          rw [hrem_expand, Submodule.coe_sum, Submodule.coe_zero] at hv
          refine Eq.trans ?_ hv
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Submodule.coe_smul_of_tower, typeII_lc_pow_basis1 h hII k.1 (by omega)]
        have hcoeff0 : ∀ k : Fin (n - 1), rem.coeff (k : ℕ) = 0 := by
          intro k
          have hk := congrArg
            (fun v : L ↦ (Finsupp.applyAddHom ⟨k.1 + 1, by omega⟩) (b.repr v)) hcomb
          rw [map_zero, map_sum, map_sum, Finset.sum_eq_single k] at hk
          · change (b.repr (rem.coeff (k : ℕ) • b ⟨k.1 + 1, by omega⟩))
              ⟨k.1 + 1, by omega⟩ = 0 at hk
            rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
              Finsupp.single_eq_same, smul_eq_mul, mul_one] at hk
            exact hk
          · intro j _ hj
            change (b.repr (rem.coeff (j : ℕ) • b ⟨j.1 + 1, by omega⟩))
              ⟨k.1 + 1, by omega⟩ = 0
            rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by
                intro heq; exact hj (Fin.ext (Nat.succ.inj heq.symm)))), smul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        apply hne
        ext d
        rw [Polynomial.coeff_zero]
        by_cases hd : d < n - 1
        · exact hcoeff0 ⟨d, hd⟩
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hdvd_neg : aMonic ∣ p - q := by
        refine ⟨(p - q) /ₘ aMonic, ?_⟩
        conv_lhs => rw [hdiv_eq, hrem_zero, zero_add]
      exact neg_dvd.mp hdvd_neg
    · rintro ⟨r, hr⟩
      have haeval_comm_pow : ∀ (p₀ : Polynomial F) (m : ℕ) (x : derivedIdeal F L),
          Polynomial.aeval lc p₀ ((lc ^ m) x) = (lc ^ m) (Polynomial.aeval lc p₀ x) := by
        intro p₀ m x
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, haeval_comm, ih, ← mul_apply_eq_comp, ← pow_succ']
      have ha0 : Polynomial.aeval lc (p - q) = 0 := by
        refine typeII_derivedIdeal_linMap_ext h hII _ _ fun k ↦ ?_
        have ha_eq : (⟨b ⟨k.1 + 1, by omega⟩,
            IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ : derivedIdeal F L) =
            (lc ^ (k : ℕ)) b1 := by
          ext
          exact (typeII_lc_pow_basis1 h hII k.1 (by omega)).symm
        rw [ha_eq, haeval_comm_pow, hr, mul_comm (typeIIPoly _ _ _) r, map_mul,
          mul_apply_eq_comp, typeII_aeval_poly_eq_zero h hII, map_zero, map_zero,
          LinearMap.zero_apply]
      have ha_eq_pq : Polynomial.aeval lc p = Polynomial.aeval lc q :=
        sub_eq_zero.mp ((map_sub (Polynomial.aeval lc) p q).symm.trans ha0)
      ext x
      dsimp only [θ, typeIILiftEnd]
      change (typeIIDecompEquiv h hII) (((Polynomial.aeval lc p).prodMap LinearMap.id)
        ((typeIIDecompEquiv h hII).symm x)) =
        (typeIIDecompEquiv h hII) (((Polynomial.aeval lc q).prodMap LinearMap.id)
          ((typeIIDecompEquiv h hII).symm x))
      rw [ha_eq_pq]
  have hθ_surj : Function.Surjective θ := by
    intro f
    let fA : Module.End F (derivedIdeal F L) :=
      { toFun := fun a ↦ ⟨f.1 (a : L), end_mem_derivedIdeal f.1 a.2⟩
        map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add f.1 (a₁ : L) (a₂ : L))
        map_smul' := fun r a ↦ Subtype.ext (map_smul f.1 r (a : L)) }
    have hfA_comm : ∀ a : derivedIdeal F L, fA (lc a) = lc (fA a) := by
      intro a
      apply Subtype.ext
      change f.1 ⁅typeIIElement h hII, (a : L)⁆ = ⁅typeIIElement h hII, f.1 (a : L)⁆
      rw [f.1.map_lie, f.2]
    have hfA_comm_pow : ∀ (m : ℕ) (a : derivedIdeal F L),
        fA ((lc ^ m) a) = (lc ^ m) (fA a) := by
      intro m a
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, hfA_comm, ih, ← mul_apply_eq_comp, ← pow_succ']
    have haeval_comm_pow : ∀ (p₀ : Polynomial F) (m : ℕ) (x : derivedIdeal F L),
        Polynomial.aeval lc p₀ ((lc ^ m) x) = (lc ^ m) (Polynomial.aeval lc p₀ x) := by
      intro p₀ m x
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, haeval_comm, ih, ← mul_apply_eq_comp, ← pow_succ']
    let df : Polynomial F :=
      ∑ k : Fin (n - 1),
        Polynomial.C (b.repr (f.1 (b ⟨1, hII.1⟩)) ⟨k.1 + 1, by omega⟩) *
          Polynomial.X ^ (k : ℕ)
    have hdf_b1 : Polynomial.aeval lc df b1 = fA b1 := by
      apply Subtype.ext
      dsimp [df]
      rw [map_sum, LinearMap.sum_apply, Submodule.coe_sum]
      have hterm : ∀ k : Fin (n - 1),
          ((Polynomial.aeval lc (Polynomial.C (b.repr (f.1 (b ⟨1, hII.1⟩)) ⟨k.1 + 1, by omega⟩) *
            Polynomial.X ^ (k : ℕ))) b1 : L) =
            b.repr (f.1 (b ⟨1, hII.1⟩)) ⟨k.1 + 1, by omega⟩ • b ⟨k.1 + 1, by omega⟩ := by
        intro k
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, mul_apply_eq_comp,
          Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
          Submodule.coe_smul_of_tower, typeII_lc_pow_basis1 h hII k.1 (by omega)]
      simp_rw [hterm]
      change _ = f.1 (b ⟨1, hII.1⟩)
      conv_rhs => rw [← b.sum_repr (f.1 (b ⟨1, hII.1⟩))]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.hn
      rw [Fin.sum_univ_succ]
      have h0 : b.repr (f.1 (b ⟨1, hII.1⟩)) ⟨0, h.hn⟩ = 0 :=
        (IsCyclicLeibnizBasis.mem_derivedIdeal_iff h).mp
          (end_mem_derivedIdeal f.1
            (IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; have := hII.1; omega)))
      rw [show (0 : Fin (m + 1)) = ⟨0, h.hn⟩ from rfl, h0, zero_smul, zero_add]
      rfl
    have hdf_eq : Polynomial.aeval lc df = fA := by
      refine typeII_derivedIdeal_linMap_ext h hII _ _ fun k ↦ ?_
      have ha_eq : (⟨b ⟨k.1 + 1, by omega⟩,
          IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)⟩ : derivedIdeal F L) =
          (lc ^ (k : ℕ)) b1 := by
        ext
        exact (typeII_lc_pow_basis1 h hII k.1 (by omega)).symm
      rw [ha_eq, haeval_comm_pow, hdf_b1, hfA_comm_pow]
    refine ⟨df, ?_⟩
    ext x
    have hx : x = (((typeIIDecompEquiv h hII).symm x).1 : L) +
        ((typeIIDecompEquiv h hII).symm x).2 • typeIIElement h hII := by
      simpa only [typeIIDecompEquiv_apply] using ((typeIIDecompEquiv h hII).apply_symm_apply x).symm
    conv_rhs => rw [hx]
    rw [map_add, map_smul, f.2]
    dsimp only [θ, typeIILiftEnd]
    change (typeIIDecompEquiv h hII) (((Polynomial.aeval lc df).prodMap LinearMap.id)
      ((typeIIDecompEquiv h hII).symm x)) =
      (fA ((typeIIDecompEquiv h hII).symm x).1 : L) +
        ((typeIIDecompEquiv h hII).symm x).2 • typeIIElement h hII
    rw [hdf_eq]
    rfl
  let φ : typeIIQuotRing F hII.1 α →* typeIICentralizerEnd h hII :=
    { toFun := Quotient.lift θ fun p q hpq ↦ (hker_iff p q).mpr (Quotient.sound hpq)
      map_one' := map_one θ
      map_mul' := Quotient.ind₂' fun p q ↦ map_mul θ p q }
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (hker_iff p q).mp hxy
    · intro f
      obtain ⟨p, rfl⟩ := hθ_surj f
      exact ⟨Ideal.Quotient.mk I p, rfl⟩
  exact (MulEquiv.ofBijective φ hbij).symm

/-- Canonical identification `C ≃* Dˣ` between automorphisms centralizing `c` and units of the
endomorphism centralizer `D` in type (II). -/
def typeIICentralizerAutUnitsEquiv (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    typeIICentralizerAut h hII ≃* (typeIICentralizerEnd h hII)ˣ where
  toFun f :=
    { val := ⟨f.1.toLeibnizHom, f.2⟩
      inv := ⟨f.1.symm.toLeibnizHom, (typeIICentralizerAut h hII).inv_mem f.2⟩
      val_inv := Subtype.ext (LeibnizHom.ext fun x ↦ f.1.apply_symm_apply x)
      inv_val := Subtype.ext (LeibnizHom.ext fun x ↦ f.1.symm_apply_apply x) }
  invFun u :=
    ⟨{ toFun := u.1.1
       invFun := u.inv.1
       left_inv := fun x ↦ DFunLike.congr_fun (congrArg Subtype.val u.inv_val) x
       right_inv := fun x ↦ DFunLike.congr_fun (congrArg Subtype.val u.val_inv) x
       map_add' := u.1.1.map_add'
       map_smul' := u.1.1.map_smul'
       map_lie' := u.1.1.map_lie' }, u.1.2⟩
  left_inv f := by ext x; rfl
  right_inv u := by ext x; rfl
  map_mul' f g := by ext x; rfl

/-- **Theorem B (Part 1)** (Theorem 4.3, `main.tex:687-691`): The normal subgroup
`C = D ∩ Aut_{[,]}(L)` of `Aut_{[,]}(L)` in type (II) is isomorphic to the unit group
`(F[X] ⧸ (a(X)))ˣ`. -/
theorem theorem_B_normal_subgroup (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    Nonempty (typeIICentralizerAut h hII ≃* (typeIIQuotRing F hII.1 α)ˣ) :=
  ⟨(typeIICentralizerAutUnitsEquiv h hII).trans (Units.mapEquiv (lemma_3_2 h hII))⟩

/-- **Theorem B (Part 2)** (Theorem 4.3, `main.tex:687-691`): The quotient `Aut_{[,]}(L) ⧸ C` in
type (II) is isomorphic to a subgroup of the multiplicative group `Fˣ`. -/
theorem theorem_B_quotient (h : IsCyclicLeibnizBasis b α) (hII : IsTypeII h) :
    have := typeIICentralizerAut_normal h hII
    Nonempty (LeibnizEquiv F L L ⧸ typeIICentralizerAut h hII ≃*
      (typeIIRightCenterCoeffHom h hII).range) := by
  have := typeIICentralizerAut_normal h hII
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (typeIICentralizerAut_eq_ker h hII)).trans
    (QuotientGroup.quotientKerEquivRange (typeIIRightCenterCoeffHom h hII))⟩

end TypeTwo

end Papers.arxiv_2108_06794

end
