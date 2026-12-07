module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Muranov, "Proof of Cayley-Hamilton
   theorem using polynomials over the algebra of module endomorphisms", arXiv:2105.09285 (v2),
   https://arxiv.org/abs/2105.09285, DOI: https://doi.org/10.1016/j.laa.2022.03.012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior-power determinant and coordinate-free adjugate endomorphism

This module formalizes Section 2 of Alexey Muranov, *Proof of Cayley-Hamilton theorem using
polynomials over the algebra of module endomorphisms* (`arXiv:2105.09285v2`):

* the exterior-power characterization of the determinant of an endomorphism `a` of a finite-rank
  free `R`-module `M`:
  `a x₁ ∧ ⋯ ∧ a xₙ = (det a) • (x₁ ∧ ⋯ ∧ xₙ)`;
* the canonical right-wedge pairing `wedgeRight` and its isomorphism
  `M ≃ₗ[R] (⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M)` when `Module.finrank R M = m + 1`;
* the coordinate-free adjugate endomorphism `adjugate a : Module.End R M`, uniquely characterized
  in positive rank by `a x₁ ∧ ⋯ ∧ a xₘ ∧ y = x₁ ∧ ⋯ ∧ xₘ ∧ (adjugate a) y`;
* Muranov's direct exterior-power deduction of `(adjugate a) * a = (det a) • id` without passing
  through `a * (adjugate a) = (adjugate a) * a` or matrix adjugates;
* compatibility with `Matrix.adjugate` in any finite basis of `M`.

## Main declarations

* `Papers.arxiv_2105_09285.exteriorPower_map_top`
* `Papers.arxiv_2105_09285.exteriorPower_det`
* `Papers.arxiv_2105_09285.exteriorAlgebra_det`
* `Papers.arxiv_2105_09285.eq_det_of_exteriorPower`
* `Papers.arxiv_2105_09285.eq_det_of_exteriorAlgebra`
* `Papers.arxiv_2105_09285.wedgeRight`
* `Papers.arxiv_2105_09285.wedgeRightEquiv`
* `Papers.arxiv_2105_09285.adjugate`
* `Papers.arxiv_2105_09285.exteriorPower_adjugate`
* `Papers.arxiv_2105_09285.exteriorAlgebra_adjugate`
* `Papers.arxiv_2105_09285.eq_adjugate_of_exteriorAlgebra`
* `Papers.arxiv_2105_09285.adjugate_mul_self`
* `Papers.arxiv_2105_09285.toMatrix_adjugate`

## Source correspondence

Corresponds to Section 2 (`paper_2021-poCHtupotaome.tex`, lines 146–165) of `arXiv:2105.09285v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_09285

open Module
open scoped Matrix

universe u v

section TopExteriorDet

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private def topSet (n : ℕ) : Set.powersetCard (Fin n) n :=
  ⟨Finset.univ, by simp⟩

private lemma powersetCard_univ_unique {n : ℕ} (s : Set.powersetCard (Fin n) n) :
    s = topSet n := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card s.1 (by simp)

private lemma ofFinEmbEquiv_symm_topSet_apply (n : ℕ) (i : Fin n) :
    Set.powersetCard.ofFinEmbEquiv.symm (topSet n) i = i := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have h := Finset.orderEmbOfFin_unique (s := (topSet n).1) (h := (topSet n).2)
    (f := id) (fun _ ↦ Finset.mem_univ _) strictMono_id
  exact congrArg (fun f : Fin n → Fin n ↦ f i) h.symm

/-- On the top exterior power `⋀[R]^(finrank R M) M` of a finite-rank free `R`-module `M`, the
induced map of an endomorphism `a` is scalar multiplication by `LinearMap.det a`. -/
theorem exteriorPower_map_top [Module.Free R M] [Module.Finite R M] (a : Module.End R M) :
    exteriorPower.map (Module.finrank R M) a =
      LinearMap.det a • (LinearMap.id : Module.End R (⋀[R]^(Module.finrank R M) M)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (⋀[R]^(Module.finrank R M) M) := Module.subsingleton R _
    exact Subsingleton.elim _ _
  · set n := Module.finrank R M
    let b : Basis (Fin n) R M := Module.finBasis R M
    let B := b.exteriorPower n
    refine B.ext fun s ↦ ?_
    have hs : s = topSet n := powersetCard_univ_unique s
    subst hs
    have htop_eq : B (topSet n) = exteriorPower.ιMulti R n b := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      have hfn : b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (topSet n) : Fin n → Fin n) = b := by
        ext i
        exact congrArg b (ofFinEmbEquiv_symm_topSet_apply n i)
      rw [hfn]
    refine B.repr.injective ?_
    ext t
    have ht : t = topSet n := powersetCard_univ_unique t
    subst ht
    rw [htop_eq, exteriorPower.map_apply_ιMulti, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, Finsupp.smul_apply, exteriorPower.basis_repr_apply,
      exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti, smul_eq_mul]
    have hmat_id :
        (Matrix.of fun i j : Fin n ↦
          b.coord (Set.powersetCard.ofFinEmbEquiv.symm (topSet n) j) (b i)) = 1 := by
      ext i j
      simp [ofFinEmbEquiv_symm_topSet_apply, Matrix.one_apply, Finsupp.single_apply]
    have hmat_a :
        (Matrix.of fun i j : Fin n ↦
          b.coord (Set.powersetCard.ofFinEmbEquiv.symm (topSet n) j) ((a ∘ b) i)) =
          (LinearMap.toMatrix b b a)ᵀ := by
      ext i j
      simp [ofFinEmbEquiv_symm_topSet_apply, LinearMap.toMatrix_apply]
    rw [hmat_id, Matrix.det_one, mul_one, hmat_a, Matrix.det_transpose, LinearMap.det_toMatrix]

/-- Exterior-power determinant identity on `⋀[R]^(finrank R M) M`:
`a x₁ ∧ ⋯ ∧ a xₙ = (det a) • (x₁ ∧ ⋯ ∧ xₙ)`. -/
theorem exteriorPower_det [Module.Free R M] [Module.Finite R M] (a : Module.End R M)
    (x : Fin (Module.finrank R M) → M) :
    exteriorPower.ιMulti R (Module.finrank R M) (a ∘ x) =
      LinearMap.det a • exteriorPower.ιMulti R (Module.finrank R M) x := by
  rw [← exteriorPower.map_apply_ιMulti, exteriorPower_map_top, LinearMap.smul_apply,
    LinearMap.id_apply]

/-- Exterior-power determinant identity parameterized by an explicit rank equality
`Module.finrank R M = n`. -/
theorem exteriorPower_det_of_finrank_eq [Module.Free R M] [Module.Finite R M] {n : ℕ}
    (hn : Module.finrank R M = n) (a : Module.End R M) (x : Fin n → M) :
    exteriorPower.ιMulti R n (a ∘ x) = LinearMap.det a • exteriorPower.ιMulti R n x := by
  subst hn
  exact exteriorPower_det a x

/-- Exterior-algebra determinant identity in `ExteriorAlgebra R M`:
`a x₁ ∧ ⋯ ∧ a xₙ = (det a) • (x₁ ∧ ⋯ ∧ xₙ)`. -/
theorem exteriorAlgebra_det [Module.Free R M] [Module.Finite R M] (a : Module.End R M)
    (x : Fin (Module.finrank R M) → M) :
    ExteriorAlgebra.ιMulti R (Module.finrank R M) (a ∘ x) =
      LinearMap.det a • ExteriorAlgebra.ιMulti R (Module.finrank R M) x := by
  have h := congrArg Subtype.val (exteriorPower_det a x)
  simpa [exteriorPower.ιMulti_apply_coe] using h

/-- Uniqueness of `LinearMap.det a` from its top exterior-power identity on a finite-rank free
`R`-module `M`. -/
theorem eq_det_of_exteriorPower [Module.Free R M] [Module.Finite R M] (a : Module.End R M)
    (r : R)
    (hr : ∀ x : Fin (Module.finrank R M) → M,
      exteriorPower.ιMulti R (Module.finrank R M) (a ∘ x) =
        r • exteriorPower.ιMulti R (Module.finrank R M) x) :
    r = LinearMap.det a := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim r (LinearMap.det a)
  · set n := Module.finrank R M
    let b : Basis (Fin n) R M := Module.finBasis R M
    let B := b.exteriorPower n
    have htop_eq : B (topSet n) = exteriorPower.ιMulti R n b := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      have hfn : b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (topSet n) : Fin n → Fin n) = b := by
        ext i
        exact congrArg b (ofFinEmbEquiv_symm_topSet_apply n i)
      rw [hfn]
    have hEq : r • B (topSet n) = LinearMap.det a • B (topSet n) := by
      rw [htop_eq, ← hr b, exteriorPower_det a b]
    have hcoord := congrArg (B.coord (topSet n)) hEq
    simpa [Basis.coord_apply, Basis.repr_self] using hcoord

/-- Uniqueness of `LinearMap.det a` from its top exterior-algebra identity on a finite-rank free
`R`-module `M`. -/
theorem eq_det_of_exteriorAlgebra [Module.Free R M] [Module.Finite R M] (a : Module.End R M)
    (r : R)
    (hr : ∀ x : Fin (Module.finrank R M) → M,
      ExteriorAlgebra.ιMulti R (Module.finrank R M) (a ∘ x) =
        r • ExteriorAlgebra.ιMulti R (Module.finrank R M) x) :
    r = LinearMap.det a := by
  refine eq_det_of_exteriorPower a r fun x ↦ Subtype.ext ?_
  simpa [exteriorPower.ιMulti_apply_coe] using hr x

end TopExteriorDet

section WedgeRight

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private lemma mul_ι_mem_exteriorPower {m : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^m M)
    (y : M) : x * ExteriorAlgebra.ι R y ∈ ⋀[R]^(m + 1) M := by
  rw [ExteriorAlgebra.exteriorPower, pow_succ]
  exact Submodule.mul_mem_mul hx ⟨y, rfl⟩

/-- Right exterior multiplication `z ↦ (η ↦ η ∧ z)` as a bilinear map
`M →ₗ[R] (⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M)`. -/
def wedgeRight (m : ℕ) : M →ₗ[R] (⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M) where
  toFun y :=
    { toFun := fun x ↦ ⟨x.1 * ExteriorAlgebra.ι R y, mul_ι_mem_exteriorPower x.2 y⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (add_mul x₁.1 x₂.1 _)
      map_smul' := fun r x ↦ Subtype.ext (smul_mul_assoc r x.1 _) }
  map_add' y₁ y₂ := LinearMap.ext fun x ↦ Subtype.ext <| by
    change x.1 * ExteriorAlgebra.ι R (y₁ + y₂) =
      x.1 * ExteriorAlgebra.ι R y₁ + x.1 * ExteriorAlgebra.ι R y₂
    rw [map_add, mul_add]
  map_smul' r y := LinearMap.ext fun x ↦ Subtype.ext <| by
    change x.1 * ExteriorAlgebra.ι R (r • y) = r • (x.1 * ExteriorAlgebra.ι R y)
    rw [map_smul, mul_smul_comm]

@[simp]
theorem coe_wedgeRight_apply (m : ℕ) (y : M) (x : ⋀[R]^m M) :
    (wedgeRight (R := R) m y x : ExteriorAlgebra R M) =
      (x : ExteriorAlgebra R M) * ExteriorAlgebra.ι R y := by
  rfl

@[simp]
theorem wedgeRight_ιMulti (m : ℕ) (y : M) (v : Fin m → M) :
    wedgeRight (R := R) m y (exteriorPower.ιMulti R m v) =
      exteriorPower.ιMulti R (m + 1) (Fin.snoc (α := fun _ ↦ M) v y) := by
  apply Subtype.ext
  rw [coe_wedgeRight_apply, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]
  have hlist :
      List.ofFn (fun i : Fin (m + 1) ↦
          ExteriorAlgebra.ι R (Fin.snoc (α := fun _ ↦ M) v y i)) =
        List.ofFn (fun i : Fin m ↦ ExteriorAlgebra.ι R (v i)) ++ [ExteriorAlgebra.ι R y] := by
    rw [List.ofFn_succ']
    simp
  rw [hlist, List.prod_append, List.prod_singleton]

private def eraseSet {m : ℕ} (k : Fin (m + 1)) : Set.powersetCard (Fin (m + 1)) m :=
  ⟨Finset.univ.erase k, by simp [Finset.card_erase_of_mem]⟩

private lemma ofFinEmbEquiv_symm_eraseSet_apply {m : ℕ} (k : Fin (m + 1)) (i : Fin m) :
    Set.powersetCard.ofFinEmbEquiv.symm (eraseSet k) i = k.succAbove i := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have hmem : ∀ j : Fin m, k.succAbove j ∈ (eraseSet k).1 := fun j ↦ by
    simp [eraseSet, Fin.succAbove_ne]
  have h := Finset.orderEmbOfFin_unique (s := (eraseSet k).1) (h := (eraseSet k).2)
    (f := k.succAbove) hmem (Fin.succAboveOrderEmb k).strictMono
  exact congrArg (fun f : Fin m → Fin (m + 1) ↦ f i) h.symm

private lemma eraseSet_surjective {m : ℕ} :
    Function.Surjective (eraseSet (m := m)) := by
  intro s
  have hcard_compl : s.1ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, s.2]
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard_compl
  refine ⟨k, Subtype.ext ?_⟩
  ext j
  simp only [eraseSet, Finset.mem_erase, Finset.mem_univ, and_true]
  have hj : j ∉ s.1 ↔ j = k := by
    rw [← Finset.mem_compl, hk, Finset.mem_singleton]
  tauto

private noncomputable def snocSuccAbovePerm {m : ℕ} (k : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.snoc (α := fun _ ↦ Fin (m + 1)) k.succAbove k) <| by
    refine Finite.injective_iff_bijective.mp fun i j ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd hij.symm (Fin.succAbove_ne k j')
    · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact absurd hij (Fin.succAbove_ne k i')
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (Fin.succAbove_right_injective hij)

private lemma wedgeRight_basis_ne {m : ℕ} (b : Basis (Fin (m + 1)) R M)
    {j k : Fin (m + 1)} (hjk : j ≠ k) :
    wedgeRight (R := R) m (b j) (b.exteriorPower m (eraseSet k)) = 0 := by
  have hcomp : b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (eraseSet k) : Fin m → Fin (m + 1)) =
      b ∘ k.succAbove := by
    ext i
    exact congrArg b (ofFinEmbEquiv_symm_eraseSet_apply k i)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hcomp, wedgeRight_ιMulti]
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjk
  refine (exteriorPower.ιMulti R (m + 1)).map_eq_zero_of_eq _ (i := i.castSucc)
    (j := Fin.last m) ?_ (Fin.castSucc_ne_last i)
  simp [hi]

private lemma wedgeRight_basis_self {m : ℕ} (b : Basis (Fin (m + 1)) R M)
    (k : Fin (m + 1)) :
    wedgeRight (R := R) m (b k) (b.exteriorPower m (eraseSet k)) =
      (Equiv.Perm.sign (snocSuccAbovePerm k) : ℤ) •
        b.exteriorPower (m + 1) (topSet (m + 1)) := by
  have hcomp_erase :
      b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (eraseSet k) : Fin m → Fin (m + 1)) =
        b ∘ k.succAbove := by
    ext i
    exact congrArg b (ofFinEmbEquiv_symm_eraseSet_apply k i)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hcomp_erase, wedgeRight_ιMulti]
  have hcomp :
      Fin.snoc (α := fun _ ↦ M) (b ∘ k.succAbove) (b k) = b ∘ snocSuccAbovePerm k := by
    ext i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [snocSuccAbovePerm]
  rw [hcomp, AlternatingMap.map_perm]
  congr 1
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have hcomp_univ :
      b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (topSet (m + 1)) :
          Fin (m + 1) → Fin (m + 1)) = b := by
    ext i
    exact congrArg b (ofFinEmbEquiv_symm_topSet_apply (m + 1) i)
  rw [hcomp_univ]

private lemma sign_mul_self_zsmul {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {N : Type*} [AddCommGroup N] (x : N) :
    (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign σ : ℤ) • x = x := by
  rw [← mul_zsmul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- For a free `R`-module `M` of rank `m + 1`, the right-wedge pairing
`wedgeRight m : M →ₗ[R] (⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M)` is bijective. -/
theorem wedgeRight_bijective [Module.Free R M] [Module.Finite R M] {m : ℕ}
    (hm : Module.finrank R M = m + 1) :
    Function.Bijective (wedgeRight (R := R) (M := M) m) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton (⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M) := Module.subsingleton R _
    exact Function.bijective_of_subsingleton' _
  · let b : Basis (Fin (m + 1)) R M :=
      (Module.finBasis R M).reindex (finCongr hm)
    let Bm := b.exteriorPower m
    let Btop := b.exteriorPower (m + 1)
    let inv : (⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M) →ₗ[R] M :=
      { toFun := fun φ ↦
          ∑ k : Fin (m + 1),
            ((Equiv.Perm.sign (snocSuccAbovePerm k) : ℤ) •
              Btop.coord (topSet (m + 1)) (φ (Bm (eraseSet k)))) • b k
        map_add' := fun φ ψ ↦ by
          simp only [LinearMap.add_apply, map_add, smul_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r φ ↦ by
          simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_comm (Equiv.Perm.sign (snocSuccAbovePerm k) : ℤ) r, smul_assoc] }
    have hleft : Function.LeftInverse inv (wedgeRight (R := R) (M := M) m) := by
      have hlin : inv.comp (wedgeRight (R := R) (M := M) m) = LinearMap.id := by
        refine b.ext fun j ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [Finset.sum_eq_single j]
        · rw [wedgeRight_basis_self b j, map_zsmul, Basis.coord_apply, Basis.repr_self,
            Finsupp.single_eq_same, sign_mul_self_zsmul, one_smul]
        · intro k _ hkj
          rw [wedgeRight_basis_ne b hkj.symm, map_zero, smul_zero, zero_smul]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      exact fun x ↦ congrArg (fun f : M →ₗ[R] M ↦ f x) hlin
    have hright : Function.RightInverse inv (wedgeRight (R := R) (M := M) m) := by
      intro φ
      refine Bm.ext fun s ↦ ?_
      obtain ⟨k, rfl⟩ := eraseSet_surjective s
      simp only [inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply]
      rw [Finset.sum_eq_single k]
      · rw [wedgeRight_basis_self b k, smul_assoc,
          smul_comm (Btop.coord (topSet (m + 1)) (φ (Bm (eraseSet k)))),
          sign_mul_self_zsmul]
        refine Btop.repr.injective ?_
        ext t
        have ht : t = topSet (m + 1) := powersetCard_univ_unique t
        subst ht
        rw [map_smul, Finsupp.smul_apply, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hjk
        rw [wedgeRight_basis_ne b hjk, smul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    exact ⟨hleft.injective, hright.surjective⟩

/-- The canonical right-wedge linear equivalence `M ≃ₗ[R] (⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M)` for
a finite-rank free `R`-module `M` of rank `m + 1`. -/
noncomputable def wedgeRightEquiv [Module.Free R M] [Module.Finite R M] {m : ℕ}
    (hm : Module.finrank R M = m + 1) :
    M ≃ₗ[R] (⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M) :=
  LinearEquiv.ofBijective (wedgeRight (R := R) (M := M) m) (wedgeRight_bijective hm)

@[simp]
theorem wedgeRightEquiv_apply [Module.Free R M] [Module.Finite R M] {m : ℕ}
    (hm : Module.finrank R M = m + 1) (y : M) :
    wedgeRightEquiv hm y = wedgeRight (R := R) (M := M) m y := by
  rfl

end WedgeRight

section Adjugate

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The coordinate-free adjugate endomorphism `adjugate a` of an endomorphism `a` of a finite-rank
free `R`-module `M`. When `Module.finrank R M = m + 1`, it is uniquely determined by
`a x₁ ∧ ⋯ ∧ a xₘ ∧ y = x₁ ∧ ⋯ ∧ xₘ ∧ (adjugate a) y`; when `Module.finrank R M = 0`, `M` is
trivial and `adjugate a = 0`. -/
noncomputable def adjugate [Module.Free R M] [Module.Finite R M] (a : Module.End R M) :
    Module.End R M :=
  match h : Module.finrank R M with
  | 0 => 0
  | m + 1 =>
    (wedgeRightEquiv h).symm.toLinearMap ∘ₗ
      { toFun := fun y ↦ (wedgeRight (R := R) (M := M) m y).comp (exteriorPower.map m a)
        map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ by simp
        map_smul' := fun r y ↦ LinearMap.ext fun x ↦ by simp }

/-- When `Module.finrank R M = 0`, the coordinate-free adjugate endomorphism is `0`. -/
theorem adjugate_of_finrank_eq_zero [Module.Free R M] [Module.Finite R M]
    (h0 : Module.finrank R M = 0) (a : Module.End R M) :
    adjugate a = 0 := by
  unfold adjugate
  split
  · rfl
  · rename_i m' hm'
    omega

/-- Evaluation of `adjugate a` via `wedgeRightEquiv` when `Module.finrank R M = m + 1`. -/
theorem adjugate_apply_of_finrank_eq [Module.Free R M] [Module.Finite R M] {m : ℕ}
    (hm : Module.finrank R M = m + 1) (a : Module.End R M) (y : M) :
    adjugate a y =
      (wedgeRightEquiv hm).symm
        ((wedgeRight (R := R) (M := M) m y).comp (exteriorPower.map m a)) := by
  unfold adjugate
  split
  · rename_i h0
    omega
  · rename_i m' hm'
    have hEq : m' = m := by omega
    subst hEq
    rfl

/-- Exterior-power defining identity for `adjugate a` in `⋀[R]^(m + 1) M`:
`a x₁ ∧ ⋯ ∧ a xₘ ∧ y = x₁ ∧ ⋯ ∧ xₘ ∧ (adjugate a) y`. -/
theorem exteriorPower_adjugate [Module.Free R M] [Module.Finite R M] {m : ℕ}
    (hm : Module.finrank R M = m + 1) (a : Module.End R M) (x : Fin m → M) (y : M) :
    exteriorPower.ιMulti R (m + 1) (Fin.snoc (α := fun _ ↦ M) (a ∘ x) y) =
      exteriorPower.ιMulti R (m + 1) (Fin.snoc (α := fun _ ↦ M) x (adjugate a y)) := by
  have hcomp :
      wedgeRight (R := R) (M := M) m (adjugate a y) =
        (wedgeRight (R := R) (M := M) m y).comp (exteriorPower.map m a) := by
    rw [adjugate_apply_of_finrank_eq hm, ← wedgeRightEquiv_apply hm, LinearEquiv.apply_symm_apply]
  have heval := congrArg (fun f : ⋀[R]^m M →ₗ[R] ⋀[R]^(m + 1) M ↦
    f (exteriorPower.ιMulti R m x)) hcomp
  simpa [exteriorPower.map_apply_ιMulti, wedgeRight_ιMulti] using heval.symm

/-- Exterior-algebra defining identity for `adjugate a` in `ExteriorAlgebra R M`:
`(a x₁ ∧ ⋯ ∧ a xₘ) ∧ y = (x₁ ∧ ⋯ ∧ xₘ) ∧ (adjugate a) y`. -/
theorem exteriorAlgebra_adjugate [Module.Free R M] [Module.Finite R M] {m : ℕ}
    (hm : Module.finrank R M = m + 1) (a : Module.End R M) (x : Fin m → M) (y : M) :
    ExteriorAlgebra.ιMulti R m (a ∘ x) * ExteriorAlgebra.ι R y =
      ExteriorAlgebra.ιMulti R m x * ExteriorAlgebra.ι R (adjugate a y) := by
  have h := congrArg Subtype.val (exteriorPower_adjugate hm a x y)
  have hL :
      (exteriorPower.ιMulti R (m + 1) (Fin.snoc (α := fun _ ↦ M) (a ∘ x) y) :
          ExteriorAlgebra R M) =
        ExteriorAlgebra.ιMulti R m (a ∘ x) * ExteriorAlgebra.ι R y := by
    rw [← wedgeRight_ιMulti, coe_wedgeRight_apply, exteriorPower.ιMulti_apply_coe]
  have hR :
      (exteriorPower.ιMulti R (m + 1) (Fin.snoc (α := fun _ ↦ M) x (adjugate a y)) :
          ExteriorAlgebra R M) =
        ExteriorAlgebra.ιMulti R m x * ExteriorAlgebra.ι R (adjugate a y) := by
    rw [← wedgeRight_ιMulti, coe_wedgeRight_apply, exteriorPower.ιMulti_apply_coe]
  rw [← hL, ← hR]
  exact h

/-- Uniqueness of the adjugate endomorphism from its exterior-algebra identity when
`Module.finrank R M = m + 1`. -/
theorem eq_adjugate_of_exteriorAlgebra [Module.Free R M] [Module.Finite R M] {m : ℕ}
    (hm : Module.finrank R M = m + 1) (a b : Module.End R M)
    (hb : ∀ (x : Fin m → M) (y : M),
      ExteriorAlgebra.ιMulti R m (a ∘ x) * ExteriorAlgebra.ι R y =
        ExteriorAlgebra.ιMulti R m x * ExteriorAlgebra.ι R (b y)) :
    b = adjugate a := by
  ext y
  apply (wedgeRight_bijective hm).1
  apply exteriorPower.linearMap_ext
  ext x
  simp only [LinearMap.compAlternatingMap_apply, coe_wedgeRight_apply,
    exteriorPower.ιMulti_apply_coe]
  exact (hb x y).symm.trans (exteriorAlgebra_adjugate hm a x y)

/-- Fundamental adjugate identity `(adjugate a) * a = algebraMap R (Module.End R M) (det a)`
for an endomorphism `a` of a finite-rank free `R`-module `M`, deduced directly from the
exterior-power identities for `LinearMap.det` and `adjugate`. -/
theorem adjugate_mul_self [Module.Free R M] [Module.Finite R M] (a : Module.End R M) :
    adjugate a * a = algebraMap R (Module.End R M) (LinearMap.det a) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    exact Subsingleton.elim _ _
  · cases hm : Module.finrank R M with
    | zero =>
      have : Subsingleton M := by
        let b := (Module.finBasis R M).reindex (finCongr hm)
        exact b.repr.toEquiv.subsingleton
      exact Subsingleton.elim _ _
    | succ m =>
      ext y
      apply (wedgeRight_bijective hm).1
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro x
      simp only [LinearMap.compAlternatingMap_apply]
      have hsnoc :
          a ∘ Fin.snoc (α := fun _ ↦ M) x y = Fin.snoc (α := fun _ ↦ M) (a ∘ x) (a y) := by
        ext i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
      calc
        wedgeRight (R := R) (M := M) m ((adjugate a * a) y) (exteriorPower.ιMulti R m x)
          = exteriorPower.ιMulti R (m + 1) (Fin.snoc (α := fun _ ↦ M) x (adjugate a (a y))) := by
              rw [mul_apply_eq_comp, wedgeRight_ιMulti]
        _ = exteriorPower.ιMulti R (m + 1) (Fin.snoc (α := fun _ ↦ M) (a ∘ x) (a y)) :=
              (exteriorPower_adjugate hm a x (a y)).symm
        _ = exteriorPower.ιMulti R (m + 1) (a ∘ Fin.snoc (α := fun _ ↦ M) x y) := by
              rw [hsnoc]
        _ = LinearMap.det a • exteriorPower.ιMulti R (m + 1) (Fin.snoc (α := fun _ ↦ M) x y) :=
              exteriorPower_det_of_finrank_eq hm a (Fin.snoc (α := fun _ ↦ M) x y)
        _ = wedgeRight (R := R) (M := M) m
              (algebraMap R (Module.End R M) (LinearMap.det a) y)
              (exteriorPower.ιMulti R m x) := by
              rw [Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply, wedgeRight_ιMulti]

/-- Compatibility of the coordinate-free adjugate with `Matrix.adjugate` in any finite basis. -/
theorem toMatrix_adjugate [Module.Free R M] [Module.Finite R M] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι R M) (a : Module.End R M) :
    LinearMap.toMatrix b b (adjugate a) = (LinearMap.toMatrix b b a).adjugate := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have hcard : Fintype.card ι = Module.finrank R M := (Module.finrank_eq_card_basis b).symm
    cases hm : Module.finrank R M with
    | zero =>
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.trans hm)
      ext i
      exact IsEmpty.elim this i
    | succ m =>
      let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq (hcard.trans hm)).symm
      let b' : Basis (Fin (m + 1)) R M := b.reindex e.symm
      suffices h' : LinearMap.toMatrix b' b' (adjugate a) =
          (LinearMap.toMatrix b' b' a).adjugate by
        have hre1 :
            LinearMap.toMatrix b' b' (adjugate a) =
              Matrix.reindex e.symm e.symm (LinearMap.toMatrix b b (adjugate a)) := by
          ext i j
          simp [b', LinearMap.toMatrix_apply, Matrix.reindex_apply]
        have hre2 :
            LinearMap.toMatrix b' b' a =
              Matrix.reindex e.symm e.symm (LinearMap.toMatrix b b a) := by
          ext i j
          simp [b', LinearMap.toMatrix_apply, Matrix.reindex_apply]
        rw [hre1, hre2, Matrix.adjugate_reindex] at h'
        exact (Matrix.reindex e.symm e.symm).injective h'
      let A := LinearMap.toMatrix b' b' a
      let b_adj : Module.End R M := Matrix.toLin b' b' A.adjugate
      have hchar : b_adj = adjugate a := by
        refine b'.ext fun j ↦ ?_
        apply (wedgeRight_bijective hm).1
        refine (b'.exteriorPower m).ext fun s ↦ ?_
        obtain ⟨k, rfl⟩ := eraseSet_surjective s
        have hcomp_erase :
            b' ∘ (Set.powersetCard.ofFinEmbEquiv.symm (eraseSet k) : Fin m → Fin (m + 1)) =
              b' ∘ k.succAbove := by
          ext i
          exact congrArg b' (ofFinEmbEquiv_symm_eraseSet_apply k i)
        have h_adj_apply :
            wedgeRight (R := R) (M := M) m (adjugate a (b' j))
              (b'.exteriorPower m (eraseSet k)) =
              exteriorPower.ιMulti R (m + 1)
                (Fin.snoc (α := fun _ ↦ M) (a ∘ (b' ∘ k.succAbove)) (b' j)) := by
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hcomp_erase,
            wedgeRight_ιMulti]
          exact (exteriorPower_adjugate hm a (b' ∘ k.succAbove) (b' j)).symm
        rw [h_adj_apply]
        let Btop := b'.exteriorPower (m + 1)
        refine Btop.repr.injective ?_
        ext t
        have ht : t = topSet (m + 1) := powersetCard_univ_unique t
        subst ht
        have hbadj_expand : b_adj (b' j) = ∑ i : Fin (m + 1), A.adjugate i j • b' i := by
          simp [b_adj, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply]
        have hL_repr :
            Btop.repr (wedgeRight (R := R) (M := M) m (b_adj (b' j))
              (b'.exteriorPower m (eraseSet k))) (topSet (m + 1)) =
              (Equiv.Perm.sign (snocSuccAbovePerm k) : ℤ) • A.adjugate k j := by
          rw [← Basis.coord_apply, hbadj_expand, map_sum, LinearMap.sum_apply, map_sum]
          rw [Finset.sum_eq_single k]
          · rw [map_smul, LinearMap.smul_apply, wedgeRight_basis_self b' k, map_smul,
              map_zsmul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
              smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
          · intro i _ hik
            rw [map_smul, LinearMap.smul_apply, wedgeRight_basis_ne b' hik, smul_zero,
              map_zero]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
        rw [hL_repr, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
        let M_lhs : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
          Matrix.of fun i r ↦
            b'.coord (Set.powersetCard.ofFinEmbEquiv.symm (topSet (m + 1)) r)
              (Fin.snoc (α := fun _ ↦ M) (a ∘ (b' ∘ k.succAbove)) (b' j) i)
        have hM_sub :
            M_lhs = (Aᵀ.updateRow k (Pi.single j 1)).submatrix (snocSuccAbovePerm k) id := by
          ext i r
          simp only [M_lhs, Matrix.of_apply, ofFinEmbEquiv_symm_topSet_apply, id_eq,
            Matrix.submatrix_apply, Matrix.updateRow_apply]
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp [snocSuccAbovePerm, Pi.single_apply, Finsupp.single_apply, eq_comm]
          · have hne : k.succAbove i' ≠ k := Fin.succAbove_ne k i'
            simp [snocSuccAbovePerm, hne, A, LinearMap.toMatrix_apply]
        change (Equiv.Perm.sign (snocSuccAbovePerm k) : ℤ) • A.adjugate k j = M_lhs.det
        rw [hM_sub, Matrix.det_permute, ← Matrix.adjugate_apply, ← Matrix.adjugate_transpose,
          Matrix.transpose_apply, zsmul_eq_mul]
      rw [← hchar]
      simp [b_adj, A]

end Adjugate

end Papers.arxiv_2105_09285
