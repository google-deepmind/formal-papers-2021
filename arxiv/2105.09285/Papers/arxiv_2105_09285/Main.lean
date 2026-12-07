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

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Papers.arxiv_2105_09285.BaseChangeAction
public import Papers.arxiv_2105_09285.ExteriorAdjugate

import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Proof of the Cayley–Hamilton theorem and multivariate generalization

This module completes the formalization of Alexey Muranov, *Proof of Cayley-Hamilton theorem using
polynomials over the algebra of module endomorphisms* (`arXiv:2105.09285v2`):

1. **Characteristic endomorphism and characteristic polynomial** (Section 2):
   For an endomorphism `a : Module.End R M` of a finite-rank free `R`-module `M`, we define
   `charPolyTensor a = a ⊗ₜ 1 - 1 ⊗ₜ X`, its image `charEnd a = a - X` in
   `Module.End R[X] (R[X] ⊗[R] M)`, and Muranov's characteristic polynomial
   `charPoly a = det (charEnd a) ∈ R[X]`, together with its coordinate-free adjugate factorization
   `adjugate (charEnd a) * charEnd a = algebraMap R[X] _ (charPoly a)` and the sign bridge
   `charPoly a = (-1) ^ (Module.finrank R M) * a.charpoly` to Mathlib's `LinearMap.charpoly`.
2. **Cayley–Hamilton theorem via the right-evaluation left action** (Sections 1 and 3):
   Using `(a - X) ◁ₐ id_M = 0` and `χ_a ◁ₐ id_M = χ_a(a)`, we prove
   `Polynomial.aeval a (charPoly a) = 0` (both in `Module.End R M` and in the `R`-subalgebra
   `R[a]`), and deduce `Polynomial.aeval a a.charpoly = 0` directly from the
   endomorphism-polynomial action without invoking Mathlib's `LinearMap.aeval_self_charpoly` or
   `Matrix.aeval_self_charpoly`.
3. **Multivariate generalization and bivariate example** (Section 4):
   For endomorphisms `f_i, a_i` of `M` satisfying `∑ i, f_i * a_i = 0` with `a_i` pairwise
   commuting, `P(a_1, …, a_n) = 0` for `P = det (∑ i, f_i X_i)`, specializing to `P(a, b) = 0`
   for `p = b X - a Y` when `a` and `b` commute.
4. **Non-vacuity verification**:
   Explicit rank-2 `ℤ`-module endomorphisms exhibiting non-commuting coefficients `f_i` with
   commuting evaluation points `a_i` satisfying all hypotheses of the Section 4 proposition.

## Main declarations

* `Papers.arxiv_2105_09285.endRightEvalModule`
* `Papers.arxiv_2105_09285.charPolyTensor`
* `Papers.arxiv_2105_09285.charPolyElem`
* `Papers.arxiv_2105_09285.charEnd`
* `Papers.arxiv_2105_09285.charPoly`
* `Papers.arxiv_2105_09285.charAdjugateTensor`
* `Papers.arxiv_2105_09285.charAdjugatePoly`
* `Papers.arxiv_2105_09285.charPoly_eq_neg_one_pow_mul_charpoly`
* `Papers.arxiv_2105_09285.charPoly_natDegree`
* `Papers.arxiv_2105_09285.charPoly_leadingCoeff`
* `Papers.arxiv_2105_09285.aeval_self_charPoly`
* `Papers.arxiv_2105_09285.aeval_self_charPoly_adjoin`
* `Papers.arxiv_2105_09285.cayley_hamilton`
* `Papers.arxiv_2105_09285.cayley_hamilton_adjoin`
* `Papers.arxiv_2105_09285.mvPencilTensor`
* `Papers.arxiv_2105_09285.mvPencilEnd`
* `Papers.arxiv_2105_09285.mvPencilDet`
* `Papers.arxiv_2105_09285.mvAevalCommute_mvPencilDet_eq_zero`
* `Papers.arxiv_2105_09285.mvAevalCommute_mvPencilDet_fin_eq_zero`
* `Papers.arxiv_2105_09285.bivariatePencilEnd`
* `Papers.arxiv_2105_09285.mvAevalCommute_det_bivariatePencilEnd_eq_zero`

## Source correspondence

Corresponds to Sections 1–4 (`paper_2021-poCHtupotaome.tex`, lines 60–85, 166–190, 233–293) of
`arXiv:2105.09285v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_09285

open Module
open scoped TensorProduct Polynomial Matrix

universe u v

section CharacteristicPolynomial

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- For any `R`-module `M`, each endomorphism `a : Module.End R M` induces a left
`(Module.End R M ⊗[R] R[X])`-module structure on `Module.End R M`. -/
@[instance_reducible]
noncomputable def endRightEvalModule (a : Module.End R M) :
    Module (Module.End R M ⊗[R] R[X]) (Module.End R M) :=
  rightEvalModule (R := R) (A := Module.End R M) a

/-- The element `a ⊗ₜ 1 - 1 ⊗ₜ X` in `Module.End R M ⊗[R] R[X]`. -/
noncomputable def charPolyTensor (a : Module.End R M) : Module.End R M ⊗[R] R[X] :=
  a ⊗ₜ[R] 1 - 1 ⊗ₜ[R] Polynomial.X

theorem charPolyTensor_def (a : Module.End R M) :
    charPolyTensor a = a ⊗ₜ[R] (1 : R[X]) - (1 : Module.End R M) ⊗ₜ[R] Polynomial.X := by
  rfl

/-- The linear polynomial `C a - X` in `(Module.End R M)[X]`. -/
noncomputable def charPolyElem (a : Module.End R M) : (Module.End R M)[X] :=
  Polynomial.C a - Polynomial.X

theorem charPolyElem_def (a : Module.End R M) :
    charPolyElem a = Polynomial.C a - Polynomial.X := by
  rfl

/-- `polyEquivTensor` sends `charPolyElem a` to `charPolyTensor a`. -/
theorem polyEquivTensor_charPolyElem (a : Module.End R M) :
    polyEquivTensor R (Module.End R M) (charPolyElem a) = charPolyTensor a := by
  simp [charPolyElem_def, charPolyTensor_def, polyEquivTensor_apply]

section FiniteFree

variable [Module.Free R M] [Module.Finite R M]

/-- The characteristic endomorphism `t_a = a - X` in `Module.End R[X] (R[X] ⊗[R] M)`, obtained
from `a ⊗ₜ 1 - 1 ⊗ₜ X` via the canonical base-change algebra isomorphism. -/
noncomputable def charEnd (a : Module.End R M) : Module.End R[X] (R[X] ⊗[R] M) :=
  endTensorAlgEquiv (R := R) (M := M) R[X] (charPolyTensor a)

theorem charEnd_def (a : Module.End R M) :
    charEnd a = endTensorAlgEquiv (R := R) (M := M) R[X] (charPolyTensor a) := by
  rfl

@[simp]
theorem charEnd_eq (a : Module.End R M) :
    charEnd a =
      a.baseChange R[X] - algebraMap R[X] (Module.End R[X] (R[X] ⊗[R] M)) Polynomial.X := by
  rw [charEnd_def, charPolyTensor_def, map_sub, endTensorAlgEquiv_tmul_one,
    endTensorAlgEquiv_one_tmul]

@[simp]
theorem endPolyAlgEquiv_charPolyElem (a : Module.End R M) :
    endPolyAlgEquiv (R := R) (M := M) (charPolyElem a) = charEnd a := by
  rw [endPolyAlgEquiv_def, polyEquivTensor_charPolyElem, charEnd_def]

/-- The characteristic polynomial `χ_a = det(a - X) ∈ R[X]` of an endomorphism `a` of a
finite-rank free `R`-module `M`. -/
noncomputable def charPoly (a : Module.End R M) : R[X] :=
  LinearMap.det (charEnd a)

theorem charPoly_def (a : Module.End R M) :
    charPoly a = LinearMap.det (charEnd a) := by
  rfl

/-- The adjugate element `t̃_a` in `Module.End R M ⊗[R] R[X]`, obtained by transporting the
coordinate-free exterior-power adjugate `adjugate (charEnd a)` back across `endTensorAlgEquiv`. -/
noncomputable def charAdjugateTensor (a : Module.End R M) : Module.End R M ⊗[R] R[X] :=
  (endTensorAlgEquiv (R := R) (M := M) R[X]).symm (adjugate (charEnd a))

/-- The adjugate polynomial `t̃_a` in `(Module.End R M)[X]`, obtained by transporting
`adjugate (charEnd a)` back across `endPolyAlgEquiv`. -/
noncomputable def charAdjugatePoly (a : Module.End R M) : (Module.End R M)[X] :=
  (endPolyAlgEquiv (R := R) (M := M)).symm (adjugate (charEnd a))

/-- `polyEquivTensor` sends `charAdjugatePoly a` to `charAdjugateTensor a`. -/
theorem polyEquivTensor_charAdjugatePoly (a : Module.End R M) :
    polyEquivTensor R (Module.End R M) (charAdjugatePoly a) = charAdjugateTensor a := by
  apply (endTensorAlgEquiv (R := R) (M := M) R[X]).injective
  rw [← endPolyAlgEquiv_def]
  simp [charAdjugatePoly, charAdjugateTensor]

/-- Adjugate factorization `adjugate t_a * t_a = χ_a • id` in `Module.End R[X] (R[X] ⊗[R] M)`. -/
theorem adjugate_mul_charEnd (a : Module.End R M) :
    adjugate (charEnd a) * charEnd a =
      algebraMap R[X] (Module.End R[X] (R[X] ⊗[R] M)) (charPoly a) :=
  adjugate_mul_self (charEnd a)

/-- Adjugate factorization `t̃_a * t_a = 1 ⊗ₜ χ_a` in `Module.End R M ⊗[R] R[X]`. -/
theorem charAdjugateTensor_mul_charPolyTensor (a : Module.End R M) :
    charAdjugateTensor a * charPolyTensor a = (1 : Module.End R M) ⊗ₜ[R] charPoly a := by
  apply (endTensorAlgEquiv (R := R) (M := M) R[X]).injective
  rw [map_mul, charAdjugateTensor, AlgEquiv.apply_symm_apply, ← charEnd_def,
    adjugate_mul_charEnd, endTensorAlgEquiv_one_tmul]

/-- Adjugate factorization `t̃_a * (C a - X) = χ_a` in `(Module.End R M)[X]`. -/
theorem charAdjugatePoly_mul_charPolyElem (a : Module.End R M) :
    charAdjugatePoly a * charPolyElem a =
      (charPoly a).map (algebraMap R (Module.End R M)) := by
  apply (endPolyAlgEquiv (R := R) (M := M)).injective
  rw [map_mul, charAdjugatePoly, AlgEquiv.apply_symm_apply, endPolyAlgEquiv_charPolyElem,
    adjugate_mul_charEnd, endPolyAlgEquiv_map_algebraMap]

/-- Sign relationship between `charPoly a = det(a - X)` and `LinearMap.charpoly a = det(X - a)`:
`charPoly a = (-1) ^ (Module.finrank R M) * a.charpoly`. -/
theorem charPoly_eq_neg_one_pow_mul_charpoly (a : Module.End R M) :
    charPoly a = (-1) ^ Module.finrank R M * a.charpoly := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · set n := Module.finrank R M
    let b : Basis (Fin n) R M := Module.finBasis R M
    let bX : Basis (Fin n) R[X] (R[X] ⊗[R] M) := Algebra.TensorProduct.basis R[X] b
    have htoMat :
        LinearMap.toMatrix bX bX (charEnd a) = -Matrix.charmatrix (LinearMap.toMatrix b b a) := by
      rw [charEnd_eq, map_sub]
      have hbase :
          LinearMap.toMatrix bX bX (a.baseChange R[X]) =
            (LinearMap.toMatrix b b a).map Polynomial.C :=
        LinearMap.toMatrix_baseChange R[X] a b b
      have hscalar :
          LinearMap.toMatrix bX bX
              (algebraMap R[X] (Module.End R[X] (R[X] ⊗[R] M)) Polynomial.X) =
            Matrix.diagonal fun _ : Fin n ↦ (Polynomial.X : R[X]) := by
        ext i j
        simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
      rw [hbase, hscalar]
      ext i j
      simp [Matrix.charmatrix_apply]
    rw [charPoly_def, ← LinearMap.det_toMatrix bX (charEnd a), htoMat, Matrix.det_neg,
      Fintype.card_fin, ← Matrix.charpoly, LinearMap.charpoly_toMatrix]

/-- Converse sign relationship `a.charpoly = (-1) ^ (Module.finrank R M) * charPoly a`. -/
theorem charpoly_eq_neg_one_pow_mul_charPoly (a : Module.End R M) :
    a.charpoly = (-1) ^ Module.finrank R M * charPoly a := by
  rw [charPoly_eq_neg_one_pow_mul_charpoly, ← mul_assoc, ← mul_pow]
  simp

/-- Over a nontrivial commutative ring `R`, `charPoly a` has `natDegree` equal to
`Module.finrank R M`. -/
theorem charPoly_natDegree [Nontrivial R] (a : Module.End R M) :
    (charPoly a).natDegree = Module.finrank R M := by
  have hcast : ((-1 : R[X]) ^ Module.finrank R M) =
      Polynomial.C ((-1 : R) ^ Module.finrank R M) := by simp
  rw [charPoly_eq_neg_one_pow_mul_charpoly, hcast]
  rcases neg_one_pow_eq_or R (Module.finrank R M) with hsign | hsign
  · rw [hsign, map_one, one_mul, LinearMap.charpoly_natDegree]
  · rw [hsign, map_neg, map_one, neg_one_mul, Polynomial.natDegree_neg,
      LinearMap.charpoly_natDegree]

/-- Over a nontrivial commutative ring `R`, `charPoly a` has `degree` equal to
`Module.finrank R M`. -/
theorem charPoly_degree [Nontrivial R] (a : Module.End R M) :
    (charPoly a).degree = Module.finrank R M := by
  have hdeg : a.charpoly.degree = Module.finrank R M := by
    rw [Polynomial.degree_eq_natDegree (LinearMap.charpoly_monic a).ne_zero,
      LinearMap.charpoly_natDegree]
  have hcast : ((-1 : R[X]) ^ Module.finrank R M) =
      Polynomial.C ((-1 : R) ^ Module.finrank R M) := by simp
  rw [charPoly_eq_neg_one_pow_mul_charpoly, hcast]
  rcases neg_one_pow_eq_or R (Module.finrank R M) with hsign | hsign
  · rw [hsign, map_one, one_mul, hdeg]
  · rw [hsign, map_neg, map_one, neg_one_mul, Polynomial.degree_neg, hdeg]

/-- The leading coefficient of `charPoly a` is `(-1) ^ (Module.finrank R M)`. -/
theorem charPoly_leadingCoeff (a : Module.End R M) :
    (charPoly a).leadingCoeff = (-1) ^ Module.finrank R M := by
  have hcast : ((-1 : R[X]) ^ Module.finrank R M) =
      Polynomial.C ((-1 : R) ^ Module.finrank R M) := by simp
  rw [charPoly_eq_neg_one_pow_mul_charpoly, hcast]
  rcases neg_one_pow_eq_or R (Module.finrank R M) with hsign | hsign
  · rw [hsign, map_one, one_mul, (LinearMap.charpoly_monic a).leadingCoeff]
  · rw [hsign, map_neg, map_one, neg_one_mul, Polynomial.leadingCoeff_neg,
      (LinearMap.charpoly_monic a).leadingCoeff]

end FiniteFree

end CharacteristicPolynomial

section CayleyHamiltonProof

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Acting by `a ⊗ₜ 1 - 1 ⊗ₜ X` on `1 = id_M` via `◁ₐ` yields `a - a = 0`. -/
@[simp]
theorem rightEvalAct_charPolyTensor_one (a : Module.End R M) :
    rightEvalAct (R := R) a (charPolyTensor a) 1 = 0 := by
  simp [charPolyTensor_def]

/-- Acting by `C a - X ∈ (Module.End R M)[X]` on `1 = id_M` via `◁ₐ` yields `a - a = 0`. -/
@[simp]
theorem rightEvalPolyAct_charPolyElem_one (a : Module.End R M) :
    rightEvalPolyAct (R := R) a (charPolyElem a) 1 = 0 := by
  rw [charPolyElem_def, rightEvalPolyAct_sub, rightEvalPolyAct_C, rightEvalPolyAct_X]
  simp

variable [Module.Free R M] [Module.Finite R M]

/-- Acting by `1 ⊗ₜ χ_a` on `1 = id_M` via `◁ₐ` yields `χ_a(a)`. -/
theorem rightEvalAct_charPoly_one (a : Module.End R M) :
    rightEvalAct (R := R) a ((1 : Module.End R M) ⊗ₜ[R] charPoly a) 1 =
      Polynomial.aeval a (charPoly a) := by
  simp

/-- Acting by `χ_a` viewed in `(Module.End R M)[X]` on `1 = id_M` via `◁ₐ` yields `χ_a(a)`. -/
theorem rightEvalPolyAct_charPoly_one (a : Module.End R M) :
    rightEvalPolyAct (R := R) a ((charPoly a).map (algebraMap R (Module.End R M))) 1 =
      Polynomial.aeval a (charPoly a) := by
  simp

/-- **Cayley–Hamilton theorem** for `χ_a = det(a - X)` proved directly via the left action `◁ₐ`
of `Module.End R M ⊗[R] R[X]` on `Module.End R M`:
`χ_a(a) = χ_a ◁ₐ id_M = (t̃_a t_a) ◁ₐ id_M = t̃_a ◁ₐ (t_a ◁ₐ id_M) = t̃_a ◁ₐ 0 = 0`. -/
theorem aeval_self_charPoly (a : Module.End R M) :
    Polynomial.aeval a (charPoly a) = 0 := by
  calc
    Polynomial.aeval a (charPoly a)
      = rightEvalAct (R := R) a ((1 : Module.End R M) ⊗ₜ[R] charPoly a) 1 :=
          (rightEvalAct_charPoly_one a).symm
    _ = rightEvalAct (R := R) a (charAdjugateTensor a * charPolyTensor a) 1 := by
          rw [charAdjugateTensor_mul_charPolyTensor]
    _ = rightEvalAct (R := R) a (charAdjugateTensor a)
          (rightEvalAct (R := R) a (charPolyTensor a) 1) :=
          rightEvalAct_mul a _ _ 1
    _ = rightEvalAct (R := R) a (charAdjugateTensor a) 0 := by
          rw [rightEvalAct_charPolyTensor_one]
    _ = 0 :=
          rightEvalAct_zero_right a _

/-- Equivalent formulation of the action proof written directly on `(Module.End R M)[X]` via
`rightEvalPolyAct`. -/
theorem aeval_self_charPoly_via_poly (a : Module.End R M) :
    Polynomial.aeval a (charPoly a) = 0 := by
  calc
    Polynomial.aeval a (charPoly a)
      = rightEvalPolyAct (R := R) a
          ((charPoly a).map (algebraMap R (Module.End R M))) 1 :=
          (rightEvalPolyAct_charPoly_one a).symm
    _ = rightEvalPolyAct (R := R) a (charAdjugatePoly a * charPolyElem a) 1 := by
          rw [charAdjugatePoly_mul_charPolyElem]
    _ = rightEvalPolyAct (R := R) a (charAdjugatePoly a)
          (rightEvalPolyAct (R := R) a (charPolyElem a) 1) :=
          rightEvalPolyAct_mul a _ _ 1
    _ = rightEvalPolyAct (R := R) a (charAdjugatePoly a) 0 := by
          rw [rightEvalPolyAct_charPolyElem_one]
    _ = 0 :=
          rightEvalPolyAct_zero_right a _

/-- **Cayley–Hamilton theorem** inside the `R`-subalgebra `R[a] ⊆ Module.End R M`:
evaluating `charPoly a` at `a ∈ R[a]` equals `0` in `Algebra.adjoin R {a}`. -/
theorem aeval_self_charPoly_adjoin (a : Module.End R M) :
    Polynomial.aeval
        (⟨a, Algebra.self_mem_adjoin_singleton R a⟩ :
          Algebra.adjoin R ({a} : Set (Module.End R M)))
        (charPoly a) = 0 := by
  apply Subtype.ext
  have hval :
      (Algebra.adjoin R ({a} : Set (Module.End R M))).val
          (Polynomial.aeval ⟨a, Algebra.self_mem_adjoin_singleton R a⟩ (charPoly a)) =
        Polynomial.aeval a (charPoly a) := by
    simp
  simpa [hval] using aeval_self_charPoly a

/-- **Cayley–Hamilton theorem** for the standard monic characteristic polynomial
`LinearMap.charpoly a = det(X - a)`, deduced from `aeval_self_charPoly` without invoking
`LinearMap.aeval_self_charpoly` or `Matrix.aeval_self_charpoly`. -/
theorem cayley_hamilton (a : Module.End R M) :
    Polynomial.aeval a a.charpoly = 0 := by
  rw [charpoly_eq_neg_one_pow_mul_charPoly, map_mul, aeval_self_charPoly, mul_zero]

/-- **Cayley–Hamilton theorem** for `LinearMap.charpoly a` inside the `R`-subalgebra
`R[a] ⊆ Module.End R M`. -/
theorem cayley_hamilton_adjoin (a : Module.End R M) :
    Polynomial.aeval
        (⟨a, Algebra.self_mem_adjoin_singleton R a⟩ :
          Algebra.adjoin R ({a} : Set (Module.End R M)))
        a.charpoly = 0 := by
  apply Subtype.ext
  have hval :
      (Algebra.adjoin R ({a} : Set (Module.End R M))).val
          (Polynomial.aeval ⟨a, Algebra.self_mem_adjoin_singleton R a⟩ a.charpoly) =
        Polynomial.aeval a a.charpoly := by
    simp
  simpa [hval] using cayley_hamilton a

end CayleyHamiltonProof

section MultivariateGeneralization

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The homogeneous linear pencil `∑ i, f_i ⊗ₜ X_i` in `Module.End R M ⊗[R] MvPolynomial ι R`. -/
noncomputable def mvPencilTensor {ι : Type*} [Fintype ι] (f : ι → Module.End R M) :
    Module.End R M ⊗[R] MvPolynomial ι R :=
  ∑ i : ι, f i ⊗ₜ[R] MvPolynomial.X i

theorem mvPencilTensor_def {ι : Type*} [Fintype ι] (f : ι → Module.End R M) :
    mvPencilTensor f = ∑ i : ι, f i ⊗ₜ[R] MvPolynomial.X i := by
  rfl

variable [Module.Free R M] [Module.Finite R M]

/-- The linear endomorphism pencil `p = ∑ i, f_i X_i` in
`Module.End (MvPolynomial ι R) (MvPolynomial ι R ⊗[R] M)`. -/
noncomputable def mvPencilEnd {ι : Type*} [Fintype ι] (f : ι → Module.End R M) :
    Module.End (MvPolynomial ι R) (MvPolynomial ι R ⊗[R] M) :=
  endTensorAlgEquiv (R := R) (M := M) (MvPolynomial ι R) (mvPencilTensor f)

@[simp]
theorem mvPencilEnd_eq {ι : Type*} [Fintype ι] (f : ι → Module.End R M) :
    mvPencilEnd f =
      ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι R) •
        (f i).baseChange (MvPolynomial ι R) := by
  simp [mvPencilEnd, mvPencilTensor_def]

/-- The determinant polynomial `P = det (∑ i, f_i X_i) ∈ MvPolynomial ι R`. -/
noncomputable def mvPencilDet {ι : Type*} [Fintype ι] (f : ι → Module.End R M) :
    MvPolynomial ι R :=
  LinearMap.det (mvPencilEnd f)

theorem mvPencilDet_def {ι : Type*} [Fintype ι] (f : ι → Module.End R M) :
    mvPencilDet f = LinearMap.det (mvPencilEnd f) := by
  rfl

/-- Multivariate generalization of the Cayley–Hamilton theorem: if endomorphisms `f_i, a_i` of a
finite-rank free `R`-module `M` satisfy `∑ i, f_i * a_i = 0` and the `a_i` commute pairwise, then
evaluating `P = det (∑ i, f_i X_i)` at `(a_i)` yields `0`. -/
theorem mvAevalCommute_mvPencilDet_eq_zero {ι : Type*} [Fintype ι]
    (f a : ι → Module.End R M)
    (hsum : ∑ i : ι, f i * a i = 0)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) :
    mvAevalCommute (R := R) a hcomm (mvPencilDet f) = 0 := by
  let pAdj : Module.End R M ⊗[R] MvPolynomial ι R :=
    (endTensorAlgEquiv (R := R) (M := M) (MvPolynomial ι R)).symm (adjugate (mvPencilEnd f))
  have hpAdj_mul :
      pAdj * mvPencilTensor f = (1 : Module.End R M) ⊗ₜ[R] mvPencilDet f := by
    apply (endTensorAlgEquiv (R := R) (M := M) (MvPolynomial ι R)).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, ← mvPencilEnd, adjugate_mul_self,
      endTensorAlgEquiv_one_tmul, mvPencilDet_def]
  have hact_pencil :
      mvRightEvalAct (R := R) a hcomm (mvPencilTensor f) 1 = 0 := by
    rw [mvPencilTensor_def, mvRightEvalAct_sum]
    simpa using hsum
  calc
    mvAevalCommute (R := R) a hcomm (mvPencilDet f)
      = mvRightEvalAct (R := R) a hcomm ((1 : Module.End R M) ⊗ₜ[R] mvPencilDet f) 1 := by
          simp
    _ = mvRightEvalAct (R := R) a hcomm (pAdj * mvPencilTensor f) 1 := by
          rw [hpAdj_mul]
    _ = mvRightEvalAct (R := R) a hcomm pAdj
          (mvRightEvalAct (R := R) a hcomm (mvPencilTensor f) 1) :=
          mvRightEvalAct_mul a hcomm _ _ 1
    _ = mvRightEvalAct (R := R) a hcomm pAdj 0 := by
          rw [hact_pencil]
    _ = 0 :=
          mvRightEvalAct_zero_right a hcomm _

/-- Finite-tuple (`Fin k`) specialization of `mvAevalCommute_mvPencilDet_eq_zero`: if
`f_1 a_1 + ⋯ + f_k a_k = 0` and `a_1, …, a_k` commute pairwise, then `P(a_1, …, a_k) = 0` for
`P = det (f_1 X_1 + ⋯ + f_k X_k)`. -/
theorem mvAevalCommute_mvPencilDet_fin_eq_zero {k : ℕ}
    (f a : Fin k → Module.End R M)
    (hsum : ∑ i : Fin k, f i * a i = 0)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) :
    mvAevalCommute (R := R) a hcomm (mvPencilDet f) = 0 :=
  mvAevalCommute_mvPencilDet_eq_zero f a hsum hcomm

/-- The bivariate linear endomorphism pencil `p = b X - a Y` in
`Module.End (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R ⊗[R] M)`. -/
noncomputable def bivariatePencilEnd (a b : Module.End R M) :
    Module.End (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R ⊗[R] M) :=
  (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) •
      b.baseChange (MvPolynomial (Fin 2) R) -
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) •
      a.baseChange (MvPolynomial (Fin 2) R)

/-- `bivariatePencilEnd a b` agrees with `mvPencilEnd ![b, -a]`. -/
theorem bivariatePencilEnd_eq_mvPencilEnd (a b : Module.End R M) :
    bivariatePencilEnd a b = mvPencilEnd ![b, -a] := by
  rw [bivariatePencilEnd, mvPencilEnd_eq, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Any two commuting elements `a, b` form a pairwise commuting `Fin 2`-indexed family `![a, b]`. -/
theorem pairwise_commute_pair {A : Type*} [Monoid A] {a b : A} (hab : Commute a b) :
    Pairwise fun i j : Fin 2 ↦ Commute (![a, b] i) (![a, b] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hab
  · exact hab.symm
  · exact absurd rfl hij

/-- Bivariate example: for any two commuting endomorphisms `a` and `b` of a finite-rank free
`R`-module `M`, substituting `a` for `X` and `b` for `Y` in `P = det(b X - a Y)` yields `0`. -/
theorem mvAevalCommute_det_bivariatePencilEnd_eq_zero {a b : Module.End R M}
    (hab : Commute a b) :
    mvAevalCommute (R := R) ![a, b] (pairwise_commute_pair hab)
      (LinearMap.det (bivariatePencilEnd a b)) = 0 := by
  rw [bivariatePencilEnd_eq_mvPencilEnd, ← mvPencilDet_def]
  refine mvAevalCommute_mvPencilDet_eq_zero ![b, -a] ![a, b] ?_ (pairwise_commute_pair hab)
  rw [Fin.sum_univ_two]
  simp [hab.symm.eq]

end MultivariateGeneralization

section NonVacuity

private def matA1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
private def matA2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![0, 2]]
private def matF1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 0], ![2, 1]]
private def matF2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 0], ![-1, -1]]

/-- Non-vacuity witness on the rank-2 free `ℤ`-module `Fin 2 → ℤ`: there exist endomorphisms
`f, a : Fin 2 → Module.End ℤ (Fin 2 → ℤ)` satisfying all hypotheses of
`mvAevalCommute_mvPencilDet_eq_zero` (`∑ i, f i * a i = 0` and `a` pairwise commuting) such that
`f 0 ≠ 0`, `¬ Commute (f 0) (a 0)` (exercising genuine non-commutativity of the coefficient
endomorphisms over a non-field commutative ring), and `mvAevalCommute a _ (mvPencilDet f) = 0`. -/
theorem exists_noncommuting_pencil_witness_int :
    ∃ (f a : Fin 2 → Module.End ℤ (Fin 2 → ℤ))
      (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)),
      (∑ i : Fin 2, f i * a i = 0) ∧
      f 0 ≠ 0 ∧
      ¬ Commute (f 0) (a 0) ∧
      mvAevalCommute (R := ℤ) a hcomm (mvPencilDet f) = 0 := by
  let e : Matrix (Fin 2) (Fin 2) ℤ ≃ₐ[ℤ] Module.End ℤ (Fin 2 → ℤ) := Matrix.toLinAlgEquiv'
  let a₁ : Module.End ℤ (Fin 2 → ℤ) := e matA1
  let a₂ : Module.End ℤ (Fin 2 → ℤ) := e matA2
  let f₁ : Module.End ℤ (Fin 2 → ℤ) := e matF1
  let f₂ : Module.End ℤ (Fin 2 → ℤ) := e matF2
  have ha_comm : Commute a₁ a₂ := by
    change e matA1 * e matA2 = e matA2 * e matA1
    rw [← map_mul, ← map_mul]
    congr 1
    decide
  let hcomm := pairwise_commute_pair ha_comm
  have hsum : ∑ i : Fin 2, (![f₁, f₂] i) * (![a₁, a₂] i) = 0 := by
    rw [Fin.sum_univ_two]
    change e matF1 * e matA1 + e matF2 * e matA2 = 0
    rw [← map_mul, ← map_mul, ← map_add]
    have hmat : matF1 * matA1 + matF2 * matA2 = 0 := by decide
    rw [hmat, map_zero]
  have hf0 : (![f₁, f₂] 0) ≠ 0 := by
    change e matF1 ≠ 0
    rw [← map_zero e]
    intro h0
    have hmat : matF1 = 0 := e.injective h0
    revert hmat
    decide
  have hncomm : ¬ Commute (![f₁, f₂] 0) (![a₁, a₂] 0) := by
    change ¬ Commute (e matF1) (e matA1)
    intro hc
    have hEq : e (matF1 * matA1) = e (matA1 * matF1) := by
      simpa only [map_mul] using hc.eq
    have hmat : matF1 * matA1 = matA1 * matF1 := e.injective hEq
    revert hmat
    decide
  exact ⟨![f₁, f₂], ![a₁, a₂], hcomm, hsum, hf0, hncomm,
    mvAevalCommute_mvPencilDet_eq_zero ![f₁, f₂] ![a₁, a₂] hsum hcomm⟩

end NonVacuity

end Papers.arxiv_2105_09285
