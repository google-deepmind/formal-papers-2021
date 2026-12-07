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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Base-change endomorphism algebra isomorphisms and right-evaluation left actions

This module formalizes the two core algebraic ingredients of Alexey Muranov, *Proof of
Cayley-Hamilton theorem using polynomials over the algebra of module endomorphisms*
(`arXiv:2105.09285v2`):

1. **Canonical base-change algebra isomorphisms** (Sections 1, 2, 4):
   For a finite-rank free `R`-module `M` and any commutative `R`-algebra `S`,
   `S ⊗[R] Module.End R M ≃ₐ[S] Module.End S (S ⊗[R] M)` and
   `Module.End R M ⊗[R] S ≃ₐ[R] Module.End S (S ⊗[R] M)`, specializing to
   `(Module.End R M)[X] ≃ₐ[R] Module.End R[X] (R[X] ⊗[R] M)` for `S = R[X]` and to
   `Module.End R M ⊗[R] MvPolynomial ι R ≃ₐ[R] Module.End S (S ⊗[R] M)` for
   `S = MvPolynomial ι R`.
2. **Univariate left action `◁ₐ`** (Section 3):
   For any `R`-algebra `A` and `a : A`, the `R`-algebra homomorphism
   `A ⊗[R] R[X] →ₐ[R] Module.End R A` defined by `(f ⊗ₜ 1) ◁ₐ g = f * g` and
   `(1 ⊗ₜ X) ◁ₐ g = g * a`, inducing a left `A ⊗[R] R[X]`-module structure on `A`.
3. **Multivariate evaluation and left action** (Section 4):
   For any pairwise commuting family `a : ι → A` in an `R`-algebra `A`, the canonical evaluation
   `mvAevalCommute a hcomm : MvPolynomial ι R →ₐ[R] A` and the `R`-algebra homomorphism
   `A ⊗[R] MvPolynomial ι R →ₐ[R] Module.End R A` sending `f ⊗ₜ 1` to left multiplication by `f`
   and `1 ⊗ₜ X i` to right multiplication by `a i`.

## Main declarations

* `Papers.arxiv_2105_09285.endBaseChangeAlgEquiv`
* `Papers.arxiv_2105_09285.endTensorAlgEquiv`
* `Papers.arxiv_2105_09285.endPolyAlgEquiv`
* `Papers.arxiv_2105_09285.rightEvalActionHom`
* `Papers.arxiv_2105_09285.rightEvalModule`
* `Papers.arxiv_2105_09285.rightEvalAct`
* `Papers.arxiv_2105_09285.rightEvalPolyActionHom`
* `Papers.arxiv_2105_09285.rightEvalPolyModule`
* `Papers.arxiv_2105_09285.rightEvalPolyAct`
* `Papers.arxiv_2105_09285.mvAevalCommute`
* `Papers.arxiv_2105_09285.mvRightEvalActionHom`
* `Papers.arxiv_2105_09285.mvRightEvalModule`
* `Papers.arxiv_2105_09285.mvRightEvalAct`

## Source correspondence

Corresponds to Sections 1–4 (`paper_2021-poCHtupotaome.tex`, lines 90–97, 130–145, 192–239,
252–280) of `arXiv:2105.09285v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_09285

open scoped TensorProduct Polynomial

universe u v w

section BaseChangeEnd

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Canonical `S`-algebra isomorphism `S ⊗[R] Module.End R M ≃ₐ[S] Module.End S (S ⊗[R] M)`
for a finite-rank free `R`-module `M` and a commutative `R`-algebra `S`. -/
noncomputable def endBaseChangeAlgEquiv (S : Type w) [CommRing S] [Algebra R S] :
    S ⊗[R] Module.End R M ≃ₐ[S] Module.End S (S ⊗[R] M) := by
  let e : S ⊗[R] Module.End R M ≃ₗ[S] Module.End S (S ⊗[R] M) :=
    (TensorProduct.isBaseChange R M S).end.equiv
  have he_tmul : ∀ (s : S) (f : Module.End R M), e (s ⊗ₜ[R] f) = s • f.baseChange S := by
    intro s f
    ext m
    change (e (s ⊗ₜ[R] f)) (1 ⊗ₜ[R] m) = (s • f.baseChange S) (1 ⊗ₜ[R] m)
    rw [show e (s ⊗ₜ[R] f) = s • (TensorProduct.isBaseChange R M S).endHom f from
      (TensorProduct.isBaseChange R M S).end.equiv_tmul s f]
    simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul]
    congr 1
    exact (TensorProduct.isBaseChange R M S).endHom_comp_apply f m
  refine AlgEquiv.ofLinearEquiv e ?_ ?_
  · rw [Algebra.TensorProduct.one_def, he_tmul, one_smul]
    ext m
    simp
  · intro x y
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]
    | tmul s₁ f₁ =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
      | tmul s₂ f₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, he_tmul, he_tmul, he_tmul]
        apply TensorProduct.AlgebraTensorModule.ext
        intro s m
        simp [mul_smul, smul_comm s₁ s₂, mul_apply_eq_comp]

@[simp]
theorem endBaseChangeAlgEquiv_tmul (S : Type w) [CommRing S] [Algebra R S]
    (s : S) (f : Module.End R M) :
    endBaseChangeAlgEquiv (R := R) (M := M) S (s ⊗ₜ[R] f) = s • f.baseChange S := by
  ext m
  change ((TensorProduct.isBaseChange R M S).end.equiv (s ⊗ₜ[R] f)) (1 ⊗ₜ[R] m) =
    (s • f.baseChange S) (1 ⊗ₜ[R] m)
  rw [IsBaseChange.equiv_tmul]
  simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul]
  congr 1
  exact (TensorProduct.isBaseChange R M S).endHom_comp_apply f m

/-- Canonical `R`-algebra isomorphism `Module.End R M ⊗[R] S ≃ₐ[R] Module.End S (S ⊗[R] M)`
for a finite-rank free `R`-module `M` and a commutative `R`-algebra `S`. -/
noncomputable def endTensorAlgEquiv (S : Type w) [CommRing S] [Algebra R S] :
    Module.End R M ⊗[R] S ≃ₐ[R] Module.End S (S ⊗[R] M) :=
  (Algebra.TensorProduct.comm R (Module.End R M) S).trans
    ((endBaseChangeAlgEquiv (R := R) (M := M) S).restrictScalars R)

@[simp]
theorem endTensorAlgEquiv_tmul (S : Type w) [CommRing S] [Algebra R S]
    (f : Module.End R M) (s : S) :
    endTensorAlgEquiv (R := R) (M := M) S (f ⊗ₜ[R] s) = s • f.baseChange S := by
  simp [endTensorAlgEquiv]

/-- Under `endTensorAlgEquiv S`, `f ⊗ₜ 1` maps to `f.baseChange S`. -/
theorem endTensorAlgEquiv_tmul_one (S : Type w) [CommRing S] [Algebra R S]
    (f : Module.End R M) :
    endTensorAlgEquiv (R := R) (M := M) S (f ⊗ₜ[R] 1) = f.baseChange S := by
  simp

/-- Under `endTensorAlgEquiv S`, `1 ⊗ₜ s` maps to scalar multiplication by `s` on `S ⊗[R] M`. -/
theorem endTensorAlgEquiv_one_tmul (S : Type w) [CommRing S] [Algebra R S] (s : S) :
    endTensorAlgEquiv (R := R) (M := M) S (1 ⊗ₜ[R] s) =
      algebraMap S (Module.End S (S ⊗[R] M)) s := by
  rw [endTensorAlgEquiv_tmul]
  ext m
  simp

/-- Canonical `R`-algebra isomorphism `(Module.End R M)[X] ≃ₐ[R] Module.End R[X] (R[X] ⊗[R] M)`
combining `polyEquivTensor` with `endTensorAlgEquiv R[X]`. -/
noncomputable def endPolyAlgEquiv :
    (Module.End R M)[X] ≃ₐ[R] Module.End R[X] (R[X] ⊗[R] M) :=
  (polyEquivTensor R (Module.End R M)).trans (endTensorAlgEquiv (R := R) (M := M) R[X])

theorem endPolyAlgEquiv_def (p : (Module.End R M)[X]) :
    endPolyAlgEquiv (R := R) (M := M) p =
      endTensorAlgEquiv (R := R) (M := M) R[X] (polyEquivTensor R (Module.End R M) p) := by
  rfl

@[simp]
theorem endPolyAlgEquiv_C (f : Module.End R M) :
    endPolyAlgEquiv (R := R) (M := M) (Polynomial.C f) = f.baseChange R[X] := by
  simp [endPolyAlgEquiv, polyEquivTensor_apply]

@[simp]
theorem endPolyAlgEquiv_X :
    endPolyAlgEquiv (R := R) (M := M) Polynomial.X =
      algebraMap R[X] (Module.End R[X] (R[X] ⊗[R] M)) Polynomial.X := by
  rw [endPolyAlgEquiv, AlgEquiv.trans_apply, polyEquivTensor_apply, Polynomial.eval₂_X,
    endTensorAlgEquiv_one_tmul]

@[simp]
theorem endPolyAlgEquiv_map_algebraMap (q : R[X]) :
    endPolyAlgEquiv (R := R) (M := M) (q.map (algebraMap R (Module.End R M))) =
      algebraMap R[X] (Module.End R[X] (R[X] ⊗[R] M)) q := by
  have h1 :
      polyEquivTensor R (Module.End R M) (q.map (algebraMap R (Module.End R M))) =
        1 ⊗ₜ[R] q := by
    apply (polyEquivTensor R (Module.End R M)).symm.injective
    rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]
  rw [endPolyAlgEquiv, AlgEquiv.trans_apply, h1, endTensorAlgEquiv_one_tmul]

end BaseChangeEnd

section UnivariateAction

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

private lemma commute_lmul_mulRight (f a : A) :
    Commute (Algebra.lmul R A f) (LinearMap.mulRight R a) := by
  ext g
  simp [mul_assoc]

private lemma commute_lmul_aeval_mulRight (f a : A) (p : R[X]) :
    Commute (Algebra.lmul R A f) (Polynomial.aeval (LinearMap.mulRight R a) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial]
    have hpow : Commute (Algebra.lmul R A f) (LinearMap.mulRight R a ^ n) :=
      (commute_lmul_mulRight f a).pow_right n
    have hcalg : Commute (Algebra.lmul R A f) (algebraMap R (Module.End R A) r) :=
      (Algebra.commutes r (Algebra.lmul R A f)).symm
    exact hcalg.mul_right hpow

/-- For an element `a` of an `R`-algebra `A`, the `R`-algebra homomorphism
`A ⊗[R] R[X] →ₐ[R] Module.End R A` sending `f ⊗ₜ 1` to left multiplication by `f` and `1 ⊗ₜ X`
to right multiplication by `a`. -/
noncomputable def rightEvalActionHom (a : A) : A ⊗[R] R[X] →ₐ[R] Module.End R A :=
  Algebra.TensorProduct.lift
    (Algebra.lmul R A)
    (Polynomial.aeval (LinearMap.mulRight R a))
    (commute_lmul_aeval_mulRight (R := R) (A := A) · a ·)

/-- The left `A ⊗[R] R[X]`-module structure on `A` determined by `a : A` via left multiplication
by `A` and right evaluation at `a`. -/
@[instance_reducible]
noncomputable def rightEvalModule (a : A) : Module (A ⊗[R] R[X]) A :=
  Module.compHom A (rightEvalActionHom (R := R) a).toRingHom

/-- The binary left action `p ◁ₐ g` of `A ⊗[R] R[X]` on `A` associated to `a : A`. -/
noncomputable def rightEvalAct (a : A) (p : A ⊗[R] R[X]) (g : A) : A :=
  rightEvalActionHom (R := R) a p g

theorem rightEvalAct_def (a : A) (p : A ⊗[R] R[X]) (g : A) :
    rightEvalAct (R := R) a p g = rightEvalActionHom (R := R) a p g := by
  rfl

private lemma mulRight_pow_apply (a g : A) (n : ℕ) :
    (LinearMap.mulRight R a ^ n) g = g * a ^ n := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, LinearMap.mulRight_apply, ih, pow_succ', mul_assoc]

private lemma aeval_mulRight_apply (a g : A) (q : R[X]) :
    Polynomial.aeval (LinearMap.mulRight R a) q g = g * Polynomial.aeval a q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, mul_add]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply, mulRight_pow_apply, Algebra.smul_def, ← mul_assoc,
      Algebra.commutes, mul_assoc]

@[simp]
theorem rightEvalAct_tmul (a f : A) (q : R[X]) (g : A) :
    rightEvalAct (R := R) a (f ⊗ₜ[R] q) g = f * g * Polynomial.aeval a q := by
  rw [rightEvalAct_def, rightEvalActionHom, Algebra.TensorProduct.lift_tmul,
    mul_apply_eq_comp, aeval_mulRight_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
    mul_assoc]

/-- Acting by `f ⊗ₜ 1` multiplies on the left by `f`. -/
theorem rightEvalAct_tmul_one (a f g : A) :
    rightEvalAct (R := R) a (f ⊗ₜ[R] (1 : R[X])) g = f * g := by
  simp

/-- Acting by `1 ⊗ₜ X` multiplies on the right by `a`. -/
theorem rightEvalAct_one_tmul_X (a g : A) :
    rightEvalAct (R := R) a ((1 : A) ⊗ₜ[R] Polynomial.X) g = g * a := by
  simp

/-- Acting by `1 ⊗ₜ q` multiplies on the right by `Polynomial.aeval a q`. -/
theorem rightEvalAct_one_tmul (a : A) (q : R[X]) (g : A) :
    rightEvalAct (R := R) a ((1 : A) ⊗ₜ[R] q) g = g * Polynomial.aeval a q := by
  simp

@[simp]
theorem rightEvalAct_mul (a : A) (p q : A ⊗[R] R[X]) (g : A) :
    rightEvalAct (R := R) a (p * q) g =
      rightEvalAct (R := R) a p (rightEvalAct (R := R) a q g) := by
  simp [rightEvalAct_def, map_mul]

@[simp]
theorem rightEvalAct_add (a : A) (p q : A ⊗[R] R[X]) (g : A) :
    rightEvalAct (R := R) a (p + q) g =
      rightEvalAct (R := R) a p g + rightEvalAct (R := R) a q g := by
  simp [rightEvalAct_def, map_add]

@[simp]
theorem rightEvalAct_sub (a : A) (p q : A ⊗[R] R[X]) (g : A) :
    rightEvalAct (R := R) a (p - q) g =
      rightEvalAct (R := R) a p g - rightEvalAct (R := R) a q g := by
  simp [rightEvalAct_def, map_sub]

@[simp]
theorem rightEvalAct_smul (a : A) (r : R) (p : A ⊗[R] R[X]) (g : A) :
    rightEvalAct (R := R) a (r • p) g = r • rightEvalAct (R := R) a p g := by
  simp [rightEvalAct_def, map_smul]

@[simp]
theorem rightEvalAct_zero_right (a : A) (p : A ⊗[R] R[X]) :
    rightEvalAct (R := R) a p 0 = 0 := by
  simp [rightEvalAct_def]

@[simp]
theorem rightEvalAct_one_left (a g : A) :
    rightEvalAct (R := R) a 1 g = g := by
  simp [rightEvalAct_def]

/-- The `R`-algebra homomorphism `A[X] →ₐ[R] Module.End R A` induced by `rightEvalActionHom`
across `polyEquivTensor R A`. -/
noncomputable def rightEvalPolyActionHom (a : A) : A[X] →ₐ[R] Module.End R A :=
  (rightEvalActionHom (R := R) a).comp (polyEquivTensor R A).toAlgHom

/-- The left `A[X]`-module structure on `A` determined by `a : A`. -/
@[instance_reducible]
noncomputable def rightEvalPolyModule (a : A) : Module A[X] A :=
  Module.compHom A (rightEvalPolyActionHom (R := R) a).toRingHom

/-- The univariate left action `p ◁ₐ g` written directly on `A[X]` via `polyEquivTensor`. -/
noncomputable def rightEvalPolyAct (a : A) (p : A[X]) (g : A) : A :=
  rightEvalAct (R := R) a (polyEquivTensor R A p) g

theorem rightEvalPolyAct_def (a : A) (p : A[X]) (g : A) :
    rightEvalPolyAct (R := R) a p g = rightEvalAct (R := R) a (polyEquivTensor R A p) g := by
  rfl

@[simp]
theorem rightEvalPolyActionHom_apply (a : A) (p : A[X]) (g : A) :
    rightEvalPolyActionHom (R := R) a p g = rightEvalPolyAct (R := R) a p g := by
  rfl

@[simp]
theorem rightEvalPolyAct_C (a f g : A) :
    rightEvalPolyAct (R := R) a (Polynomial.C f) g = f * g := by
  simp [rightEvalPolyAct_def, polyEquivTensor_apply]

@[simp]
theorem rightEvalPolyAct_X (a g : A) :
    rightEvalPolyAct (R := R) a Polynomial.X g = g * a := by
  simp [rightEvalPolyAct_def, polyEquivTensor_apply]

@[simp]
theorem rightEvalPolyAct_monomial (a f g : A) (k : ℕ) :
    rightEvalPolyAct (R := R) a (Polynomial.monomial k f) g = f * g * a ^ k := by
  rw [rightEvalPolyAct_def]
  have hmon :
      polyEquivTensor R A (Polynomial.monomial k f) = f ⊗ₜ[R] (Polynomial.X ^ k : R[X]) := by
    apply (polyEquivTensor R A).symm.injective
    rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hmon, rightEvalAct_tmul, map_pow, Polynomial.aeval_X]

@[simp]
theorem rightEvalPolyAct_mul (a : A) (p q : A[X]) (g : A) :
    rightEvalPolyAct (R := R) a (p * q) g =
      rightEvalPolyAct (R := R) a p (rightEvalPolyAct (R := R) a q g) := by
  simp [rightEvalPolyAct_def, map_mul]

@[simp]
theorem rightEvalPolyAct_add (a : A) (p q : A[X]) (g : A) :
    rightEvalPolyAct (R := R) a (p + q) g =
      rightEvalPolyAct (R := R) a p g + rightEvalPolyAct (R := R) a q g := by
  simp [rightEvalPolyAct_def, map_add]

@[simp]
theorem rightEvalPolyAct_sub (a : A) (p q : A[X]) (g : A) :
    rightEvalPolyAct (R := R) a (p - q) g =
      rightEvalPolyAct (R := R) a p g - rightEvalPolyAct (R := R) a q g := by
  simp [rightEvalPolyAct_def, map_sub]

@[simp]
theorem rightEvalPolyAct_zero_right (a : A) (p : A[X]) :
    rightEvalPolyAct (R := R) a p 0 = 0 := by
  simp [rightEvalPolyAct_def]

@[simp]
theorem rightEvalPolyAct_map_algebraMap (a : A) (q : R[X]) (g : A) :
    rightEvalPolyAct (R := R) a (q.map (algebraMap R A)) g = g * Polynomial.aeval a q := by
  rw [rightEvalPolyAct_def]
  have hmap : polyEquivTensor R A (q.map (algebraMap R A)) = (1 : A) ⊗ₜ[R] q := by
    apply (polyEquivTensor R A).symm.injective
    rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]
  rw [hmap, rightEvalAct_tmul, one_mul]

/-- Explicit right-evaluation expansion of `p ◁ₐ g` for `p ∈ A[X]`:
`(∑ f_k X^k) ◁ₐ g = ∑ f_k g a^k`. -/
theorem rightEvalPolyAct_eq_sum (a : A) (p : A[X]) (g : A) :
    rightEvalPolyAct (R := R) a p g = p.sum fun k f ↦ f * g * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [rightEvalPolyAct_add, hp, hq, Polynomial.sum_add_index]
    · intro _; simp
    · intro _ _ _; simp [add_mul]
  | monomial k f =>
    rw [rightEvalPolyAct_monomial, Polynomial.sum_monomial_index]
    simp

/-- Evaluating `p ◁ₐ 1` yields right substitution `∑ f_k a^k`. -/
theorem rightEvalPolyAct_one (a : A) (p : A[X]) :
    rightEvalPolyAct (R := R) a p 1 = p.sum fun k f ↦ f * a ^ k := by
  simpa using rightEvalPolyAct_eq_sum (R := R) a p 1

end UnivariateAction

section MultivariateAction

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

private lemma commute_of_pairwise {ι : Type*} {a : ι → A}
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) (i j : ι) :
    Commute (a i) (a j) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Commute.refl _
  · exact hcomm hij

private lemma isMulCommutative_adjoin_range {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) :
    IsMulCommutative (Algebra.adjoin R (Set.range a)) := by
  refine Algebra.isMulCommutative_adjoin R ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact hcomm fun hij ↦ hne (congrArg a hij)

/-- Canonical evaluation `MvPolynomial ι R →ₐ[R] A` at a pairwise commuting family `a : ι → A`
in a (possibly non-commutative) `R`-algebra `A`, factored through the commutative subalgebra
`Algebra.adjoin R (Set.range a)`. -/
noncomputable def mvAevalCommute {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) : MvPolynomial ι R →ₐ[R] A :=
  let S := Algebra.adjoin R (Set.range a)
  have : IsMulCommutative S := isMulCommutative_adjoin_range (R := R) a hcomm
  let _ : CommRing S :=
    { (inferInstance : Ring S) with mul_comm := fun x y ↦ IsMulCommutative.is_comm.comm x y }
  let g : ι → S := fun i ↦ ⟨a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  S.val.comp (MvPolynomial.aeval g)

/-- `mvAevalCommute` maps constants `MvPolynomial.C r` to `algebraMap R A r`. -/
theorem mvAevalCommute_C {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) (r : R) :
    mvAevalCommute (R := R) a hcomm (MvPolynomial.C r) = algebraMap R A r := by
  simp

@[simp]
theorem mvAevalCommute_X {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) (i : ι) :
    mvAevalCommute (R := R) a hcomm (MvPolynomial.X i) = a i := by
  unfold mvAevalCommute
  simp

/-- Every value of `mvAevalCommute a hcomm` lies in the subalgebra `R[a_i : i ∈ ι]`. -/
theorem mvAevalCommute_mem_adjoin {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) (P : MvPolynomial ι R) :
    mvAevalCommute (R := R) a hcomm P ∈ Algebra.adjoin R (Set.range a) := by
  unfold mvAevalCommute
  exact Subtype.prop _

/-- Uniqueness of `mvAevalCommute`: any `R`-algebra homomorphism sending `X i` to `a i` agrees
with `mvAevalCommute a hcomm`. -/
theorem mvAevalCommute_unique {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (φ : MvPolynomial ι R →ₐ[R] A) (hφ : ∀ i, φ (MvPolynomial.X i) = a i) :
    φ = mvAevalCommute (R := R) a hcomm := by
  apply AlgHom.ext
  intro P
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, hφ]

/-- Over a commutative `R`-algebra `B`, `mvAevalCommute` agrees with `MvPolynomial.aeval`. -/
theorem mvAevalCommute_eq_aeval {B : Type*} [CommRing B] [Algebra R B] {ι : Type*}
    (a : ι → B) (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) :
    mvAevalCommute (R := R) a hcomm = MvPolynomial.aeval a :=
  (mvAevalCommute_unique (R := R) a hcomm (MvPolynomial.aeval a) (fun i ↦ by simp)).symm

private lemma commute_mulRight_of_commute {a b : A} (h : Commute a b) :
    Commute (LinearMap.mulRight R a) (LinearMap.mulRight R b) := by
  ext g
  simp [mul_assoc, h.eq]

private lemma pairwise_commute_mulRight {ι : Type*} {a : ι → A}
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) :
    Pairwise fun i j ↦ Commute (LinearMap.mulRight R (a i)) (LinearMap.mulRight R (a j)) :=
  fun _ _ hij ↦ commute_mulRight_of_commute (R := R) (hcomm hij)

private lemma commute_lmul_mvAeval_mulRight {ι : Type*} (f : A) (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) (P : MvPolynomial ι R) :
    Commute (Algebra.lmul R A f)
      (mvAevalCommute (R := R) (fun i ↦ LinearMap.mulRight R (a i))
        (pairwise_commute_mulRight (R := R) hcomm) P) := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (mvAevalCommute_mem_adjoin (R := R) (fun i ↦ LinearMap.mulRight R (a i))
      (pairwise_commute_mulRight (R := R) hcomm) P) ?_
  rintro _ ⟨i, rfl⟩
  exact commute_lmul_mulRight (R := R) f (a i)

/-- For a pairwise commuting family `a : ι → A` in an `R`-algebra `A`, the `R`-algebra
homomorphism `A ⊗[R] MvPolynomial ι R →ₐ[R] Module.End R A` sending `f ⊗ₜ 1` to left
multiplication by `f` and `1 ⊗ₜ X i` to right multiplication by `a i`. -/
noncomputable def mvRightEvalActionHom {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) :
    A ⊗[R] MvPolynomial ι R →ₐ[R] Module.End R A :=
  Algebra.TensorProduct.lift
    (Algebra.lmul R A)
    (mvAevalCommute (R := R) (fun i ↦ LinearMap.mulRight R (a i))
      (pairwise_commute_mulRight (R := R) hcomm))
    (commute_lmul_mvAeval_mulRight (R := R) · a hcomm ·)

/-- The left `A ⊗[R] MvPolynomial ι R`-module structure on `A` determined by a pairwise commuting
family `a : ι → A`. -/
@[instance_reducible]
noncomputable def mvRightEvalModule {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) :
    Module (A ⊗[R] MvPolynomial ι R) A :=
  Module.compHom A (mvRightEvalActionHom (R := R) a hcomm).toRingHom

/-- The multivariate left action of `A ⊗[R] MvPolynomial ι R` on `A` associated to a pairwise
commuting family `a : ι → A`. -/
noncomputable def mvRightEvalAct {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) (p : A ⊗[R] MvPolynomial ι R) (g : A) : A :=
  mvRightEvalActionHom (R := R) a hcomm p g

theorem mvRightEvalAct_def {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (p : A ⊗[R] MvPolynomial ι R) (g : A) :
    mvRightEvalAct (R := R) a hcomm p g = mvRightEvalActionHom (R := R) a hcomm p g := by
  rfl

private lemma mvAeval_mulRight_apply {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j)) (P : MvPolynomial ι R) (g : A) :
    mvAevalCommute (R := R) (fun i ↦ LinearMap.mulRight R (a i))
      (pairwise_commute_mulRight (R := R) hcomm) P g =
      g * mvAevalCommute (R := R) a hcomm P := by
  induction P using MvPolynomial.induction_on generalizing g with
  | C r =>
    simp [Module.algebraMap_end_apply, Algebra.smul_def, Algebra.commutes]
  | add p q hp hq =>
    simp [map_add, hp, hq, mul_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, mul_apply_eq_comp, mvAevalCommute_X, LinearMap.mulRight_apply,
      hp, mvAevalCommute_X, mul_assoc]
    have hcomm_pi : Commute (a i) (mvAevalCommute (R := R) a hcomm p) :=
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute
        (mvAevalCommute_mem_adjoin (R := R) a hcomm p)
        (by rintro _ ⟨j, rfl⟩; exact commute_of_pairwise hcomm i j)
    rw [hcomm_pi.eq]

@[simp]
theorem mvRightEvalAct_tmul {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (f : A) (P : MvPolynomial ι R) (g : A) :
    mvRightEvalAct (R := R) a hcomm (f ⊗ₜ[R] P) g =
      f * g * mvAevalCommute (R := R) a hcomm P := by
  rw [mvRightEvalAct_def, mvRightEvalActionHom, Algebra.TensorProduct.lift_tmul,
    mul_apply_eq_comp, mvAeval_mulRight_apply (R := R) a hcomm, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', mul_assoc]

/-- Acting by `f ⊗ₜ 1` multiplies on the left by `f`. -/
theorem mvRightEvalAct_tmul_one {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (f g : A) :
    mvRightEvalAct (R := R) a hcomm (f ⊗ₜ[R] (1 : MvPolynomial ι R)) g = f * g := by
  simp

/-- Acting by `1 ⊗ₜ X i` multiplies on the right by `a i`. -/
theorem mvRightEvalAct_one_tmul_X {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (i : ι) (g : A) :
    mvRightEvalAct (R := R) a hcomm ((1 : A) ⊗ₜ[R] MvPolynomial.X i) g = g * a i := by
  simp

/-- Acting by `1 ⊗ₜ P` multiplies on the right by `mvAevalCommute a hcomm P`. -/
theorem mvRightEvalAct_one_tmul {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (P : MvPolynomial ι R) (g : A) :
    mvRightEvalAct (R := R) a hcomm ((1 : A) ⊗ₜ[R] P) g =
      g * mvAevalCommute (R := R) a hcomm P := by
  simp

@[simp]
theorem mvRightEvalAct_mul {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (p q : A ⊗[R] MvPolynomial ι R) (g : A) :
    mvRightEvalAct (R := R) a hcomm (p * q) g =
      mvRightEvalAct (R := R) a hcomm p (mvRightEvalAct (R := R) a hcomm q g) := by
  simp [mvRightEvalAct_def, map_mul]

@[simp]
theorem mvRightEvalAct_add {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (p q : A ⊗[R] MvPolynomial ι R) (g : A) :
    mvRightEvalAct (R := R) a hcomm (p + q) g =
      mvRightEvalAct (R := R) a hcomm p g + mvRightEvalAct (R := R) a hcomm q g := by
  simp [mvRightEvalAct_def, map_add]

@[simp]
theorem mvRightEvalAct_sub {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (p q : A ⊗[R] MvPolynomial ι R) (g : A) :
    mvRightEvalAct (R := R) a hcomm (p - q) g =
      mvRightEvalAct (R := R) a hcomm p g - mvRightEvalAct (R := R) a hcomm q g := by
  simp [mvRightEvalAct_def, map_sub]

@[simp]
theorem mvRightEvalAct_zero_right {ι : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (p : A ⊗[R] MvPolynomial ι R) :
    mvRightEvalAct (R := R) a hcomm p 0 = 0 := by
  simp [mvRightEvalAct_def]

@[simp]
theorem mvRightEvalAct_sum {ι κ : Type*} (a : ι → A)
    (hcomm : Pairwise fun i j ↦ Commute (a i) (a j))
    (s : Finset κ) (p : κ → A ⊗[R] MvPolynomial ι R) (g : A) :
    mvRightEvalAct (R := R) a hcomm (∑ k ∈ s, p k) g =
      ∑ k ∈ s, mvRightEvalAct (R := R) a hcomm (p k) g := by
  simp [mvRightEvalAct_def, map_sum]

end MultivariateAction

end Papers.arxiv_2105_09285
