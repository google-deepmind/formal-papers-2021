/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "A Determinantal Identity
   for the Permanent of a Rank 2 Matrix", arXiv:2108.02528, https://arxiv.org/abs/2108.02528.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

import Mathlib.GroupTheory.Perm.Sign

/-!
# Definitions and Canonical Carriers for `arXiv:2108.02528v2`

This module defines the paper-specific matrix constructions, alternating-polynomial predicate,
and Cauchy–Binet minor wrapper for Adam W. Marcus, *"A Determinantal Identity for the Permanent of
a Rank 2 Matrix"* (`arXiv:2108.02528v2`), stated directly on canonical `Mathlib` and `TauCeti`
carriers (`Matrix`, `Matrix.vandermonde`, `MvPolynomial.esymm`, `MvPolynomial.IsSymmetric`,
`TauCeti.alternant`) and accompanied by their evaluation, transpose, evaluation-homomorphism,
homogeneity, and sign-characterization APIs, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_02528.hadamardPowNat`, `Papers.arxiv_2108_02528.hadamardZPow`:
  entrywise Hadamard powers $M_p(i, j) = M(i, j)^p$ for natural and integer exponents.
* `Papers.arxiv_2108_02528.vandermondeProd`, `Papers.arxiv_2108_02528.vandermondePoly`:
  the Vandermonde product $\Delta(\vec{x}) = \prod_{i < j} (x_j - x_i)$ and its universal
  multivariate polynomial version, linked to `Matrix.vandermonde` and `TauCeti.alternant`.
* `Papers.arxiv_2108_02528.IsAlternatingPoly`: sign-equivariance predicate for alternating
  multivariate polynomials, together with equivalence characterizations via all transpositions and
  adjacent transpositions.
* `Papers.arxiv_2108_02528.QMatrix`, `Papers.arxiv_2108_02528.QMatrixPoly`,
  `Papers.arxiv_2108_02528.QHatMatrix`: the $n \times n$ matrices $Q_{\vec{x}}^k$ and the
  $n \times (n + 1)$ matrix $\hat{Q}_{\vec{x}}$.
* `Papers.arxiv_2108_02528.cauchyBinetMinor`: the $(I, J)$-minor $|M|_{I, J}$ indexed by
  equal-cardinality finite subsets in increasing order.

## Source correspondence

* `main.tex` (`arXiv:2108.02528v2`):
  - Section 1 (`main.tex:96–100`): entrywise power matrix $M_p$.
  - Section 2 (`main.tex:185–228`): symmetric/alternating polynomials, $e_k$, $\Delta$.
  - Section 2.2 (`main.tex:280–285`): minor notation $|M|_{I, J}$.
  - Section 3 (`main.tex:349–357, 473–476`): $Q_{\vec{x}}^k$ and $\hat{Q}_{\vec{x}}$.

## Formalization Notes

* E1 (`main.tex:169` vs `main.tex:67, 205`): the paper defines $|\sigma|$ as the number of cycles
  of $\sigma$, whereas the alternating-sign factor $(-1)^{|\pi|}$ in `main.tex:205` must be the
  permutation sign `Equiv.Perm.sign π` (`(-1) ^ (n - #cycles)`).
* E2 (`main.tex:497`): deleting the 1-based $p$-th column ($q = p - 1$ in $0$-based indexing)
  from $\hat{Q}_{\vec{x}}$ yields $(Q_{\vec{x}}^{p-1})^{\mathrm{T}}$ rather than $Q_{\vec{x}}^p$.
-/

public section

namespace Papers.arxiv_2108_02528

open Equiv Equiv.Perm Finset MvPolynomial
open scoped Matrix

/-! ### 1. Entrywise Hadamard Powers -/

section HadamardPow

/-- Entrywise `p`-th Hadamard power $M_p(i, j) = M(i, j)^p$ for natural exponent `p`. -/
def hadamardPowNat {m n R : Type*} [Monoid R] (M : Matrix m n R) (p : ℕ) : Matrix m n R :=
  Matrix.of fun i j ↦ M i j ^ p

theorem hadamardPowNat_def {m n R : Type*} [Monoid R] (M : Matrix m n R) (p : ℕ) :
    hadamardPowNat M p = Matrix.of fun i j ↦ M i j ^ p := by
  rfl

@[simp, grind =]
theorem hadamardPowNat_apply {m n R : Type*} [Monoid R] (M : Matrix m n R) (p : ℕ)
    (i : m) (j : n) : hadamardPowNat M p i j = M i j ^ p := by
  rfl

theorem hadamardPowNat_zero {m n R : Type*} [Monoid R] (M : Matrix m n R) (i : m) (j : n) :
    hadamardPowNat M 0 i j = 1 := by
  rw [hadamardPowNat_apply, pow_zero]

@[simp]
theorem hadamardPowNat_one {m n R : Type*} [Monoid R] (M : Matrix m n R) :
    hadamardPowNat M 1 = M := by
  ext i j
  simp [hadamardPowNat_apply]

@[simp]
theorem hadamardPowNat_transpose {m n R : Type*} [Monoid R] (M : Matrix m n R) (p : ℕ) :
    (hadamardPowNat M p)ᵀ = hadamardPowNat Mᵀ p := by
  rfl

@[simp]
theorem hadamardPowNat_submatrix {m n m' n' R : Type*} [Monoid R] (M : Matrix m n R) (p : ℕ)
    (f : m' → m) (g : n' → n) :
    (hadamardPowNat M p).submatrix f g = hadamardPowNat (M.submatrix f g) p := by
  rfl

theorem map_hadamardPowNat {m n R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (M : Matrix m n R) (p : ℕ) :
    (hadamardPowNat M p).map φ = hadamardPowNat (M.map φ) p := by
  ext i j
  simp [hadamardPowNat_apply]

/-- Entrywise `p`-th Hadamard power $M_p(i, j) = M(i, j)^p$ for integer exponent `p`. -/
def hadamardZPow {m n R : Type*} [DivInvMonoid R] (M : Matrix m n R) (p : ℤ) : Matrix m n R :=
  Matrix.of fun i j ↦ M i j ^ p

theorem hadamardZPow_def {m n R : Type*} [DivInvMonoid R] (M : Matrix m n R) (p : ℤ) :
    hadamardZPow M p = Matrix.of fun i j ↦ M i j ^ p := by
  rfl

@[simp, grind =]
theorem hadamardZPow_apply {m n R : Type*} [DivInvMonoid R] (M : Matrix m n R) (p : ℤ)
    (i : m) (j : n) : hadamardZPow M p i j = M i j ^ p := by
  rfl

@[simp]
theorem hadamardZPow_natCast {m n R : Type*} [DivInvMonoid R] (M : Matrix m n R) (p : ℕ) :
    hadamardZPow M (p : ℤ) = hadamardPowNat M p := by
  ext i j
  simp [hadamardZPow_apply, hadamardPowNat_apply]

@[simp]
theorem hadamardZPow_transpose {m n R : Type*} [DivInvMonoid R] (M : Matrix m n R) (p : ℤ) :
    (hadamardZPow M p)ᵀ = hadamardZPow Mᵀ p := by
  rfl

@[simp]
theorem hadamardZPow_submatrix {m n m' n' R : Type*} [DivInvMonoid R] (M : Matrix m n R) (p : ℤ)
    (f : m' → m) (g : n' → n) :
    (hadamardZPow M p).submatrix f g = hadamardZPow (M.submatrix f g) p := by
  rfl

theorem map_hadamardZPow {m n R S : Type*} [GroupWithZero R] [GroupWithZero S] (φ : R →*₀ S)
    (M : Matrix m n R) (p : ℤ) :
    (hadamardZPow M p).map φ = hadamardZPow (M.map φ) p := by
  ext i j
  simp [hadamardZPow_apply]

end HadamardPow

/-! ### 2. Vandermonde Product and Vandermonde Polynomial -/

section Vandermonde

/-- The Vandermonde product $\Delta(\vec{x}) = \prod_{i < j} (x_j - x_i)$ for `x : Fin n → R`. -/
def vandermondeProd {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)

theorem vandermondeProd_def {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    vandermondeProd x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rfl

/-- Connection to Mathlib's `Matrix.vandermonde` determinant. -/
theorem det_vandermonde_eq_vandermondeProd {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (Matrix.vandermonde x).det = vandermondeProd x := by
  rw [vandermondeProd_def, Matrix.det_vandermonde]

@[simp]
theorem vandermondeProd_fin_zero {R : Type*} [CommRing R] (x : Fin 0 → R) :
    vandermondeProd x = 1 := by
  simp [vandermondeProd_def]

@[simp]
theorem vandermondeProd_fin_one {R : Type*} [CommRing R] (x : Fin 1 → R) :
    vandermondeProd x = 1 := by
  rw [vandermondeProd_def, Fin.prod_univ_one]
  exact Finset.prod_empty

theorem vandermondeProd_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : Fin n → R) : φ (vandermondeProd x) = vandermondeProd (fun i ↦ φ (x i)) := by
  simp [vandermondeProd_def, map_prod]

/-- The universal multivariate Vandermonde polynomial $\Delta(X_0, \dots, X_{n-1})$ in
`MvPolynomial (Fin n) R`. -/
noncomputable def vandermondePoly (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

theorem vandermondePoly_def (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly n R =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i) := by
  rfl

/-- Identification with `TauCeti.alternant` for exponents `0, 1, ..., n - 1`. -/
theorem vandermondePoly_eq_alternant (n : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly n R = TauCeti.alternant (Fin n) R (fun j ↦ (j : ℕ)) := by
  rw [vandermondePoly_def, ← TauCeti.alternant_fin_val_eq_vandermonde n]

@[simp]
theorem eval_vandermondePoly {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    MvPolynomial.eval x (vandermondePoly n R) = vandermondeProd x := by
  simp [vandermondePoly_def, vandermondeProd_def, map_prod]

@[simp]
theorem aeval_vandermondePoly {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : Fin n → S) :
    MvPolynomial.aeval x (vandermondePoly n R) = vandermondeProd x := by
  simp [vandermondePoly_def, vandermondeProd_def, map_prod]

@[simp]
theorem rename_vandermondePoly {n : ℕ} {R : Type*} [CommRing R] (e : Equiv.Perm (Fin n)) :
    MvPolynomial.rename e (vandermondePoly n R) = Equiv.Perm.sign e • vandermondePoly n R := by
  rw [vandermondePoly_eq_alternant, TauCeti.rename_alternant]

theorem isHomogeneous_vandermondePoly (n : ℕ) (R : Type*) [CommRing R] :
    (vandermondePoly n R).IsHomogeneous (∑ i : Fin n, (i : ℕ)) := by
  rw [vandermondePoly_eq_alternant]
  exact TauCeti.isHomogeneous_alternant _

theorem vandermondePoly_ne_zero (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    vandermondePoly n R ≠ 0 := by
  rw [vandermondePoly_eq_alternant]
  exact TauCeti.alternant_ne_zero_of_injective Fin.val_injective

theorem degreeOf_vandermondePoly_le (n : ℕ) (R : Type*) [CommRing R] (k : Fin n) :
    (vandermondePoly n R).degreeOf k ≤ n - 1 := by
  have hk_pair : ∀ (i j : Fin n),
      ((MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) R).degreeOf k) ≤
        if k = i ∨ k = j then 1 else 0 := fun i j ↦ by
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hm' := Finset.mem_of_subset
      (MvPolynomial.support_sub (Fin n) (MvPolynomial.X j : MvPolynomial (Fin n) R)
        (MvPolynomial.X i))
      hm
    rcases Finset.mem_union.mp hm' with hXj | hXi
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hXj
      split_ifs at hXj with h
      · subst h
        by_cases hkj : k = j
        · simp [hkj]
        · rw [Finsupp.single_eq_of_ne hkj]
          simp
      · contradiction
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hXi
      split_ifs at hXi with h
      · subst h
        by_cases hki : k = i
        · simp [hki]
        · rw [Finsupp.single_eq_of_ne hki]
          simp
      · contradiction
  rw [vandermondePoly_def]
  have hprod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) R)).degreeOf k ≤
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) R).degreeOf k := by
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ MvPolynomial.degreeOf_prod_le _ _ _
  refine hprod.trans ?_
  have hbound :
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) R).degreeOf k) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (if k = i ∨ k = j then 1 else 0) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hk_pair i j
  refine hbound.trans ?_
  have hle :
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (if k = i ∨ k = j then (1 : ℕ) else 0)) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          ((if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs <;> omega
  refine hle.trans ?_
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, (if k = i then (1 : ℕ) else 0)) =
      (Finset.Ioi k).card := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik.symm]
    · intro hk'
      exact False.elim (hk' (Finset.mem_univ k))
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (if k = j then (1 : ℕ) else 0)) =
      (Finset.Iio k).card := by
    have hsplit : ∀ i : Fin n,
        (∑ j ∈ Finset.Ioi i, (if k = j then (1 : ℕ) else 0)) =
          if i < k then 1 else 0 := fun i ↦ by
      by_cases hik : i < k
      · simp only [ite_true, hik]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [hjk.symm]
        · intro hk'
          exact False.elim (hk' (Finset.mem_Ioi.mpr hik))
      · simp only [ite_false, hik]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : i < j := Finset.mem_Ioi.mp hj
        have hne : k ≠ j := fun h ↦ hik (h ▸ hlt)
        simp [hne]
    simp_rw [hsplit]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext i
    simp [Finset.mem_Iio]
  rw [h1, h2]
  have hdisj : Disjoint (Finset.Ioi k) (Finset.Iio k) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Ioi] at hj1
    rw [Finset.mem_Iio] at hj2
    exact absurd (hj1.trans hj2) (lt_irrefl k)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hsub : Finset.Ioi k ∪ Finset.Iio k ⊆ Finset.univ.erase k := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rcases Finset.mem_union.mp hj with hgt | hlt
    · exact (Finset.mem_Ioi.mp hgt).ne'
    · exact (Finset.mem_Iio.mp hlt).ne
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at hcard

theorem degreeOf_vandermondePoly (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] (k : Fin n) :
    (vandermondePoly n R).degreeOf k = n - 1 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    refine le_antisymm (degreeOf_vandermondePoly_le (m + 1) R k) ?_
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
    let d : Fin (m + 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Fin.val ∘ τ)
    have hcoeff : (vandermondePoly (m + 1) R).coeff d = ((Equiv.Perm.sign τ : ℤ) : R) := by
      rw [vandermondePoly_eq_alternant]
      exact TauCeti.coeff_alternant_of_injective Fin.val_injective τ
    have hne : ((Equiv.Perm.sign τ : ℤ) : R) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    have hsupp : d ∈ (vandermondePoly (m + 1) R).support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ hne)
    have hle := MvPolynomial.le_degreeOf_of_mem_support k hsupp
    simpa [d, τ] using hle

end Vandermonde

/-! ### 3. Alternating Multivariate Polynomials -/

section Alternating

/-- A multivariate polynomial $p \in R[x_1, \dots, x_n]$ is **alternating** if renaming variables
by any permutation $\pi$ scales $p$ by the permutation sign `Equiv.Perm.sign π`. -/
def IsAlternatingPoly {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (f : MvPolynomial σ R) : Prop :=
  ∀ e : Equiv.Perm σ, MvPolynomial.rename e f = Equiv.Perm.sign e • f

theorem isAlternatingPoly_def {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (f : MvPolynomial σ R) :
    IsAlternatingPoly f ↔ ∀ e : Equiv.Perm σ, MvPolynomial.rename e f = Equiv.Perm.sign e • f :=
  Iff.rfl

@[simp, grind =]
theorem isAlternatingPoly_iff {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (f : MvPolynomial σ R) :
    IsAlternatingPoly f ↔ ∀ e : Equiv.Perm σ, MvPolynomial.rename e f = Equiv.Perm.sign e • f :=
  Iff.rfl

/-- Characterization of alternating polynomials by all transpositions `swap i j` (`i ≠ j`). -/
theorem isAlternatingPoly_iff_forall_swap {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (f : MvPolynomial σ R) :
    IsAlternatingPoly f ↔
      ∀ i j : σ, i ≠ j → MvPolynomial.rename (Equiv.swap i j) f = -f := by
  refine ⟨fun hf i j hij ↦ ?_, fun hswap e ↦ ?_⟩
  · simpa [Equiv.Perm.sign_swap hij] using hf (Equiv.swap i j)
  · induction e using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul g i j hij ih =>
      rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, ih, Units.smul_def,
        map_zsmul, hswap i j hij, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij,
        Units.smul_def, Units.val_mul, Units.val_neg, Units.val_one, zsmul_neg, mul_zsmul,
        neg_one_zsmul]

/-- Characterization of alternating polynomials on `Fin (m + 1)` by adjacent transpositions
`swap i.castSucc i.succ`. -/
theorem isAlternatingPoly_iff_forall_swap_succ {m : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin (m + 1)) R) :
    IsAlternatingPoly f ↔
      ∀ i : Fin m, MvPolynomial.rename (Equiv.swap i.castSucc i.succ) f = -f := by
  refine ⟨fun hf i ↦ ?_, fun hadj e ↦ ?_⟩
  · have hne : i.castSucc ≠ i.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    simpa [Equiv.Perm.sign_swap hne] using hf (Equiv.swap i.castSucc i.succ)
  · let M : Submonoid (Equiv.Perm (Fin (m + 1))) :=
      { carrier := { π | MvPolynomial.rename π f = Equiv.Perm.sign π • f }
        one_mem' := by simp
        mul_mem' := by
          intro π₁ π₂ h₁ h₂
          change MvPolynomial.rename (π₁ * π₂) f = Equiv.Perm.sign (π₁ * π₂) • f
          rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, h₂, Units.smul_def,
            map_zsmul, h₁, ← Units.smul_def, Equiv.Perm.sign_mul, mul_comm π₁.sign π₂.sign,
            mul_smul, Units.smul_def] }
    have hle : Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) ≤ M := by
      rw [Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      have hne : i.castSucc ≠ i.succ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      change MvPolynomial.rename (Equiv.swap i.castSucc i.succ) f =
        Equiv.Perm.sign (Equiv.swap i.castSucc i.succ) • f
      rw [hadj i, Equiv.Perm.sign_swap hne, Units.neg_smul, one_smul]
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
    exact hle (Submonoid.mem_top e)

theorem isAlternatingPoly_vandermondePoly (n : ℕ) (R : Type*) [CommRing R] :
    IsAlternatingPoly (vandermondePoly n R) := fun e ↦ rename_vandermondePoly e

theorem IsAlternatingPoly.add {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    {f g : MvPolynomial σ R} (hf : IsAlternatingPoly f) (hg : IsAlternatingPoly g) :
    IsAlternatingPoly (f + g) := fun e ↦ by
  rw [map_add, hf e, hg e, smul_add]

theorem IsAlternatingPoly.neg {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    {f : MvPolynomial σ R} (hf : IsAlternatingPoly f) : IsAlternatingPoly (-f) := fun e ↦ by
  rw [map_neg, hf e, smul_neg]

theorem IsAlternatingPoly.mul_isSymmetric {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] {f t : MvPolynomial σ R} (hf : IsAlternatingPoly f) (ht : t.IsSymmetric) :
    IsAlternatingPoly (f * t) := fun e ↦ by
  rw [map_mul, hf e, ht e, smul_mul_assoc]

theorem isAlternatingPoly_alternant {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (α : σ → ℕ) : IsAlternatingPoly (TauCeti.alternant σ R α) := fun e ↦
  TauCeti.rename_alternant e α

end Alternating

/-! ### 4. The $Q_{\vec{x}}^k$ and $\hat{Q}_{\vec{x}}$ Matrices -/

section QMatrices

/-- The $n \times n$ matrix $Q_{\vec{x}}^k$ indexed by `i j : Fin n`:
$Q_{\vec{x}}^k(i, j) = x_j^{i+1}$ if $k \le i$ and $x_j^i$ if $i < k$. -/
def QMatrix {n : ℕ} {R : Type*} [Monoid R] (x : Fin n → R) (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if k ≤ (i : ℕ) then x j ^ ((i : ℕ) + 1) else x j ^ (i : ℕ)

theorem QMatrix_def {n : ℕ} {R : Type*} [Monoid R] (x : Fin n → R) (k : ℕ) :
    QMatrix x k =
      Matrix.of fun (i j : Fin n) ↦
        if k ≤ (i : ℕ) then x j ^ ((i : ℕ) + 1) else x j ^ (i : ℕ) := by
  rfl

@[simp, grind =]
theorem QMatrix_apply {n : ℕ} {R : Type*} [Monoid R] (x : Fin n → R) (k : ℕ) (i j : Fin n) :
    QMatrix x k i j = if k ≤ (i : ℕ) then x j ^ ((i : ℕ) + 1) else x j ^ (i : ℕ) := by
  rfl

theorem QMatrix_eq_vandermonde_transpose_of_le {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    {k : ℕ} (hk : n ≤ k) :
    QMatrix x k = (Matrix.vandermonde x)ᵀ := by
  ext i j
  have hi : ¬ k ≤ (i : ℕ) := by omega
  simp [QMatrix_apply, hi, Matrix.vandermonde_apply]

theorem QMatrix_map {n : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (x : Fin n → R) (k : ℕ) :
    (QMatrix x k).map φ = QMatrix (fun j ↦ φ (x j)) k := by
  ext i j
  simp only [Matrix.map_apply, QMatrix_apply]
  split_ifs <;> simp

/-- Universal polynomial matrix $Q_{\vec{X}}^k$ over `MvPolynomial (Fin n) R`. -/
noncomputable def QMatrixPoly (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  QMatrix MvPolynomial.X k

theorem QMatrixPoly_def (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) :
    QMatrixPoly n R k = QMatrix MvPolynomial.X k := by
  rfl

@[simp, grind =]
theorem QMatrixPoly_apply (n : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) (i j : Fin n) :
    QMatrixPoly n R k i j =
      if k ≤ (i : ℕ) then MvPolynomial.X j ^ ((i : ℕ) + 1) else MvPolynomial.X j ^ (i : ℕ) := by
  rfl

theorem det_QMatrixPoly_eq_alternant (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    (QMatrixPoly n R k).det =
      TauCeti.alternant (Fin n) R (fun i : Fin n ↦ if k ≤ (i : ℕ) then (i : ℕ) + 1 else i) := by
  rw [← Matrix.det_transpose, TauCeti.alternant_def]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, QMatrixPoly_apply, Matrix.of_apply]
  split_ifs <;> rfl

theorem det_QMatrix_eq_eval_det_QMatrixPoly {n : ℕ} {R : Type*} [CommRing R]
    (x : Fin n → R) (k : ℕ) :
    (QMatrix x k).det = MvPolynomial.eval x (QMatrixPoly n R k).det := by
  have hmap : (QMatrixPoly n R k).map (MvPolynomial.eval x) = QMatrix x k := by
    ext i j
    simp only [Matrix.map_apply, QMatrixPoly_apply, QMatrix_apply]
    split_ifs <;> simp
  rw [← hmap, show (QMatrixPoly n R k).map (MvPolynomial.eval x) =
    (MvPolynomial.eval x).mapMatrix (QMatrixPoly n R k) from rfl, RingHom.map_det]

/-- The $n \times (n + 1)$ Vandermonde-type matrix $\hat{Q}_{\vec{x}}$ with entries
$\hat{Q}_{\vec{x}}(i, j) = x_i^j$ (`0 ≤ j ≤ n`). -/
def QHatMatrix {n : ℕ} {R : Type*} [Monoid R] (x : Fin n → R) :
    Matrix (Fin n) (Fin (n + 1)) R :=
  Matrix.of fun (i : Fin n) (j : Fin (n + 1)) ↦ x i ^ (j : ℕ)

theorem QHatMatrix_def {n : ℕ} {R : Type*} [Monoid R] (x : Fin n → R) :
    QHatMatrix x = Matrix.of fun (i : Fin n) (j : Fin (n + 1)) ↦ x i ^ (j : ℕ) := by
  rfl

@[simp, grind =]
theorem QHatMatrix_apply {n : ℕ} {R : Type*} [Monoid R] (x : Fin n → R)
    (i : Fin n) (j : Fin (n + 1)) : QHatMatrix x i j = x i ^ (j : ℕ) := by
  rfl

/-- Deleting column `q : Fin (n + 1)` from $\hat{Q}_{\vec{x}}$ yields
$(Q_{\vec{x}}^q)^{\mathrm{T}}$. -/
theorem QHatMatrix_submatrix_succAbove_eq_QMatrix_transpose {n : ℕ} {R : Type*} [Monoid R]
    (x : Fin n → R) (q : Fin (n + 1)) :
    (QHatMatrix x).submatrix id q.succAbove = (QMatrix x q.1)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, QHatMatrix_apply, Matrix.transpose_apply,
    QMatrix_apply]
  rcases lt_or_ge j.castSucc q with hlt | hle
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have hnot : ¬ (q : ℕ) ≤ (j : ℕ) := by
      rw [Fin.lt_def, Fin.val_castSucc] at hlt
      omega
    simp [hnot]
  · rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have hle' : (q : ℕ) ≤ (j : ℕ) := by
      rw [Fin.le_def, Fin.val_castSucc] at hle
      exact hle
    simp [hle']

end QMatrices

/-! ### 5. Cauchy–Binet Submatrix Minors -/

section Minors

/-- The $(I, J)$-minor $|M|_{I, J} = \det[M(I, J)]$, formed by taking the elements of `I` and `J`
in strictly increasing order via `Finset.orderEmbOfFin`. -/
def cauchyBinetMinor {m n k : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) : R :=
  (M.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det

theorem cauchyBinetMinor_def {m n k : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) :
    cauchyBinetMinor M I J hI hJ =
      (M.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
  rfl

@[simp]
theorem cauchyBinetMinor_univ {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    cauchyBinetMinor M Finset.univ Finset.univ (Finset.card_fin n) (Finset.card_fin n) =
      M.det := by
  have heq : ⇑((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) = id :=
    (Finset.orderEmbOfFin_unique (Finset.card_fin n)
      (fun x ↦ Finset.mem_univ x) strictMono_id).symm
  rw [cauchyBinetMinor_def, heq, Matrix.submatrix_id_id]

@[simp]
theorem cauchyBinetMinor_transpose {m n k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) R) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hI : I.card = k) (hJ : J.card = k) :
    cauchyBinetMinor Mᵀ J I hJ hI = cauchyBinetMinor M I J hI hJ := by
  rw [cauchyBinetMinor_def, cauchyBinetMinor_def, ← Matrix.det_transpose,
    Matrix.transpose_submatrix, Matrix.transpose_transpose]

end Minors

end Papers.arxiv_2108_02528
