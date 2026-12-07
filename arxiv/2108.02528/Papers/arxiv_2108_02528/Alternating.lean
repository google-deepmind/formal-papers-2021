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

public import PaperLib.Analysis.TotalPositivity.Basic
public import Papers.arxiv_2108_02528.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Alternating Polynomial Factorization and Cauchy–Binet Minors (`arXiv:2108.02528v2`)

This module formalizes Section 2 (symmetric and alternating polynomial preliminaries, Lemma 2 on
Vandermonde factorization of alternating polynomials, and Theorem 3 on Cauchy–Binet minors together
with its $k = 1$ and $k = n$ specializations) from Adam W. Marcus, *"A Determinantal Identity for
the Permanent of a Rank 2 Matrix"* (`arXiv:2108.02528v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_02528.isSymmetric_iff_forall_swap_succ`,
  `Papers.arxiv_2108_02528.eval_eq_zero_of_isAlternatingPoly`,
  `Papers.arxiv_2108_02528.eval_esymm_zero`,
  `Papers.arxiv_2108_02528.eval_esymm_eq_sum_powersetCard`,
  `Papers.arxiv_2108_02528.eval_esymm_of_gt`,
  `Papers.arxiv_2108_02528.eval_psum_eq_sum_pow`:
  adjacent-transposition characterization of symmetric polynomials, vanishing of alternating
  polynomials on repeated coordinates, and evaluation formulas for $e_k$ and $p_k$.
* `Papers.arxiv_2108_02528.exists_isSymmetric_mul_vandermondePoly_of_isAlternatingPoly`,
  `Papers.arxiv_2108_02528.exists_isSymmetric_mul_vandermondePoly`:
  every alternating polynomial factors as $\Delta \cdot t$ for a symmetric polynomial $t$.
* `Papers.arxiv_2108_02528.cauchyBinetMinor_mul`,
  `Papers.arxiv_2108_02528.cauchyBinetMinor_mul_powersetCard`,
  `Papers.arxiv_2108_02528.cauchyBinetMinor_mul_singleton`,
  `Papers.arxiv_2108_02528.cauchyBinetMinor_mul_univ`:
  the Cauchy–Binet minor identity and its $k = 1$ and $m = n = p = k$ specializations.

## Source correspondence

* `main.tex` (`arXiv:2108.02528v2`):
  - Section 2.1 (`main.tex:185–223`): symmetric/alternating preliminaries, $e_k$, $p_k$.
  - Section 2.1, Lemma 2 (``, `main.tex:231–272`): Vandermonde factorization.
  - Section 2.2, Theorem 3 (``, `main.tex:289–307`): Cauchy–Binet and $k = 1, n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_02528

open Equiv Equiv.Perm Finset MvPolynomial
open scoped Matrix

/-! ### 1. Symmetric and Alternating Polynomial Preliminaries -/

section Preliminaries

/-- A multivariate polynomial in $m + 1$ variables is symmetric if and only if it is invariant
under every adjacent transposition $(i, i + 1)$. -/
theorem isSymmetric_iff_forall_swap_succ {m : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin (m + 1)) R) :
    f.IsSymmetric ↔
      ∀ i : Fin m, MvPolynomial.rename (Equiv.swap i.castSucc i.succ) f = f := by
  refine ⟨fun hf i ↦ hf (Equiv.swap i.castSucc i.succ), fun hadj e ↦ ?_⟩
  let M : Submonoid (Equiv.Perm (Fin (m + 1))) :=
    { carrier := { π | MvPolynomial.rename π f = f }
      one_mem' := by simp
      mul_mem' := by
        intro π₁ π₂ h₁ h₂
        change MvPolynomial.rename (π₁ * π₂) f = f
        rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, h₂, h₁] }
  have hle : Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) ≤ M := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hadj i
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
  exact hle (Submonoid.mem_top e)

/-- Evaluating an alternating polynomial at a tuple with two equal entries in distinct positions
yields zero whenever $2 \neq 0$ and the ring has no zero divisors. -/
theorem eval_eq_zero_of_isAlternatingPoly {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) {f : MvPolynomial σ R}
    (hf : IsAlternatingPoly f) {x : σ → R} {i j : σ} (hij : i ≠ j) (hx : x i = x j) :
    MvPolynomial.eval x f = 0 := by
  have hcomp : x ∘ Equiv.swap i j = x := by
    funext k
    by_cases hki : k = i
    · simp [hki, hx]
    · by_cases hkj : k = j
      · simp [hkj, hx]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hren : MvPolynomial.rename (Equiv.swap i j) f = -f :=
    (isAlternatingPoly_iff_forall_swap f).mp hf i j hij
  have heval : MvPolynomial.eval x f = -MvPolynomial.eval x f := by
    have h := congrArg (MvPolynomial.eval x) hren
    rwa [MvPolynomial.eval_rename, hcomp, map_neg] at h
  have htwo : (2 : R) * MvPolynomial.eval x f = 0 := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact heval
  exact (mul_eq_zero.mp htwo).resolve_left h2

/-- Evaluation of the degree-$0$ elementary symmetric polynomial $e_0(\vec{x}) = 1$. -/
theorem eval_esymm_zero {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R 0) = 1 := by
  simp

/-- Evaluation of the $k$-th elementary symmetric polynomial as a sum over $k$-subsets of
`Fin n`. -/
theorem eval_esymm_eq_sum_powersetCard {n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R k) =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ S, x i := by
  simp [MvPolynomial.esymm, map_sum, map_prod]

/-- Vanishing of the $k$-th elementary symmetric polynomial in $n$ variables when $n < k$. -/
theorem eval_esymm_of_gt {n k : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) (hk : n < k) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R k) = 0 := by
  rw [eval_esymm_eq_sum_powersetCard]
  have hemp : Finset.powersetCard k (Finset.univ : Finset (Fin n)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hk)
  simp [hemp]

/-- Evaluation of the $k$-th power-sum symmetric polynomial $p_k(\vec{x}) = \sum_i x_i^k$. -/
theorem eval_psum_eq_sum_pow {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.psum (Fin n) R k) = ∑ i : Fin n, x i ^ k := by
  simp [MvPolynomial.psum, map_sum]

end Preliminaries

/-! ### 2. Vandermonde Factorization of Alternating Polynomials (`lem:alternate`) -/

section VandermondeFactorization

/-- Inductive decomposition of the Vandermonde polynomial in $m + 1$ variables into the product of
$\prod_{j} (X_{j+1} - X_0)$ and the Vandermonde polynomial in the remaining $m$ variables. -/
private theorem vandermondePoly_succ (m : ℕ) (R : Type*) [CommRing R] :
    vandermondePoly (m + 1) R =
      (∏ j : Fin m, (MvPolynomial.X j.succ - MvPolynomial.X 0)) *
        MvPolynomial.rename Fin.succ (vandermondePoly m R) := by
  rw [vandermondePoly_def, vandermondePoly_def, Fin.prod_univ_succ]
  congr 1
  · have hIoi0 : Finset.Ioi (0 : Fin (m + 1)) =
        (Finset.univ : Finset (Fin m)).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and]
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp
      · simp [Fin.succ_pos]
    rw [hIoi0, Finset.prod_map]
    rfl
  · rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    have hIoiSucc : Finset.Ioi i.succ =
        (Finset.Ioi i).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp
      · simp [Fin.succ_lt_succ_iff]
    rw [hIoiSucc, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp

/-- Over an integral domain, if a univariate polynomial vanishes at pairwise distinct elements
indexed by a finite set `s`, then $\prod_{i \in s} (C(r_i) - X)$ divides it. -/
private theorem prod_C_sub_X_dvd_of_isRoot {ι S : Type*} [CommRing S] [IsDomain S]
    {r : ι → S} (hr : Function.Injective r) {P : Polynomial S} (s : Finset ι)
    (hroot : ∀ i ∈ s, P.IsRoot (r i)) :
    (∏ i ∈ s, (Polynomial.C (r i) - Polynomial.X)) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    obtain ⟨Q, hQ⟩ := ih (fun i hi ↦ hroot i (Finset.mem_insert_of_mem hi))
    have ha_root : P.eval (r a) = 0 := hroot a (Finset.mem_insert_self a t)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha_root
    have hprod_ne : (∏ i ∈ t, (Polynomial.C (r i) - Polynomial.X).eval (r a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      have hne : r i ≠ r a := fun h ↦ hat (hr h ▸ hi)
      exact sub_ne_zero.mpr hne
    have hQ_root : Polynomial.IsRoot Q (r a) := (mul_eq_zero.mp ha_root).resolve_left hprod_ne
    have hdvd : Polynomial.C (r a) - Polynomial.X ∣ Q := by
      have h1 : Polynomial.X - Polynomial.C (r a) ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ_root
      simpa [neg_sub] using neg_dvd.mpr h1
    obtain ⟨Q', rfl⟩ := hdvd
    refine ⟨Q', ?_⟩
    rw [Finset.prod_insert hat, hQ]
    ring

/-- Compatibility of `MvPolynomial.finSuccEquiv` with permutations fixing `0`. -/
private theorem finSuccEquiv_rename_decomposeFin_zero {m : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin m)) (h : MvPolynomial (Fin (m + 1)) R) :
    MvPolynomial.finSuccEquiv R m
        (MvPolynomial.rename (Equiv.Perm.decomposeFin.symm (0, σ)) h) =
      (MvPolynomial.finSuccEquiv R m h).map (MvPolynomial.rename σ).toRingHom := by
  have hext :
      (MvPolynomial.finSuccEquiv R m).toRingEquiv.toRingHom.comp
          (MvPolynomial.rename (Equiv.Perm.decomposeFin.symm (0, σ))).toRingHom =
        (Polynomial.mapRingHom (MvPolynomial.rename σ).toRingHom).comp
          (MvPolynomial.finSuccEquiv R m).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun hext h

/-- Inductive divisibility step: over an integral domain with $2 \neq 0$, every alternating
polynomial is divisible by the Vandermonde polynomial. -/
private theorem exists_mul_vandermondePoly_of_isAlternatingPoly {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) {f : MvPolynomial (Fin n) R}
    (hf : IsAlternatingPoly f) :
    ∃ t : MvPolynomial (Fin n) R, f = vandermondePoly n R * t := by
  induction n with
  | zero =>
    refine ⟨f, ?_⟩
    simp [vandermondePoly_def]
  | succ m ih =>
    let e := MvPolynomial.finSuccEquiv R m
    have hroot : ∀ j : Fin m, (e f).IsRoot (MvPolynomial.X j) := by
      intro j
      change Polynomial.eval (MvPolynomial.X j) (MvPolynomial.finSuccEquiv R m f) = 0
      rw [← MvPolynomial.finSuccEquiv'_zero, MvPolynomial.polynomial_eval_finSuccEquiv']
      let φ : Fin (m + 1) → MvPolynomial (Fin m) R :=
        Fin.insertNth 0 (MvPolynomial.X j) MvPolynomial.X
      change MvPolynomial.aeval φ f = 0
      have h0j : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      have hφ_eq : φ 0 = φ j.succ := by
        simp [φ]
      have hcomp : φ ∘ Equiv.swap 0 j.succ = φ := by
        funext k
        by_cases hk0 : k = 0
        · simp [hk0, hφ_eq]
        · by_cases hkj : k = j.succ
          · simp [hkj, hφ_eq]
          · simp [Equiv.swap_apply_of_ne_of_ne hk0 hkj]
      have hren : MvPolynomial.rename (Equiv.swap 0 j.succ) f = -f :=
        (isAlternatingPoly_iff_forall_swap f).mp hf 0 j.succ h0j
      have haeval : MvPolynomial.aeval φ f = -MvPolynomial.aeval φ f := by
        have h := congrArg (MvPolynomial.aeval φ) hren
        rwa [MvPolynomial.aeval_rename, hcomp, map_neg] at h
      have htwo : MvPolynomial.C (2 : R) * MvPolynomial.aeval φ f = 0 := by
        rw [map_ofNat, two_mul, add_eq_zero_iff_eq_neg]
        exact haeval
      have hC2 : (MvPolynomial.C (2 : R) : MvPolynomial (Fin m) R) ≠ 0 :=
        MvPolynomial.C_ne_zero.mpr h2
      exact (mul_eq_zero.mp htwo).resolve_left hC2
    have hdvd_poly :
        (∏ j : Fin m, (Polynomial.C (MvPolynomial.X j) - Polynomial.X)) ∣ e f :=
      prod_C_sub_X_dvd_of_isRoot MvPolynomial.X_injective Finset.univ (fun j _ ↦ hroot j)
    obtain ⟨H, hH⟩ := hdvd_poly
    let P₀ : MvPolynomial (Fin (m + 1)) R :=
      ∏ j : Fin m, (MvPolynomial.X j.succ - MvPolynomial.X 0)
    have heP₀ : e P₀ = ∏ j : Fin m, (Polynomial.C (MvPolynomial.X j) - Polynomial.X) := by
      simp [e, P₀, map_prod, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero]
    let h : MvPolynomial (Fin (m + 1)) R := e.symm H
    have hf_eq : f = P₀ * h := by
      apply e.injective
      rw [map_mul, heP₀, hH]
      simp [h]
    have hP₀_ne : P₀ ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      have hj0 : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
      exact sub_ne_zero.mpr fun hX ↦ hj0 (MvPolynomial.X_injective hX)
    have hh_alt : ∀ σ : Equiv.Perm (Fin m),
        MvPolynomial.rename (Equiv.Perm.decomposeFin.symm (0, σ)) h =
          Equiv.Perm.sign σ • h := by
      intro σ
      let σ' : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (0, σ)
      have hP₀_fix : MvPolynomial.rename σ' P₀ = P₀ := by
        simp only [P₀, σ', map_prod, map_sub, MvPolynomial.rename_X,
          Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
          Equiv.Perm.decomposeFin_symm_apply_zero]
        exact Equiv.prod_comp σ (fun k : Fin m ↦ MvPolynomial.X k.succ - MvPolynomial.X 0)
      have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
        simp [σ']
      have h1 : P₀ * MvPolynomial.rename σ' h = P₀ * (Equiv.Perm.sign σ • h) := by
        calc
          P₀ * MvPolynomial.rename σ' h
              = MvPolynomial.rename σ' (P₀ * h) := by rw [map_mul, hP₀_fix]
          _ = MvPolynomial.rename σ' f := by rw [← hf_eq]
          _ = Equiv.Perm.sign σ' • f := (isAlternatingPoly_iff f).mp hf σ'
          _ = Equiv.Perm.sign σ • (P₀ * h) := by rw [hsign, hf_eq]
          _ = P₀ * (Equiv.Perm.sign σ • h) := by rw [mul_smul_comm]
      exact mul_left_cancel₀ hP₀_ne h1
    have hcoeff_alt : ∀ d : ℕ, IsAlternatingPoly ((e h).coeff d) := by
      intro d
      rw [isAlternatingPoly_iff]
      intro σ
      have hmap := finSuccEquiv_rename_decomposeFin_zero σ h
      have hcoeff := congrArg (fun P ↦ P.coeff d) hmap
      simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hcoeff
      dsimp only [e]
      rw [← hcoeff, hh_alt σ]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    have hcoeff_div : ∀ d : ℕ, ∃ q : MvPolynomial (Fin m) R,
        (e h).coeff d = vandermondePoly m R * q := fun d ↦ ih (hcoeff_alt d)
    choose q hq using hcoeff_div
    let Q : Polynomial (MvPolynomial (Fin m) R) :=
      ∑ d ∈ (e h).support, Polynomial.monomial d (q d)
    have heh : e h = Polynomial.C (vandermondePoly m R) * Q := by
      conv_lhs => rw [Polynomial.as_sum_support (e h)]
      simp only [Q, Finset.mul_sum, Polynomial.C_mul_monomial]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hq d]
    have he_succ : e (MvPolynomial.rename Fin.succ (vandermondePoly m R)) =
        Polynomial.C (vandermondePoly m R) := by
      dsimp only [e]
      rw [← MvPolynomial.finSuccEquiv'_zero]
      exact MvPolynomial.finSuccEquiv'_rename_succAbove 0 (vandermondePoly m R)
    let t : MvPolynomial (Fin (m + 1)) R := e.symm Q
    have hh_eq : h = MvPolynomial.rename Fin.succ (vandermondePoly m R) * t := by
      apply e.injective
      rw [map_mul, he_succ, heh]
      simp [t]
    refine ⟨t, ?_⟩
    rw [hf_eq, hh_eq, ← mul_assoc, ← vandermondePoly_succ]

/-- Every alternating polynomial over an integral domain with $2 \neq 0$ factors as the product of
the Vandermonde polynomial and a symmetric polynomial. -/
theorem exists_isSymmetric_mul_vandermondePoly_of_isAlternatingPoly {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) {f : MvPolynomial (Fin n) R}
    (hf : IsAlternatingPoly f) :
    ∃ t : MvPolynomial (Fin n) R, t.IsSymmetric ∧ f = vandermondePoly n R * t := by
  obtain ⟨t, ht⟩ := exists_mul_vandermondePoly_of_isAlternatingPoly h2 hf
  refine ⟨t, fun σ ↦ ?_, ht⟩
  have hvan_ne : vandermondePoly n R ≠ 0 := vandermondePoly_ne_zero n R
  have hren := congrArg (MvPolynomial.rename σ) ht
  rw [(isAlternatingPoly_iff f).mp hf σ, map_mul, rename_vandermondePoly, ht,
    smul_mul_assoc] at hren
  have h1 := congrArg (fun p ↦ (Equiv.Perm.sign σ)⁻¹ • p) hren
  simp only [inv_smul_smul] at h1
  exact (mul_left_cancel₀ hvan_ne h1).symm

/-- Characteristic-zero specialization of Vandermonde factorization for alternating polynomials,
covering $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$ directly. -/
theorem exists_isSymmetric_mul_vandermondePoly {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] [CharZero R] {f : MvPolynomial (Fin n) R}
    (hf : IsAlternatingPoly f) :
    ∃ t : MvPolynomial (Fin n) R, t.IsSymmetric ∧ f = vandermondePoly n R * t :=
  exists_isSymmetric_mul_vandermondePoly_of_isAlternatingPoly two_ne_zero hf

end VandermondeFactorization

/-! ### 3. Cauchy–Binet Theorem (`thm:cb`) and Specializations -/

section CauchyBinet

/-- **Cauchy–Binet minor formula**: the $(I, J)$-minor of $A B$ equals the sum over all
$k$-element subsets $K \subseteq \mathrm{Fin}\, n$ of the product of the $(I, K)$-minor of $A$ and
the $(K, J)$-minor of $B$. -/
theorem cauchyBinetMinor_mul {m n p k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R)
    (I : Finset (Fin m)) (J : Finset (Fin p)) (hI : I.card = k) (hJ : J.card = k) :
    cauchyBinetMinor (A * B) I J hI hJ =
      ∑ K : {K : Finset (Fin n) // K.card = k},
        cauchyBinetMinor A I K.1 hI K.2 * cauchyBinetMinor B K.1 J K.2 hJ := by
  simp only [cauchyBinetMinor_def]
  exact Matrix.det_submatrix_mul_eq_sum_powersetCard A B (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)

/-- Cauchy–Binet minor formula indexed explicitly over `(Finset.powersetCard k Finset.univ).attach`
matching $\binom{[n]}{k}$. -/
theorem cauchyBinetMinor_mul_powersetCard {m n p k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R)
    (I : Finset (Fin m)) (J : Finset (Fin p)) (hI : I.card = k) (hJ : J.card = k) :
    cauchyBinetMinor (A * B) I J hI hJ =
      ∑ K ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
        cauchyBinetMinor A I K.1 hI (Finset.mem_powersetCard_univ.mp K.2) *
          cauchyBinetMinor B K.1 J (Finset.mem_powersetCard_univ.mp K.2) hJ := by
  rw [cauchyBinetMinor_mul, ← Finset.univ_eq_attach]
  let e : {K : Finset (Fin n) // K.card = k} ≃
      {K : Finset (Fin n) // K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))} :=
    ⟨fun K ↦ ⟨K.1, Finset.mem_powersetCard_univ.mpr K.2⟩,
      fun K ↦ ⟨K.1, Finset.mem_powersetCard_univ.mp K.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- A $1 \times 1$ minor on singleton row and column sets equals the corresponding matrix entry. -/
@[simp]
theorem cauchyBinetMinor_singleton {m n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    cauchyBinetMinor M {i} {j} (Finset.card_singleton i) (Finset.card_singleton j) = M i j := by
  rw [cauchyBinetMinor_def, Matrix.det_fin_one]
  have hi : ({i} : Finset (Fin m)).orderEmbOfFin (Finset.card_singleton i) 0 = i :=
    Finset.mem_singleton.mp
      (Finset.orderEmbOfFin_mem ({i} : Finset (Fin m)) (Finset.card_singleton i) 0)
  have hj : ({j} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton j) 0 = j :=
    Finset.mem_singleton.mp
      (Finset.orderEmbOfFin_mem ({j} : Finset (Fin n)) (Finset.card_singleton j) 0)
  simp [hi, hj]

/-- Order-$1$ specialization of Cauchy–Binet (`k = 1`), recovering the entrywise formula for
matrix multiplication $(A B)_{i, j} = \sum_r A_{i, r} B_{r, j}$. -/
theorem cauchyBinetMinor_mul_singleton {m n p : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R)
    (i : Fin m) (j : Fin p) :
    cauchyBinetMinor (A * B) {i} {j} (Finset.card_singleton i) (Finset.card_singleton j) =
      ∑ r : Fin n, A i r * B r j := by
  rw [cauchyBinetMinor_mul]
  let e : Fin n ≃ {K : Finset (Fin n) // K.card = 1} :=
    { toFun := fun r ↦ ⟨{r}, Finset.card_singleton r⟩
      invFun := fun K ↦ (K.1.orderEmbOfFin K.2) 0
      left_inv := fun r ↦
        Finset.mem_singleton.mp
          (Finset.orderEmbOfFin_mem ({r} : Finset (Fin n)) (Finset.card_singleton r) 0)
      right_inv := fun ⟨K, hK⟩ ↦ by
        apply Subtype.ext
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hK
        have ha : ({a} : Finset (Fin n)).orderEmbOfFin hK 0 = a :=
          Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({a} : Finset (Fin n)) hK 0)
        simp [ha] }
  symm
  refine Fintype.sum_equiv e _ _ fun r ↦ ?_
  simp [e]

/-- Full-size specialization of Cauchy–Binet (`m = n = p = k`), recovering multiplicativity of the
determinant $\det(A B) = \det A \cdot \det B$. -/
theorem cauchyBinetMinor_mul_univ {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    cauchyBinetMinor (A * B) Finset.univ Finset.univ (Finset.card_fin n) (Finset.card_fin n) =
      A.det * B.det := by
  rw [cauchyBinetMinor_mul]
  let u₀ : {K : Finset (Fin n) // K.card = n} := ⟨Finset.univ, Finset.card_fin n⟩
  have huniq : ∀ x : {K : Finset (Fin n) // K.card = n}, x = u₀ := by
    rintro ⟨K, hK⟩
    apply Subtype.ext
    exact Finset.eq_univ_of_card K (hK.trans (Fintype.card_fin n).symm)
  rw [Finset.sum_eq_single u₀ (fun b _ hb ↦ False.elim (hb (huniq b)))
    (fun h ↦ False.elim (h (Finset.mem_univ u₀)))]
  simp [u₀]

end CauchyBinet

end Papers.arxiv_2108_02528
