module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magali Bardet, Rocco Mora, Jean-Pierre
   Tillich, "Decoding Reed-Solomon codes by solving a bilinear system with a Gr\"obner basis
   approach", arXiv:2102.02544 (v3), https://arxiv.org/abs/2102.02544. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon

/-!
# Bilinear System and Decoding Correspondence for Reed–Solomon Decoding

This module formalizes the bilinear polynomial system modeling Reed–Solomon decoding, its
decoding correspondence with Reed–Solomon codewords within Hamming distance `t`, and its
linearized reformulation, following Sections 1 and 2 of Bardet, Mora, and Tillich
(`arXiv:2102.02544v3`).

## Main declarations

* `Papers.«arxiv-2102.02544».Unknown`, `Papers.«arxiv-2102.02544».messagePoly`,
  `Papers.«arxiv-2102.02544».totalDegree_coeff_messagePoly_le`,
  `Papers.«arxiv-2102.02544».errorLocatorVarPoly`,
  `Papers.«arxiv-2102.02544».totalDegree_coeff_errorLocatorVarPoly_le`,
  `Papers.«arxiv-2102.02544».vars_coeff_errorLocatorVarPoly_subset`,
  `Papers.«arxiv-2102.02544».groundErrorLocator`: unknown index type `Fin k ⊕ Fin t`, symbolic
  message polynomial `P(X)`, monic symbolic error locator `Λ(X)`, and ground error locator
  `Λ_E(X)`, with `_def`, `@[simp]` coefficient/evaluation lemmas, monicity, `natDegree`,
  `degree`, `totalDegree`, and `vars` bounds.
* `Papers.«arxiv-2102.02544».bilinearSystemEq`, `Papers.«arxiv-2102.02544».bilinearSystemList`,
  `Papers.«arxiv-2102.02544».bilinearSystemEq_eq_eval`,
  `Papers.«arxiv-2102.02544».totalDegree_bilinearSystemEq_le`,
  `Papers.«arxiv-2102.02544».totalDegree_bilinearSystemEq_eq_two`: bilinear decoding equations,
  polynomial evaluation characterization, and exact total degree `2` for `k ≥ 1, t ≥ 1`.
* `Papers.«arxiv-2102.02544».reconstructedMessagePoly`,
  `Papers.«arxiv-2102.02544».mem_degreeLT_reconstructedMessagePoly`,
  `Papers.«arxiv-2102.02544».reconstructedErrorLocator`,
  `Papers.«arxiv-2102.02544».monic_reconstructedErrorLocator`,
  `Papers.«arxiv-2102.02544».natDegree_reconstructedErrorLocator`,
  `Papers.«arxiv-2102.02544».eval_reconstructedMessagePoly`,
  `Papers.«arxiv-2102.02544».eval_reconstructedErrorLocator`,
  `Papers.«arxiv-2102.02544».eval_bilinearSystemEq_eq_zero_of_poly`,
  `Papers.«arxiv-2102.02544».eval_bilinearSystemEq_eq_zero_of_decoding`,
  `Papers.«arxiv-2102.02544».decoding_of_eval_bilinearSystemEq_eq_zero`: polynomial
  reconstruction and two-way decoding correspondence between Reed–Solomon codewords within Hamming
  distance `t` and solutions of the bilinear system.
* `Papers.«arxiv-2102.02544».linearizedProductVar`,
  `Papers.«arxiv-2102.02544».linearizedProductVar_eq_zero_of_le`,
  `Papers.«arxiv-2102.02544».bilinearSystemEq_eq_linearized`: linearized product variables
  `z_s = ∑_{i+j=s} p_i λ_j` and linearized system identity.

## Source correspondence

* `main.tex` (`arXiv:2102.02544v3`, Sections 1 and 2):
  `\label{eq:error_locator}` (`groundErrorLocator`),
  `\label{eq:bilinear}` (`bilinearSystemEq`, `bilinearSystemList`),
  `\label{eq:bilinearprime}` (`linearizedProductVar`, `bilinearSystemEq_eq_linearized`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators

/-! ### 1. Unknowns, symbolic polynomials, and ground error locator -/

section Polynomials

/-- Index type for the `k + t` unknowns `(p_0, ..., p_{k-1}, λ_0, ..., λ_{t-1})` of the
Reed–Solomon decoding bilinear system. -/
abbrev Unknown (k t : ℕ) : Type := Fin k ⊕ Fin t

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (d : ℕ) : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

private lemma sum_fin_ite_eq {R : Type*} [AddCommMonoid R] (m d : ℕ) (f : Fin m → R) :
    (∑ i : Fin m, if (i : ℕ) = d then f i else 0) =
      if hd : d < m then f ⟨d, hd⟩ else 0 := by
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro i _ hi
      exact ite_eq_right (fun h ↦ absurd (Fin.ext h) hi)
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun h ↦ by omega)

private lemma degree_sum_monomial_lt {R : Type*} [Semiring R] (m : ℕ) (f : Fin m → R) :
    (∑ j : Fin m, Polynomial.monomial (j : ℕ) (f j)).degree < m := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro d hd
  rw [coeff_finset_sum]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [sum_fin_ite_eq m d f, dite_eq_right (fun h ↦ absurd h (not_lt.mpr hd))]

/-- Symbolic message polynomial `P(X) = ∑_{i=0}^{k-1} p_i X^i` over
`MvPolynomial (Unknown k t) F`. -/
def messagePoly (F : Type*) [CommSemiring F] (k t : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  ∑ i : Fin k, Polynomial.monomial (i : ℕ) (MvPolynomial.X (Sum.inl i))

/-- Defining formula for `messagePoly`. -/
theorem messagePoly_def (F : Type*) [CommSemiring F] (k t : ℕ) :
    messagePoly F k t = ∑ i : Fin k, Polynomial.monomial (i : ℕ) (MvPolynomial.X (Sum.inl i)) :=
  rfl

@[simp, grind =]
theorem coeff_messagePoly (F : Type*) [CommSemiring F] (k t d : ℕ) :
    (messagePoly F k t).coeff d =
      if hd : d < k then MvPolynomial.X (Sum.inl ⟨d, hd⟩) else 0 := by
  rw [messagePoly_def, coeff_finset_sum]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  exact sum_fin_ite_eq k d (fun i ↦ MvPolynomial.X (Sum.inl i))

/-- Strict degree bound `(messagePoly F k t).degree < k`. -/
theorem degree_messagePoly_lt (F : Type*) [CommSemiring F] (k t : ℕ) :
    (messagePoly F k t).degree < k :=
  degree_sum_monomial_lt k _

/-- Natural degree bound `(messagePoly F k t).natDegree ≤ k - 1`. -/
theorem natDegree_messagePoly_le (F : Type*) [CommSemiring F] (k t : ℕ) :
    (messagePoly F k t).natDegree ≤ k - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_messagePoly, dite_eq_right (fun _ ↦ by omega)]

/-- Degree bound `(messagePoly F k t).degree ≤ ↑(k - 1)` when `1 ≤ k`. -/
theorem degree_messagePoly_le (F : Type*) [CommSemiring F] {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (messagePoly F k t).degree ≤ ↑(k - 1) := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  rw [Nat.cast_lt] at hm
  rw [coeff_messagePoly, dite_eq_right (fun _ ↦ by omega)]

private lemma totalDegree_X_le {F σ : Type*} [CommSemiring F] (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ F).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- Each coefficient of `messagePoly F k t` has total degree at most `1`. -/
theorem totalDegree_coeff_messagePoly_le (F : Type*) [CommSemiring F] (k t d : ℕ) :
    ((messagePoly F k t).coeff d).totalDegree ≤ 1 := by
  rw [coeff_messagePoly]
  split_ifs
  · exact totalDegree_X_le _
  · simp

/-- Symbolic monic error locator polynomial `Λ(X) = X^t + ∑_{j=0}^{t-1} λ_j X^j` over
`MvPolynomial (Unknown k t) F`. -/
def errorLocatorVarPoly (F : Type*) [CommSemiring F] (k t : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  Polynomial.X ^ t + ∑ j : Fin t, Polynomial.monomial (j : ℕ) (MvPolynomial.X (Sum.inr j))

/-- Defining formula for `errorLocatorVarPoly`. -/
theorem errorLocatorVarPoly_def (F : Type*) [CommSemiring F] (k t : ℕ) :
    errorLocatorVarPoly F k t =
      Polynomial.X ^ t + ∑ j : Fin t, Polynomial.monomial (j : ℕ) (MvPolynomial.X (Sum.inr j)) :=
  rfl

private lemma errorLocatorVarPoly_eq_sum (F : Type*) [CommSemiring F] (k t : ℕ) :
    errorLocatorVarPoly F k t =
      ∑ j : Fin (t + 1), Polynomial.monomial (j : ℕ)
        (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1) := by
  rw [errorLocatorVarPoly_def, Fin.sum_univ_castSucc, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  · simp [Polynomial.monomial_one_right_eq_X_pow]

@[simp, grind =]
theorem coeff_errorLocatorVarPoly (F : Type*) [CommSemiring F] (k t d : ℕ) :
    (errorLocatorVarPoly F k t).coeff d =
      if d = t then 1 else if hd : d < t then MvPolynomial.X (Sum.inr ⟨d, hd⟩) else 0 := by
  rw [errorLocatorVarPoly_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    coeff_finset_sum]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [sum_fin_ite_eq t d (fun j ↦ MvPolynomial.X (Sum.inr j))]
  rcases lt_trichotomy d t with hdt | hdt | hdt
  · simp [hdt.ne, hdt]
  · subst hdt
    simp
  · simp [hdt.ne', dite_eq_right (fun h ↦ absurd h (not_lt.mpr hdt.le))]

/-- The symbolic error locator polynomial `errorLocatorVarPoly F k t` is monic. -/
theorem monic_errorLocatorVarPoly (F : Type*) [CommSemiring F] (k t : ℕ) :
    (errorLocatorVarPoly F k t).Monic :=
  Polynomial.monic_X_pow_add (degree_sum_monomial_lt t _)

/-- Over a nontrivial ring `F`, `errorLocatorVarPoly F k t` has `natDegree = t`. -/
theorem natDegree_errorLocatorVarPoly (F : Type*) [CommSemiring F] [Nontrivial F] (k t : ℕ) :
    (errorLocatorVarPoly F k t).natDegree = t := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_errorLocatorVarPoly, ite_eq_right (fun _ ↦ by omega),
      dite_eq_right (fun _ ↦ by omega)]
  · rw [coeff_errorLocatorVarPoly, ite_eq_left rfl]
    exact one_ne_zero

/-- Over a nontrivial ring `F`, `errorLocatorVarPoly F k t` has `degree = t`. -/
theorem degree_errorLocatorVarPoly (F : Type*) [CommSemiring F] [Nontrivial F] (k t : ℕ) :
    (errorLocatorVarPoly F k t).degree = t := by
  rw [Polynomial.degree_eq_natDegree (monic_errorLocatorVarPoly F k t).ne_zero,
    natDegree_errorLocatorVarPoly]

/-- Each coefficient of `errorLocatorVarPoly F k t` has total degree at most `1`. -/
theorem totalDegree_coeff_errorLocatorVarPoly_le (F : Type*) [CommSemiring F] (k t d : ℕ) :
    ((errorLocatorVarPoly F k t).coeff d).totalDegree ≤ 1 := by
  rw [coeff_errorLocatorVarPoly]
  split_ifs
  · simp
  · exact totalDegree_X_le _
  · simp

/-- Every variable occurring in any coefficient of `errorLocatorVarPoly F k t` is an error-locator
variable `Sum.inr j`. -/
theorem vars_coeff_errorLocatorVarPoly_subset (F : Type*) [CommSemiring F] (k t d : ℕ) :
    ((errorLocatorVarPoly F k t).coeff d).vars ⊆ Finset.image Sum.inr Finset.univ := by
  rcases subsingleton_or_nontrivial F with _ | _
  · simp [Subsingleton.elim ((errorLocatorVarPoly F k t).coeff d) 0]
  · rw [coeff_errorLocatorVarPoly]
    split_ifs <;> simp

/-- Ground error locator polynomial `Λ_E(X) = ∏_{i ∈ E} (X - a_i)` associated to an error
support `E : Finset ι` and evaluation points `a : ι → F`. -/
def groundErrorLocator {F ι : Type*} [CommRing F] (a : ι → F) (E : Finset ι) : F[X] :=
  ∏ i ∈ E, (Polynomial.X - Polynomial.C (a i))

/-- Defining product formula for `groundErrorLocator`. -/
theorem groundErrorLocator_def {F ι : Type*} [CommRing F] (a : ι → F) (E : Finset ι) :
    groundErrorLocator a E = ∏ i ∈ E, (Polynomial.X - Polynomial.C (a i)) := rfl

/-- `groundErrorLocator a E` is monic. -/
theorem monic_groundErrorLocator {F ι : Type*} [CommRing F] (a : ι → F) (E : Finset ι) :
    (groundErrorLocator a E).Monic :=
  Polynomial.monic_prod_of_monic E _ fun i _ ↦ Polynomial.monic_X_sub_C (a i)

/-- Over a nontrivial ring `F`, `(groundErrorLocator a E).natDegree = E.card`. -/
theorem natDegree_groundErrorLocator {F ι : Type*} [CommRing F] [Nontrivial F]
    (a : ι → F) (E : Finset ι) :
    (groundErrorLocator a E).natDegree = E.card := by
  rw [groundErrorLocator_def, Polynomial.natDegree_prod_of_monic E
    (fun i ↦ Polynomial.X - Polynomial.C (a i))
    (fun i _ ↦ Polynomial.monic_X_sub_C (a i))]
  simp

/-- Over a nontrivial ring `F`, `(groundErrorLocator a E).degree = E.card`. -/
theorem degree_groundErrorLocator {F ι : Type*} [CommRing F] [Nontrivial F]
    (a : ι → F) (E : Finset ι) :
    (groundErrorLocator a E).degree = E.card := by
  rw [Polynomial.degree_eq_natDegree (monic_groundErrorLocator a E).ne_zero,
    natDegree_groundErrorLocator]

@[simp, grind =]
theorem eval_groundErrorLocator {F ι : Type*} [CommRing F] (a : ι → F) (E : Finset ι) (x : F) :
    (groundErrorLocator a E).eval x = ∏ i ∈ E, (x - a i) := by
  rw [groundErrorLocator_def, Polynomial.eval_prod]
  simp

/-- `groundErrorLocator a E` vanishes at `a i` whenever `i ∈ E`. -/
theorem eval_groundErrorLocator_mem {F ι : Type*} [CommRing F] (a : ι → F) {E : Finset ι}
    {i : ι} (hi : i ∈ E) :
    (groundErrorLocator a E).eval (a i) = 0 := by
  rw [eval_groundErrorLocator]
  exact Finset.prod_eq_zero hi (sub_self (a i))

end Polynomials

/-! ### 2. Bilinear decoding system -/

section BilinearSystem

/-- The `l`-th bilinear equation
`∑_{i=0}^{k-1} ∑_{j=0}^{t} a_l^{i+j} p_i λ_j - ∑_{j=0}^{t} b_l a_l^j λ_j` with `λ_t = 1`. -/
def bilinearSystemEq {F : Type*} [CommRing F] {n : ℕ} (a b : Fin n → F) (k t : ℕ)
    (l : Fin n) : MvPolynomial (Unknown k t) F :=
  ∑ i : Fin k, ∑ j : Fin (t + 1),
    MvPolynomial.C (a l ^ ((i : ℕ) + (j : ℕ))) * MvPolynomial.X (Sum.inl i) *
      (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1) -
  ∑ j : Fin (t + 1),
    MvPolynomial.C (b l * a l ^ (j : ℕ)) *
      (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1)

/-- Defining formula for `bilinearSystemEq`. -/
theorem bilinearSystemEq_def {F : Type*} [CommRing F] {n : ℕ} (a b : Fin n → F) (k t : ℕ)
    (l : Fin n) :
    bilinearSystemEq a b k t l =
      ∑ i : Fin k, ∑ j : Fin (t + 1),
        MvPolynomial.C (a l ^ ((i : ℕ) + (j : ℕ))) * MvPolynomial.X (Sum.inl i) *
          (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1) -
      ∑ j : Fin (t + 1),
        MvPolynomial.C (b l * a l ^ (j : ℕ)) *
          (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1) := rfl

/-- List of the `n` bilinear equations `bilinearSystemEq a b k t l` for `l : Fin n`. -/
def bilinearSystemList {F : Type*} [CommRing F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    List (MvPolynomial (Unknown k t) F) :=
  List.ofFn (bilinearSystemEq a b k t)

/-- Defining formula for `bilinearSystemList`. -/
theorem bilinearSystemList_def {F : Type*} [CommRing F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    bilinearSystemList a b k t = List.ofFn (bilinearSystemEq a b k t) := rfl

@[simp, grind =]
theorem mem_bilinearSystemList {F : Type*} [CommRing F] {n : ℕ} (a b : Fin n → F) (k t : ℕ)
    (f : MvPolynomial (Unknown k t) F) :
    f ∈ bilinearSystemList a b k t ↔ ∃ l : Fin n, bilinearSystemEq a b k t l = f := by
  rw [bilinearSystemList_def, List.mem_ofFn]

@[simp]
theorem length_bilinearSystemList {F : Type*} [CommRing F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    (bilinearSystemList a b k t).length = n := by
  rw [bilinearSystemList_def, List.length_ofFn]

private lemma eval_messagePoly (F : Type*) [CommSemiring F] (k t : ℕ)
    (x : MvPolynomial (Unknown k t) F) :
    (messagePoly F k t).eval x =
      ∑ i : Fin k, MvPolynomial.X (Sum.inl i) * x ^ (i : ℕ) := by
  rw [messagePoly_def, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]

private lemma eval_errorLocatorVarPoly (F : Type*) [CommSemiring F] (k t : ℕ)
    (x : MvPolynomial (Unknown k t) F) :
    (errorLocatorVarPoly F k t).eval x =
      ∑ j : Fin (t + 1),
        (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1) * x ^ (j : ℕ) := by
  rw [errorLocatorVarPoly_eq_sum, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]

/-- Polynomial evaluation identity: `bilinearSystemEq a b k t l` equals
`((P(X) - b_l) * Λ(X))` evaluated at `a_l`. -/
theorem bilinearSystemEq_eq_eval {F : Type*} [CommRing F] {n : ℕ}
    (a b : Fin n → F) (k t : ℕ) (l : Fin n) :
    bilinearSystemEq a b k t l =
      (messagePoly F k t * errorLocatorVarPoly F k t -
        Polynomial.C (MvPolynomial.C (b l)) * errorLocatorVarPoly F k t).eval
          (MvPolynomial.C (a l)) := by
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    eval_messagePoly, eval_errorLocatorVarPoly, bilinearSystemEq_def]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_pow, pow_add]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow]
    ring

private lemma totalDegree_sub_le {F σ : Type*} [CommRing F] (p q : MvPolynomial σ F) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl ?_)
  rw [← neg_one_mul, ← MvPolynomial.C_1, ← map_neg]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private lemma totalDegree_bilinearTail_le {F : Type*} [CommRing F] {n : ℕ} (a b : Fin n → F)
    (k t : ℕ) (l : Fin n) :
    (∑ j : Fin (t + 1),
      (MvPolynomial.C (b l * a l ^ (j : ℕ)) : MvPolynomial (Unknown k t) F) *
        (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr (⟨j, hj⟩ : Fin t))
          else 1)).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  split_ifs
  · exact totalDegree_X_le _
  · simp

private lemma totalDegree_bilinearHead_le {F : Type*} [CommRing F] {n : ℕ} (a : Fin n → F)
    (k t : ℕ) (l : Fin n) :
    (∑ i : Fin k, ∑ j : Fin (t + 1),
      (MvPolynomial.C (a l ^ ((i : ℕ) + (j : ℕ))) : MvPolynomial (Unknown k t) F) *
        MvPolynomial.X (Sum.inl i) *
        (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr (⟨j, hj⟩ : Fin t))
          else 1)).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((MvPolynomial.C (a l ^ ((i : ℕ) + (j : ℕ))) : MvPolynomial (Unknown k t) F) *
      MvPolynomial.X (Sum.inl i)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_X_le _
  have h2 : (if hj : (j : ℕ) < t then (MvPolynomial.X (Sum.inr ⟨j, hj⟩) :
      MvPolynomial (Unknown k t) F) else 1).totalDegree ≤ 1 := by
    split_ifs
    · exact totalDegree_X_le _
    · simp
  exact add_le_add h1 h2

/-- Each bilinear decoding equation `bilinearSystemEq a b k t l` has total degree at most `2`. -/
theorem totalDegree_bilinearSystemEq_le {F : Type*} [CommRing F] {n : ℕ} (a b : Fin n → F)
    (k t : ℕ) (l : Fin n) :
    (bilinearSystemEq a b k t l).totalDegree ≤ 2 := by
  rw [bilinearSystemEq_def]
  refine (totalDegree_sub_le _ _).trans ?_
  exact max_le (totalDegree_bilinearHead_le a k t l)
    ((totalDegree_bilinearTail_le a b k t l).trans (Nat.le_succ 1))

/-- For `k ≥ 1`, `t ≥ 1`, and a nontrivial coefficient ring `F`, each bilinear decoding equation
`bilinearSystemEq a b k t l` has total degree equal to `2`. -/
theorem totalDegree_bilinearSystemEq_eq_two {F : Type*} [CommRing F] [Nontrivial F] {n : ℕ}
    (a b : Fin n → F) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (l : Fin n) :
    (bilinearSystemEq a b k t l).totalDegree = 2 := by
  refine le_antisymm (totalDegree_bilinearSystemEq_le a b k t l) ?_
  let i₀ : Fin k := ⟨0, hk⟩
  let j₀ : Fin t := ⟨0, ht⟩
  let m : Unknown k t →₀ ℕ := Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr j₀) 1
  have hm_sum : ∑ u ∈ m.support, m u = 2 := by
    change m.sum (fun _ e ↦ e) = 2
    dsimp [m]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have htail := MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    (lt_of_le_of_lt (totalDegree_bilinearTail_le a b k t l) (hm_sum ▸ Nat.one_lt_two))
  have hterm : ∀ (i : Fin k) (j : Fin (t + 1)),
      ((MvPolynomial.C (a l ^ ((i : ℕ) + (j : ℕ))) : MvPolynomial (Unknown k t) F) *
        MvPolynomial.X (Sum.inl i) *
        (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr (⟨j, hj⟩ : Fin t))
          else 1)).coeff m =
        if i = i₀ ∧ (j : ℕ) = 0 then 1 else 0 := by
    intro i j
    by_cases hj : (j : ℕ) < t
    · rw [dite_eq_left hj, mul_assoc]
      have hXX : (MvPolynomial.X (Sum.inl i : Unknown k t) *
          MvPolynomial.X (Sum.inr ⟨j, hj⟩) : MvPolynomial (Unknown k t) F) =
          MvPolynomial.monomial
            (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ⟨j, hj⟩) 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hiff : Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr (⟨j, hj⟩ : Fin t)) 1 =
          m ↔ i = i₀ ∧ (j : ℕ) = 0 := by
        refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj0⟩ ↦ ?_⟩
        · by_contra hne
          have hval := DFunLike.congr_fun h (Sum.inl i₀)
          simp [m, Ne.symm hne] at hval
        · by_contra hne
          have hval := DFunLike.congr_fun h (Sum.inr j₀)
          simp [m, j₀, Fin.ext_iff, Ne.symm hne] at hval
        · have hfin : (⟨(j : ℕ), hj⟩ : Fin t) = j₀ := Fin.ext hj0
          subst hi
          rw [hfin]
      rw [hXX, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      simp only [hiff]
      split_ifs with h2
      · simp [i₀, h2.1, h2.2]
      · exact mul_zero _
    · have hne1 : Finsupp.single (Sum.inl i : Unknown k t) 1 ≠ m := fun h ↦ by
        simpa [m] using DFunLike.congr_fun h (Sum.inr j₀)
      classical
      rw [dite_eq_right hj, mul_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right hne1, mul_zero, ite_eq_right (fun h ↦ hj (by omega))]
  have hcoeff : (bilinearSystemEq a b k t l).coeff m = 1 := by
    rw [bilinearSystemEq_def]
    refine ((MvPolynomial.coeffAddMonoidHom (R := F) m).map_sub _ _).trans ?_
    simp only [MvPolynomial.coeffAddMonoidHom_apply, htail, sub_zero]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, hterm]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ t⟩]
      · simp
      · intro j _ hj
        exact ite_eq_right fun h ↦ hj (Fin.ext h.2)
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · exact fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi h.1
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  calc
    2 = m.sum (fun _ e ↦ e) := hm_sum.symm
    _ ≤ (bilinearSystemEq a b k t l).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hcoeff ▸ one_ne_zero))

end BilinearSystem

/-! ### 3. Decoding correspondence -/

section DecodingCorrespondence

/-- Reconstructed message polynomial `∑_{i=0}^{k-1} pVal_i X^i` from variable values
`pVal : Fin k → F`. -/
def reconstructedMessagePoly {F : Type*} [CommSemiring F] {k : ℕ} (pVal : Fin k → F) : F[X] :=
  ∑ i : Fin k, Polynomial.monomial (i : ℕ) (pVal i)

/-- Defining formula for `reconstructedMessagePoly`. -/
theorem reconstructedMessagePoly_def {F : Type*} [CommSemiring F] {k : ℕ} (pVal : Fin k → F) :
    reconstructedMessagePoly pVal = ∑ i : Fin k, Polynomial.monomial (i : ℕ) (pVal i) := rfl

@[simp, grind =]
theorem coeff_reconstructedMessagePoly {F : Type*} [CommSemiring F] {k : ℕ}
    (pVal : Fin k → F) (d : ℕ) :
    (reconstructedMessagePoly pVal).coeff d = if hd : d < k then pVal ⟨d, hd⟩ else 0 := by
  rw [reconstructedMessagePoly_def, coeff_finset_sum]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  exact sum_fin_ite_eq k d pVal

/-- `reconstructedMessagePoly pVal` lies in `Polynomial.degreeLT F k`. -/
theorem mem_degreeLT_reconstructedMessagePoly {F : Type*} [CommSemiring F] {k : ℕ}
    (pVal : Fin k → F) :
    reconstructedMessagePoly pVal ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT]
  exact degree_sum_monomial_lt k pVal

/-- Pointwise evaluation formula for `reconstructedMessagePoly`. -/
@[simp, grind =]
theorem eval_reconstructedMessagePoly {F : Type*} [CommSemiring F] {k : ℕ} (pVal : Fin k → F)
    (x : F) :
    (reconstructedMessagePoly pVal).eval x = ∑ i : Fin k, pVal i * x ^ (i : ℕ) := by
  rw [reconstructedMessagePoly_def, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]

/-- Reconstructed monic error locator `X^t + ∑_{j=0}^{t-1} lamVal_j X^j` from variable values
`lamVal : Fin t → F`. -/
def reconstructedErrorLocator {F : Type*} [CommSemiring F] {t : ℕ} (lamVal : Fin t → F) : F[X] :=
  Polynomial.X ^ t + ∑ j : Fin t, Polynomial.monomial (j : ℕ) (lamVal j)

/-- Defining formula for `reconstructedErrorLocator`. -/
theorem reconstructedErrorLocator_def {F : Type*} [CommSemiring F] {t : ℕ} (lamVal : Fin t → F) :
    reconstructedErrorLocator lamVal =
      Polynomial.X ^ t + ∑ j : Fin t, Polynomial.monomial (j : ℕ) (lamVal j) := rfl

@[simp, grind =]
theorem coeff_reconstructedErrorLocator {F : Type*} [CommSemiring F] {t : ℕ}
    (lamVal : Fin t → F) (d : ℕ) :
    (reconstructedErrorLocator lamVal).coeff d =
      if d = t then 1 else if hd : d < t then lamVal ⟨d, hd⟩ else 0 := by
  rw [reconstructedErrorLocator_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    coeff_finset_sum]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [sum_fin_ite_eq t d lamVal]
  rcases lt_trichotomy d t with hdt | hdt | hdt
  · simp [hdt.ne, hdt]
  · subst hdt
    simp
  · simp [hdt.ne', dite_eq_right (fun h ↦ absurd h (not_lt.mpr hdt.le))]

/-- `reconstructedErrorLocator lamVal` is monic. -/
theorem monic_reconstructedErrorLocator {F : Type*} [CommSemiring F] {t : ℕ}
    (lamVal : Fin t → F) :
    (reconstructedErrorLocator lamVal).Monic :=
  Polynomial.monic_X_pow_add (degree_sum_monomial_lt t lamVal)

/-- Over a nontrivial ring `F`, `(reconstructedErrorLocator lamVal).natDegree = t`. -/
theorem natDegree_reconstructedErrorLocator {F : Type*} [CommSemiring F] [Nontrivial F] {t : ℕ}
    (lamVal : Fin t → F) :
    (reconstructedErrorLocator lamVal).natDegree = t := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_reconstructedErrorLocator, ite_eq_right (fun _ ↦ by omega),
      dite_eq_right (fun _ ↦ by omega)]
  · rw [coeff_reconstructedErrorLocator, ite_eq_left rfl]
    exact one_ne_zero

/-- Pointwise evaluation formula for `reconstructedErrorLocator`. -/
@[simp, grind =]
theorem eval_reconstructedErrorLocator {F : Type*} [CommSemiring F] {t : ℕ} (lamVal : Fin t → F)
    (x : F) :
    (reconstructedErrorLocator lamVal).eval x = x ^ t + ∑ j : Fin t, lamVal j * x ^ (j : ℕ) := by
  rw [reconstructedErrorLocator_def, Polynomial.eval_add, Polynomial.eval_X_pow,
    Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]

private lemma eval_bilinearSystemEq_eq {F : Type*} [CommRing F] {n : ℕ}
    (a b : Fin n → F) {k t : ℕ} (pVal : Fin k → F) (lamVal : Fin t → F) (l : Fin n) :
    MvPolynomial.eval (Sum.elim pVal lamVal) (bilinearSystemEq a b k t l) =
      ((reconstructedMessagePoly pVal).eval (a l) - b l) *
        (reconstructedErrorLocator lamVal).eval (a l) := by
  let σ : Unknown k t → F := Sum.elim pVal lamVal
  have hP : (MvPolynomial.eval σ) ((messagePoly F k t).eval (MvPolynomial.C (a l))) =
      (reconstructedMessagePoly pVal).eval (a l) := by
    rw [eval_messagePoly, reconstructedMessagePoly_def, Polynomial.eval_finsetSum]
    simp [σ]
  have hLam : (MvPolynomial.eval σ) ((errorLocatorVarPoly F k t).eval (MvPolynomial.C (a l))) =
      (reconstructedErrorLocator lamVal).eval (a l) := by
    rw [errorLocatorVarPoly_def, Polynomial.eval_add, Polynomial.eval_X_pow,
      Polynomial.eval_finsetSum, reconstructedErrorLocator_def, Polynomial.eval_add,
      Polynomial.eval_X_pow, Polynomial.eval_finsetSum]
    simp [σ]
  rw [bilinearSystemEq_eq_eval, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C]
  change (MvPolynomial.eval σ)
      ((messagePoly F k t).eval (MvPolynomial.C (a l)) *
        (errorLocatorVarPoly F k t).eval (MvPolynomial.C (a l)) -
      MvPolynomial.C (b l) * (errorLocatorVarPoly F k t).eval (MvPolynomial.C (a l))) = _
  rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, hP, hLam, sub_mul]

/-- Explicit polynomial-level forward decoding soundness: for `P_ground ∈ Polynomial.degreeLT F k`
and error set `E : Finset (Fin n)` of cardinality `t` outside which `b l = P_ground.eval (a l)`,
the coefficient assignment from `P_ground` and `groundErrorLocator a E` annihilates
`bilinearSystemEq a b k t l` for all `l`. -/
theorem eval_bilinearSystemEq_eq_zero_of_poly {F : Type*} [CommRing F] {n : ℕ}
    {a b : Fin n → F} {k t : ℕ} {P_ground : F[X]} (hP : P_ground ∈ Polynomial.degreeLT F k)
    {E : Finset (Fin n)} (hE : E.card = t)
    (hb : ∀ l ∉ E, b l = P_ground.eval (a l)) (l : Fin n) :
    MvPolynomial.eval
      (Sum.elim (fun i : Fin k ↦ P_ground.coeff i)
        (fun j : Fin t ↦ (groundErrorLocator a E).coeff j))
      (bilinearSystemEq a b k t l) = 0 := by
  nontriviality F
  let pVal : Fin k → F := fun i ↦ P_ground.coeff i
  let lamVal : Fin t → F := fun j ↦ (groundErrorLocator a E).coeff j
  have hP_rec : reconstructedMessagePoly pVal = P_ground := by
    ext d
    rw [coeff_reconstructedMessagePoly]
    split_ifs with hd
    · rfl
    · rw [Polynomial.mem_degreeLT] at hP
      exact (Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hP (Nat.cast_le.mpr (not_lt.mp hd)))).symm
  have hLam_rec : reconstructedErrorLocator lamVal = groundErrorLocator a E := by
    ext d
    rw [coeff_reconstructedErrorLocator]
    rcases lt_trichotomy d t with hdt | hdt | hdt
    · simp [hdt.ne, hdt, lamVal]
    · subst hdt
      have hdeg : (groundErrorLocator a E).natDegree = d :=
        (natDegree_groundErrorLocator a E).trans hE
      have hlead : (groundErrorLocator a E).coeff d = 1 := by
        rw [← hdeg, ← Polynomial.leadingCoeff, (monic_groundErrorLocator a E).leadingCoeff]
      simp [hlead]
    · have hdeg : (groundErrorLocator a E).degree = t := by
        rw [degree_groundErrorLocator a E, hE]
      have hzero : (groundErrorLocator a E).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (hdeg ▸ Nat.cast_lt.mpr hdt)
      simp [hdt.ne', dite_eq_right (fun h ↦ absurd h (not_lt.mpr hdt.le)), hzero]
  rw [eval_bilinearSystemEq_eq, hP_rec, hLam_rec]
  by_cases hl : l ∈ E
  · rw [eval_groundErrorLocator_mem a hl, mul_zero]
  · rw [hb l hl, sub_self, zero_mul]

/-- **Forward decoding correspondence**: given a codeword `c ∈ TauCeti.reedSolomonCode a k` and
an error support `E : Finset (Fin n)` with `E.card = t` such that `b l = c l` for all `l ∉ E`,
there exists an assignment `(pVal, lamVal)` annihilating `bilinearSystemEq a b k t l` for all
`l : Fin n`. -/
theorem eval_bilinearSystemEq_eq_zero_of_decoding
    {F : Type*} [Field F] {n : ℕ} {a b c : Fin n → F} {k t : ℕ}
    (hc : c ∈ TauCeti.reedSolomonCode a k) {E : Finset (Fin n)} (hE : E.card = t)
    (hb : ∀ l ∉ E, b l = c l) :
    ∃ (pVal : Fin k → F) (lamVal : Fin t → F),
      ∀ l : Fin n,
        MvPolynomial.eval (Sum.elim pVal lamVal) (bilinearSystemEq a b k t l) = 0 := by
  obtain ⟨P_ground, hP, hPc⟩ := TauCeti.mem_reedSolomonCode.mp hc
  exact ⟨fun i ↦ P_ground.coeff i, fun j ↦ (groundErrorLocator a E).coeff j,
    eval_bilinearSystemEq_eq_zero_of_poly hP hE fun l hl ↦ (hb l hl).trans (hPc l).symm⟩

/-- **Converse decoding correspondence**: over a field `F`, if `a` is injective and `(pVal, lamVal)`
annihilates `bilinearSystemEq a b k t l` for all `l : Fin n`, then the reconstructed message
polynomial `P_ground ∈ Polynomial.degreeLT F k` evaluates to a codeword in
`TauCeti.reedSolomonCode a k` differing from `b` on at most `t` coordinates. -/
theorem decoding_of_eval_bilinearSystemEq_eq_zero
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {a b : Fin n → F} (ha : Function.Injective a)
    {k t : ℕ} {pVal : Fin k → F} {lamVal : Fin t → F}
    (hsol : ∀ l : Fin n,
      MvPolynomial.eval (Sum.elim pVal lamVal) (bilinearSystemEq a b k t l) = 0) :
    ∃ P_ground ∈ Polynomial.degreeLT F k,
      (fun l : Fin n ↦ P_ground.eval (a l)) ∈ TauCeti.reedSolomonCode a k ∧
      (Finset.univ.filter fun l : Fin n ↦ P_ground.eval (a l) ≠ b l).card ≤ t := by
  let P_ground := reconstructedMessagePoly pVal
  let Lam_ground := reconstructedErrorLocator lamVal
  have hP_deg : P_ground ∈ Polynomial.degreeLT F k := mem_degreeLT_reconstructedMessagePoly pVal
  have hP_code : (fun l : Fin n ↦ P_ground.eval (a l)) ∈ TauCeti.reedSolomonCode a k :=
    TauCeti.mem_reedSolomonCode.mpr ⟨P_ground, hP_deg, fun _ ↦ rfl⟩
  have hLam_ne : Lam_ground ≠ 0 := (monic_reconstructedErrorLocator lamVal).ne_zero
  have hLam_deg : Lam_ground.natDegree = t := natDegree_reconstructedErrorLocator lamVal
  let errPos : Finset (Fin n) := Finset.univ.filter fun l : Fin n ↦ P_ground.eval (a l) ≠ b l
  have herr_sub : Finset.image a errPos ⊆ Lam_ground.roots.toFinset := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    simp only [errPos, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hev := hsol l
    rw [eval_bilinearSystemEq_eq] at hev
    have hlam0 : Lam_ground.eval (a l) = 0 :=
      (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hl)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hLam_ne).mpr hlam0)
  have hcard : errPos.card ≤ t := by
    calc errPos.card
        = (Finset.image a errPos).card := (Finset.card_image_of_injective errPos ha).symm
      _ ≤ Lam_ground.roots.toFinset.card := Finset.card_le_card herr_sub
      _ ≤ Multiset.card Lam_ground.roots := Multiset.toFinset_card_le _
      _ ≤ Lam_ground.natDegree := Polynomial.card_roots' Lam_ground
      _ = t := hLam_deg
  exact ⟨P_ground, hP_deg, hP_code, hcard⟩

end DecodingCorrespondence

/-! ### 4. Linearized system -/

section LinearizedSystem

/-- Linearized product variable `z_s = ∑_{i+j=s} p_i λ_j` (with `λ_t = 1`). -/
def linearizedProductVar (F : Type*) [CommSemiring F] (k t s : ℕ) :
    MvPolynomial (Unknown k t) F :=
  ∑ i : Fin k, ∑ j : Fin (t + 1),
    if (i : ℕ) + (j : ℕ) = s then
      MvPolynomial.X (Sum.inl i) *
        (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1)
    else 0

/-- Defining formula for `linearizedProductVar`. -/
theorem linearizedProductVar_def (F : Type*) [CommSemiring F] (k t s : ℕ) :
    linearizedProductVar F k t s =
      ∑ i : Fin k, ∑ j : Fin (t + 1),
        if (i : ℕ) + (j : ℕ) = s then
          MvPolynomial.X (Sum.inl i) *
            (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1)
        else 0 := rfl

@[simp]
theorem coeff_messagePoly_mul_errorLocatorVarPoly (F : Type*) [CommRing F] (k t s : ℕ) :
    (messagePoly F k t * errorLocatorVarPoly F k t).coeff s =
      linearizedProductVar F k t s := by
  rw [messagePoly_def, errorLocatorVarPoly_eq_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]

/-- For `t + k ≤ s`, `linearizedProductVar F k t s = 0`. -/
theorem linearizedProductVar_eq_zero_of_le (F : Type*) [CommSemiring F] {k t s : ℕ}
    (hs : t + k ≤ s) :
    linearizedProductVar F k t s = 0 := by
  rw [linearizedProductVar_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  exact ite_eq_right (fun _ ↦ by omega)

/-- Linearized reformulation of `bilinearSystemEq a b k t l`:
`bilinearSystemEq a b k t l =`
`∑_{s=0}^{t+k-1} a_l^s z_s - (b_l a_l^t + ∑_{j=0}^{t-1} b_l a_l^j λ_j)`. -/
theorem bilinearSystemEq_eq_linearized {F : Type*} [CommRing F] {n : ℕ}
    (a b : Fin n → F) (k t : ℕ) (l : Fin n) :
    bilinearSystemEq a b k t l =
      (∑ s : Fin (t + k), MvPolynomial.C (a l ^ (s : ℕ)) * linearizedProductVar F k t s) -
      (MvPolynomial.C (b l * a l ^ t) +
        ∑ j : Fin t, MvPolynomial.C (b l * a l ^ (j : ℕ)) * MvPolynomial.X (Sum.inr j)) := by
  have hsum2 :
      (∑ j : Fin (t + 1), (MvPolynomial.C (b l * a l ^ (j : ℕ)) : MvPolynomial (Unknown k t) F) *
        if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1) =
      MvPolynomial.C (b l * a l ^ t) +
        ∑ j : Fin t, MvPolynomial.C (b l * a l ^ (j : ℕ)) *
          MvPolynomial.X (Sum.inr j : Unknown k t) := by
    rw [Fin.sum_univ_castSucc, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.isLt]
  have hsum1 :
      (∑ s : Fin (t + k), MvPolynomial.C (a l ^ (s : ℕ)) * linearizedProductVar F k t s) =
      ∑ i : Fin k, ∑ j : Fin (t + 1),
        MvPolynomial.C (a l ^ ((i : ℕ) + (j : ℕ))) * MvPolynomial.X (Sum.inl i) *
          (if hj : (j : ℕ) < t then MvPolynomial.X (Sum.inr ⟨j, hj⟩) else 1) := by
    simp_rw [linearizedProductVar_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : (i : ℕ) + (j : ℕ) < t + k := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + (j : ℕ), hij⟩]
    · simp [mul_assoc]
    · intro s _ hs
      have hne : (i : ℕ) + (j : ℕ) ≠ (s : ℕ) := fun h ↦ hs (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [bilinearSystemEq_def, hsum1, hsum2]

end LinearizedSystem

end Papers.arxiv_2102_02544
