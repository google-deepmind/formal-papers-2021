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

public import Papers.arxiv_2102_02544.SymbolicEvaluator

/-!
# Power-Decoding Polynomials $\chi(s, u)$ and Recurrence Identities

This module formalizes the power-decoding polynomials $\chi(s, u)$ and $\chi(s, u)_H$
(`chiPoly`, `chiPolyHigh`), the closed-form product identity for $u < s$
(`chiPoly_eq_mul_of_lt`), their total-degree, variable-support, and univariate-degree bounds,
and Lemmas 6 and 7 (`chiPoly_self`, `chiPoly_mul_messagePoly_sub_succ_of_lt`,
`chiPoly_mul_messagePoly_sub_succ_mod_of_ge`) of Bardet, Mora, and Tillich (`arXiv:2102.02544v3`).

## Main declarations

- **Polynomials $\chi(s, u)$ and $\chi(s, u)_H$**:
  `Papers.«arxiv-2102.02544».chiPoly`,
  `Papers.«arxiv-2102.02544».chiPoly_def`,
  `Papers.«arxiv-2102.02544».chiPoly_eq_mul_of_lt`,
  `Papers.«arxiv-2102.02544».highPart`,
  `Papers.«arxiv-2102.02544».highPart_def`,
  `Papers.«arxiv-2102.02544».coeff_highPart`,
  `Papers.«arxiv-2102.02544».chiPolyHigh`,
  `Papers.«arxiv-2102.02544».chiPolyHigh_def`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_chiPoly`,
  `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_chiPolyHigh`,
  `Papers.«arxiv-2102.02544».vars_coeff_chiPoly_subset`,
  `Papers.«arxiv-2102.02544».vars_coeff_chiPolyHigh_subset`,
  `Papers.«arxiv-2102.02544».degree_chiPoly_le_of_lt`,
  `Papers.«arxiv-2102.02544».degree_chiPoly_lt_of_ge`.
- **Recurrence identities**:
  `Papers.«arxiv-2102.02544».chiPoly_self`,
  `Papers.«arxiv-2102.02544».chiPoly_mul_messagePoly_sub_succ_of_lt`,
  `Papers.«arxiv-2102.02544».chiPoly_mul_messagePoly_sub_succ_mod_of_ge`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`, Sections 3.2 and 3.3):
  - Definitions, closed-form product identity ($u < s$), and degree bounds of $\chi(s, u)$ and
    $\chi(s, u)_H$:
    `Papers.«arxiv-2102.02544».chiPoly`,
    `Papers.«arxiv-2102.02544».chiPoly_eq_mul_of_lt`,
    `Papers.«arxiv-2102.02544».chiPolyHigh`,
    `Papers.«arxiv-2102.02544».coeffTotalDegreeLE_chiPoly`,
    `Papers.«arxiv-2102.02544».vars_coeff_chiPoly_subset`,
    `Papers.«arxiv-2102.02544».degree_chiPoly_le_of_lt`,
    `Papers.«arxiv-2102.02544».degree_chiPoly_lt_of_ge`.
  - Lemma 6 (`\label{lem:chiss}`): `Papers.«arxiv-2102.02544».chiPoly_self`.
  - Lemma 7 (`\label{lem:identity}`):
    `Papers.«arxiv-2102.02544».chiPoly_mul_messagePoly_sub_succ_of_lt`,
    `Papers.«arxiv-2102.02544».chiPoly_mul_messagePoly_sub_succ_mod_of_ge`.

## Formalization Notes

Lemma 6 (`\label{lem:chiss}`) is stated in the preprint without restricting $s$, whereas at $s = 0$
the definition gives $\chi(0, 0) = 0 \bmod 1 = 0 \neq 1 = (\Lambda R + \Omega G)^0$.
`Papers.«arxiv-2102.02544».chiPoly_self` requires `1 ≤ s`; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators

section SymbolicChi

private lemma degree_le_sub_one_of_lt_pd {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (hp : p.degree < n) : p.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  rw [Nat.cast_lt] at hm
  rw [Polynomial.degree_lt_iff_coeff_zero] at hp
  exact hp m (by omega)

private def restrictVarsSubmodulePD (F : Type*) [Field F] {σ : Type*} (S : Finset σ) :
    Submodule F (MvPolynomial σ F) where
  carrier := { p | p.vars ⊆ S }
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    classical
    exact (MvPolynomial.vars_add_subset p q).trans (Finset.union_subset hp hq)
  smul_mem' c {p} hp := by
    classical
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset (by rw [MvPolynomial.vars_C]; exact Finset.empty_subset _) hp)

/-- The power-decoding polynomial `χ(s, u)` over `(MvPolynomial (Unknown k t) F)[X]`. -/
def chiPoly (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t s u : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  if u < s then
    ∑ i ∈ Finset.range (u + 1),
      (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
        errorLocatorVarPoly F k t ^ (s - i) *
        ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
        (symbolicErrorEvaluator F a b k t) ^ i *
        ((supportVanishingPoly a).map MvPolynomial.C) ^ i
  else
    (∑ i ∈ Finset.range s,
      (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
        errorLocatorVarPoly F k t ^ (s - i) *
        ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
        (symbolicErrorEvaluator F a b k t) ^ i *
        ((supportVanishingPoly a).map MvPolynomial.C) ^ i) %ₘ
      (((supportVanishingPoly a).map MvPolynomial.C) ^ s)

/-- Defining formula for `chiPoly`. -/
theorem chiPoly_def (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t s u : ℕ) :
    chiPoly F a b k t s u =
      if u < s then
        ∑ i ∈ Finset.range (u + 1),
          (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
            errorLocatorVarPoly F k t ^ (s - i) *
            ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
            (symbolicErrorEvaluator F a b k t) ^ i *
            ((supportVanishingPoly a).map MvPolynomial.C) ^ i
      else
        (∑ i ∈ Finset.range s,
          (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
            errorLocatorVarPoly F k t ^ (s - i) *
            ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
            (symbolicErrorEvaluator F a b k t) ^ i *
            ((supportVanishingPoly a).map MvPolynomial.C) ^ i) %ₘ
          (((supportVanishingPoly a).map MvPolynomial.C) ^ s) :=
  rfl

/-- High-degree truncation `Q_H` dropping all terms of degree `≤ d`. -/
def highPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) : A[X] :=
  ∑ i ∈ Q.support.filter (fun i ↦ d < i), Polynomial.monomial i (Q.coeff i)

/-- Defining formula for `highPart`. -/
theorem highPart_def {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) :
    highPart d Q = ∑ i ∈ Q.support.filter (fun i ↦ d < i), Polynomial.monomial i (Q.coeff i) :=
  rfl

/-- Coefficient formula for `highPart d Q`. -/
@[simp, grind =]
theorem coeff_highPart {A : Type*} [Semiring A] (d : ℕ) (Q : A[X]) (i : ℕ) :
    (highPart d Q).coeff i = if d < i then Q.coeff i else 0 := by
  change (Polynomial.lcoeff A i)
      (∑ j ∈ Q.support.filter (fun j ↦ d < j), Polynomial.monomial j (Q.coeff j)) = _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hi : d < i
  · rw [ite_eq_left hi]
    by_cases hsupp : i ∈ Q.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        exact ite_eq_right (fun h ↦ absurd h hbi)
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hsupp, hi⟩) hnot
    · rw [Polynomial.notMem_support_iff.mp hsupp]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbsupp := (Finset.mem_filter.mp hb).1
      refine ite_eq_right fun h ↦ ?_
      subst h
      exact hsupp hbsupp
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have hbd := (Finset.mem_filter.mp hb).2
    omega

/-- High-degree part `χ(s, u)_H` dropping all terms of degree `≤ t * s + u * (k - 1)`. -/
def chiPolyHigh (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t s u : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  highPart (t * s + u * (k - 1)) (chiPoly F a b k t s u)

/-- Defining formula for `chiPolyHigh`. -/
theorem chiPolyHigh_def (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t s u : ℕ) :
    chiPolyHigh F a b k t s u = highPart (t * s + u * (k - 1)) (chiPoly F a b k t s u) := rfl

private lemma coeffTotalDegreeLE_pow {σ F : Type*} [CommSemiring F] {d : ℕ}
    {Q : Polynomial (MvPolynomial σ F)} (hQ : coeffTotalDegreeLE d Q) (m : ℕ) :
    coeffTotalDegreeLE (m * d) (Q ^ m) := by
  induction m with
  | zero =>
    intro i
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hQ

private lemma coeffTotalDegreeLE_sum {σ F ι : Type*} [CommSemiring F] (s : Finset ι) {d : ℕ}
    (Q : ι → Polynomial (MvPolynomial σ F)) (hQ : ∀ i ∈ s, coeffTotalDegreeLE d (Q i)) :
    coeffTotalDegreeLE d (∑ i ∈ s, Q i) := by
  intro k
  change ((Polynomial.lcoeff (MvPolynomial σ F) k) (∑ i ∈ s, Q i)).totalDegree ≤ d
  rw [map_sum]
  exact MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ hQ i hi k

private lemma coeffTotalDegreeLE_natCast {σ F : Type*} [CommSemiring F] (c : ℕ) :
    coeffTotalDegreeLE 0 (c : Polynomial (MvPolynomial σ F)) := by
  intro i
  rw [← map_natCast Polynomial.C c, Polynomial.coeff_C]
  split_ifs with h
  · rw [← map_natCast MvPolynomial.C c, MvPolynomial.totalDegree_C]
  · simp

/-- Every coefficient of `chiPoly F a b k t s u` has total degree at most `s`. -/
theorem coeffTotalDegreeLE_chiPoly (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t s u : ℕ) :
    coeffTotalDegreeLE s (chiPoly F a b k t s u) := by
  have hLam : coeffTotalDegreeLE 1 (errorLocatorVarPoly F k t) :=
    totalDegree_coeff_errorLocatorVarPoly_le F k t
  have hOmega : coeffTotalDegreeLE 1 (symbolicErrorEvaluator F a b k t) :=
    coeffTotalDegreeLE_symbolicErrorEvaluator F a b k t
  have hR : coeffTotalDegreeLE 0 ((lagrangeInterpPoly a b).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)) := by
    intro d
    rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
  have hG : coeffTotalDegreeLE 0 ((supportVanishingPoly a).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)) := by
    intro d
    rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
  have hterm : ∀ i ≤ s, coeffTotalDegreeLE s
      ((Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
        errorLocatorVarPoly F k t ^ (s - i) *
        ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
        (symbolicErrorEvaluator F a b k t) ^ i *
        ((supportVanishingPoly a).map MvPolynomial.C) ^ i) := by
    intro i his
    have h1 : coeffTotalDegreeLE (s - i)
        ((Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
          errorLocatorVarPoly F k t ^ (s - i)) := by
      intro d
      have := (coeffTotalDegreeLE_natCast (σ := Unknown k t) (F := F) (Nat.choose u i)).mul
        (coeffTotalDegreeLE_pow hLam (s - i)) d
      omega
    have h2 : coeffTotalDegreeLE (s - i)
        ((Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
          errorLocatorVarPoly F k t ^ (s - i) *
          ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i)) := by
      intro d
      have := h1.mul (coeffTotalDegreeLE_pow hR (u - i)) d
      omega
    have h3 : coeffTotalDegreeLE (s - i + i)
        ((Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
          errorLocatorVarPoly F k t ^ (s - i) *
          ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
          (symbolicErrorEvaluator F a b k t) ^ i) := by
      intro d
      have := h2.mul (coeffTotalDegreeLE_pow hOmega i) d
      omega
    have h4 : coeffTotalDegreeLE (s - i + i)
        ((Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
          errorLocatorVarPoly F k t ^ (s - i) *
          ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
          (symbolicErrorEvaluator F a b k t) ^ i *
          ((supportVanishingPoly a).map MvPolynomial.C) ^ i) := by
      intro d
      have := h3.mul (coeffTotalDegreeLE_pow hG i) d
      omega
    have hsum : s - i + i = s := Nat.sub_add_cancel his
    rwa [hsum] at h4
  rw [chiPoly_def]
  split_ifs with hus
  · refine coeffTotalDegreeLE_sum _ _ fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    exact hterm i (by omega)
  · have hsum_deg : coeffTotalDegreeLE s
        (∑ i ∈ Finset.range s,
          (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
            errorLocatorVarPoly F k t ^ (s - i) *
            ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
            (symbolicErrorEvaluator F a b k t) ^ i *
            ((supportVanishingPoly a).map MvPolynomial.C) ^ i) :=
      coeffTotalDegreeLE_sum _ _ fun i hi ↦ hterm i (Finset.mem_range.mp hi).le
    have hGs_eq : (((supportVanishingPoly a).map MvPolynomial.C) ^ s :
        (MvPolynomial (Unknown k t) F)[X]) =
        ((supportVanishingPoly a) ^ s).map MvPolynomial.C :=
      (Polynomial.map_pow _ _).symm
    rw [hGs_eq]
    exact hsum_deg.modByMonic_map_C ((monic_supportVanishingPoly a).pow s)

/-- Every coefficient of `chiPolyHigh F a b k t s u` has total degree at most `s`. -/
theorem coeffTotalDegreeLE_chiPolyHigh (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t s u : ℕ) :
    coeffTotalDegreeLE s (chiPolyHigh F a b k t s u) := by
  intro d
  rw [chiPolyHigh_def, coeff_highPart]
  split_ifs
  · exact coeffTotalDegreeLE_chiPoly F a b k t s u d
  · simp

private lemma vars_coeff_mul_subset {σ F : Type*} [CommSemiring F]
    {P Q : Polynomial (MvPolynomial σ F)} {S : Finset σ}
    (hP : ∀ d, (P.coeff d).vars ⊆ S) (hQ : ∀ d, (Q.coeff d).vars ⊆ S) (d : ℕ) :
    ((P * Q).coeff d).vars ⊆ S := by
  classical
  rw [Polynomial.coeff_mul]
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  rw [Finset.biUnion_subset]
  intro x _
  exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (hP x.1) (hQ x.2))

private lemma vars_coeff_pow_subset {σ F : Type*} [CommSemiring F]
    {P : Polynomial (MvPolynomial σ F)} {S : Finset σ}
    (hP : ∀ d, (P.coeff d).vars ⊆ S) (m d : ℕ) :
    ((P ^ m).coeff d).vars ⊆ S := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ]
    exact vars_coeff_mul_subset ih hP d

/-- Every coefficient of `chiPoly F a b k t s u` depends only on the error-locator unknowns
`Sum.inr j`. -/
theorem vars_coeff_chiPoly_subset (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t s u d : ℕ) :
    ((chiPoly F a b k t s u).coeff d).vars ⊆ Finset.image Sum.inr Finset.univ := by
  classical
  let S := Finset.image (Sum.inr : Fin t → Unknown k t) Finset.univ
  have hterm : ∀ i m,
      (((Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
        errorLocatorVarPoly F k t ^ (s - i) *
        ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
        (symbolicErrorEvaluator F a b k t) ^ i *
        ((supportVanishingPoly a).map MvPolynomial.C) ^ i).coeff m).vars ⊆ S := by
    intro i m
    refine vars_coeff_mul_subset (vars_coeff_mul_subset (vars_coeff_mul_subset
      (vars_coeff_mul_subset ?_ ?_) ?_) ?_) ?_ m
    · intro r
      rw [← map_natCast Polynomial.C (Nat.choose u i), Polynomial.coeff_C]
      split_ifs
      · rw [← map_natCast MvPolynomial.C (Nat.choose u i), MvPolynomial.vars_C]
        exact Finset.empty_subset _
      · simp
    · exact vars_coeff_pow_subset (vars_coeff_errorLocatorVarPoly_subset F k t) (s - i)
    · exact vars_coeff_pow_subset
        (fun r ↦ by rw [Polynomial.coeff_map, MvPolynomial.vars_C]; exact Finset.empty_subset _)
        (u - i)
    · exact vars_coeff_pow_subset (vars_coeff_symbolicErrorEvaluator_subset F a b k t) i
    · exact vars_coeff_pow_subset
        (fun r ↦ by rw [Polynomial.coeff_map, MvPolynomial.vars_C]; exact Finset.empty_subset _)
        i
  rw [chiPoly_def]
  split_ifs with hus
  · change ((Polynomial.lcoeff (MvPolynomial (Unknown k t) F) d) _).vars ⊆ S
    rw [map_sum]
    refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    rw [Finset.biUnion_subset]
    intro i _
    exact hterm i d
  · let Q := ∑ i ∈ Finset.range s,
      (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
        errorLocatorVarPoly F k t ^ (s - i) *
        ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
        (symbolicErrorEvaluator F a b k t) ^ i *
        ((supportVanishingPoly a).map MvPolynomial.C) ^ i
    have hGs_eq : (((supportVanishingPoly a).map MvPolynomial.C) ^ s :
        (MvPolynomial (Unknown k t) F)[X]) =
        ((supportVanishingPoly a) ^ s).map MvPolynomial.C :=
      (Polynomial.map_pow _ _).symm
    have hQ : coeffInIdeal Q (restrictVarsSubmodulePD F S) := by
      intro r
      change ((Polynomial.lcoeff (MvPolynomial (Unknown k t) F) r) Q).vars ⊆ S
      rw [map_sum]
      refine (MvPolynomial.vars_sum_subset _ _).trans ?_
      rw [Finset.biUnion_subset]
      intro i _
      exact hterm i r
    rw [hGs_eq]
    exact hQ.modByMonic_map_C ((monic_supportVanishingPoly a).pow s) d

/-- Every coefficient of `chiPolyHigh F a b k t s u` depends only on the error-locator unknowns
`Sum.inr j`. -/
theorem vars_coeff_chiPolyHigh_subset (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t s u d : ℕ) :
    ((chiPolyHigh F a b k t s u).coeff d).vars ⊆ Finset.image Sum.inr Finset.univ := by
  rw [chiPolyHigh_def, coeff_highPart]
  split_ifs
  · exact vars_coeff_chiPoly_subset F a b k t s u d
  · simp

private lemma lrPlusOmegaG_eq_mod (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C +
      symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C =
    (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C) %ₘ
      (supportVanishingPoly a).map MvPolynomial.C := by
  let Lam := errorLocatorVarPoly F k t
  let R_M := (lagrangeInterpPoly a b).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hdiv := Polynomial.modByMonic_add_div (Lam * R_M) G_M
  rw [symbolicErrorEvaluator_def]
  calc
    Lam * R_M + -((Lam * R_M) /ₘ G_M) * G_M
      = Lam * R_M - G_M * ((Lam * R_M) /ₘ G_M) := by ring
    _ = (Lam * R_M) %ₘ G_M := (eq_sub_of_add_eq hdiv).symm

/-- Closed-form product identity `χ(s, u) = Λ(X)^{s - u} (Λ(X) R(X) + Ω(X) G(X))^u` when
`u < s`. -/
theorem chiPoly_eq_mul_of_lt (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t : ℕ) {s u : ℕ} (hus : u < s) :
    chiPoly F a b k t s u =
      errorLocatorVarPoly F k t ^ (s - u) *
        (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C +
          symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C) ^ u := by
  let Lam := errorLocatorVarPoly F k t
  let R_M : (MvPolynomial (Unknown k t) F)[X] := (lagrangeInterpPoly a b).map MvPolynomial.C
  let Omega := symbolicErrorEvaluator F a b k t
  let G_M : (MvPolynomial (Unknown k t) F)[X] := (supportVanishingPoly a).map MvPolynomial.C
  symm
  calc
    Lam ^ (s - u) * (Lam * R_M + Omega * G_M) ^ u
      = Lam ^ (s - u) *
          ∑ i ∈ Finset.range (u + 1),
            (Lam * R_M) ^ i * (Omega * G_M) ^ (u - i) *
              (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) := by
          rw [add_pow]
    _ = Lam ^ (s - u) *
          ∑ i ∈ Finset.range (u + 1),
            (Lam * R_M) ^ (u - i) * (Omega * G_M) ^ i *
              (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) := by
          rw [← Finset.sum_range_reflect]
          simp_rw [Nat.add_sub_cancel]
          refine congrArg (Lam ^ (s - u) * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
          have hiu : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.sub_sub_self hiu, Nat.choose_symm hiu]
    _ = ∑ i ∈ Finset.range (u + 1),
          (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
            Lam ^ (s - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiu : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsi : s - u + (u - i) = s - i := by omega
          calc
            Lam ^ (s - u) *
                ((Lam * R_M) ^ (u - i) * (Omega * G_M) ^ i * (Nat.choose u i : _))
              = (Nat.choose u i : _) * (Lam ^ (s - u) * Lam ^ (u - i)) *
                  R_M ^ (u - i) * Omega ^ i * G_M ^ i := by
                rw [mul_pow, mul_pow]
                ring
            _ = (Nat.choose u i : _) * Lam ^ (s - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i := by
                rw [← pow_add, hsi]
    _ = chiPoly F a b k t s u := by rw [chiPoly_def, ite_eq_left hus]

/-- Degree upper bound `(chiPoly F a b k t s u).degree ≤ t * s + u * (n - 1)` when `u < s`. -/
theorem degree_chiPoly_le_of_lt (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t : ℕ) {s u : ℕ} (hus : u < s) :
    (chiPoly F a b k t s u).degree ≤ ((t * s + u * (n - 1) : ℕ) : WithBot ℕ) := by
  have hG : ((supportVanishingPoly a).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)).Monic :=
    (monic_supportVanishingPoly a).map _
  have hLR_deg : (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C +
      symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C).degree ≤
      ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [lrPlusOmegaG_eq_mod]
    apply degree_le_sub_one_of_lt_pd
    calc
      ((errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C) %ₘ
          (supportVanishingPoly a).map MvPolynomial.C).degree <
          ((supportVanishingPoly a).map
            (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)).degree :=
        Polynomial.degree_modByMonic_lt _ hG
      _ = Fintype.card (Fin n) := by
        rw [(monic_supportVanishingPoly a).degree_map _, degree_supportVanishingPoly]
      _ = n := by simp
  rw [chiPoly_eq_mul_of_lt F a b k t hus]
  calc
    (errorLocatorVarPoly F k t ^ (s - u) *
        (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C +
          symbolicErrorEvaluator F a b k t *
            (supportVanishingPoly a).map MvPolynomial.C) ^ u).degree
      ≤ (errorLocatorVarPoly F k t ^ (s - u)).degree +
          ((errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C +
            symbolicErrorEvaluator F a b k t *
              (supportVanishingPoly a).map MvPolynomial.C) ^ u).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ (s - u) • (errorLocatorVarPoly F k t).degree +
          u • (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C +
            symbolicErrorEvaluator F a b k t *
              (supportVanishingPoly a).map MvPolynomial.C).degree :=
        add_le_add (Polynomial.degree_pow_le _ _) (Polynomial.degree_pow_le _ _)
    _ ≤ (s - u) • (t : WithBot ℕ) + u • ((n - 1 : ℕ) : WithBot ℕ) :=
        add_le_add (nsmul_le_nsmul_right (degree_errorLocatorVarPoly F k t).le _)
          (nsmul_le_nsmul_right hLR_deg _)
    _ = (((s - u) * t + u * (n - 1) : ℕ) : WithBot ℕ) := by
        simp only [nsmul_eq_mul]
        norm_cast
    _ ≤ ((t * s + u * (n - 1) : ℕ) : WithBot ℕ) := by
        rw [Nat.cast_le]
        have h1 : (s - u) * t ≤ s * t := Nat.mul_le_mul_right t (Nat.sub_le s u)
        have h2 : s * t = t * s := mul_comm s t
        omega

/-- Degree upper bound `(chiPoly F a b k t s u).degree < s * n` when `1 ≤ s` and `s ≤ u`. -/
theorem degree_chiPoly_lt_of_ge (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F)
    (k t : ℕ) {s u : ℕ} (hs : 1 ≤ s) (hsu : s ≤ u) :
    (chiPoly F a b k t s u).degree < ((s * n : ℕ) : WithBot ℕ) := by
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hGs : (G_M ^ s).Monic := ((monic_supportVanishingPoly a).map _).pow s
  rw [chiPoly_def, ite_eq_right (not_lt.mpr hsu)]
  calc
    (_ %ₘ (G_M ^ s)).degree < (G_M ^ s).degree := Polynomial.degree_modByMonic_lt _ hGs
    _ = s • G_M.degree := by
      have hne : (s : WithBot ℕ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      cases h0 : G_M.degree with
      | bot =>
        exact absurd (Polynomial.degree_eq_bot.mp h0)
          ((monic_supportVanishingPoly a).map _).ne_zero
      | coe d =>
        rw [Polynomial.degree_pow, h0, nsmul_eq_mul]
    _ = ((s * n : ℕ) : WithBot ℕ) := by
      rw [(monic_supportVanishingPoly a).degree_map _, degree_supportVanishingPoly,
        Fintype.card_fin, nsmul_eq_mul]
      norm_cast

/-- Diagonal evaluation `χ(s, s) = (Λ(X) R(X) + Ω(X) G(X))^s` for `1 ≤ s`. -/
theorem chiPoly_self (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ)
    {s : ℕ} (hs : 1 ≤ s) :
    chiPoly F a b k t s s =
      (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C +
        symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C) ^ s := by
  let Lam := errorLocatorVarPoly F k t
  let R_M : (MvPolynomial (Unknown k t) F)[X] := (lagrangeInterpPoly a b).map MvPolynomial.C
  let Omega := symbolicErrorEvaluator F a b k t
  let G_M : (MvPolynomial (Unknown k t) F)[X] := (supportVanishingPoly a).map MvPolynomial.C
  have hG : G_M.Monic := (monic_supportVanishingPoly a).map _
  have hGs : (G_M ^ s).Monic := hG.pow s
  have hbin : (Lam * R_M + Omega * G_M) ^ s =
      ∑ i ∈ Finset.range (s + 1),
        (Nat.choose s i : (MvPolynomial (Unknown k t) F)[X]) *
          Lam ^ (s - i) * R_M ^ (s - i) * Omega ^ i * G_M ^ i := by
    rw [add_pow, ← Finset.sum_range_reflect]
    simp_rw [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_sub_self his, Nat.choose_symm his, mul_pow, mul_pow]
    ring
  rw [chiPoly_def, ite_eq_right (lt_irrefl s)]
  have hsum_eq : (∑ i ∈ Finset.range s,
      (Nat.choose s i : (MvPolynomial (Unknown k t) F)[X]) *
        Lam ^ (s - i) * R_M ^ (s - i) * Omega ^ i * G_M ^ i) %ₘ (G_M ^ s) =
      ((Lam * R_M + Omega * G_M) ^ s) %ₘ (G_M ^ s) := by
    rw [hbin, Finset.sum_range_succ, Polynomial.add_modByMonic]
    have hdiv : G_M ^ s ∣
        (Nat.choose s s : (MvPolynomial (Unknown k t) F)[X]) *
          Lam ^ (s - s) * R_M ^ (s - s) * Omega ^ s * G_M ^ s :=
      dvd_mul_left _ _
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGs).mpr hdiv, add_zero]
  rw [hsum_eq]
  refine (Polynomial.modByMonic_eq_self_iff hGs).mpr ?_
  have hLR_deg : (Lam * R_M + Omega * G_M).degree < G_M.degree := by
    rw [lrPlusOmegaG_eq_mod]
    exact Polynomial.degree_modByMonic_lt _ hG
  have hs_ne : (s : WithBot ℕ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    ((Lam * R_M + Omega * G_M) ^ s).degree
      ≤ s • (Lam * R_M + Omega * G_M).degree := Polynomial.degree_pow_le _ _
    _ < s • G_M.degree := by
        cases hdegG : G_M.degree with
        | bot => exact absurd (Polynomial.degree_eq_bot.mp hdegG) hG.ne_zero
        | coe nG =>
          cases hdegL : (Lam * R_M + Omega * G_M).degree with
          | bot =>
            rw [nsmul_eq_mul, WithBot.mul_bot hs_ne]
            exact WithBot.bot_lt_coe _
          | coe nL =>
            rw [hdegG, hdegL, WithBot.coe_lt_coe] at hLR_deg
            simp only [nsmul_eq_mul]
            exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_left hLR_deg hs)
    _ = (G_M ^ s).degree := by rw [Polynomial.degree_pow]

/-- Exact recurrence `χ(s, u) P - χ(s, u + 1) = Λ^{s - u - 1} (Λ R + Ω G)^u (Λ P - Λ R - Ω G)`
when `u < s`. -/
theorem chiPoly_mul_messagePoly_sub_succ_of_lt (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) (k t : ℕ) {s u : ℕ} (hus : u < s) :
    chiPoly F a b k t s u * messagePoly F k t - chiPoly F a b k t s (u + 1) =
      errorLocatorVarPoly F k t ^ (s - u - 1) *
        (errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C +
          symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C) ^ u *
        (errorLocatorVarPoly F k t * messagePoly F k t -
          errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C -
          symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C) := by
  let Lam := errorLocatorVarPoly F k t
  let P := messagePoly F k t
  let R_M : (MvPolynomial (Unknown k t) F)[X] := (lagrangeInterpPoly a b).map MvPolynomial.C
  let Omega := symbolicErrorEvaluator F a b k t
  let G_M : (MvPolynomial (Unknown k t) F)[X] := (supportVanishingPoly a).map MvPolynomial.C
  have hchi_u : chiPoly F a b k t s u =
      Lam ^ (s - u) * (Lam * R_M + Omega * G_M) ^ u :=
    chiPoly_eq_mul_of_lt F a b k t hus
  have hchi_succ : chiPoly F a b k t s (u + 1) =
      Lam ^ (s - u - 1) * (Lam * R_M + Omega * G_M) ^ (u + 1) := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hus) with hlt | heq
    · exact chiPoly_eq_mul_of_lt F a b k t hlt
    · have hs_eq : s = u + 1 := heq.symm
      rw [hs_eq]
      have h0 : u + 1 - u - 1 = 0 := by omega
      rw [chiPoly_self F a b k t (s := u + 1) (by omega), h0, pow_zero, one_mul]
  obtain ⟨m, hm⟩ : ∃ m, s - u = m + 1 := ⟨s - u - 1, by omega⟩
  have hm0 : s - u - 1 = m := by omega
  have hLam_pow : Lam ^ (s - u) = Lam ^ m * Lam := by
    rw [hm, pow_succ]
  calc
    chiPoly F a b k t s u * P - chiPoly F a b k t s (u + 1)
      = Lam ^ (s - u) * (Lam * R_M + Omega * G_M) ^ u * P -
          Lam ^ m * (Lam * R_M + Omega * G_M) ^ (u + 1) := by
        rw [hchi_u, hchi_succ, hm0]
    _ = (Lam ^ m * Lam) * (Lam * R_M + Omega * G_M) ^ u * P -
          Lam ^ m * ((Lam * R_M + Omega * G_M) ^ u * (Lam * R_M + Omega * G_M)) := by
        rw [hLam_pow, pow_succ]
    _ = Lam ^ (s - u - 1) * (Lam * R_M + Omega * G_M) ^ u *
          (Lam * P - Lam * R_M - Omega * G_M) := by
        rw [hm0]
        ring

private lemma modByMonic_mul_left_pd {R : Type*} [CommRing R] (A B : R[X]) {H : R[X]}
    (hH : H.Monic) :
    ((A %ₘ H) * B) %ₘ H = (A * B) %ₘ H := by
  have hdiv := Polynomial.modByMonic_add_div A H
  have hmul : A * B = (A %ₘ H) * B + H * ((A /ₘ H) * B) := by
    calc
      A * B = (A %ₘ H + H * (A /ₘ H)) * B := by rw [hdiv]
      _ = (A %ₘ H) * B + H * ((A /ₘ H) * B) := by ring
  rw [hmul, Polynomial.add_modByMonic ((A %ₘ H) * B) (H * ((A /ₘ H) * B)),
    (Polynomial.modByMonic_eq_zero_iff_dvd hH).mpr (dvd_mul_right H _), add_zero]

private lemma modByMonic_modByMonic_pd {R : Type*} [CommRing R] (A : R[X]) {H : R[X]}
    (hH : H.Monic) :
    (A %ₘ H) %ₘ H = A %ₘ H := by
  nontriviality R
  exact (Polynomial.modByMonic_eq_self_iff hH).mpr (Polynomial.degree_modByMonic_lt A hH)

private lemma binomial_step_sum_pd {R : Type*} [CommRing R]
    (A₀ B₀ C₀ D₀ : R) (m u : ℕ) :
    (∑ i ∈ Finset.range (m + 1),
        (Nat.choose u i : R) * A₀ ^ (m + 1 - i) * B₀ ^ (u + 1 - i) * C₀ ^ i * D₀ ^ i) +
      (∑ i ∈ Finset.range (m + 1),
        (Nat.choose u i : R) * A₀ ^ (m - i) * B₀ ^ (u - i) * C₀ ^ (i + 1) * D₀ ^ (i + 1)) =
      (∑ i ∈ Finset.range (m + 1),
        (Nat.choose (u + 1) i : R) * A₀ ^ (m + 1 - i) * B₀ ^ (u + 1 - i) * C₀ ^ i * D₀ ^ i) +
        (Nat.choose u m : R) * B₀ ^ (u - m) * C₀ ^ (m + 1) * D₀ ^ (m + 1) := by
  rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
  have htop : (Nat.choose u m : R) * A₀ ^ (m - m) * B₀ ^ (u - m) * C₀ ^ (m + 1) * D₀ ^ (m + 1) =
      (Nat.choose u m : R) * B₀ ^ (u - m) * C₀ ^ (m + 1) * D₀ ^ (m + 1) := by
    rw [Nat.sub_self, pow_zero, mul_one]
  rw [htop]
  have hlow : ((∑ k ∈ Finset.range m, (Nat.choose u (k + 1) : R) * A₀ ^ (m + 1 - (k + 1)) *
        B₀ ^ (u + 1 - (k + 1)) * C₀ ^ (k + 1) * D₀ ^ (k + 1)) +
        (Nat.choose u 0 : R) * A₀ ^ (m + 1 - 0) * B₀ ^ (u + 1 - 0) * C₀ ^ 0 * D₀ ^ 0) +
      (∑ k ∈ Finset.range m, (Nat.choose u k : R) * A₀ ^ (m - k) * B₀ ^ (u - k) *
        C₀ ^ (k + 1) * D₀ ^ (k + 1)) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (u + 1) k : R) * A₀ ^ (m + 1 - k) *
        B₀ ^ (u + 1 - k) * C₀ ^ k * D₀ ^ k := by
    conv_rhs => rw [Finset.sum_range_succ' _ m]
    simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
    rw [add_assoc, add_comm (A₀ ^ (m + 1) * B₀ ^ (u + 1)), ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : m - k = m + 1 - (k + 1) := by omega
    have hk2 : u - k = u + 1 - (k + 1) := by omega
    rw [hk1, hk2, Nat.choose_succ_succ, Nat.cast_add]
    ring
  calc
    _ = (((∑ k ∈ Finset.range m, (Nat.choose u (k + 1) : R) * A₀ ^ (m + 1 - (k + 1)) *
          B₀ ^ (u + 1 - (k + 1)) * C₀ ^ (k + 1) * D₀ ^ (k + 1)) +
          (Nat.choose u 0 : R) * A₀ ^ (m + 1 - 0) * B₀ ^ (u + 1 - 0) * C₀ ^ 0 * D₀ ^ 0) +
        (∑ k ∈ Finset.range m, (Nat.choose u k : R) * A₀ ^ (m - k) * B₀ ^ (u - k) *
          C₀ ^ (k + 1) * D₀ ^ (k + 1))) +
        (Nat.choose u m : R) * B₀ ^ (u - m) * C₀ ^ (m + 1) * D₀ ^ (m + 1) := by ring
    _ = _ := by rw [hlow]

/-- Modular recurrence modulo `G(X)^s` when `s ≤ u`:
`(χ(s, u) P - χ(s, u + 1)) %ₘ G^s =`
`((Λ P - Λ R - Ω G) ∑_{i=0}^{s-1} \binom{u}{i} Λ^{s-1-i} R^{u-i} Ω^i G^i) %ₘ G^s`. -/
theorem chiPoly_mul_messagePoly_sub_succ_mod_of_ge (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) (k t : ℕ) {s u : ℕ} (hsu : s ≤ u) :
    (chiPoly F a b k t s u * messagePoly F k t - chiPoly F a b k t s (u + 1)) %ₘ
        (((supportVanishingPoly a).map MvPolynomial.C) ^ s) =
      ((errorLocatorVarPoly F k t * messagePoly F k t -
          errorLocatorVarPoly F k t * (lagrangeInterpPoly a b).map MvPolynomial.C -
          symbolicErrorEvaluator F a b k t * (supportVanishingPoly a).map MvPolynomial.C) *
        ∑ i ∈ Finset.range s,
          (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
            errorLocatorVarPoly F k t ^ (s - 1 - i) *
            ((lagrangeInterpPoly a b).map MvPolynomial.C) ^ (u - i) *
            (symbolicErrorEvaluator F a b k t) ^ i *
            ((supportVanishingPoly a).map MvPolynomial.C) ^ i) %ₘ
        (((supportVanishingPoly a).map MvPolynomial.C) ^ s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Polynomial.modByMonic_one]
  · let Lam := errorLocatorVarPoly F k t
    let P := messagePoly F k t
    let R_M : (MvPolynomial (Unknown k t) F)[X] := (lagrangeInterpPoly a b).map MvPolynomial.C
    let Omega := symbolicErrorEvaluator F a b k t
    let G_M : (MvPolynomial (Unknown k t) F)[X] := (supportVanishingPoly a).map MvPolynomial.C
    have hG : G_M.Monic := (monic_supportVanishingPoly a).map _
    have hGs : (G_M ^ s).Monic := hG.pow s
    let B := ∑ i ∈ Finset.range s,
      (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
        Lam ^ (s - 1 - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i
    let A := ∑ i ∈ Finset.range s,
      (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
        Lam ^ (s - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i
    have hA_eq : A = Lam * B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his : i < s := Finset.mem_range.mp hi
      have hsi : s - i = (s - 1 - i) + 1 := by omega
      rw [hsi, pow_succ]
      ring
    have hchi_u : chiPoly F a b k t s u = A %ₘ (G_M ^ s) := by
      rw [chiPoly_def, ite_eq_right (not_lt.mpr hsu)]
    have hchi_succ_eq : chiPoly F a b k t s (u + 1) =
        ((Lam * R_M + Omega * G_M) * B) %ₘ (G_M ^ s) := by
      rw [chiPoly_def, ite_eq_right (by omega : ¬ u + 1 < s)]
      have hLRB : (Lam * R_M + Omega * G_M) * B =
          (∑ i ∈ Finset.range s,
            (Nat.choose (u + 1) i : (MvPolynomial (Unknown k t) F)[X]) *
              Lam ^ (s - i) * R_M ^ (u + 1 - i) * Omega ^ i * G_M ^ i) +
            (Nat.choose u (s - 1) : (MvPolynomial (Unknown k t) F)[X]) *
              R_M ^ (u - (s - 1)) * Omega ^ s * G_M ^ s := by
        have hsplit2 : ∀ i ∈ Finset.range s,
            (Lam * R_M + Omega * G_M) *
              ((Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
                Lam ^ (s - 1 - i) * R_M ^ (u - i) * Omega ^ i * G_M ^ i) =
            (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
              Lam ^ (s - i) * R_M ^ (u + 1 - i) * Omega ^ i * G_M ^ i +
            (Nat.choose u i : (MvPolynomial (Unknown k t) F)[X]) *
              Lam ^ (s - 1 - i) * R_M ^ (u - i) * Omega ^ (i + 1) * G_M ^ (i + 1) := by
          intro i hi
          have his : i < s := Finset.mem_range.mp hi
          have hsi : s - i = (s - 1 - i) + 1 := by omega
          have hui : u + 1 - i = (u - i) + 1 := by omega
          rw [hsi, hui, pow_succ, pow_succ, pow_succ, pow_succ]
          ring
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_congr rfl hsplit2, Finset.sum_add_distrib]
        obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
        have hm1 : m + 1 - 1 = m := by omega
        simp_rw [hm1]
        exact binomial_step_sum_pd Lam R_M Omega G_M m u
      rw [hLRB, Polynomial.add_modByMonic]
      have hdiv : G_M ^ s ∣
          (Nat.choose u (s - 1) : (MvPolynomial (Unknown k t) F)[X]) *
            R_M ^ (u - (s - 1)) * Omega ^ s * G_M ^ s :=
        dvd_mul_left _ _
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGs).mpr hdiv, add_zero]
    change (chiPoly F a b k t s u * P - chiPoly F a b k t s (u + 1)) %ₘ (G_M ^ s) =
      ((Lam * P - Lam * R_M - Omega * G_M) * B) %ₘ (G_M ^ s)
    rw [hchi_u, hchi_succ_eq, Polynomial.sub_modByMonic _ _ (G_M ^ s),
      modByMonic_mul_left_pd A P hGs, modByMonic_modByMonic_pd _ hGs,
      hA_eq, ← Polynomial.sub_modByMonic _ _ (G_M ^ s)]
    congr 1
    ring

end SymbolicChi

end Papers.arxiv_2102_02544
