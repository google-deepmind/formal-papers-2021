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

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2102_02544.BilinearSystem
public import Papers.arxiv_2102_02544.MacaulayAlgorithm

/-!
# Key Equation System and Equivalence with the Bilinear Decoding System

This module formalizes the univariate key equation polynomial system
$P(X)\Lambda(X) \equiv R(X)\Lambda(X) \pmod{G(X)}$ (`keyEquationPoly`, `keyEquationRemPoly`,
`keyEquationList`), Lagrange coefficient reconstruction (`lagrange_coeff_expansion`), linear span
and $D$-Gröbner span equivalence with the bilinear system (`span_keyEquationList_eq`,
`dGroebnerSpan_keyEquationList_eq`), and the direct linear equations obtained from degrees
$d \ge t + k - 1$, following Section 3.1 of Bardet, Mora, and Tillich (`arXiv:2102.02544v3`).

## Main declarations

- **Support vanishing and interpolating polynomials**:
  `Papers.«arxiv-2102.02544».supportVanishingPoly`,
  `Papers.«arxiv-2102.02544».supportVanishingPoly_def`,
  `Papers.«arxiv-2102.02544».monic_supportVanishingPoly`,
  `Papers.«arxiv-2102.02544».natDegree_supportVanishingPoly`,
  `Papers.«arxiv-2102.02544».degree_supportVanishingPoly`,
  `Papers.«arxiv-2102.02544».eval_supportVanishingPoly`,
  `Papers.«arxiv-2102.02544».eval_supportVanishingPoly_at`,
  `Papers.«arxiv-2102.02544».lagrangeInterpPoly`,
  `Papers.«arxiv-2102.02544».lagrangeInterpPoly_def`,
  `Papers.«arxiv-2102.02544».degree_lagrangeInterpPoly_lt`,
  `Papers.«arxiv-2102.02544».eval_lagrangeInterpPoly`.
- **Lagrange coefficient reconstruction**:
  `Papers.«arxiv-2102.02544».lagrange_poly_expansion`,
  `Papers.«arxiv-2102.02544».lagrange_coeff_expansion`.
- **Key equation system and span equivalence**:
  `Papers.«arxiv-2102.02544».keyEquationPoly`,
  `Papers.«arxiv-2102.02544».keyEquationPoly_def`,
  `Papers.«arxiv-2102.02544».keyEquationRemPoly`,
  `Papers.«arxiv-2102.02544».keyEquationRemPoly_def`,
  `Papers.«arxiv-2102.02544».keyEquationList`,
  `Papers.«arxiv-2102.02544».keyEquationList_def`,
  `Papers.«arxiv-2102.02544».degree_keyEquationRemPoly_lt`,
  `Papers.«arxiv-2102.02544».eval_keyEquationRemPoly_eq_bilinearSystemEq`,
  `Papers.«arxiv-2102.02544».totalDegree_coeff_keyEquationRemPoly_le`,
  `Papers.«arxiv-2102.02544».span_keyEquationList_eq`,
  `Papers.«arxiv-2102.02544».dGroebnerSpan_keyEquationList_eq`.
- **Direct linear equations from high-degree coefficients**:
  `Papers.«arxiv-2102.02544».coeff_keyEquationRemPoly_of_add_le`,
  `Papers.«arxiv-2102.02544».coeff_keyEquationRemPoly_top`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`, Section 3.1,
  `\label{ss:Sudan}`):
  - Support vanishing polynomial $G(X)$ and interpolating polynomial $R(X)$:
    `Papers.«arxiv-2102.02544».supportVanishingPoly`,
    `Papers.«arxiv-2102.02544».lagrangeInterpPoly`.
  - Key equation `\label{eq:bilinear_better}`:
    `Papers.«arxiv-2102.02544».keyEquationPoly`,
    `Papers.«arxiv-2102.02544».keyEquationRemPoly`,
    `Papers.«arxiv-2102.02544».keyEquationList`.
  - Fact 2 (Lagrange coefficient expansion):
    `Papers.«arxiv-2102.02544».lagrange_poly_expansion`,
    `Papers.«arxiv-2102.02544».lagrange_coeff_expansion`.
  - Proposition 1 (linear equivalence of `\label{eq:bilinear}` and `\label{eq:bilinear_better}`):
    `Papers.«arxiv-2102.02544».span_keyEquationList_eq`,
    `Papers.«arxiv-2102.02544».dGroebnerSpan_keyEquationList_eq`.
  - Direct linear equations in degrees $\llbracket t+k, n-1 \rrbracket$ and $t+k-1$:
    `Papers.«arxiv-2102.02544».coeff_keyEquationRemPoly_of_add_le`,
    `Papers.«arxiv-2102.02544».coeff_keyEquationRemPoly_top`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators

/-! ### 1. Support vanishing polynomial and Lagrange interpolating polynomial -/

section SupportAndInterpolation

/-- Vanishing polynomial `G(X) = ∏_{l} (X - a_l)` of the evaluation support `a : ι → F`. -/
def supportVanishingPoly {F ι : Type*} [CommRing F] [Fintype ι] (a : ι → F) : F[X] :=
  Lagrange.nodal Finset.univ a

/-- Defining product formula for `supportVanishingPoly`. -/
theorem supportVanishingPoly_def {F ι : Type*} [CommRing F] [Fintype ι] (a : ι → F) :
    supportVanishingPoly a = ∏ l : ι, (Polynomial.X - Polynomial.C (a l)) :=
  rfl

/-- `supportVanishingPoly a` is monic. -/
theorem monic_supportVanishingPoly {F ι : Type*} [CommRing F] [Fintype ι] (a : ι → F) :
    (supportVanishingPoly a).Monic :=
  Lagrange.nodal_monic

/-- Over a nontrivial ring `F`, `(supportVanishingPoly a).natDegree = Fintype.card ι`. -/
theorem natDegree_supportVanishingPoly {F ι : Type*} [CommRing F] [Nontrivial F] [Fintype ι]
    (a : ι → F) :
    (supportVanishingPoly a).natDegree = Fintype.card ι := by
  rw [supportVanishingPoly_def, Polynomial.natDegree_prod_of_monic Finset.univ
    (fun l ↦ Polynomial.X - Polynomial.C (a l))
    (fun l _ ↦ Polynomial.monic_X_sub_C (a l))]
  simp

/-- Over a nontrivial ring `F`, `(supportVanishingPoly a).degree = Fintype.card ι`. -/
theorem degree_supportVanishingPoly {F ι : Type*} [CommRing F] [Nontrivial F] [Fintype ι]
    (a : ι → F) :
    (supportVanishingPoly a).degree = Fintype.card ι := by
  rw [Polynomial.degree_eq_natDegree (monic_supportVanishingPoly a).ne_zero,
    natDegree_supportVanishingPoly]

/-- Pointwise evaluation formula for `supportVanishingPoly`. -/
@[simp, grind =]
theorem eval_supportVanishingPoly {F ι : Type*} [CommRing F] [Fintype ι] (a : ι → F) (x : F) :
    (supportVanishingPoly a).eval x = ∏ l : ι, (x - a l) := by
  rw [supportVanishingPoly_def, Polynomial.eval_prod]
  simp

/-- `supportVanishingPoly a` vanishes at every support point `a l`. -/
theorem eval_supportVanishingPoly_at {F ι : Type*} [CommRing F] [Fintype ι] (a : ι → F)
    (l : ι) :
    (supportVanishingPoly a).eval (a l) = 0 := by
  rw [eval_supportVanishingPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (sub_self (a l))

/-- Lagrange interpolating polynomial `R(X)` of degree `< Fintype.card ι` satisfying
`R(a l) = b l` for injective `a : ι → F`. -/
def lagrangeInterpPoly {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (a b : ι → F) :
    F[X] :=
  Lagrange.interpolate Finset.univ a b

/-- Defining formula for `lagrangeInterpPoly`. -/
theorem lagrangeInterpPoly_def {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (a b : ι → F) :
    lagrangeInterpPoly a b = Lagrange.interpolate Finset.univ a b := rfl

private lemma degree_basisDivisor_le {F : Type*} [Field F] (x y : F) :
    (Lagrange.basisDivisor x y).degree ≤ 1 := by
  rw [Lagrange.basisDivisor]
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have h1 : (Polynomial.C (x - y)⁻¹).degree ≤ 0 := Polynomial.degree_C_le
  have h2 : (Polynomial.X - Polynomial.C y).degree ≤ 1 := Polynomial.degree_X_sub_C_le y
  exact (add_le_add h1 h2).trans (by simp)

/-- `lagrangeInterpPoly a b` has degree strictly less than `Fintype.card ι`. -/
theorem degree_lagrangeInterpPoly_lt {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (a b : ι → F) :
    (lagrangeInterpPoly a b).degree < Fintype.card ι := by
  rw [lagrangeInterpPoly_def, Lagrange.interpolate_apply]
  refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  rw [Lagrange.basis]
  have hle : (∏ j ∈ Finset.univ.erase i, Lagrange.basisDivisor (a i) (a j)).degree ≤
      ∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (a i) (a j)).degree :=
    Polynomial.degree_prod_le _ _
  have hsum : (∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (a i) (a j)).degree) ≤
      ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := by
    calc
      (∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (a i) (a j)).degree)
        ≤ ∑ _j ∈ Finset.univ.erase i, (1 : WithBot ℕ) :=
          Finset.sum_le_sum fun j _ ↦ degree_basisDivisor_le (a i) (a j)
      _ = ((Finset.univ.erase i).card : WithBot ℕ) := by simp
      _ = ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hC : (Polynomial.C (b i)).degree ≤ 0 := Polynomial.degree_C_le
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hlt : (Fintype.card ι - 1 : ℕ) < Fintype.card ι := Nat.sub_lt hpos Nat.zero_lt_one
  calc
    (Polynomial.C (b i)).degree +
        (∏ j ∈ Finset.univ.erase i, Lagrange.basisDivisor (a i) (a j)).degree
      ≤ 0 + ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := add_le_add hC (hle.trans hsum)
    _ = ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := zero_add _
    _ < (Fintype.card ι : WithBot ℕ) := Nat.cast_lt.mpr hlt

/-- For injective `a : ι → F`, `lagrangeInterpPoly a b` evaluates to `b l` at `a l`. -/
theorem eval_lagrangeInterpPoly {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {a : ι → F} (ha : Function.Injective a) (b : ι → F) (l : ι) :
    (lagrangeInterpPoly a b).eval (a l) = b l :=
  Lagrange.eval_interpolate_at_node b ha.injOn (Finset.mem_univ l)

end SupportAndInterpolation

/-! ### 2. Lagrange polynomial and coefficient reconstruction -/

section LagrangeExpansion

private lemma isCoprime_X_sub_C_algebraMap {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {x y : F} (hxy : x ≠ y) :
    IsCoprime (Polynomial.X - Polynomial.C (algebraMap F A x))
      (Polynomial.X - Polynomial.C (algebraMap F A y)) := by
  obtain ⟨u, hu⟩ := (sub_ne_zero.mpr hxy).isUnit
  refine ⟨-Polynomial.C (algebraMap F A (u⁻¹ : F)), Polynomial.C (algebraMap F A (u⁻¹ : F)), ?_⟩
  have hdiff : Polynomial.C (algebraMap F A x) - Polynomial.C (algebraMap F A y) =
      Polynomial.C (algebraMap F A (u : F)) := by
    rw [← map_sub, ← map_sub, hu]
  calc
    -Polynomial.C (algebraMap F A (u⁻¹ : F)) * (Polynomial.X - Polynomial.C (algebraMap F A x)) +
        Polynomial.C (algebraMap F A (u⁻¹ : F)) *
          (Polynomial.X - Polynomial.C (algebraMap F A y))
      = Polynomial.C (algebraMap F A (u⁻¹ : F)) *
          (Polynomial.C (algebraMap F A x) - Polynomial.C (algebraMap F A y)) := by ring
    _ = Polynomial.C (algebraMap F A (u⁻¹ : F)) * Polynomial.C (algebraMap F A (u : F)) := by
        rw [hdiff]
    _ = Polynomial.C (algebraMap F A ((u⁻¹ : F) * (u : F))) := by
        rw [← map_mul, ← map_mul]
    _ = 1 := by rw [← Units.val_inv_eq_inv_val, Units.inv_mul, map_one, map_one]

/-- Over any `F`-algebra `A`, a polynomial `Q : A[X]` of degree strictly less than
`Fintype.card ι` equals its Lagrange interpolation polynomial at injective nodes `a : ι → F`. -/
theorem lagrange_poly_expansion {F A ι : Type*} [Field F] [CommRing A] [Algebra F A]
    [Fintype ι] [DecidableEq ι] {a : ι → F} (ha : Function.Injective a)
    {Q : A[X]} (hQ : Q.degree < Fintype.card ι) :
    Q = ∑ l : ι,
      Q.eval (algebraMap F A (a l)) •
        ((Lagrange.basis Finset.univ a l).map (algebraMap F A)) := by
  nontriviality A
  let f := algebraMap F A
  let Q₀ : A[X] := ∑ l : ι, Q.eval (f (a l)) • ((Lagrange.basis Finset.univ a l).map f)
  have hQ₀_deg : Q₀.degree < Fintype.card ι := by
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro l _
    refine (Polynomial.degree_smul_le (Q.eval (f (a l))) _).trans_lt ?_
    refine Polynomial.degree_map_le.trans_lt ?_
    rw [Lagrange.degree_basis ha.injOn (Finset.mem_univ l), Nat.cast_lt]
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨l⟩
    exact Nat.sub_lt hpos Nat.zero_lt_one
  have hQ₀_eval : ∀ l' : ι, Q₀.eval (f (a l')) = Q.eval (f (a l')) := by
    intro l'
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single l']
    · rw [Polynomial.eval_smul, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        Lagrange.eval_basis_self ha.injOn (Finset.mem_univ l'), smul_eq_mul, map_one, mul_one]
    · intro l _ hll'
      rw [Polynomial.eval_smul, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        Lagrange.eval_basis_of_ne hll' (Finset.mem_univ l'), smul_eq_mul, map_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ l') hmem
  have hdvd : (supportVanishingPoly a).map f ∣ Q - Q₀ := by
    rw [supportVanishingPoly_def, Polynomial.map_prod]
    refine Finset.prod_dvd_of_coprime ?_ fun l _ ↦ ?_
    · intro l₁ _ l₂ _ hne
      simpa using isCoprime_X_sub_C_algebraMap (A := A) (ha.ne hne)
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hQ₀_eval l,
        sub_self]
  obtain ⟨H, hH⟩ := hdvd
  have hmon : ((supportVanishingPoly a).map f).Monic :=
    (monic_supportVanishingPoly a).map f
  by_cases hH0 : H = 0
  · rw [hH0, mul_zero, sub_eq_zero] at hH
    exact hH
  · exfalso
    have hdeg_lhs : (Q - Q₀).degree < Fintype.card ι :=
      (Polynomial.degree_sub_le Q Q₀).trans_lt (max_lt hQ hQ₀_deg)
    have hdeg_rhs : (((supportVanishingPoly a).map f) * H).degree =
        (H.natDegree : WithBot ℕ) + (Fintype.card ι : WithBot ℕ) := by
      rw [mul_comm, hmon.degree_mul, (monic_supportVanishingPoly a).degree_map f,
        degree_supportVanishingPoly, Polynomial.degree_eq_natDegree hH0]
    rw [hH, hdeg_rhs, ← Nat.cast_add, Nat.cast_lt] at hdeg_lhs
    omega

/-- For any polynomial `Q : A[X]` of degree `< Fintype.card ι` over an `F`-algebra `A`, every
coefficient `Q.coeff d` is an `F`-linear combination of the point evaluations
`Q.eval (algebraMap F A (a l))` at injective nodes `a : ι → F`. -/
theorem lagrange_coeff_expansion {F A ι : Type*} [Field F] [CommRing A] [Algebra F A]
    [Fintype ι] [DecidableEq ι] {a : ι → F} (ha : Function.Injective a)
    {Q : A[X]} (hQ : Q.degree < Fintype.card ι) (d : ℕ) :
    Q.coeff d = ∑ l : ι,
      (Lagrange.basis Finset.univ a l).coeff d • Q.eval (algebraMap F A (a l)) := by
  conv_lhs => rw [lagrange_poly_expansion ha hQ]
  change (Polynomial.lcoeff A d)
      (∑ l : ι, Q.eval (algebraMap F A (a l)) •
        ((Lagrange.basis Finset.univ a l).map (algebraMap F A))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_map,
    Algebra.smul_def, mul_comm, ← Algebra.smul_def, Algebra.algebraMap_self (R := A),
    RingHom.id_apply]

end LagrangeExpansion

/-! ### 3. Key equation system and span equivalence -/

section KeyEquation

/-- Key equation numerator `Q(X) = P(X) * Λ(X) - R(X) * Λ(X)` over
`(MvPolynomial (Unknown k t) F)[X]`. -/
def keyEquationPoly (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  messagePoly F k t * errorLocatorVarPoly F k t -
    (lagrangeInterpPoly a b).map MvPolynomial.C * errorLocatorVarPoly F k t

/-- Defining formula for `keyEquationPoly`. -/
theorem keyEquationPoly_def (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    keyEquationPoly F a b k t =
      messagePoly F k t * errorLocatorVarPoly F k t -
        (lagrangeInterpPoly a b).map MvPolynomial.C * errorLocatorVarPoly F k t :=
  rfl

/-- Key equation remainder `S(X) = (P(X) * Λ(X) - R(X) * Λ(X)) %ₘ G(X)`. -/
def keyEquationRemPoly (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    (MvPolynomial (Unknown k t) F)[X] :=
  keyEquationPoly F a b k t %ₘ (supportVanishingPoly a).map MvPolynomial.C

/-- Defining formula for `keyEquationRemPoly`. -/
theorem keyEquationRemPoly_def (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    keyEquationRemPoly F a b k t =
      keyEquationPoly F a b k t %ₘ (supportVanishingPoly a).map MvPolynomial.C :=
  rfl

/-- The list of `n` key-equation polynomials `(keyEquationRemPoly F a b k t).coeff d` for
`d : Fin n`. -/
def keyEquationList (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    List (MvPolynomial (Unknown k t) F) :=
  List.ofFn fun d : Fin n ↦ (keyEquationRemPoly F a b k t).coeff d

/-- Defining formula for `keyEquationList`. -/
theorem keyEquationList_def (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    keyEquationList F a b k t =
      List.ofFn fun d : Fin n ↦ (keyEquationRemPoly F a b k t).coeff d :=
  rfl

@[simp, grind =]
theorem mem_keyEquationList (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ)
    (f : MvPolynomial (Unknown k t) F) :
    f ∈ keyEquationList F a b k t ↔
      ∃ d : Fin n, (keyEquationRemPoly F a b k t).coeff d = f := by
  rw [keyEquationList_def, List.mem_ofFn]

@[simp]
theorem length_keyEquationList (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    (keyEquationList F a b k t).length = n := by
  rw [keyEquationList_def, List.length_ofFn]

/-- `keyEquationRemPoly F a b k t` has degree strictly less than `n`. -/
theorem degree_keyEquationRemPoly_lt (F : Type*) [Field F] {n : ℕ} (a b : Fin n → F) (k t : ℕ) :
    (keyEquationRemPoly F a b k t).degree < n := by
  have hmon : ((supportVanishingPoly a).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)).Monic :=
    (monic_supportVanishingPoly a).map _
  calc
    (keyEquationRemPoly F a b k t).degree
      < ((supportVanishingPoly a).map
          (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)).degree :=
        Polynomial.degree_modByMonic_lt _ hmon
    _ = (supportVanishingPoly a).degree :=
        (monic_supportVanishingPoly a).degree_map _
    _ = Fintype.card (Fin n) := degree_supportVanishingPoly a
    _ = n := by simp

private lemma eval_keyEquationPoly_eq_bilinearSystemEq {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) (k t : ℕ) (l : Fin n) :
    (keyEquationPoly F a b k t).eval (MvPolynomial.C (a l)) =
      bilinearSystemEq a b k t l := by
  rw [keyEquationPoly_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_map, Polynomial.eval₂_at_apply, eval_lagrangeInterpPoly ha b l,
    bilinearSystemEq_eq_eval, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C]

/-- Evaluating `keyEquationRemPoly F a b k t` at `MvPolynomial.C (a l)` recovers
`bilinearSystemEq a b k t l`. -/
theorem eval_keyEquationRemPoly_eq_bilinearSystemEq {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) (k t : ℕ) (l : Fin n) :
    (keyEquationRemPoly F a b k t).eval (MvPolynomial.C (a l)) =
      bilinearSystemEq a b k t l := by
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  have hdiv := Polynomial.modByMonic_add_div (keyEquationPoly F a b k t) G_M
  have hev := congrArg (fun P ↦ P.eval (MvPolynomial.C (a l))) hdiv
  have hG0 : G_M.eval (MvPolynomial.C (a l)) = 0 := by
    rw [Polynomial.eval_map_apply, eval_supportVanishingPoly_at, map_zero]
  rw [Polynomial.eval_add, Polynomial.eval_mul, hG0, zero_mul, add_zero] at hev
  exact hev.trans (eval_keyEquationPoly_eq_bilinearSystemEq ha b k t l)

/-- Every coefficient of `keyEquationRemPoly F a b k t` has total degree at most `2`. -/
theorem totalDegree_coeff_keyEquationRemPoly_le (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) (k t d : ℕ) :
    ((keyEquationRemPoly F a b k t).coeff d).totalDegree ≤ 2 := by
  have hP : coeffTotalDegreeLE 1 (messagePoly F k t) := totalDegree_coeff_messagePoly_le F k t
  have hLam : coeffTotalDegreeLE 1 (errorLocatorVarPoly F k t) :=
    totalDegree_coeff_errorLocatorVarPoly_le F k t
  have hR : coeffTotalDegreeLE 0 ((lagrangeInterpPoly a b).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)) := by
    intro i
    simp [Polynomial.coeff_map]
  have hQ : coeffTotalDegreeLE 2 (keyEquationPoly F a b k t) := by
    intro i
    rw [keyEquationPoly_def, Polynomial.coeff_sub]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact hP.mul hLam i
    · exact (hR.mul hLam i).trans (by omega)
  exact (hQ.modByMonic_map_C (monic_supportVanishingPoly a)) d

/-- For injective `a : Fin n → F`, the `n` key equations in `keyEquationList F a b k t` span the
exact same `F`-vector space as the `n` bilinear equations in `bilinearSystemList a b k t`. -/
theorem span_keyEquationList_eq (F : Type*) [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) (k t : ℕ) :
    Submodule.span F {f | f ∈ keyEquationList F a b k t} =
      Submodule.span F {f | f ∈ bilinearSystemList a b k t} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro f hf
    rw [Set.mem_ofPred_eq, mem_keyEquationList] at hf
    obtain ⟨d, rfl⟩ := hf
    have hdeg : (keyEquationRemPoly F a b k t).degree < Fintype.card (Fin n) := by
      simpa using degree_keyEquationRemPoly_lt F a b k t
    rw [lagrange_coeff_expansion ha hdeg d]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Set.mem_ofPred_eq, mem_bilinearSystemList]
    refine ⟨l, ?_⟩
    simp only [MvPolynomial.algebraMap_eq]
    rw [eval_keyEquationRemPoly_eq_bilinearSystemEq ha]
  · refine Submodule.span_le.mpr ?_
    rintro f hf
    rw [Set.mem_ofPred_eq, mem_bilinearSystemList] at hf
    obtain ⟨l, rfl⟩ := hf
    rw [← eval_keyEquationRemPoly_eq_bilinearSystemEq ha]
    have hdeg : (keyEquationRemPoly F a b k t).degree < n :=
      degree_keyEquationRemPoly_lt F a b k t
    have hsum : (keyEquationRemPoly F a b k t).eval (MvPolynomial.C (a l)) =
        ∑ d : Fin n, (a l ^ (d : ℕ)) • (keyEquationRemPoly F a b k t).coeff d := by
      by_cases h0 : keyEquationRemPoly F a b k t = 0
      · simp [h0]
      · rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg),
          ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_pow, mul_comm]
    rw [hsum]
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Set.mem_ofPred_eq, mem_keyEquationList]
    exact ⟨d, rfl⟩

/-- The `D`-Gröbner span of `keyEquationList F a b k t` coincides with that of
`bilinearSystemList a b k t` for every `D ≥ 2`. -/
theorem dGroebnerSpan_keyEquationList_eq {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) (k t : ℕ)
    {m : MonomialOrder (Unknown k t)} (hm : IsGradedMonomialOrder m) {D : ℕ} (hD : 2 ≤ D) :
    dGroebnerSpan m D (keyEquationList F a b k t) =
      dGroebnerSpan m D (bilinearSystemList a b k t) := by
  refine dGroebnerSpan_eq_of_span_eq hm D (span_keyEquationList_eq F ha b k t) ?_ ?_
  · intro f hf
    obtain ⟨d, rfl⟩ := (mem_keyEquationList F a b k t f).mp hf
    exact (totalDegree_coeff_keyEquationRemPoly_le F a b k t d).trans hD
  · intro f hf
    obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b k t f).mp hf
    exact (totalDegree_bilinearSystemEq_le a b k t l).trans hD

end KeyEquation

/-! ### 4. Direct linear equations from high-degree coefficients -/

section DirectLinearEquations

private lemma degree_messagePoly_mul_errorLocatorVarPoly_lt (F : Type*) [CommSemiring F]
    [Nontrivial F] (k t : ℕ) :
    (messagePoly F k t * errorLocatorVarPoly F k t).degree < t + k := by
  calc
    (messagePoly F k t * errorLocatorVarPoly F k t).degree
      ≤ (messagePoly F k t).degree + (errorLocatorVarPoly F k t).degree :=
        Polynomial.degree_mul_le _ _
    _ = (messagePoly F k t).degree + t := by rw [degree_errorLocatorVarPoly]
    _ < (k : WithBot ℕ) + t :=
        WithBot.add_lt_add_right WithBot.coe_ne_bot (degree_messagePoly_lt F k t)
    _ = ((t + k : ℕ) : WithBot ℕ) := by norm_cast; ring

private lemma modByMonic_messagePoly_mul_errorLocatorVarPoly (F : Type*) [Field F] {n : ℕ}
    (a : Fin n → F) {k t : ℕ} (htk : t + k ≤ n) :
    (messagePoly F k t * errorLocatorVarPoly F k t) %ₘ
      (supportVanishingPoly a).map (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F) =
    messagePoly F k t * errorLocatorVarPoly F k t := by
  refine Polynomial.modByMonic_eq_self_iff
    ((monic_supportVanishingPoly a).map _) |>.mpr ?_
  rw [(monic_supportVanishingPoly a).degree_map _,
    degree_supportVanishingPoly, Fintype.card_fin]
  exact (degree_messagePoly_mul_errorLocatorVarPoly_lt F k t).trans_le (Nat.cast_le.mpr htk)

/-- Direct linear equations in degrees `d ≥ t + k` (in particular `d ∈ ⟦t + k, n - 1⟧`):
`coeff(S(X), X^d) = - coeff((Λ(X) * R(X)) %ₘ G(X), X^d)`, which is affine in the `λ_j`'s. -/
theorem coeff_keyEquationRemPoly_of_add_le (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) {k t d : ℕ} (htk : t + k ≤ n) (hd : t + k ≤ d) :
    (keyEquationRemPoly F a b k t).coeff d =
      -((errorLocatorVarPoly F k t *
          (lagrangeInterpPoly a b).map MvPolynomial.C) %ₘ
          (supportVanishingPoly a).map MvPolynomial.C).coeff d := by
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  rw [keyEquationRemPoly_def, keyEquationPoly_def, Polynomial.sub_modByMonic _ _ G_M,
    modByMonic_messagePoly_mul_errorLocatorVarPoly F a htk]
  have hzero : (messagePoly F k t * errorLocatorVarPoly F k t).coeff d = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt
      ((degree_messagePoly_mul_errorLocatorVarPoly_lt F k t).trans_le (Nat.cast_le.mpr hd))
  rw [Polynomial.coeff_sub, hzero, zero_sub, mul_comm]

/-- Direct linear equation at degree `d = t + k - 1` (for `1 ≤ k` and `t + k ≤ n`):
`coeff(S(X), X^{t + k - 1}) = p_{k - 1} - coeff((Λ(X) * R(X)) %ₘ G(X), X^{t + k - 1})`. -/
theorem coeff_keyEquationRemPoly_top (F : Type*) [Field F] {n : ℕ}
    (a b : Fin n → F) {k t : ℕ} (hk : 1 ≤ k) (htk : t + k ≤ n) :
    (keyEquationRemPoly F a b k t).coeff (t + k - 1) =
      MvPolynomial.X (Sum.inl ⟨k - 1, by omega⟩) -
        ((errorLocatorVarPoly F k t *
            (lagrangeInterpPoly a b).map MvPolynomial.C) %ₘ
            (supportVanishingPoly a).map MvPolynomial.C).coeff (t + k - 1) := by
  let G_M := (supportVanishingPoly a).map
    (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)
  rw [keyEquationRemPoly_def, keyEquationPoly_def, Polynomial.sub_modByMonic _ _ G_M,
    modByMonic_messagePoly_mul_errorLocatorVarPoly F a htk, Polynomial.coeff_sub]
  congr 1
  · have hmul : (messagePoly F k t * errorLocatorVarPoly F k t).coeff ((k - 1) + t) =
        (messagePoly F k t).coeff (k - 1) * (errorLocatorVarPoly F k t).coeff t :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le
        (natDegree_messagePoly_le F k t) (natDegree_errorLocatorVarPoly F k t).le
    have hidx : t + k - 1 = (k - 1) + t := by omega
    rw [hidx, hmul, coeff_messagePoly, dite_eq_left (by omega), coeff_errorLocatorVarPoly,
      ite_eq_left rfl, mul_one]
  · rw [mul_comm]

end DirectLinearEquations

end Papers.arxiv_2102_02544
