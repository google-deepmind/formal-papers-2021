module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rafael M. Antalan, Jerwin G. De Leon,
   Regine P. Dominguez, "On $k$-dprime Divisor Function Graph", arXiv:2111.02183,
   https://arxiv.org/abs/2111.02183. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Distance
public import Papers.arxiv_2111_02183.EdgesAndDistances

import Mathlib.Tactic.NormNum.Prime

/-!
# Distance-Based and First Zagreb Indices of the $k$-dprime Divisor Function Graph

This module formalizes (under standard Lean axioms) the matrix variants (square distance matrix
and reciprocal distance matrix), matrix-sum expressions, the explicit $\Gamma_3$ distance-matrix
example ($n = p_1 p_2 p_3$ and $n = 30$), and exact closed-form formulas for the Wiener index
$W(\Gamma_k)$, hyper-Wiener index $WW(\Gamma_k)$, Harary index $H(\Gamma_k)$, and first Zagreb
index $M_1(\Gamma_k)$, following compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`) Section 3
(lines 369–573).

## Main declarations

- `Papers.arxiv_2111_02183.sqDistanceMatrix`,
  `Papers.arxiv_2111_02183.reciprocalDistanceMatrix`: the square distance matrix
  $\mathbf{D}^2(G)$ and reciprocal distance matrix $\mathbf{D}^{-1}(G)$, with `_def`, `_apply`,
  symmetry, and isomorphism-reindexing lemmas.
- `Papers.arxiv_2111_02183.two_mul_wienerIndex_eq_sum_distanceMatrix`,
  `Papers.arxiv_2111_02183.wienerIndex_eq_half_sum_distanceMatrix`,
  `Papers.arxiv_2111_02183.hararyIndex_eq_half_sum_reciprocalDistanceMatrix`,
  `Papers.arxiv_2111_02183.hyperWienerIndex_eq_half_wienerIndex_add_quarter_sum_sqDistanceMatrix`
  (matrix-sum formulas for $W(G)$, $H(G)$, and $WW(G)$, ``).
- `Papers.arxiv_2111_02183.gamma3DistanceMatrix`,
  `Papers.arxiv_2111_02183.gamma3SqDistanceMatrix`,
  `Papers.arxiv_2111_02183.gamma3ReciprocalDistanceMatrix`,
  `Papers.arxiv_2111_02183.distanceMatrix_divisorFunctionGraph_three_primes`,
  `Papers.arxiv_2111_02183.sqDistanceMatrix_divisorFunctionGraph_three_primes`,
  `Papers.arxiv_2111_02183.reciprocalDistanceMatrix_divisorFunctionGraph_three_primes`,
  `Papers.arxiv_2111_02183.divisorFunctionGraph_thirty_distance_example`: explicit $8 \times 8$
  distance matrices of $\Gamma_3$ and the $n = 30$ evaluation $W = 37$, $WW = 46$, $H = 47/2$
  (``).
- `Papers.arxiv_2111_02183.wienerIndex_divisorFunctionGraph`: $W(\Gamma_k) = 2^{2k} - 3^k$
  (``).
- `Papers.arxiv_2111_02183.hyperWienerIndex_divisorFunctionGraph`,
  `Papers.arxiv_2111_02183.hyperWienerIndex_divisorFunctionGraph_of_pos`,
  `Papers.arxiv_2111_02183.hyperWienerIndex_divisorFunctionGraph_zero`:
  $WW(\Gamma_k) = 2^{k-1}(2^{k+1} + 2^k + 1) - 2 \cdot 3^k$ (``).
- `Papers.arxiv_2111_02183.hararyIndex_divisorFunctionGraph`,
  `Papers.arxiv_2111_02183.hararyIndex_divisorFunctionGraph_of_pos`,
  `Papers.arxiv_2111_02183.hararyIndex_divisorFunctionGraph_zero`:
  $H(\Gamma_k) = \frac{2^{k-1}(2^k - 3) + 3^k}{2}$ (``).
- `Papers.arxiv_2111_02183.wienerIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.hyperWienerIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.hararyIndex_divisorFunctionGraph_three`: specialization to $k = 3$.
- `Papers.arxiv_2111_02183.firstZagrebIndex_divisorFunctionGraph_sum_range`,
  `Papers.arxiv_2111_02183.firstZagrebIndex_divisorFunctionGraph`,
  `Papers.arxiv_2111_02183.firstZagrebIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.firstZagrebIndex_divisorFunctionGraph_four`,
  `Papers.arxiv_2111_02183.firstZagrebIndex_divisorFunctionGraph_five`: closed-form formula
  $M_1(\Gamma_k) = 2(2^k - 1)^2 + \sum_{j=1}^{k-1} \binom{k}{j}(2^j + 2^{k-j} - 2)^2$ and
  evaluations for $k = 3, 4, 5$.

## Source correspondence

Corresponds to compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`), Section 3 (lines 369–573):
- Matrix definitions (lines 390–391): `sqDistanceMatrix`, `reciprocalDistanceMatrix`.
- Example (``, lines 393–481): `gamma3DistanceMatrix`, `gamma3SqDistanceMatrix`,
  `gamma3ReciprocalDistanceMatrix`, `threePrimesDivisorsEquiv`,
  `distanceMatrix_divisorFunctionGraph_three_primes`,
  `sqDistanceMatrix_divisorFunctionGraph_three_primes`,
  `reciprocalDistanceMatrix_divisorFunctionGraph_three_primes`,
  `divisorFunctionGraph_thirty_distance_example`.
- Remark (``, lines 483–486): `two_mul_wienerIndex_eq_sum_distanceMatrix`,
  `wienerIndex_eq_half_sum_distanceMatrix`, `hararyIndex_eq_half_sum_reciprocalDistanceMatrix`,
  `hyperWienerIndex_eq_half_wienerIndex_add_quarter_sum_sqDistanceMatrix`.
- Theorem (``, lines 490–496): `wienerIndex_divisorFunctionGraph`.
- Theorem (``, lines 513–519): `hyperWienerIndex_divisorFunctionGraph`,
  `hyperWienerIndex_divisorFunctionGraph_of_pos`, `hyperWienerIndex_divisorFunctionGraph_zero`.
- Theorem (``, lines 535–541): `hararyIndex_divisorFunctionGraph`,
  `hararyIndex_divisorFunctionGraph_of_pos`, `hararyIndex_divisorFunctionGraph_zero`.
- Remark (lines 555–557): `wienerIndex_divisorFunctionGraph_three`,
  `hyperWienerIndex_divisorFunctionGraph_three`, `hararyIndex_divisorFunctionGraph_three`.
- Theorem (lines 561–567): `firstZagrebIndex_divisorFunctionGraph_sum_range`,
  `firstZagrebIndex_divisorFunctionGraph`, `firstZagrebIndex_divisorFunctionGraph_three`,
  `firstZagrebIndex_divisorFunctionGraph_four`, `firstZagrebIndex_divisorFunctionGraph_five`.

## Formalization Notes

None in Section 3 (lines 369–573). Note that in Theorems `` and ``, the
exponent $2^{k-1}$ is stated in real arithmetic (`(2 : ℝ) ^ ((k : ℤ) - 1)` for all $k \ge 0$,
and `(2 : ℝ) ^ (k - 1)` for $k \ge 1$, with $WW(\Gamma_0) = H(\Gamma_0) = 0$ at $k = 0$), and in
the First Zagreb Index theorem the empty sum $\sum_{j=1}^{k-1}$ at $k = 0$ gives
$2(2^0 - 1)^2 + 0 = 0 = M_1(\Gamma_0)$.
-/

public section

namespace Papers.arxiv_2111_02183

open Finset
open scoped ArithmeticFunction.omega Finset

/-! ### 1. Square and Reciprocal Distance Matrices and Index Identities -/

section MatrixVariants

variable {V W : Type*}

/-- The **square distance matrix** $\mathbf{D}^2(G)$ of a simple graph $G$ with entries in $R$,
whose $(u, v)$-entry is $(d_G(u, v) : R)^2$. -/
noncomputable def sqDistanceMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] [Pow R ℕ] :
    Matrix V V R :=
  Matrix.of fun u v ↦ (G.dist u v : R) ^ 2

/-- Definitional unfolding of `sqDistanceMatrix`. -/
theorem sqDistanceMatrix_def (G : SimpleGraph V) (R : Type*) [NatCast R] [Pow R ℕ] :
    sqDistanceMatrix G R = Matrix.of fun u v ↦ (G.dist u v : R) ^ 2 := by
  rfl

/-- Entry evaluation of `sqDistanceMatrix`. -/
@[simp, grind =]
theorem sqDistanceMatrix_apply (G : SimpleGraph V) (R : Type*) [NatCast R] [Pow R ℕ]
    (u v : V) : sqDistanceMatrix G R u v = (G.dist u v : R) ^ 2 := by
  rfl

/-- The square distance matrix `sqDistanceMatrix G R` is symmetric. -/
theorem isSymm_sqDistanceMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] [Pow R ℕ] :
    (sqDistanceMatrix G R).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, sqDistanceMatrix_apply, G.dist_comm]

/-- A graph isomorphism `e : G ≃g H` conjugates `sqDistanceMatrix G R` to
`sqDistanceMatrix H R`. -/
theorem Iso.reindex_sqDistanceMatrix {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : Type*) [NatCast R] [Pow R ℕ] :
    (sqDistanceMatrix G R).reindex e e = sqDistanceMatrix H R := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change (G.dist (e.symm u) (e.symm v) : R) ^ 2 = (H.dist u v : R) ^ 2
  have h := e.dist_eq (e.symm u) (e.symm v)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h]

/-- The **reciprocal distance matrix** $\mathbf{D}^{-1}(G)$ of a simple graph $G$ with entries in
$R$, whose $(u, v)$-entry is $1 / (d_G(u, v) : R)$ (with $1 / 0 = 0$ on the diagonal and between
unreachable vertices). -/
noncomputable def reciprocalDistanceMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] [One R]
    [Div R] : Matrix V V R :=
  Matrix.of fun u v ↦ 1 / (G.dist u v : R)

/-- Definitional unfolding of `reciprocalDistanceMatrix`. -/
theorem reciprocalDistanceMatrix_def (G : SimpleGraph V) (R : Type*) [NatCast R] [One R]
    [Div R] :
    reciprocalDistanceMatrix G R = Matrix.of fun u v ↦ 1 / (G.dist u v : R) := by
  rfl

/-- Entry evaluation of `reciprocalDistanceMatrix`. -/
@[simp, grind =]
theorem reciprocalDistanceMatrix_apply (G : SimpleGraph V) (R : Type*) [NatCast R] [One R]
    [Div R] (u v : V) :
    reciprocalDistanceMatrix G R u v = 1 / (G.dist u v : R) := by
  rfl

/-- The reciprocal distance matrix `reciprocalDistanceMatrix G R` is symmetric. -/
theorem isSymm_reciprocalDistanceMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] [One R]
    [Div R] :
    (reciprocalDistanceMatrix G R).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, reciprocalDistanceMatrix_apply, G.dist_comm]

/-- A graph isomorphism `e : G ≃g H` conjugates `reciprocalDistanceMatrix G R` to
`reciprocalDistanceMatrix H R`. -/
theorem Iso.reindex_reciprocalDistanceMatrix {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Type*) [NatCast R] [One R] [Div R] :
    (reciprocalDistanceMatrix G R).reindex e e = reciprocalDistanceMatrix H R := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change 1 / (G.dist (e.symm u) (e.symm v) : R) = 1 / (H.dist u v : R)
  have h := e.dist_eq (e.symm u) (e.symm v)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h]

/-- Twice the real Wiener index equals the sum of all entries of `G.distanceMatrix ℝ`. -/
theorem two_mul_wienerIndex_eq_sum_distanceMatrix (G : SimpleGraph V) [Fintype V] :
    2 * (G.wienerIndex : ℝ) = ∑ u : V, ∑ v : V, G.distanceMatrix ℝ u v := by
  have h : 2 * G.wienerIndex = ∑ u : V, ∑ v : V, G.dist u v :=
    G.two_mul_wienerIndex.trans (Finset.sum_congr rfl fun u _ ↦ G.transmission_def u)
  have hcast : ((2 * G.wienerIndex : ℕ) : ℝ) = ((∑ u : V, ∑ v : V, G.dist u v : ℕ) : ℝ) :=
    congrArg Nat.cast h
  push_cast at hcast
  simpa only [SimpleGraph.distanceMatrix_apply] using hcast

/-- For any finite simple graph $G$, the Wiener index $W(G)$ equals half the sum of all entries in
$\mathbf{D}(G)$. -/
theorem wienerIndex_eq_half_sum_distanceMatrix (G : SimpleGraph V) [Fintype V] :
    (G.wienerIndex : ℝ) = (∑ u : V, ∑ v : V, G.distanceMatrix ℝ u v) / 2 := by
  linarith [two_mul_wienerIndex_eq_sum_distanceMatrix G]

/-- For any finite simple graph $G$, the Harary index $H(G)$ equals half the sum of all entries in
$\mathbf{D}^{-1}(G)$. -/
theorem hararyIndex_eq_half_sum_reciprocalDistanceMatrix (G : SimpleGraph V) [Fintype V] :
    G.hararyIndex = (∑ u : V, ∑ v : V, reciprocalDistanceMatrix G ℝ u v) / 2 := by
  rw [G.hararyIndex_eq_half_sum_inv_distanceMatrix]
  simp only [SimpleGraph.distanceMatrix_apply, reciprocalDistanceMatrix_apply, one_div]
  ring

/-- For any finite simple graph $G$, the hyper-Wiener index $WW(G)$ equals half of $W(G)$ plus a
quarter of the sum of all entries in $\mathbf{D}^2(G)$. -/
theorem hyperWienerIndex_eq_half_wienerIndex_add_quarter_sum_sqDistanceMatrix
    (G : SimpleGraph V) [Fintype V] :
    G.hyperWienerIndex =
      (G.wienerIndex : ℝ) / 2 + (∑ u : V, ∑ v : V, sqDistanceMatrix G ℝ u v) / 4 := by
  rw [G.hyperWienerIndex_eq_half_wienerIndex_add_quarter_sum_sq]
  simp only [SimpleGraph.distanceMatrix_apply, sqDistanceMatrix_apply]

end MatrixVariants

/-! ### 2. Explicit Distance Matrices for $\Gamma_3$ (``) -/

section ExampleThreePrimes

/-- Boolean adjacency table of $\Gamma_3$ in the ordered divisor basis
`[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]` indexed by `Fin 8`. -/
def gamma3Adj (i j : Fin 8) : Bool :=
  match i.1, j.1 with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => false
  | 0, _ | _, 0 | 7, _ | _, 7 => true
  | 1, 4 | 1, 5 | 4, 1 | 5, 1 => true
  | 2, 4 | 2, 6 | 4, 2 | 6, 2 => true
  | 3, 5 | 3, 6 | 5, 3 | 6, 3 => true
  | _, _ => false

/-- Explicit characterization of the Boolean adjacency table `gamma3Adj` on `Fin 8`. -/
theorem gamma3Adj_def (i j : Fin 8) :
    gamma3Adj i j =
      match i.1, j.1 with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => false
      | 0, _ | _, 0 | 7, _ | _, 7 => true
      | 1, 4 | 1, 5 | 4, 1 | 5, 1 => true
      | 2, 4 | 2, 6 | 4, 2 | 6, 2 => true
      | 3, 5 | 3, 6 | 5, 3 | 6, 3 => true
      | _, _ => false := by
  rfl

/-- `gamma3Adj` is irreflexive on the diagonal. -/
@[simp, grind =]
theorem gamma3Adj_self (i : Fin 8) : gamma3Adj i i = false := by
  fin_cases i <;> rfl

/-- `gamma3Adj` is symmetric. -/
theorem gamma3Adj_symm (i j : Fin 8) : gamma3Adj i j = gamma3Adj j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The $8 \times 8$ distance matrix $\mathbf{D}(\Gamma_3)$ indexed by
`[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]`. -/
def gamma3DistanceMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if gamma3Adj i j then 1 else 2

/-- Definitional unfolding of `gamma3DistanceMatrix`. -/
theorem gamma3DistanceMatrix_def :
    gamma3DistanceMatrix =
      Matrix.of fun i j ↦ if i = j then 0 else if gamma3Adj i j then 1 else 2 := by
  rfl

/-- Entry evaluation of `gamma3DistanceMatrix`. -/
@[simp, grind =]
theorem gamma3DistanceMatrix_apply (i j : Fin 8) :
    gamma3DistanceMatrix i j = if i = j then 0 else if gamma3Adj i j then 1 else 2 := by
  rfl

/-- The $8 \times 8$ square distance matrix $\mathbf{D}^2(\Gamma_3)$ indexed by
`[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]`. -/
def gamma3SqDistanceMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if gamma3Adj i j then 1 else 4

/-- Definitional unfolding of `gamma3SqDistanceMatrix`. -/
theorem gamma3SqDistanceMatrix_def :
    gamma3SqDistanceMatrix =
      Matrix.of fun i j ↦ if i = j then 0 else if gamma3Adj i j then 1 else 4 := by
  rfl

/-- Entry evaluation of `gamma3SqDistanceMatrix`. -/
@[simp, grind =]
theorem gamma3SqDistanceMatrix_apply (i j : Fin 8) :
    gamma3SqDistanceMatrix i j = if i = j then 0 else if gamma3Adj i j then 1 else 4 := by
  rfl

/-- The $8 \times 8$ reciprocal distance matrix $\mathbf{D}^{-1}(\Gamma_3)$ indexed by
`[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]`. -/
noncomputable def gamma3ReciprocalDistanceMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if gamma3Adj i j then 1 else 1 / 2

/-- Definitional unfolding of `gamma3ReciprocalDistanceMatrix`. -/
theorem gamma3ReciprocalDistanceMatrix_def :
    gamma3ReciprocalDistanceMatrix =
      Matrix.of fun i j ↦ if i = j then 0 else if gamma3Adj i j then 1 else 1 / 2 := by
  rfl

/-- Entry evaluation of `gamma3ReciprocalDistanceMatrix`. -/
@[simp, grind =]
theorem gamma3ReciprocalDistanceMatrix_apply (i j : Fin 8) :
    gamma3ReciprocalDistanceMatrix i j =
      if i = j then 0 else if gamma3Adj i j then 1 else 1 / 2 := by
  rfl

/-- Explicit ordered divisor table `[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]` indexed by
`Fin 8`. -/
def threePrimesVal (p₁ p₂ p₃ : ℕ) (i : Fin 8) : ℕ :=
  match i.1 with
  | 0 => 1
  | 1 => p₁
  | 2 => p₂
  | 3 => p₃
  | 4 => p₁ * p₂
  | 5 => p₁ * p₃
  | 6 => p₂ * p₃
  | _ => p₁ * p₂ * p₃

/-- Definitional unfolding of `threePrimesVal`. -/
theorem threePrimesVal_def (p₁ p₂ p₃ : ℕ) (i : Fin 8) :
    threePrimesVal p₁ p₂ p₃ i =
      match i.1 with
      | 0 => 1
      | 1 => p₁
      | 2 => p₂
      | 3 => p₃
      | 4 => p₁ * p₂
      | 5 => p₁ * p₃
      | 6 => p₂ * p₃
      | _ => p₁ * p₂ * p₃ := by
  rfl

/-- Explicit value of `threePrimesVal` at index `0`. -/
@[simp, grind =]
theorem threePrimesVal_zero (p₁ p₂ p₃ : ℕ) : threePrimesVal p₁ p₂ p₃ 0 = 1 := by rfl

/-- Explicit value of `threePrimesVal` at index `1`. -/
@[simp, grind =]
theorem threePrimesVal_one (p₁ p₂ p₃ : ℕ) : threePrimesVal p₁ p₂ p₃ 1 = p₁ := by rfl

/-- Explicit value of `threePrimesVal` at index `2`. -/
@[simp, grind =]
theorem threePrimesVal_two (p₁ p₂ p₃ : ℕ) : threePrimesVal p₁ p₂ p₃ 2 = p₂ := by rfl

/-- Explicit value of `threePrimesVal` at index `3`. -/
@[simp, grind =]
theorem threePrimesVal_three (p₁ p₂ p₃ : ℕ) : threePrimesVal p₁ p₂ p₃ 3 = p₃ := by rfl

/-- Explicit value of `threePrimesVal` at index `4`. -/
@[simp, grind =]
theorem threePrimesVal_four (p₁ p₂ p₃ : ℕ) : threePrimesVal p₁ p₂ p₃ 4 = p₁ * p₂ := by rfl

/-- Explicit value of `threePrimesVal` at index `5`. -/
@[simp, grind =]
theorem threePrimesVal_five (p₁ p₂ p₃ : ℕ) : threePrimesVal p₁ p₂ p₃ 5 = p₁ * p₃ := by rfl

/-- Explicit value of `threePrimesVal` at index `6`. -/
@[simp, grind =]
theorem threePrimesVal_six (p₁ p₂ p₃ : ℕ) : threePrimesVal p₁ p₂ p₃ 6 = p₂ * p₃ := by rfl

/-- Explicit value of `threePrimesVal` at index `7`. -/
@[simp, grind =]
theorem threePrimesVal_seven (p₁ p₂ p₃ : ℕ) : threePrimesVal p₁ p₂ p₃ 7 = p₁ * p₂ * p₃ := by rfl

private lemma isKDPrime_three_mul {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    IsKDPrime 3 (p₁ * p₂ * p₃) := by
  have h1 : IsKDPrime 1 p₁ := by
    simpa using isKDPrime_mul_prime isKDPrime_zero_one hp₁ (by simp [hp₁.ne_one])
  have hndvd₂ : ¬ p₂ ∣ p₁ := fun hd ↦ h₁₂ ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hd).symm
  have h12 : IsKDPrime 2 (p₁ * p₂) := isKDPrime_mul_prime h1 hp₂ hndvd₂
  have hndvd₃ : ¬ p₃ ∣ p₁ * p₂ := by
    rw [hp₃.dvd_mul]
    rintro (h31 | h32)
    · exact h₁₃ ((Nat.prime_dvd_prime_iff_eq hp₃ hp₁).mp h31).symm
    · exact h₂₃ ((Nat.prime_dvd_prime_iff_eq hp₃ hp₂).mp h32).symm
  exact isKDPrime_mul_prime h12 hp₃ hndvd₃

private lemma threePrimesVal_mem_divisors {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) (i : Fin 8) :
    threePrimesVal p₁ p₂ p₃ i ∈ (p₁ * p₂ * p₃).divisors := by
  have hne : p₁ * p₂ * p₃ ≠ 0 :=
    (isKDPrime_three_mul hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃).ne_zero
  rw [Nat.mem_divisors]
  refine ⟨?_, hne⟩
  fin_cases i <;> simp only [threePrimesVal]
  · exact one_dvd _
  · exact dvd_mul_of_dvd_left (dvd_mul_right p₁ p₂) p₃
  · exact dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) p₃
  · exact dvd_mul_left p₃ (p₁ * p₂)
  · exact dvd_mul_right (p₁ * p₂) p₃
  · exact ⟨p₂, by ac_rfl⟩
  · exact ⟨p₁, by ac_rfl⟩
  · exact dvd_rfl

private def bit1 (i : Fin 8) : Bool :=
  i.1 == 1 || i.1 == 4 || i.1 == 5 || i.1 == 7

private def bit2 (i : Fin 8) : Bool :=
  i.1 == 2 || i.1 == 4 || i.1 == 6 || i.1 == 7

private def bit3 (i : Fin 8) : Bool :=
  i.1 == 3 || i.1 == 5 || i.1 == 6 || i.1 == 7

private lemma prime_one_dvd_threePrimesVal {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (i : Fin 8) :
    p₁ ∣ threePrimesVal p₁ p₂ p₃ i ↔ bit1 i = true := by
  have hd12 : ¬ p₁ ∣ p₂ := fun h ↦ h₁₂ ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)
  have hd13 : ¬ p₁ ∣ p₃ := fun h ↦ h₁₃ ((Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp h)
  fin_cases i <;> simp only [threePrimesVal, bit1, hp₁.dvd_mul, hd12, hd13,
    hp₁.not_dvd_one, dvd_rfl, or_false] <;> decide

private lemma prime_two_dvd_threePrimesVal {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (i : Fin 8) :
    p₂ ∣ threePrimesVal p₁ p₂ p₃ i ↔ bit2 i = true := by
  have hd21 : ¬ p₂ ∣ p₁ := fun h ↦ h₁₂ ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h).symm
  have hd23 : ¬ p₂ ∣ p₃ := fun h ↦ h₂₃ ((Nat.prime_dvd_prime_iff_eq hp₂ hp₃).mp h)
  fin_cases i <;> simp only [threePrimesVal, bit2, hp₂.dvd_mul, hd21, hd23,
    hp₂.not_dvd_one, dvd_rfl, or_false] <;> decide

private lemma prime_three_dvd_threePrimesVal {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) (i : Fin 8) :
    p₃ ∣ threePrimesVal p₁ p₂ p₃ i ↔ bit3 i = true := by
  have hd31 : ¬ p₃ ∣ p₁ := fun h ↦ h₁₃ ((Nat.prime_dvd_prime_iff_eq hp₃ hp₁).mp h).symm
  have hd32 : ¬ p₃ ∣ p₂ := fun h ↦ h₂₃ ((Nat.prime_dvd_prime_iff_eq hp₃ hp₂).mp h).symm
  fin_cases i <;> simp only [threePrimesVal, bit3, hp₃.dvd_mul, hd31, hd32,
    hp₃.not_dvd_one, dvd_rfl, or_false] <;> decide

private lemma threePrimesVal_injective {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    Function.Injective (threePrimesVal p₁ p₂ p₃) := by
  intro i j hij
  have hb1 : bit1 i = bit1 j := by
    rw [Bool.eq_iff_iff, ← prime_one_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₂ h₁₃ i,
      ← prime_one_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₂ h₁₃ j, hij]
  have hb2 : bit2 i = bit2 j := by
    rw [Bool.eq_iff_iff, ← prime_two_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₂ h₂₃ i,
      ← prime_two_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₂ h₂₃ j, hij]
  have hb3 : bit3 i = bit3 j := by
    rw [Bool.eq_iff_iff, ← prime_three_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₃ h₂₃ i,
      ← prime_three_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₃ h₂₃ j, hij]
  clear hij
  revert i j hb1 hb2 hb3
  decide

/-- Ordered bijection `Fin 8 ≃ ↥(p₁ * p₂ * p₃).divisors` enumerating the $8$ divisors
`[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]` of a $3$-dprime integer $n = p_1 p_2 p_3$. -/
noncomputable def threePrimesDivisorsEquiv {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    Fin 8 ≃ ↥(p₁ * p₂ * p₃).divisors :=
  Equiv.ofBijective
    (fun i ↦ ⟨threePrimesVal p₁ p₂ p₃ i, threePrimesVal_mem_divisors hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ threePrimesVal_injective hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ (congrArg Subtype.val h),
        by
          have hcard := card_divisors_of_isKDPrime (isKDPrime_three_mul hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃)
          simp [hcard]⟩)

/-- Underlying natural-number evaluation of `threePrimesDivisorsEquiv` on `i : Fin 8`. -/
@[simp, grind =]
theorem coe_threePrimesDivisorsEquiv_apply {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) (i : Fin 8) :
    (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i).1 = threePrimesVal p₁ p₂ p₃ i := by
  rfl

private lemma threePrimesVal_dvd_iff {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) (i j : Fin 8) :
    threePrimesVal p₁ p₂ p₃ i ∣ threePrimesVal p₁ p₂ p₃ j ↔
      ((bit1 i → bit1 j) ∧ (bit2 i → bit2 j) ∧ (bit3 i → bit3 j)) := by
  have h1 := prime_one_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₂ h₁₃
  have h2 := prime_two_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₂ h₂₃
  have h3 := prime_three_dvd_threePrimesVal hp₁ hp₂ hp₃ h₁₃ h₂₃
  refine ⟨fun hdvd ↦ ⟨fun hb ↦ (h1 j).mp (dvd_trans ((h1 i).mpr hb) hdvd),
    fun hb ↦ (h2 j).mp (dvd_trans ((h2 i).mpr hb) hdvd),
    fun hb ↦ (h3 j).mp (dvd_trans ((h3 i).mpr hb) hdvd)⟩, ?_⟩
  rintro ⟨hb1, hb2, hb3⟩
  revert i j hb1 hb2 hb3
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [bit1, bit2, bit3, threePrimesVal] <;>
    intro hb1 hb2 hb3
  all_goals first
    | contradiction
    | exact one_dvd _
    | exact dvd_rfl
    | exact dvd_mul_right _ _
    | exact dvd_mul_left _ _
    | exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    | exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    | exact ⟨p₂, by ac_rfl⟩
    | exact ⟨p₁, by ac_rfl⟩

/-- Adjacency in $G_{D(p_1 p_2 p_3)}$ along `threePrimesDivisorsEquiv` coincides with
`gamma3Adj`. -/
theorem adj_threePrimesDivisorsEquiv_iff {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) (i j : Fin 8) :
    (divisorFunctionGraph (p₁ * p₂ * p₃)).Adj
        (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i)
        (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ j) ↔
      gamma3Adj i j = true := by
  rw [divisorFunctionGraph_adj,
    (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃).injective.ne_iff]
  simp only [coe_threePrimesDivisorsEquiv_apply,
    threePrimesVal_dvd_iff hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃]
  revert i j
  decide

private lemma dist_divisorFunctionGraph_threePrimes_eq {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (i j : Fin 8) :
    (divisorFunctionGraph (p₁ * p₂ * p₃)).dist
        (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i)
        (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ j) =
      if i = j then 0 else if gamma3Adj i j then 1 else 2 := by
  have hk := isKDPrime_three_mul hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃
  rw [dist_divisorFunctionGraph_eq hk.ne_zero]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i ≠
        threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ j :=
      (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃).injective.ne hij
    by_cases hadj : gamma3Adj i j = true
    · have hadj' := (adj_threePrimesDivisorsEquiv_iff hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i j).mpr hadj
      simp only [hij, hne, hadj, hadj', ↓reduceIte]
    · have hadj' : ¬ (divisorFunctionGraph (p₁ * p₂ * p₃)).Adj
          (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i)
          (threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ j) :=
        fun h ↦ hadj ((adj_threePrimesDivisorsEquiv_iff hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i j).mp h)
      simp only [hij, hne, hadj, hadj', ↓reduceIte, Bool.false_eq_true]

/-- For any three distinct primes $p_1, p_2, p_3$, reindexing the distance matrix
$\mathbf{D}(G_{D(p_1 p_2 p_3)})$ along `threePrimesDivisorsEquiv`
(`[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]`) yields `gamma3DistanceMatrix`. -/
theorem distanceMatrix_divisorFunctionGraph_three_primes {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    let e := threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃
    ((divisorFunctionGraph (p₁ * p₂ * p₃)).distanceMatrix ℝ).reindex e.symm e.symm =
      gamma3DistanceMatrix := by
  intro e
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    SimpleGraph.distanceMatrix_apply,
    dist_divisorFunctionGraph_threePrimes_eq hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i j,
    gamma3DistanceMatrix_apply]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hadj : gamma3Adj i j = true <;> simp [hij, hadj]

/-- For any three distinct primes $p_1, p_2, p_3$, reindexing the square distance matrix
$\mathbf{D}^2(G_{D(p_1 p_2 p_3)})$ along `threePrimesDivisorsEquiv`
(`[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]`) yields `gamma3SqDistanceMatrix`. -/
theorem sqDistanceMatrix_divisorFunctionGraph_three_primes {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    let e := threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃
    (sqDistanceMatrix (divisorFunctionGraph (p₁ * p₂ * p₃)) ℝ).reindex e.symm e.symm =
      gamma3SqDistanceMatrix := by
  intro e
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, sqDistanceMatrix_apply,
    dist_divisorFunctionGraph_threePrimes_eq hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i j,
    gamma3SqDistanceMatrix_apply]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hadj : gamma3Adj i j = true
    · simp [hij, hadj]
    · simp [hij, hadj]
      norm_num

/-- For any three distinct primes $p_1, p_2, p_3$, reindexing the reciprocal distance matrix
$\mathbf{D}^{-1}(G_{D(p_1 p_2 p_3)})$ along `threePrimesDivisorsEquiv`
(`[1, p₁, p₂, p₃, p₁*p₂, p₁*p₃, p₂*p₃, p₁*p₂*p₃]`) yields `gamma3ReciprocalDistanceMatrix`. -/
theorem reciprocalDistanceMatrix_divisorFunctionGraph_three_primes {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    let e := threePrimesDivisorsEquiv hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃
    (reciprocalDistanceMatrix (divisorFunctionGraph (p₁ * p₂ * p₃)) ℝ).reindex e.symm e.symm =
      gamma3ReciprocalDistanceMatrix := by
  intro e
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    reciprocalDistanceMatrix_apply,
    dist_divisorFunctionGraph_threePrimes_eq hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ i j,
    gamma3ReciprocalDistanceMatrix_apply]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hadj : gamma3Adj i j = true <;> simp [hij, hadj]

private lemma sum_gamma3DistanceMatrix :
    ∑ i : Fin 8, ∑ j : Fin 8, gamma3DistanceMatrix i j = 74 := by
  simp only [Fin.sum_univ_eight, gamma3DistanceMatrix_apply]
  norm_num [gamma3Adj]

private lemma sum_gamma3SqDistanceMatrix :
    ∑ i : Fin 8, ∑ j : Fin 8, gamma3SqDistanceMatrix i j = 110 := by
  simp only [Fin.sum_univ_eight, gamma3SqDistanceMatrix_apply]
  norm_num [gamma3Adj]

private lemma sum_gamma3ReciprocalDistanceMatrix :
    ∑ i : Fin 8, ∑ j : Fin 8, gamma3ReciprocalDistanceMatrix i j = 47 := by
  simp only [Fin.sum_univ_eight, gamma3ReciprocalDistanceMatrix_apply]
  norm_num [gamma3Adj]

/-- On $G_{D(30)}$ ($30 = 2 \cdot 3 \cdot 5$), the Wiener, hyper-Wiener, and Harary indices take
the values $W(G_{D(30)}) = 37$, $WW(G_{D(30)}) = 46$, and $H(G_{D(30)}) = 47 / 2$. -/
theorem divisorFunctionGraph_thirty_distance_example :
    (divisorFunctionGraph 30).wienerIndex = 37 ∧
      (divisorFunctionGraph 30).hyperWienerIndex = 46 ∧
      (divisorFunctionGraph 30).hararyIndex = 47 / 2 := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  let e := threePrimesDivisorsEquiv hp2 hp3 hp5 (by decide) (by decide) (by decide)
  have hD : ∑ u : ↥(2 * 3 * 5 : ℕ).divisors, ∑ v : ↥(2 * 3 * 5 : ℕ).divisors,
      (divisorFunctionGraph (2 * 3 * 5)).distanceMatrix ℝ u v = 74 := by
    have h1 := Fintype.sum_equiv e
      (fun i ↦ ∑ j : Fin 8, (divisorFunctionGraph (2 * 3 * 5)).distanceMatrix ℝ (e i) (e j))
      (fun u ↦ ∑ v : ↥(2 * 3 * 5 : ℕ).divisors,
        (divisorFunctionGraph (2 * 3 * 5)).distanceMatrix ℝ u v)
      fun i ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have h2 : ∑ i : Fin 8, ∑ j : Fin 8,
        (divisorFunctionGraph (2 * 3 * 5)).distanceMatrix ℝ (e i) (e j) =
        ∑ i : Fin 8, ∑ j : Fin 8, gamma3DistanceMatrix i j := by
      have hm := distanceMatrix_divisorFunctionGraph_three_primes
        hp2 hp3 hp5 (by decide) (by decide) (by decide)
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrFun (congrFun hm i) j
      simpa [e] using hij
    rw [← h1, h2, sum_gamma3DistanceMatrix]
  have hD2 : ∑ u : ↥(2 * 3 * 5 : ℕ).divisors, ∑ v : ↥(2 * 3 * 5 : ℕ).divisors,
      sqDistanceMatrix (divisorFunctionGraph (2 * 3 * 5)) ℝ u v = 110 := by
    have h1 := Fintype.sum_equiv e
      (fun i ↦ ∑ j : Fin 8, sqDistanceMatrix (divisorFunctionGraph (2 * 3 * 5)) ℝ (e i) (e j))
      (fun u ↦ ∑ v : ↥(2 * 3 * 5 : ℕ).divisors,
        sqDistanceMatrix (divisorFunctionGraph (2 * 3 * 5)) ℝ u v)
      fun i ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have h2 : ∑ i : Fin 8, ∑ j : Fin 8,
        sqDistanceMatrix (divisorFunctionGraph (2 * 3 * 5)) ℝ (e i) (e j) =
        ∑ i : Fin 8, ∑ j : Fin 8, gamma3SqDistanceMatrix i j := by
      have hm := sqDistanceMatrix_divisorFunctionGraph_three_primes
        hp2 hp3 hp5 (by decide) (by decide) (by decide)
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrFun (congrFun hm i) j
      simpa [e] using hij
    rw [← h1, h2, sum_gamma3SqDistanceMatrix]
  have hDinv : ∑ u : ↥(2 * 3 * 5 : ℕ).divisors, ∑ v : ↥(2 * 3 * 5 : ℕ).divisors,
      reciprocalDistanceMatrix (divisorFunctionGraph (2 * 3 * 5)) ℝ u v = 47 := by
    have h1 := Fintype.sum_equiv e
      (fun i ↦ ∑ j : Fin 8,
        reciprocalDistanceMatrix (divisorFunctionGraph (2 * 3 * 5)) ℝ (e i) (e j))
      (fun u ↦ ∑ v : ↥(2 * 3 * 5 : ℕ).divisors,
        reciprocalDistanceMatrix (divisorFunctionGraph (2 * 3 * 5)) ℝ u v)
      fun i ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have h2 : ∑ i : Fin 8, ∑ j : Fin 8,
        reciprocalDistanceMatrix (divisorFunctionGraph (2 * 3 * 5)) ℝ (e i) (e j) =
        ∑ i : Fin 8, ∑ j : Fin 8, gamma3ReciprocalDistanceMatrix i j := by
      have hm := reciprocalDistanceMatrix_divisorFunctionGraph_three_primes
        hp2 hp3 hp5 (by decide) (by decide) (by decide)
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := congrFun (congrFun hm i) j
      simpa [e] using hij
    rw [← h1, h2, sum_gamma3ReciprocalDistanceMatrix]
  have hW_real : ((divisorFunctionGraph (2 * 3 * 5)).wienerIndex : ℝ) = 37 := by
    rw [wienerIndex_eq_half_sum_distanceMatrix, hD]
    norm_num
  have hW : (divisorFunctionGraph (2 * 3 * 5)).wienerIndex = 37 := by
    exact_mod_cast hW_real
  have hWW : (divisorFunctionGraph (2 * 3 * 5)).hyperWienerIndex = 46 := by
    rw [hyperWienerIndex_eq_half_wienerIndex_add_quarter_sum_sqDistanceMatrix, hW_real, hD2]
    norm_num
  have hH : (divisorFunctionGraph (2 * 3 * 5)).hararyIndex = 47 / 2 := by
    rw [hararyIndex_eq_half_sum_reciprocalDistanceMatrix, hDinv]
  exact ⟨hW, hWW, hH⟩

end ExampleThreePrimes

/-! ### 3. Closed Forms for $W(\Gamma_k)$, $WW(\Gamma_k)$, and $H(\Gamma_k)$ -/

section DistanceIndices

/-- For any $k$-dprime integer $n$, the Wiener index of the divisor function graph $G_{D(n)}$ is
$W(G_{D(n)}) = 2^{2k} - 3^k$. -/
theorem wienerIndex_divisorFunctionGraph {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).wienerIndex = 2 ^ (2 * k) - 3 ^ k := by
  have heq :=
    (h.connected.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_ediam_le_two).mpr
      (ediam_divisorFunctionGraph_le_two h.ne_zero)
  rw [card_divisors_of_isKDPrime h, card_edgeFinset_divisorFunctionGraph h] at heq
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [two_mul, pow_add]
  have hz : ((2 ^ k * (2 ^ k - 1) : ℕ) : ℤ) =
      ((divisorFunctionGraph n).wienerIndex : ℤ) + ((3 ^ k - 2 ^ k : ℕ) : ℤ) := by
    exact_mod_cast heq
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h23, Nat.cast_one] at hz
  push_cast at hz
  have hwiener_z : ((divisorFunctionGraph n).wienerIndex : ℤ) =
      ((2 ^ (2 * k) : ℕ) : ℤ) - ((3 ^ k : ℕ) : ℤ) := by
    rw [hpow]
    push_cast
    linarith
  have hle : 3 ^ k ≤ 2 ^ (2 * k) := by
    rw [hpow, ← sq]
    have h34 : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
    have h4 : 4 ^ k = (2 ^ k) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
    linarith
  have hcast : ((divisorFunctionGraph n).wienerIndex : ℤ) = ((2 ^ (2 * k) - 3 ^ k : ℕ) : ℤ) := by
    rw [hwiener_z, Nat.cast_sub hle]
  exact_mod_cast hcast

/-- For any $k$-dprime integer $n$ ($k \ge 0$), the hyper-Wiener index of $G_{D(n)}$ is
$WW(G_{D(n)}) = 2^{k-1}(2^{k+1} + 2^k + 1) - 2 \cdot 3^k$ (with integer exponent $k - 1$). -/
theorem hyperWienerIndex_divisorFunctionGraph {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).hyperWienerIndex =
      (2 : ℝ) ^ ((k : ℤ) - 1) * ((2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ k + 1) - 2 * (3 : ℝ) ^ k := by
  rw [(divisorFunctionGraph n).hyperWienerIndex_eq_of_ediam_le_two
      (ediam_divisorFunctionGraph_le_two h.ne_zero),
    card_divisors_of_isKDPrime h, card_edgeFinset_divisorFunctionGraph h]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h23, Nat.cast_one]
  push_cast
  have hzpow : (2 : ℝ) ^ ((k : ℤ) - 1) * 2 = (2 : ℝ) ^ k := by
    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    ring
  have hpow1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  rw [hpow1]
  linear_combination ((2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ k + 1) * (-hzpow / 2)

/-- Natural-number exponent form of the hyper-Wiener index for $k \ge 1$: for any $k$-dprime
integer $n$, $WW(G_{D(n)}) = 2^{k-1}(2^{k+1} + 2^k + 1) - 2 \cdot 3^k$. -/
theorem hyperWienerIndex_divisorFunctionGraph_of_pos {k n : ℕ} (hk : 1 ≤ k) (h : IsKDPrime k n) :
    (divisorFunctionGraph n).hyperWienerIndex =
      (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ k + 1) - 2 * (3 : ℝ) ^ k := by
  have hsub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hyperWienerIndex_divisorFunctionGraph h, hsub, zpow_natCast]

/-- For a $0$-dprime integer ($n = 1$), the hyper-Wiener index of $G_{D(n)}$ vanishes:
$WW(G_{D(n)}) = 0$. -/
theorem hyperWienerIndex_divisorFunctionGraph_zero {n : ℕ} (h : IsKDPrime 0 n) :
    (divisorFunctionGraph n).hyperWienerIndex = 0 := by
  rw [hyperWienerIndex_divisorFunctionGraph h]
  norm_num

/-- For any $k$-dprime integer $n$ ($k \ge 0$), the Harary index of $G_{D(n)}$ is
$H(G_{D(n)}) = \frac{2^{k-1}(2^k - 3) + 3^k}{2}$ (with integer exponent $k - 1$). -/
theorem hararyIndex_divisorFunctionGraph {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).hararyIndex =
      ((2 : ℝ) ^ ((k : ℤ) - 1) * ((2 : ℝ) ^ k - 3) + (3 : ℝ) ^ k) / 2 := by
  rw [(divisorFunctionGraph n).hararyIndex_eq_of_ediam_le_two
      (ediam_divisorFunctionGraph_le_two h.ne_zero),
    card_divisors_of_isKDPrime h, card_edgeFinset_divisorFunctionGraph h]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h23, Nat.cast_one]
  push_cast
  have hzpow : (2 : ℝ) ^ ((k : ℤ) - 1) * 2 = (2 : ℝ) ^ k := by
    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    ring
  linear_combination ((2 : ℝ) ^ k - 3) * (-hzpow / 4)

/-- Natural-number exponent form of the Harary index for $k \ge 1$: for any $k$-dprime integer
$n$, $H(G_{D(n)}) = \frac{2^{k-1}(2^k - 3) + 3^k}{2}$. -/
theorem hararyIndex_divisorFunctionGraph_of_pos {k n : ℕ} (hk : 1 ≤ k) (h : IsKDPrime k n) :
    (divisorFunctionGraph n).hararyIndex =
      ((2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ k - 3) + (3 : ℝ) ^ k) / 2 := by
  have hsub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hararyIndex_divisorFunctionGraph h, hsub, zpow_natCast]

/-- For a $0$-dprime integer ($n = 1$), the Harary index of $G_{D(n)}$ vanishes:
$H(G_{D(n)}) = 0$. -/
theorem hararyIndex_divisorFunctionGraph_zero {n : ℕ} (h : IsKDPrime 0 n) :
    (divisorFunctionGraph n).hararyIndex = 0 := by
  rw [hararyIndex_divisorFunctionGraph h]
  norm_num

/-- For any $3$-dprime integer $n$, the Wiener index of $G_{D(n)}$ is $W(G_{D(n)}) = 37$. -/
theorem wienerIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).wienerIndex = 37 := by
  rw [wienerIndex_divisorFunctionGraph h]
  decide

/-- For any $3$-dprime integer $n$, the hyper-Wiener index of $G_{D(n)}$ is $WW(G_{D(n)}) = 46$. -/
theorem hyperWienerIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).hyperWienerIndex = 46 := by
  rw [hyperWienerIndex_divisorFunctionGraph_of_pos (by decide) h]
  norm_num

/-- For any $3$-dprime integer $n$, the Harary index of $G_{D(n)}$ is $H(G_{D(n)}) = 47 / 2$. -/
theorem hararyIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).hararyIndex = 47 / 2 := by
  rw [hararyIndex_divisorFunctionGraph_of_pos (by decide) h]
  norm_num

end DistanceIndices

/-! ### 4. First Zagreb Index of $\Gamma_k$ -/

section FirstZagrebIndex

private lemma cardDistinctFactors_le_of_isKDPrime {k n : ℕ} (h : IsKDPrime k n)
    (v : ↥n.divisors) : ω v.1 ≤ k := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← h.card_primeFactors_eq]
  exact Finset.card_le_card (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors v.2) h.ne_zero)

/-- Unsplit binomial sum for the first Zagreb index of a $k$-dprime divisor function graph:
$M_1(G_{D(n)}) = \sum_{j=0}^{k} \binom{k}{j} (2^j + 2^{k-j} - 2)^2$. -/
theorem firstZagrebIndex_divisorFunctionGraph_sum_range {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).firstZagrebIndex =
      ((∑ j ∈ Finset.range (k + 1), k.choose j * (2 ^ j + 2 ^ (k - j) - 2) ^ 2 : ℕ) : ℝ) := by
  rw [(divisorFunctionGraph n).firstZagrebIndex_eq_sum_degree_sq]
  have hnat : ∑ u : ↥n.divisors, (divisorFunctionGraph n).degree u ^ 2 =
      ∑ j ∈ Finset.range (k + 1), k.choose j * (2 ^ j + 2 ^ (k - j) - 2) ^ 2 := by
    have hmaps : ∀ u ∈ (Finset.univ : Finset ↥n.divisors),
        ω u.1 ∈ Finset.range (k + 1) := fun u _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (cardDistinctFactors_le_of_isKDPrime h u))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∀ u ∈ (Finset.univ : Finset ↥n.divisors).filter (fun u ↦ ω u.1 = j),
        (divisorFunctionGraph n).degree u ^ 2 = (2 ^ j + 2 ^ (k - j) - 2) ^ 2 := by
      intro u hu
      have hj : ω u.1 = j := (Finset.mem_filter.mp hu).2
      rw [degree_divisorFunctionGraph_eq h u, hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      card_divisors_cardDistinctFactors_eq_choose h j]
  exact_mod_cast hnat

/-- For any $k$-dprime integer $n$, the first Zagreb index of the divisor function graph
$G_{D(n)}$ is
$M_1(G_{D(n)}) = 2(2^k - 1)^2 + \sum_{j=1}^{k-1} \binom{k}{j} (2^j + 2^{k-j} - 2)^2$. -/
theorem firstZagrebIndex_divisorFunctionGraph {k n : ℕ} (h : IsKDPrime k n) :
    (divisorFunctionGraph n).firstZagrebIndex =
      ((2 * (2 ^ k - 1) ^ 2 +
        ∑ j ∈ Finset.Icc 1 (k - 1), k.choose j * (2 ^ j + 2 ^ (k - j) - 2) ^ 2 : ℕ) : ℝ) := by
  rw [firstZagrebIndex_divisorFunctionGraph_sum_range h]
  congr 1
  cases k with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, pow_succ,
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, one_mul, Nat.add_sub_cancel]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hpow : 1 + 2 ^ (m + 1) - 2 = 2 ^ (m + 1) - 1 := by omega
    have hpow' : 2 ^ (m + 1) + 1 - 2 = 2 ^ (m + 1) - 1 := by omega
    rw [hpow, hpow']
    simp_rw [Nat.succ_sub_succ]
    have hshift :
        ∑ x ∈ Finset.range m, (m + 1).choose (x + 1) * (2 ^ (x + 1) + 2 ^ (m - x) - 2) ^ 2 =
        ∑ j ∈ Finset.Icc 1 m, (m + 1).choose j * (2 ^ j + 2 ^ (m + 1 - j) - 2) ^ 2 := by
      refine Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
        (fun _ _ _ _ h12 ↦ Nat.succ.inj h12)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
        fun x _ ↦ by
          rw [Nat.succ_sub_succ]
    rw [hshift]
    ring

/-- Evaluation of the first Zagreb index at $k = 3$: $M_1(\Gamma_3) = 194$. -/
theorem firstZagrebIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).firstZagrebIndex = 194 := by
  rw [firstZagrebIndex_divisorFunctionGraph h]
  norm_cast

/-- Evaluation of the first Zagreb index at $k = 4$: $M_1(\Gamma_4) = 1178$. -/
theorem firstZagrebIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).firstZagrebIndex = 1178 := by
  rw [firstZagrebIndex_divisorFunctionGraph h]
  norm_cast

/-- Evaluation of the first Zagreb index at $k = 5$: $M_1(\Gamma_5) = 6482$. -/
theorem firstZagrebIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).firstZagrebIndex = 6482 := by
  rw [firstZagrebIndex_divisorFunctionGraph h]
  norm_cast

end FirstZagrebIndex

end Papers.arxiv_2111_02183
