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

public import PaperLib.LinearAlgebra.Permanent.CarlitzLevine
public import PaperLib.LinearAlgebra.Permanent.RankTwoBlock
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Papers.arxiv_2108_02528.MainIdentity

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Carlitz–Levine Specialization, Motivational Eigenvalue Matrix, Block Conjecture, and Witnesses

This module formalizes the remaining mathematical statements, motivational constructions,
intended-domain witnesses, sharpness counterexamples, and compiled-source discrepancy repairs for
Adam W. Marcus, *"A Determinantal Identity for the Permanent of a Rank 2 Matrix"*
(`arXiv:2108.02528v2`), under standard Lean axioms:

1. **Section 1, Theorem 1 (``, `main.tex:102–108`)**: the Carlitz–Levine identity
   $\det[M_{-2}] = \det[M_{-1}]\,\mathrm{per}[M_{-1}]$ stated in the paper's integer
   Hadamard-power carrier `hadamardZPow`, both over any infinite field for
   $\mathrm{rank}(M) \le 2$ and specialized 1-to-1 to exact rank-$2$ real matrices.
2. **Section 1.1 (``, `main.tex:148–152`)**: the eigenvalue-difference
   matrix $\{x - \lambda_i(A) - \lambda_j(B)\}_{i, j = 1}^n$, its two-term outer-product
   decomposition, its rank bound $\mathrm{rank} \le 2$, and its Hadamard-power determinantal
   identity via `factorial_sq_mul_det_hadamardPowNat_of_rank_le_two`.
3. **Section 4 (``, `main.tex:616–631`)**: paper-level conditional
   formulation consuming the canonical open conjecture `Matrix.RankTwoBlockPermanentConjecture`,
   unconditional proofs for $\mathrm{rank}(T) \le 1$ and orders $n \le 2$, plus the rank-$3$
   sharpness counterexample at $n = 3$.
4. **Intended-domain joint non-vacuity and rank-$3$ sharpness (`n = 3` over $\mathbb{R}$)**:
   an explicit zero-free $3 \times 3$ real matrix of exact rank $2$ on which all determinants and
   permanents are nonzero and both the cubic Hadamard identity and the Carlitz–Levine identity
   hold simultaneously, paired with a strictly positive $3 \times 3$ real matrix of rank $3$
   violating the main identity.
5. **Source-discrepancy counterexamples and sharp repairs (`E1` & `E2`)**:
   real-carrier `Fin 3` counterexamples showing that neither cycle-count reading of $|\sigma|$ in
   `main.tex:169` matches the permutation sign in `main.tex:67, 205` (together with the universal
   `Equiv.Perm.sign` identity for `vandermondeProd`), and a concrete $n = 1$ real counterexample
   to the 1-based index $Q_{\vec{x}}^p$ in `main.tex:497` paired with the general Cauchy–Binet
   minor identity $\lvert \hat{Q}_{\vec{x}} \rvert_{[n], [n+1] \setminus \{q\}} =
   \det Q_{\vec{x}}^q$.

## Main declarations

* `Papers.arxiv_2108_02528.det_hadamardZPow_neg_two_of_rank_le_two`,
  `Papers.arxiv_2108_02528.det_hadamardZPow_neg_two_of_rank_eq_two`: Carlitz–Levine identity in
  `hadamardZPow` notation.
* `Papers.arxiv_2108_02528.eigenvalueDiffMatrix`,
  `Papers.arxiv_2108_02528.eigenvalueDiffMatrix_eq_vecMulVec_add`,
  `Papers.arxiv_2108_02528.rank_eigenvalueDiffMatrix_le_two`,
  `Papers.arxiv_2108_02528.factorial_sq_mul_det_hadamardPowNat_eigenvalueDiffMatrix`:
  motivational eigenvalue-difference matrix, its rank-at-most-$2$ bound, and its main
  determinant-permanent identity.
* `Papers.arxiv_2108_02528.permanent_fromBlocks_le_of_conjecture`,
  `Papers.arxiv_2108_02528.permanent_fromBlocks_eq_of_rank_le_one`,
  `Papers.arxiv_2108_02528.permanent_fromBlocks_le_of_le_two`,
  `Papers.arxiv_2108_02528.exists_rank_three_permanent_fromBlocks_gt_real`: block permanent
  conjecture interface, unconditional regimes, and rank-$3$ sharpness.
* `Papers.arxiv_2108_02528.exists_rank_two_real_joint_witness_fin_three`,
  `Papers.arxiv_2108_02528.not_main_identity_rank_three_real`: intended-domain joint non-vacuity
  and rank-$3$ sharpness over $\mathbb{R}$.
* `Papers.arxiv_2108_02528.cyclePartitionCount`,
  `Papers.arxiv_2108_02528.nontrivialCycleCount`,
  `Papers.arxiv_2108_02528.errata_E1_cyclePartitionCount_vandermonde`,
  `Papers.arxiv_2108_02528.errata_E1_nontrivialCycleCount_vandermonde`,
  `Papers.arxiv_2108_02528.vandermondeProd_eq_sign_smul_comp`: `E1` counterexamples and repair.
* `Papers.arxiv_2108_02528.cauchyBinetMinor_QHatMatrix_erase_eq_det_QMatrix`,
  `Papers.arxiv_2108_02528.errata_E2_QHatMatrix_minor_counterexample`: `E2` sharp repair and
  counterexample.

## Source correspondence

* `main.tex` (`arXiv:2108.02528v2`):
  - Section 1, Theorem 1 (``, `main.tex:102–108`).
  - Section 1.1 (``, `main.tex:148–152`).
  - Section 2 (`main.tex:67, 169, 205`) and Section 3 (`main.tex:495–500`).
  - Section 4 (``, `main.tex:616–631`).

## Formalization Notes

* `E1` (`main.tex:67, 169, 205`): see `README.md#formalization-notes` and Section 5 below.
* `E2` (`main.tex:497`): deleting the 1-based $p$-th column ($q = p - 1$ in $0$-based indexing)
  from $\hat{Q}_{\vec{x}}$ produces $(Q_{\vec{x}}^{p-1})^{\mathsf{T}}$, not $Q_{\vec{x}}^p$.
-/

public section

namespace Papers.arxiv_2108_02528

open Equiv Equiv.Perm Finset MvPolynomial
open scoped Matrix

/-! ### 1. Carlitz–Levine Identity in `hadamardZPow` Notation -/

section CarlitzLevine

/-- **Carlitz–Levine theorem** over any infinite field `F`: for any `n × n` matrix `M` with
`M.rank ≤ 2` and no zero entries,
`(hadamardZPow M (-2)).det = (hadamardZPow M (-1)).det * (hadamardZPow M (-1)).permanent`. -/
theorem det_hadamardZPow_neg_two_of_rank_le_two {n : ℕ} {F : Type*} [Field F] [Infinite F]
    (M : Matrix (Fin n) (Fin n) F) (hrank : M.rank ≤ 2) (hne : ∀ i j, M i j ≠ 0) :
    (hadamardZPow M (-2)).det =
      (hadamardZPow M (-1)).det * (hadamardZPow M (-1)).permanent := by
  rw [hadamardZPow_def M (-2), hadamardZPow_def M (-1)]
  exact Matrix.det_entrywiseNegTwo_eq_det_mul_permanent_of_rank_le_two M hrank hne

/-- Exact rank-`2` real specialization of the Carlitz–Levine theorem: for any real `n × n` matrix
`M` with `M.rank = 2` and `∀ i j, M i j ≠ 0`,
`(hadamardZPow M (-2)).det = (hadamardZPow M (-1)).det * (hadamardZPow M (-1)).permanent`. -/
theorem det_hadamardZPow_neg_two_of_rank_eq_two {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hrank : M.rank = 2) (hne : ∀ i j, M i j ≠ 0) :
    (hadamardZPow M (-2)).det =
      (hadamardZPow M (-1)).det * (hadamardZPow M (-1)).permanent :=
  det_hadamardZPow_neg_two_of_rank_le_two M hrank.le hne

end CarlitzLevine

/-! ### 2. Motivational Eigenvalue-Difference Matrix -/

section Motivation

/-- The `n × n` eigenvalue-difference matrix `{x - λ_i(A) - λ_j(B)}_{i, j}` associated to a scalar
`x` and two vectors `lamA, lamB : Fin n → R`. -/
def eigenvalueDiffMatrix {n : ℕ} {R : Type*} [Ring R] (x : R) (lamA lamB : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ x - lamA i - lamB j

theorem eigenvalueDiffMatrix_def {n : ℕ} {R : Type*} [Ring R] (x : R) (lamA lamB : Fin n → R) :
    eigenvalueDiffMatrix x lamA lamB = Matrix.of fun i j ↦ x - lamA i - lamB j := by
  rfl

@[simp, grind =]
theorem eigenvalueDiffMatrix_apply {n : ℕ} {R : Type*} [Ring R] (x : R) (lamA lamB : Fin n → R)
    (i j : Fin n) :
    eigenvalueDiffMatrix x lamA lamB i j = x - lamA i - lamB j := by
  rfl

/-- Outer-product decomposition of `eigenvalueDiffMatrix x lamA lamB` into the sum of
`(x - lamA) ⊗ 1` and `1 ⊗ (-lamB)`. -/
theorem eigenvalueDiffMatrix_eq_vecMulVec_add {n : ℕ} {R : Type*} [Ring R] (x : R)
    (lamA lamB : Fin n → R) :
    eigenvalueDiffMatrix x lamA lamB =
      Matrix.vecMulVec (fun i ↦ x - lamA i) (fun _ ↦ 1) +
        Matrix.vecMulVec (fun _ ↦ 1) (fun j ↦ -lamB j) := by
  ext i j
  simp [eigenvalueDiffMatrix_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]

/-- Over any field `F`, the eigenvalue-difference matrix `eigenvalueDiffMatrix x lamA lamB` has
rank at most `2`. -/
theorem rank_eigenvalueDiffMatrix_le_two {n : ℕ} {F : Type*} [Field F] (x : F)
    (lamA lamB : Fin n → F) :
    (eigenvalueDiffMatrix x lamA lamB).rank ≤ 2 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of fun (i : Fin n) (k : Fin 2) ↦ if k.1 = 0 then x - lamA i else 1,
    Matrix.of fun (k : Fin 2) (j : Fin n) ↦ if k.1 = 0 then 1 else -lamB j, ?_⟩
  ext i j
  rw [eigenvalueDiffMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Specialization of the main Hadamard-power identity to `eigenvalueDiffMatrix x lamA lamB` over
any commutative ring (`n ≥ 1`). -/
theorem factorial_sq_mul_det_hadamardPowNat_eigenvalueDiffMatrix {n : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) (x : R) (lamA lamB : Fin n → R) :
    ((n.factorial : R) ^ 2) * (hadamardPowNat (eigenvalueDiffMatrix x lamA lamB) n).det =
      ((n ^ n : ℕ) : R) * (hadamardPowNat (eigenvalueDiffMatrix x lamA lamB) (n - 1)).det *
        (eigenvalueDiffMatrix x lamA lamB).permanent := by
  rw [eigenvalueDiffMatrix_eq_vecMulVec_add]
  exact factorial_sq_mul_det_hadamardPowNat_vecMulVec_add hn
    (fun i ↦ x - lamA i) (fun _ ↦ 1) (fun _ ↦ 1) (fun j ↦ -lamB j)

end Motivation

/-! ### 3. Block Permanent Conjecture and Unconditional Regimes -/

section BlockPermanentConjecture

/-- Conditional bound for the permanent of the $2 \times 2$ block-repeated matrix
`fromBlocks T T T T` of a real rank-at-most-`2` matrix `T`, assuming
`Matrix.RankTwoBlockPermanentConjecture`. -/
theorem permanent_fromBlocks_le_of_conjecture (h : Matrix.RankTwoBlockPermanentConjecture)
    {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hT : T.rank ≤ 2) :
    (Matrix.fromBlocks T T T T).permanent ≤ (Nat.choose (2 * n) n : ℝ) * T.permanent ^ 2 :=
  h.bound hT

/-- Unconditional equality case when `T.rank ≤ 1` over any field `F`:
`(fromBlocks T T T T).permanent = ((2 * n).choose n) * T.permanent ^ 2`. -/
theorem permanent_fromBlocks_eq_of_rank_le_one {n : ℕ} {F : Type*} [Field F]
    (T : Matrix (Fin n) (Fin n) F) (hT : T.rank ≤ 1) :
    (Matrix.fromBlocks T T T T).permanent = (Nat.choose (2 * n) n : F) * T.permanent ^ 2 :=
  Matrix.permanent_fromBlocks_eq_choose_mul_sq_of_rank_le_one hT

/-- Unconditional verification of the block permanent inequality for all real `n × n` matrices `T`
of rank at most `2` with `n ≤ 2`. -/
theorem permanent_fromBlocks_le_of_le_two {n : ℕ} (hn : n ≤ 2)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : T.rank ≤ 2) :
    (Matrix.fromBlocks T T T T).permanent ≤ (Nat.choose (2 * n) n : ℝ) * T.permanent ^ 2 := by
  interval_cases n
  · exact (Matrix.rankTwoBlockPermanentConjectureAt_iff 0).mp
      Matrix.rankTwoBlockPermanentConjectureAt_zero T hT
  · exact (Matrix.rankTwoBlockPermanentConjectureAt_iff 1).mp
      Matrix.rankTwoBlockPermanentConjectureAt_one T hT
  · exact (Matrix.rankTwoBlockPermanentConjectureAt_iff 2).mp
      Matrix.rankTwoBlockPermanentConjectureAt_two T hT

/-- Sharpness of the hypothesis `T.rank ≤ 2` (`n = 3` over `ℝ`): there exists a rank-`3` real
`3 × 3` matrix `T` with
`((2 * 3).choose 3) * T.permanent ^ 2 < (fromBlocks T T T T).permanent`. -/
theorem exists_rank_three_permanent_fromBlocks_gt_real :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
      T.rank = 3 ∧
        (Nat.choose (2 * 3) 3 : ℝ) * T.permanent ^ 2 <
          (Matrix.fromBlocks T T T T).permanent :=
  Matrix.exists_rank_three_permanent_fromBlocks_gt

end BlockPermanentConjecture

/-! ### 4. Intended-Domain Joint Non-Vacuity and Rank-3 Sharpness (`n = 3` over `ℝ`) -/

section WitnessesAndSharpness

private lemma permanent_fin_one_aux {R : Type*} [CommSemiring R] (A : Matrix (Fin 1) (Fin 1) R) :
    A.permanent = A 0 0 := by
  rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_one]
  simp [Matrix.permanent_isEmpty]

private lemma permanent_fin_two_aux {R : Type*} [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_two,
    permanent_fin_one_aux, permanent_fin_one_aux]
  rfl

private lemma permanent_fin_three_aux {R : Type*} [CommSemiring R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    A.permanent =
      A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
        A 0 1 * (A 1 0 * A 2 2 + A 1 2 * A 2 0) +
        A 0 2 * (A 1 0 * A 2 1 + A 1 1 * A 2 0) := by
  rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_three,
    permanent_fin_two_aux, permanent_fin_two_aux, permanent_fin_two_aux]
  rfl

/-- **Intended-domain joint non-vacuity witness (`n = 3` over `ℝ`)**: the strictly positive
`3 × 3` real matrix `X(i, j) = 1 + (i + 1)(j + 1)` simultaneously satisfies `X.rank = 2`, has no
zero entries, has `(hadamardPowNat X 3).det = 3216 ≠ 0`, `(hadamardPowNat X 2).det = 8 ≠ 0`,
`X.permanent = 536 ≠ 0`, and `(hadamardZPow X (-2)).det ≠ 0`, and satisfies both the main
Hadamard-power identity `(3!)^2 * det(X_3) = 3^3 * det(X_2) * per(X)` and the Carlitz–Levine
identity `det(X_{-2}) = det(X_{-1}) * per(X_{-1})`. -/
theorem exists_rank_two_real_joint_witness_fin_three :
    ∃ X : Matrix (Fin 3) (Fin 3) ℝ,
      X.rank = 2 ∧
        (∀ i j, X i j ≠ 0) ∧
        (hadamardPowNat X 3).det ≠ 0 ∧
        (hadamardPowNat X 2).det ≠ 0 ∧
        X.permanent ≠ 0 ∧
        (hadamardZPow X (-2)).det ≠ 0 ∧
        ((3 : ℕ).factorial : ℝ) ^ 2 * (hadamardPowNat X 3).det =
          ((3 ^ 3 : ℕ) : ℝ) * (hadamardPowNat X (3 - 1)).det * X.permanent ∧
        (hadamardZPow X (-2)).det =
          (hadamardZPow X (-1)).det * (hadamardZPow X (-1)).permanent := by
  let X : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ 1 + ((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ))
  have hrank_le : X.rank ≤ 2 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun (i : Fin 3) (k : Fin 2) ↦ if k.1 = 0 then 1 else (i.1 + 1 : ℝ),
      Matrix.of fun (k : Fin 2) (j : Fin 3) ↦ if k.1 = 0 then 1 else (j.1 + 1 : ℝ), ?_⟩
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [X]
  have hrank_ge : 2 ≤ X.rank := by
    let f : Fin 2 → Fin 3 := Fin.castLE (by decide : 2 ≤ 3)
    have hsub : (X.submatrix f f).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [X, f]
    have h2 : (X.submatrix f f).rank = 2 := by
      simpa using Matrix.rank_of_det_ne_zero hsub
    rw [← h2]
    exact Matrix.rank_submatrix_le X f f
  have hrank : X.rank = 2 := le_antisymm hrank_le hrank_ge
  have hne : ∀ i j : Fin 3, X i j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [X]
  have hdet3 : (hadamardPowNat X 3).det = 3216 := by
    rw [Matrix.det_fin_three]
    norm_num [X, hadamardPowNat_apply]
  have hdet2 : (hadamardPowNat X 2).det = 8 := by
    rw [Matrix.det_fin_three]
    norm_num [X, hadamardPowNat_apply]
  have hper : X.permanent = 536 := by
    rw [permanent_fin_three_aux]
    norm_num [X]
  have hdet_neg2 : (hadamardZPow X (-2)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [X, hadamardZPow_apply]
  refine ⟨X, hrank, hne, ?_, ?_, ?_, hdet_neg2,
    factorial_sq_mul_det_hadamardPowNat_of_rank_eq_two X hrank,
    det_hadamardZPow_neg_two_of_rank_eq_two X hrank hne⟩
  · rw [hdet3]
    norm_num
  · rw [hdet2]
    norm_num
  · rw [hper]
    norm_num

/-- **Sharpness of the rank-`≤ 2` hypothesis in the main identity (`n = 3` over `ℝ`)**: there
exists a strictly positive `3 × 3` real matrix `M` of rank `3` (with rows `(1, 1, 1)`,
`(1, 2, 3)`, and `(1, 3, 6)`) for which
`(3!)^2 * det(M_3) = 29844 ≠ 38745 = 3^3 * det(M_2) * per(M)`. -/
theorem not_main_identity_rank_three_real :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      M.rank = 3 ∧
        (∀ i j, 0 < M i j) ∧
        ((3 : ℕ).factorial : ℝ) ^ 2 * (hadamardPowNat M 3).det ≠
          (3 : ℝ) ^ 3 * (hadamardPowNat M 2).det * M.permanent := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = 0 then 1
      else if i.1 = 1 then (if j.1 = 0 then 1 else if j.1 = 1 then 2 else 3)
      else (if j.1 = 0 then 1 else if j.1 = 1 then 3 else 6)
  have hdetM : M.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [M]
  have hrank : M.rank = 3 := by
    simpa using Matrix.rank_of_det_ne_zero hdetM
  have hpos : ∀ i j : Fin 3, 0 < M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  refine ⟨M, hrank, hpos, ?_⟩
  rw [Matrix.det_fin_three, Matrix.det_fin_three, permanent_fin_three_aux,
    show (3 : ℕ).factorial = 6 by decide]
  norm_num [M, hadamardPowNat_apply]

end WitnessesAndSharpness

/-! ### 5. Source-Discrepancy Counterexamples and Sharp Repairs (`E1` & `E2`) -/

section SourceDiscrepancies

/-- Number of cycles in the full cycle partition of `σ : Perm (Fin n)` (counting nontrivial cycles
plus fixed points/`1`-cycles). -/
def cyclePartitionCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleType.card + (Finset.univ.filter fun i : Fin n ↦ σ i = i).card

theorem cyclePartitionCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cyclePartitionCount σ =
      σ.cycleType.card + (Finset.univ.filter fun i : Fin n ↦ σ i = i).card := by
  rfl

/-- Number of nontrivial cycles (length at least `2`) in the cycle decomposition of
`σ : Perm (Fin n)`. -/
def nontrivialCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleType.card

theorem nontrivialCycleCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    nontrivialCycleCount σ = σ.cycleType.card := by
  rfl

/-- Counterexample under the full cycle-partition count on `Fin 3` over `ℝ`: the identity
permutation `1` has `cyclePartitionCount 1 = 3`, so both the alternating-polynomial sign formula
`p(x) = (-1)^{|π|} p(x ∘ π)` on `vandermondeProd ![0, 1, 2]` and the determinant formula
`det A = ∑_σ (-1)^{|σ|} ∏_i A(i, σ(i))` on `A = 1` fail by a factor of `-1`. -/
theorem errata_E1_cyclePartitionCount_vandermonde :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let σ : Equiv.Perm (Fin 3) := 1
    let I₃ : Matrix (Fin 3) (Fin 3) ℝ := 1
    vandermondeProd x ≠ (-1 : ℝ) ^ cyclePartitionCount σ * vandermondeProd (x ∘ σ) ∧
      I₃.det ≠
        ∑ τ : Equiv.Perm (Fin 3),
          (-1 : ℝ) ^ cyclePartitionCount τ * ∏ i : Fin 3, I₃ i (τ i) := by
  intro x σ I₃
  have hcyc1 : cyclePartitionCount σ = 3 := by
    rw [cyclePartitionCount_def]
    simp [σ, Equiv.Perm.cycleType_one]
  have hvan : vandermondeProd x = 2 := by
    rw [← det_vandermonde_eq_vandermondeProd, Matrix.det_fin_three]
    norm_num [x, Matrix.vandermonde]
  have hcomp : x ∘ σ = x := rfl
  constructor
  · rw [hcomp, hvan, hcyc1]
    norm_num
  · have hsum :
        (∑ τ : Equiv.Perm (Fin 3),
            (-1 : ℝ) ^ cyclePartitionCount τ * ∏ i : Fin 3, I₃ i (τ i)) = -1 := by
      rw [Finset.sum_eq_single σ]
      · rw [hcyc1]
        have hprod1 : ∏ i : Fin 3, I₃ i (σ i) = 1 := Finset.prod_eq_one fun i _ ↦ by simp [I₃, σ]
        rw [hprod1]
        norm_num
      · intro τ _ hτ
        have hex : ∃ i : Fin 3, τ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hτ (Equiv.Perm.ext fun i ↦ hall i)
        obtain ⟨i, hi⟩ := hex
        have hzero : ∏ j : Fin 3, I₃ j (τ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I₃, hi.symm])
        rw [hzero, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ σ))
    rw [hsum, show I₃.det = 1 from Matrix.det_one]
    norm_num

/-- Counterexample under the nontrivial cycle count on `Fin 3` over `ℝ`: the 3-cycle
`π = swap 0 1 * swap 1 2` is an even permutation with `nontrivialCycleCount π = 1`, so
`vandermondeProd ![0, 1, 2] = 2 ≠ -2 = (-1) ^ nontrivialCycleCount π *
vandermondeProd (![0, 1, 2] ∘ π)`. -/
theorem errata_E1_nontrivialCycleCount_vandermonde :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    vandermondeProd x ≠ (-1 : ℝ) ^ nontrivialCycleCount π * vandermondeProd (x ∘ π) := by
  intro x π
  have hcyc : π.IsCycle := by
    refine ⟨0, by decide, fun y _ ↦ ?_⟩
    fin_cases y
    · exact ⟨(0 : ℤ), rfl⟩
    · exact ⟨(1 : ℤ), by decide⟩
    · exact ⟨(2 : ℤ), by decide⟩
  have hcount : nontrivialCycleCount π = 1 := by
    rw [nontrivialCycleCount_def, hcyc.cycleType, Multiset.card_singleton]
  have hvan_x : vandermondeProd x = 2 := by
    rw [← det_vandermonde_eq_vandermondeProd, Matrix.det_fin_three]
    norm_num [x, Matrix.vandermonde]
  have hcomp_eq : x ∘ π = ![1, 2, 0] := by
    ext i
    fin_cases i <;> simp [x, π, Equiv.swap_apply_def]
  have hvan_π : vandermondeProd (x ∘ π) = 2 := by
    rw [hcomp_eq, ← det_vandermonde_eq_vandermondeProd, Matrix.det_fin_three]
    norm_num [Matrix.vandermonde]
  rw [hvan_x, hvan_π, hcount]
  norm_num

/-- For every `n : ℕ`, commutative ring `R`, `x : Fin n → R`, and `π : Perm (Fin n)`,
`vandermondeProd x = Equiv.Perm.sign π • vandermondeProd (x ∘ π)` using the permutation sign
`Equiv.Perm.sign π`. -/
theorem vandermondeProd_eq_sign_smul_comp {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (π : Equiv.Perm (Fin n)) :
    vandermondeProd x = Equiv.Perm.sign π • vandermondeProd (x ∘ π) := by
  have heval := congrArg (MvPolynomial.eval x) (rename_vandermondePoly π)
  rw [MvPolynomial.eval_rename, eval_vandermondePoly, Units.smul_def, map_zsmul,
    eval_vandermondePoly] at heval
  calc
    vandermondeProd x
      = (Equiv.Perm.sign π * Equiv.Perm.sign π) • vandermondeProd x := by simp
    _ = Equiv.Perm.sign π • (Equiv.Perm.sign π • vandermondeProd x) := mul_smul _ _ _
    _ = Equiv.Perm.sign π • vandermondeProd (x ∘ π) := by
        rw [heval, ← Units.smul_def]

/-- For every `n : ℕ`, commutative ring `R`, `x : Fin n → R`, and deleted column `q : Fin (n + 1)`
(where `0`-based `q` corresponds to the 1-based column `p = q + 1`), the Cauchy–Binet minor of
`QHatMatrix x` on `Finset.univ.erase q` equals `(QMatrix x q.1).det`. -/
theorem cauchyBinetMinor_QHatMatrix_erase_eq_det_QMatrix {n : ℕ} {R : Type*} [CommRing R]
    (x : Fin n → R) (q : Fin (n + 1)) (hK : (Finset.univ.erase q).card = n) :
    cauchyBinetMinor (QHatMatrix x) Finset.univ (Finset.univ.erase q)
      (Finset.card_fin n) hK = (QMatrix x q.1).det := by
  have hI : ⇑((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) = id :=
    (Finset.orderEmbOfFin_unique (Finset.card_fin n)
      (fun i ↦ Finset.mem_univ i) strictMono_id).symm
  have hJ : ⇑((Finset.univ.erase q).orderEmbOfFin hK) = q.succAbove :=
    (Finset.orderEmbOfFin_unique hK
      (fun j ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne q j, Finset.mem_univ _⟩)
      (Fin.strictMono_succAbove q)).symm
  rw [cauchyBinetMinor_def, hI, hJ, QHatMatrix_submatrix_succAbove_eq_QMatrix_transpose,
    Matrix.det_transpose]

/-- Concrete `n = 1` counterexample over `ℝ`: for `x = ![2]` and `K = {1} ⊆ Fin 2` (complement
`{0}`, corresponding to 1-based `p = 1`), the minor `|QHatMatrix x|_{[1], K}` equals
`2 = (QMatrix x 0).det`, whereas `(QMatrix x 1).det = 1 ≠ 2`. -/
theorem errata_E2_QHatMatrix_minor_counterexample :
    let x : Fin 1 → ℝ := ![2]
    let K : Finset (Fin 2) := {1}
    cauchyBinetMinor (QHatMatrix x) Finset.univ K (Finset.card_fin 1)
        (Finset.card_singleton 1) = 2 ∧
      (QMatrix x 0).det = 2 ∧
      (QMatrix x 1).det = 1 ∧
      cauchyBinetMinor (QHatMatrix x) Finset.univ K (Finset.card_fin 1)
        (Finset.card_singleton 1) ≠ (QMatrix x 1).det := by
  intro x K
  have hdet0 : (QMatrix x 0).det = 2 := by
    rw [Matrix.det_fin_one, QMatrix_apply]
    norm_num [x]
  have hdet1 : (QMatrix x 1).det = 1 := by
    rw [Matrix.det_fin_one, QMatrix_apply]
    norm_num [x]
  have hminor :
      cauchyBinetMinor (QHatMatrix x) Finset.univ K (Finset.card_fin 1)
        (Finset.card_singleton 1) = 2 := by
    have hcard : (Finset.univ.erase (0 : Fin 2)).card = 1 := by decide
    have hK_eq : K = Finset.univ.erase (0 : Fin 2) := by
      ext j
      fin_cases j <;> decide
    have hcongr :
        cauchyBinetMinor (QHatMatrix x) Finset.univ K (Finset.card_fin 1)
            (Finset.card_singleton 1) =
          cauchyBinetMinor (QHatMatrix x) Finset.univ (Finset.univ.erase (0 : Fin 2))
            (Finset.card_fin 1) hcard := by
      congr 1
    rw [hcongr, cauchyBinetMinor_QHatMatrix_erase_eq_det_QMatrix, Fin.val_zero, hdet0]
  refine ⟨hminor, hdet0, hdet1, ?_⟩
  rw [hminor, hdet1]
  norm_num

end SourceDiscrepancies

end Papers.arxiv_2108_02528
