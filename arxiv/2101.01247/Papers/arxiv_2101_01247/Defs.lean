module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "A Block Bidiagonalization
   Method for Fixed-Accuracy Low-Rank Matrix Approximation", arXiv:2101.01247 (v1, SIMAX 2022,
   https://doi.org/10.1137/21m1397866), https://arxiv.org/abs/2101.01247. Copyright (c) 2021
   Eric Hallman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BlockGolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Core Definitions for Fixed-Accuracy Randomized Block Bidiagonalization (`randUBV`)

Canonical Lean 4 definitions on Mathlib and `PaperLib` matrix carriers for the factorizations,
deflated pivoted QR, `randUBV` state invariants, and truncated-SVD postprocessing studied in Eric
Hallman, *A Block Bidiagonalization Method for Fixed-Accuracy Low-Rank Matrix Approximation*
(`arXiv:2101.01247v2`).

## Main declarations

- `frobenius_norm_sq_real`: entrywise sum-of-squares formula for the squared Frobenius norm of a
  real matrix.
- `IsExactQB`, `IsExactRandQBEI`: exact-arithmetic QB factorization `B = Qᵀ A` with orthonormal
  columns `Q` and incremental `randQB_EI` block update invariants.
- `IsDeflQR`, `deflQRError`: pivoted column-thresholded deflated QR factorization
  `X Π = Q_full R_full` with `Q_full ∈ unitaryGroup (Fin m) ℝ`, retained diagonal entries
  `δ ≤ |R_full j j|`, and dropped residual tail columns bounded by `δ`, together with residual
  matrix `X - Q * R`.
- `randUBVPrefixB`, `randUBVFullB`, `randUBVLastRCol`, `IsRandUBVApproxState`: exact-`V`
  one-sided reorthogonalized deflated block Lanczos state at step `k`, modeling
  `A V_{(k+1)} = U_{(k+1)} B'_{k+1} + D_{k+1}` with `‖D_{k+1}‖_F ≤ δ √d` and conformal block
  sizes `(r_0, ..., r_k)` and `(c_0, ..., c_k)`.
- `randUBVErrorEst`, `randUBVPostprocessed`: incremental Frobenius error indicator
  `‖A‖_F^2 - ‖B_k‖_F^2` and truncated-SVD postprocessed factor `U * (B.truncatedSVD t) * Vᵀ`.
- Low-dimensional positive and negative witnesses on genuine `Matrix (Fin 2) (Fin 2) ℝ`
  carriers (`exists_isExactQB_fin_two`, `exists_isDeflQR_and_not_fin_two`,
  `exists_isRandUBVApproxState_and_not_fin_two`).

## Source correspondence

- `main.tex` (`arXiv:2101.01247v2`):
  - Section 1, Eqs. (1.1)–(1.2) & Section 2.1, Algorithm 2.1 (`alg:randqb`, `randqb_ei`):
    `IsExactQB`, `IsExactRandQBEI`.
  - Section 3.3, Algorithm 3.1 (`alg:deflqr`, `deflQR`): `IsDeflQR`, `deflQRError`.
  - Section 4, Algorithm 4.1 (`alg:randubv`) & Section 4.1, Eq. (4.5) (`eqn:newgkrelation`) and
    Theorem 4.3 (`thm:accuracy`): `randUBVPrefixB`, `randUBVFullB`, `randUBVLastRCol`,
    `IsRandUBVApproxState`, `randUBVErrorEst`.
  - Section 4.2 (`Postprocessing of B`): `randUBVPostprocessed`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for the statement discrepancy in
Section 4.1, Theorem 4.3 (Eq. (4.6)) formalized in `Errata.lean` and repaired in `Accuracy.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01247

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-- Entrywise sum-of-squares formula for the squared Frobenius norm of a finite real matrix. -/
theorem frobenius_norm_sq_real {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ x : α, ∑ y : β, (M x y) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-! ### 1. Exact-arithmetic QB and incremental `randQB_EI` invariants -/

section ExactQB

/-- Exact-arithmetic **QB factorization** of `A : Matrix (Fin m) (Fin n) ℝ`: `Q` has orthonormal
columns (`Qᵀ * Q = 1`) and `B = Qᵀ * A`. -/
def IsExactQB {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  Q.IsOrthonormalCols ∧ B = Qᵀ * A

/-- Definitional expansion of `IsExactQB`. -/
theorem isExactQB_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ) :
    IsExactQB A Q B ↔ Q.IsOrthonormalCols ∧ B = Qᵀ * A := Iff.rfl

@[simp, grind =]
theorem isExactQB_iff {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin r) ℝ} {B : Matrix (Fin r) (Fin n) ℝ} :
    IsExactQB A Q B ↔ Q.IsOrthonormalCols ∧ B = Qᵀ * A := Iff.rfl

/-- Incremental exact-arithmetic invariant of blocked `randQB_EI`: the accumulated block family `Q`
has globally orthonormal columns (`(blockCols Q).IsOrthonormalCols`) and each block row `B i`
satisfies `B i = (Q i)ᵀ * A`. -/
def IsExactRandQBEI {m n t : ℕ} {b : Fin t → ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : ∀ i : Fin t, Matrix (Fin m) (Fin (b i)) ℝ)
    (B : ∀ i : Fin t, Matrix (Fin (b i)) (Fin n) ℝ) : Prop :=
  (blockCols Q).IsOrthonormalCols ∧ ∀ i : Fin t, B i = (Q i)ᵀ * A

/-- Definitional expansion of `IsExactRandQBEI`. -/
theorem isExactRandQBEI_def {m n t : ℕ} {b : Fin t → ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : ∀ i : Fin t, Matrix (Fin m) (Fin (b i)) ℝ)
    (B : ∀ i : Fin t, Matrix (Fin (b i)) (Fin n) ℝ) :
    IsExactRandQBEI A Q B ↔
      (blockCols Q).IsOrthonormalCols ∧ ∀ i : Fin t, B i = (Q i)ᵀ * A := Iff.rfl

@[simp, grind =]
theorem isExactRandQBEI_iff {m n t : ℕ} {b : Fin t → ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : ∀ i : Fin t, Matrix (Fin m) (Fin (b i)) ℝ}
    {B : ∀ i : Fin t, Matrix (Fin (b i)) (Fin n) ℝ} :
    IsExactRandQBEI A Q B ↔
      (blockCols Q).IsOrthonormalCols ∧ ∀ i : Fin t, B i = (Q i)ᵀ * A := Iff.rfl

end ExactQB

/-! ### 2. Deflated pivoted QR (`deflQR`) -/

section DeflQR

/-- Output predicate for **column-pivoted deflated QR (`deflQR`)**: for input matrix
`X : Matrix (Fin m) (Fin p) ℝ`, tolerance `δ ≥ 0`, and numerical rank `s ≤ min m p`, there exists
a column permutation `π` and full QR factorization `X.submatrix id π = Q_full * R_full` with
`Q_full ∈ unitaryGroup (Fin m) ℝ` and `R_full` upper trapezoidal such that every retained diagonal
entry `j < s` satisfies `δ ≤ |R_full j j|`, every dropped column `j ≥ s` has tail Euclidean norm
`‖R_full(s:m, j)‖₂ ≤ δ`, `Q` comprises the first `s` columns of `Q_full`, and `R` comprises the
first `s` rows of `R_full` unpermuted by `π⁻¹`. -/
def IsDeflQR {m p s : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (δ : ℝ)
    (Q : Matrix (Fin m) (Fin s) ℝ) (R : Matrix (Fin s) (Fin p) ℝ) : Prop :=
  ∃ (hs_m : s ≤ m) (hs_p : s ≤ p) (π : Equiv.Perm (Fin p))
    (Q_full : Matrix (Fin m) (Fin m) ℝ) (R_full : Matrix (Fin m) (Fin p) ℝ),
    0 ≤ δ ∧
    Q_full ∈ unitaryGroup (Fin m) ℝ ∧
    R_full.IsUpperTrapezoidal ∧
    (∀ j : Fin s,
      δ ≤ |R_full ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩ ⟨j.1, lt_of_lt_of_le j.isLt hs_p⟩|) ∧
    (∀ j : Fin p, s ≤ (j : ℕ) →
      ‖WithLp.toLp 2 (fun a : Fin (m - s) ↦ R_full ⟨s + a.1, by omega⟩ j)‖ ≤ δ) ∧
    (X.submatrix id π) = Q_full * R_full ∧
    Q = Matrix.of (fun i j ↦ Q_full i ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩) ∧
    R = Matrix.of (fun i j ↦ R_full ⟨i.1, lt_of_lt_of_le i.isLt hs_m⟩ (π.symm j))

/-- Definitional unfolding of `Matrix.IsDeflQR`. -/
theorem isDeflQR_def {m p s : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (δ : ℝ)
    (Q : Matrix (Fin m) (Fin s) ℝ) (R : Matrix (Fin s) (Fin p) ℝ) :
    IsDeflQR X δ Q R ↔
      ∃ (hs_m : s ≤ m) (hs_p : s ≤ p) (π : Equiv.Perm (Fin p))
        (Q_full : Matrix (Fin m) (Fin m) ℝ) (R_full : Matrix (Fin m) (Fin p) ℝ),
        0 ≤ δ ∧ Q_full ∈ unitaryGroup (Fin m) ℝ ∧ R_full.IsUpperTrapezoidal ∧
        (∀ j : Fin s,
          δ ≤ |R_full ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩ ⟨j.1, lt_of_lt_of_le j.isLt hs_p⟩|) ∧
        (∀ j : Fin p, s ≤ (j : ℕ) →
          ‖WithLp.toLp 2 (fun a : Fin (m - s) ↦ R_full ⟨s + a.1, by omega⟩ j)‖ ≤ δ) ∧
        (X.submatrix id π) = Q_full * R_full ∧
        Q = Matrix.of (fun i j ↦ Q_full i ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩) ∧
        R = Matrix.of (fun i j ↦ R_full ⟨i.1, lt_of_lt_of_le i.isLt hs_m⟩ (π.symm j)) :=
  Iff.rfl

@[simp, grind =]
theorem isDeflQR_iff {m p s : ℕ} {X : Matrix (Fin m) (Fin p) ℝ} {δ : ℝ}
    {Q : Matrix (Fin m) (Fin s) ℝ} {R : Matrix (Fin s) (Fin p) ℝ} :
    IsDeflQR X δ Q R ↔
      ∃ (hs_m : s ≤ m) (hs_p : s ≤ p) (π : Equiv.Perm (Fin p))
        (Q_full : Matrix (Fin m) (Fin m) ℝ) (R_full : Matrix (Fin m) (Fin p) ℝ),
        0 ≤ δ ∧ Q_full ∈ unitaryGroup (Fin m) ℝ ∧ R_full.IsUpperTrapezoidal ∧
        (∀ j : Fin s,
          δ ≤ |R_full ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩ ⟨j.1, lt_of_lt_of_le j.isLt hs_p⟩|) ∧
        (∀ j : Fin p, s ≤ (j : ℕ) →
          ‖WithLp.toLp 2 (fun a : Fin (m - s) ↦ R_full ⟨s + a.1, by omega⟩ j)‖ ≤ δ) ∧
        (X.submatrix id π) = Q_full * R_full ∧
        Q = Matrix.of (fun i j ↦ Q_full i ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩) ∧
        R = Matrix.of (fun i j ↦ R_full ⟨i.1, lt_of_lt_of_le i.isLt hs_m⟩ (π.symm j)) :=
  Iff.rfl

/-- Deflation error matrix `X - Q * R` associated with `(X, Q, R)`. -/
def deflQRError {m p s : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin m) (Fin s) ℝ) (R : Matrix (Fin s) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  X - Q * R

/-- Definitional formula for `Matrix.deflQRError`. -/
theorem deflQRError_def {m p s : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin m) (Fin s) ℝ) (R : Matrix (Fin s) (Fin p) ℝ) :
    deflQRError X Q R = X - Q * R := rfl

@[simp, grind =]
theorem deflQRError_apply {m p s : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin m) (Fin s) ℝ) (R : Matrix (Fin s) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    deflQRError X Q R i j = X i j - (Q * R) i j := rfl

end DeflQR

/-! ### 3. `randUBV` approximate state and truncated-SVD postprocessing -/

section RandUBVState

/-- Prefix bidiagonal factor `B_k` of a `randUBV` state (`k` block rows, `k + 1` block cols). -/
def randUBVPrefixB {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) :
    Matrix (Σ i : Fin k, Fin (r i.castSucc)) (Σ j : Fin (k + 1), Fin (c j)) ℝ :=
  blockUpperBidiag (fun i : Fin k ↦ R_blk i.castSucc) L_blk

/-- Definitional formula for `Matrix.randUBVPrefixB`. -/
theorem randUBVPrefixB_def {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) :
    randUBVPrefixB R_blk L_blk =
      blockUpperBidiag (fun i : Fin k ↦ R_blk i.castSucc) L_blk := rfl

/-- `Matrix.randUBVPrefixB` is unconditionally block upper bidiagonal. -/
theorem isBlockUpperBidiag_randUBVPrefixB {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) :
    IsBlockUpperBidiag (randUBVPrefixB R_blk L_blk) :=
  isBlockUpperBidiag_blockUpperBidiag _ _

/-- Full `(k + 1) × (k + 1)` conformal block upper bidiagonal factor `B'_{k+1}` of a `randUBV`
state, whose top `k` block rows equal `randUBVPrefixB R_blk L_blk` and whose last block row holds
`R_blk (Fin.last k)` in block column `Fin.last k`. -/
def randUBVFullB {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) :
    Matrix (Σ i : Fin (k + 1), Fin (r i)) (Σ j : Fin (k + 1), Fin (c j)) ℝ :=
  Matrix.of fun row col ↦
    if h1 : col.1 = row.1 then
      R_blk row.1 row.2 (Fin.cast (congrArg c h1) col.2)
    else if h2 : (col.1 : ℕ) = (row.1 : ℕ) + 1 then
      let i : Fin k := ⟨row.1.1, by omega⟩
      L_blk i row.2 (Fin.cast (congrArg c (Fin.ext h2)) col.2)
    else 0

/-- Definitional formula for `Matrix.randUBVFullB`. -/
theorem randUBVFullB_def {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) :
    randUBVFullB R_blk L_blk = Matrix.of fun row col ↦
      if h1 : col.1 = row.1 then
        R_blk row.1 row.2 (Fin.cast (congrArg c h1) col.2)
      else if h2 : (col.1 : ℕ) = (row.1 : ℕ) + 1 then
        let i : Fin k := ⟨row.1.1, by omega⟩
        L_blk i row.2 (Fin.cast (congrArg c (Fin.ext h2)) col.2)
      else 0 := rfl

@[simp, grind =]
theorem blockEntry_randUBVFullB_diag {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) (i : Fin (k + 1)) :
    blockEntry (randUBVFullB R_blk L_blk) i i = R_blk i := by
  ext a b; simp [randUBVFullB]

@[simp, grind =]
theorem blockEntry_randUBVFullB_succ {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) (i : Fin k) :
    blockEntry (randUBVFullB R_blk L_blk) i.castSucc i.succ = L_blk i := by
  ext a b
  have hne : i.succ ≠ i.castSucc := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv
  simp [randUBVFullB, hne]

/-- `Matrix.randUBVFullB` is unconditionally block upper bidiagonal. -/
theorem isBlockUpperBidiag_randUBVFullB {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) :
    IsBlockUpperBidiag (randUBVFullB R_blk L_blk) := by
  intro i j hij; ext a b
  have h1 : j ≠ i := fun h ↦ hij.1 (by simp [h])
  have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := hij.2
  simp [randUBVFullB, h1, h2]

/-- The block-column matrix `[0, ..., 0, U_k * R_k]` appearing in the `(k + 1)`-step `randUBV`
decomposition `U_{(k+1)} B'_{k+1} = U_{(k)} B_k + [0, U_{k+1} R_{k+1}]`. -/
def randUBVLastRCol {m k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ)
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ) :
    Matrix (Fin m) (Σ j : Fin (k + 1), Fin (c j)) ℝ :=
  Matrix.of fun row col ↦
    if hlast : col.1 = Fin.last k then
      (U (Fin.last k) * R_blk (Fin.last k)) row (Fin.cast (congrArg c hlast) col.2)
    else 0

/-- Definitional formula for `Matrix.randUBVLastRCol`. -/
theorem randUBVLastRCol_def {m k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ)
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ) :
    randUBVLastRCol U R_blk = Matrix.of fun row col ↦
      if hlast : col.1 = Fin.last k then
        (U (Fin.last k) * R_blk (Fin.last k)) row (Fin.cast (congrArg c hlast) col.2)
      else 0 := rfl

@[simp, grind =]
theorem blockCol_randUBVLastRCol_last {m k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ)
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ) :
    blockCol (randUBVLastRCol U R_blk) (Fin.last k) = U (Fin.last k) * R_blk (Fin.last k) := by
  ext row b; simp [randUBVLastRCol]

@[simp, grind =]
theorem blockCol_randUBVLastRCol_of_ne {m k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ)
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    {j : Fin (k + 1)} (hj : j ≠ Fin.last k) :
    blockCol (randUBVLastRCol U R_blk) j = 0 := by
  ext row b; simp [randUBVLastRCol, hj]

/-- Exact-`V` approximate state of **one-sided deflated block Lanczos (`randUBV`)** at step `k`:
- `U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ` stores all `k + 1` left block bases
  `[U_0, ..., U_k]`;
- `V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ` has globally orthonormal columns
  (`(blockCols V).IsOrthonormalCols`);
- `B'_{k+1} = randUBVFullB R_blk L_blk` is the conformal `(k + 1) × (k + 1)` block upper
  bidiagonal matrix;
- `D : Matrix (Fin m) (Σ j : Fin (k + 1), Fin (c j)) ℝ` is the cumulative deflation residual
  satisfying `A * blockCols V = blockCols U * randUBVFullB R_blk L_blk + D` and `‖D‖_F ≤ δ * √d`. -/
def IsRandUBVApproxState {m n k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) (d : ℕ)
    (U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ)
    (V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ)
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ)
    (D : Matrix (Fin m) (Σ j : Fin (k + 1), Fin (c j)) ℝ) : Prop :=
  0 ≤ δ ∧
  (blockCols V).IsOrthonormalCols ∧
  ‖D‖ ≤ δ * Real.sqrt d ∧
  A * blockCols V = blockCols U * randUBVFullB R_blk L_blk + D

/-- Definitional unfolding of `Matrix.IsRandUBVApproxState`. -/
theorem isRandUBVApproxState_def {m n k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) (d : ℕ)
    (U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ)
    (V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ)
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ)
    (D : Matrix (Fin m) (Σ j : Fin (k + 1), Fin (c j)) ℝ) :
    IsRandUBVApproxState A δ d U V R_blk L_blk D ↔
      0 ≤ δ ∧ (blockCols V).IsOrthonormalCols ∧ ‖D‖ ≤ δ * Real.sqrt d ∧
      A * blockCols V = blockCols U * randUBVFullB R_blk L_blk + D := Iff.rfl

@[simp, grind =]
theorem isRandUBVApproxState_iff {m n k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {δ : ℝ} {d : ℕ}
    {U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ}
    {V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ}
    {R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ}
    {L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ}
    {D : Matrix (Fin m) (Σ j : Fin (k + 1), Fin (c j)) ℝ} :
    IsRandUBVApproxState A δ d U V R_blk L_blk D ↔
      0 ≤ δ ∧ (blockCols V).IsOrthonormalCols ∧ ‖D‖ ≤ δ * Real.sqrt d ∧
      A * blockCols V = blockCols U * randUBVFullB R_blk L_blk + D := Iff.rfl

/-- Squared Frobenius error indicator `E = ‖A‖_F^2 - ‖B_k‖_F^2` tracked by `randUBV`. -/
noncomputable def randUBVErrorEst {m n α β : Type*} [Fintype m] [Fintype n] [Fintype α]
    [Fintype β] (A : Matrix m n ℝ) (B : Matrix α β ℝ) : ℝ :=
  ‖A‖ ^ 2 - ‖B‖ ^ 2

/-- Definitional formula for `Matrix.randUBVErrorEst`. -/
theorem randUBVErrorEst_def {m n α β : Type*} [Fintype m] [Fintype n] [Fintype α]
    [Fintype β] (A : Matrix m n ℝ) (B : Matrix α β ℝ) :
    randUBVErrorEst A B = ‖A‖ ^ 2 - ‖B‖ ^ 2 := rfl

@[simp, grind =]
theorem randUBVErrorEst_zero_right {m n α β : Type*} [Fintype m] [Fintype n] [Fintype α]
    [Fintype β] (A : Matrix m n ℝ) :
    randUBVErrorEst A (0 : Matrix α β ℝ) = ‖A‖ ^ 2 := by
  simp [randUBVErrorEst_def]

/-- Truncated-SVD postprocessing of a bidiagonal approximation `(U, B, V)` at rank `t`:
`U * (B.truncatedSVD t) * Vᵀ`. -/
noncomputable def randUBVPostprocessed {m n p q : ℕ} (U : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin n) (Fin q) ℝ) (t : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  U * (B.truncatedSVD t) * Vᵀ

/-- Definitional formula for `Matrix.randUBVPostprocessed`. -/
theorem randUBVPostprocessed_def {m n p q : ℕ} (U : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin n) (Fin q) ℝ) (t : ℕ) :
    randUBVPostprocessed U B V t = U * (B.truncatedSVD t) * Vᵀ := rfl

@[simp, grind =]
theorem randUBVPostprocessed_zero_rank {m n p q : ℕ} (U : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin n) (Fin q) ℝ) :
    randUBVPostprocessed U B V 0 = 0 := by
  simp [randUBVPostprocessed_def]

end RandUBVState

/-! ### 4. Positive and negative witnesses on genuine `Matrix` carriers -/

section Witnesses

/-- Positive and negative witnesses for `Matrix.IsExactQB` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isExactQB_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 3]]
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    (∃ B : Matrix (Fin 1) (Fin 2) ℝ, IsExactQB A Q B) ∧
      (∃ B : Matrix (Fin 1) (Fin 2) ℝ, ¬ IsExactQB A Q B) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 3]]
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hQ : Q.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply]
  refine ⟨⟨Qᵀ * A, ⟨hQ, rfl⟩⟩, ⟨0, fun h ↦ ?_⟩⟩
  have h00 := congrFun (congrFun h.2 0) 0
  simp [Matrix.mul_apply] at h00

/-- Positive and negative witnesses for `Matrix.IsDeflQR` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isDeflQR_and_not_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 0]]
    IsDeflQR X 1 Q R ∧ ¬ IsDeflQR X 3 Q R := by
  dsimp only
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 0]]
  refine ⟨⟨by decide, by decide, Equiv.refl _, (1 : Matrix (Fin 2) (Fin 2) ℝ), X, by norm_num,
    Submonoid.one_mem _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun ⟨_, _, π, _, Rf, _, _, _, hdiag, _, _, _, hR⟩ ↦ ?_⟩
  · rw [isUpperTrapezoidal_iff]; intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [X]
  · intro j; fin_cases j; simp [X]
  · intro j hj
    have hj1 : j = 1 := Fin.ext (by omega)
    subst hj1
    rw [EuclideanSpace.norm_eq]; simp [X]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  · ext i j; fin_cases i; fin_cases j <;> simp [X]
  · have hD := hdiag 0
    have hentry := congrFun (congrFun hR 0) (π 0)
    simp only [Matrix.of_apply, Equiv.symm_apply_apply] at hentry
    change R 0 (π 0) = Rf 0 0 at hentry
    change 3 ≤ |Rf 0 0| at hD
    rw [← hentry] at hD
    by_cases hval : π 0 = 0
    · rw [hval] at hD; norm_num [R] at hD
    · have hval1 : π 0 = 1 := Fin.ext (by omega)
      rw [hval1] at hD; norm_num [R] at hD

/-- Positive and negative witnesses for `Matrix.IsRandUBVApproxState` on `Matrix (Fin 2) (Fin 2) ℝ`
with genuine column deflation `r = ![1, 0]`, `c = ![1, 1]`, `d = ∑ i, (c i - r i) = 1`, and
nontrivial deflation residual `D`. -/
theorem exists_isRandUBVApproxState_and_not_fin_two :
    let r : Fin 2 → ℕ := fun i ↦ if (i : ℕ) = 0 then 1 else 0
    let c : Fin 2 → ℕ := fun _ ↦ 1
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (U : ∀ i : Fin 2, Matrix (Fin 2) (Fin (r i)) ℝ)
      (V : ∀ j : Fin 2, Matrix (Fin 2) (Fin (c j)) ℝ)
      (R_blk : ∀ i : Fin 2, Matrix (Fin (r i)) (Fin (c i)) ℝ)
      (L_blk : ∀ i : Fin 1, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ)
      (D : Matrix (Fin 2) (Σ j : Fin 2, Fin (c j)) ℝ),
      (∑ i : Fin 2, (c i - r i)) = 1 ∧
      IsRandUBVApproxState A (1 / 2) (∑ i : Fin 2, (c i - r i)) U V R_blk L_blk D ∧
        ¬ IsRandUBVApproxState A (1 / 4) (∑ i : Fin 2, (c i - r i)) U V R_blk L_blk D ∧
        A ≠ 0 := by
  dsimp only
  let r : Fin 2 → ℕ := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  let c : Fin 2 → ℕ := fun _ ↦ 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1 / 2]]
  let e0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 0 then 1 else 0
  let e1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 1 then 1 else 0
  let U : ∀ i : Fin 2, Matrix (Fin 2) (Fin (r i)) ℝ := fun i ↦
    if hi : (i : ℕ) = 0 then
      Matrix.of fun row col ↦ e0 row (Fin.cast (by simp [r, Fin.val_eq_zero_iff.mp hi]) col)
    else 0
  let V : ∀ j : Fin 2, Matrix (Fin 2) (Fin (c j)) ℝ := fun j ↦ if j = 0 then e0 else e1
  let R_blk : ∀ i : Fin 2, Matrix (Fin (r i)) (Fin (c i)) ℝ := fun i ↦
    if (i : ℕ) = 0 then Matrix.of (fun _ _ ↦ 1) else 0
  let L_blk : ∀ i : Fin 1, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ := fun _ ↦ 0
  let D : Matrix (Fin 2) (Σ j : Fin 2, Fin (c j)) ℝ :=
    Matrix.of fun row col ↦ if row = 1 ∧ col.1 = 1 then 1 / 2 else 0
  have hd : (∑ i : Fin 2, (1 - if (i : ℕ) = 0 then 1 else 0)) = 1 := by decide
  have hD : ‖D‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [frobenius_norm_sq_real, Fin.sum_univ_two]
    simp only [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, D, c, of_apply]
    norm_num
  have hDnorm : ‖D‖ = 1 / 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hD
  refine ⟨A, U, V, R_blk, L_blk, D, hd, ⟨by norm_num, ?_, ?_, ?_⟩, fun hbad ↦ ?_, fun h0 ↦ ?_⟩
  · rw [isOrthonormalCols_iff]; ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [V, c, e0, e1, Matrix.mul_apply]
  · rw [hd]; norm_num [hDnorm]
  · ext row ⟨q, b⟩; fin_cases row <;> fin_cases q <;> fin_cases b <;>
      simp [A, U, V, R_blk, L_blk, D, r, c, e0, e1, Matrix.mul_apply, Fintype.sum_sigma,
        randUBVFullB]
  · have hle := hbad.2.2.1
    rw [hd] at hle; norm_num [hDnorm] at hle
  · have h00 := congrFun (congrFun h0 0) 0; simp [A] at h00

end Witnesses

end Papers.arxiv_2101_01247
