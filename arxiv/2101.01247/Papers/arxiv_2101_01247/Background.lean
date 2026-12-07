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

public import Papers.arxiv_2101_01247.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Background Exact Factorizations, Block Golub–Kahan, and Deflated QR (`arXiv:2101.01247v2`)

Exact-arithmetic results and constructive `deflQR` theory corresponding to Sections 1–3 of Eric
Hallman, *A Block Bidiagonalization Method for Fixed-Accuracy Low-Rank Matrix Approximation*
(`arXiv:2101.01247v2`):

1. **Exact QB and `randQB_EI` error tracking (`sec:background`, Algorithm 2.1 `randqb_ei`)**:
   - `IsExactQB.frobenius_norm_sq_sub_eq`: `‖A - Q * B‖_F^2 = ‖A‖_F^2 - ‖B‖_F^2` (Eq. (2.1)).
   - `IsExactRandQBEI.frobenius_norm_sq_sub_eq` and `IsExactRandQBEI.step`: incremental
     block-column orthogonality invariant and Frobenius error update `E_{t+1} = E_t - ‖B_new‖_F^2`.
2. **Exact block Golub–Kahan (`bGKL`, Eqs. (2.4)–(2.6), Algorithm 2.2 `alg:bidiag`)**:
   - `isExactRandUBV_projection_eq`, `isExactRandUBV_errorEstimate` (`eqn:errorEstimate`),
     `frobenius_norm_sq_randUBVPrefixB`: projection identity
     `U_{(k)} B_k V_{(k+1)}ᵀ = U_{(k)} U_{(k)}ᵀ A` and exact Frobenius error identity.
   - `isBlockGolubKahan_of_recurrence`: construction of `Matrix.IsBlockGolubKahan` from the
     three-term `bGKL` QR recurrences (`alg:bidiag`, `main.tex` lines 223–224).
   - `isExactRandUBV_krylov_eq`: left and right block Krylov subspace equalities under nonsingular
     bidiagonal blocks.
3. **Deflated pivoted QR (`deflQR`, Algorithm 3.1 `alg:deflqr`)**:
   - `IsDeflQR.isOrthonormalCols`, `IsDeflQR.rank_le`, `IsDeflQR.frobenius_norm_sq_deflQRError_le`,
     `IsDeflQR.frobenius_norm_deflQRError_le`: orthonormal-column guarantee and sharp residual
     bound `‖X - Q * R‖_F ≤ δ √(p - s)` (`main.tex` line 397).
   - `exists_isDeflQR`: constructive existence of column-thresholded deflated QR for every real
     matrix `X` and `0 ≤ δ`.
4. **Low-dimensional intended-domain witnesses** on `Matrix (Fin 2) (Fin 2) ℝ`:
   `exists_isExactQB_error_fin_two`, `exists_isExactRandQBEI_step_fin_two`,
   `exists_isDeflQR_rank_drop_fin_two`.

## Source correspondence

- `main.tex` (`arXiv:2101.01247v2`):
  - Section 2.1 (Eq. (2.1), Algorithm 2.1 `randqb_ei`, lines 142–175): `IsExactQB`,
    `IsExactRandQBEI`.
  - Section 2.2 (lines 196–199 Krylov displays, Eqs. (2.4)–(2.6) `eqn:gkrelations` /
    `eqn:errorEstimate`, Algorithm 2.2 `alg:bidiag`): `isExactRandUBV_projection_eq`,
    `isExactRandUBV_errorEstimate`, `isBlockGolubKahan_of_recurrence`, `isExactRandUBV_krylov_eq`.
  - Section 3.3 (Algorithm 3.1 `alg:deflqr`) & Section 4.1 (`main.tex` line 397):
    `IsDeflQR.frobenius_norm_deflQRError_le`, `exists_isDeflQR`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for Section 4.1 (Theorem 4.3).
-/

@[expose] public section

namespace Papers.arxiv_2101_01247

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Exact QB and incremental `randQB_EI` error formulas -/

section ExactQBEI

/-- **Exact-arithmetic QB error identity**: whenever `IsExactQB A Q B`,
`‖A - Q * B‖_F^2 = ‖A‖_F^2 - ‖B‖_F^2`. -/
theorem IsExactQB.frobenius_norm_sq_sub_eq {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin r) ℝ} {B : Matrix (Fin r) (Fin n) ℝ} (h : IsExactQB A Q B) :
    ‖A - Q * B‖ ^ 2 = ‖A‖ ^ 2 - ‖B‖ ^ 2 := by
  rw [isExactQB_iff] at h
  rw [h.2, h.1.frobenius_norm_sq_sub_mul_transpose_mul A]

private def blockRows {t n : ℕ} {b : Fin t → ℕ}
    (B : ∀ i : Fin t, Matrix (Fin (b i)) (Fin n) ℝ) :
    Matrix (Σ i : Fin t, Fin (b i)) (Fin n) ℝ :=
  Matrix.of fun row col ↦ B row.1 row.2 col

private lemma blockCols_mul_blockRows {m n t : ℕ} {b : Fin t → ℕ}
    (Q : ∀ i : Fin t, Matrix (Fin m) (Fin (b i)) ℝ)
    (B : ∀ i : Fin t, Matrix (Fin (b i)) (Fin n) ℝ) :
    blockCols Q * blockRows B = ∑ i : Fin t, Q i * B i := by
  ext row col
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  rfl

private lemma frobenius_norm_sq_blockRows {t n : ℕ} {b : Fin t → ℕ}
    (B : ∀ i : Fin t, Matrix (Fin (b i)) (Fin n) ℝ) :
    ‖blockRows B‖ ^ 2 = ∑ i : Fin t, ‖B i‖ ^ 2 := by
  rw [frobenius_norm_sq_real, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_norm_sq_real]
  rfl

/-- **Incremental `randQB_EI` error formula**: under `IsExactRandQBEI A Q B`,
`‖A - ∑ i, Q i * B i‖_F^2 = ‖A‖_F^2 - ∑ i, ‖B i‖_F^2`. -/
theorem IsExactRandQBEI.frobenius_norm_sq_sub_eq {m n t : ℕ} {b : Fin t → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {Q : ∀ i : Fin t, Matrix (Fin m) (Fin (b i)) ℝ}
    {B : ∀ i : Fin t, Matrix (Fin (b i)) (Fin n) ℝ} (h : IsExactRandQBEI A Q B) :
    ‖A - ∑ i : Fin t, Q i * B i‖ ^ 2 = ‖A‖ ^ 2 - ∑ i : Fin t, ‖B i‖ ^ 2 := by
  rw [isExactRandQBEI_iff] at h
  have hB : blockRows B = (blockCols Q)ᵀ * A := by
    ext ⟨i, a⟩ j
    rw [Matrix.mul_apply]
    have hi := congrFun (congrFun (h.2 i) a) j
    rw [Matrix.mul_apply] at hi
    simpa only [blockRows, of_apply, transpose_apply, blockCols_apply] using hi
  have hqb := h.1.frobenius_norm_sq_sub_mul_transpose_mul A
  rw [← hB, blockCols_mul_blockRows, frobenius_norm_sq_blockRows] at hqb
  exact hqb

/-- **One outer iteration of `randQB_EI`**: appending a new orthonormal block `Q_new` orthogonal
to `blockCols Q` with `B_new = Q_newᵀ * A` preserves `IsExactRandQBEI` and decrements the squared
Frobenius error by `‖B_new‖_F^2`. -/
theorem IsExactRandQBEI.step {m n t b_new : ℕ} {b : Fin t → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {Q : ∀ i : Fin t, Matrix (Fin m) (Fin (b i)) ℝ}
    {B : ∀ i : Fin t, Matrix (Fin (b i)) (Fin n) ℝ} (h : IsExactRandQBEI A Q B)
    {Q_new : Matrix (Fin m) (Fin b_new) ℝ} {B_new : Matrix (Fin b_new) (Fin n) ℝ}
    (hQ_new : Q_new.IsOrthonormalCols) (horth : (blockCols Q)ᵀ * Q_new = 0)
    (hB_new : B_new = Q_newᵀ * A) :
    let b' : Fin (t + 1) → ℕ := fun i ↦ if hlt : i.1 < t then b ⟨i.1, hlt⟩ else b_new
    let Q' : ∀ i : Fin (t + 1), Matrix (Fin m) (Fin (b' i)) ℝ := fun i ↦
      if hlt : i.1 < t then
        Matrix.of fun r c ↦ Q ⟨i.1, hlt⟩ r (Fin.cast (by simp [b', hlt]) c)
      else
        Matrix.of fun r c ↦ Q_new r (Fin.cast (by simp [b', hlt]) c)
    let B' : ∀ i : Fin (t + 1), Matrix (Fin (b' i)) (Fin n) ℝ := fun i ↦
      if hlt : i.1 < t then
        Matrix.of fun r c ↦ B ⟨i.1, hlt⟩ (Fin.cast (by simp [b', hlt]) r) c
      else
        Matrix.of fun r c ↦ B_new (Fin.cast (by simp [b', hlt]) r) c
    IsExactRandQBEI A Q' B' ∧
      ‖A - ∑ i : Fin (t + 1), Q' i * B' i‖ ^ 2 =
        ‖A - ∑ i : Fin t, Q i * B i‖ ^ 2 - ‖B_new‖ ^ 2 := by
  intro b' Q' B'
  rw [isExactRandQBEI_iff] at h
  have hQ'_orth : (blockCols Q').IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
    simp only [Matrix.mul_apply, transpose_apply, blockCols_apply, Matrix.one_apply]
    by_cases h1 : i₁.1 < t <;> by_cases h2 : i₂.1 < t
    · have horig := congrFun (congrFun (isOrthonormalCols_iff.mp h.1)
        ⟨⟨i₁.1, h1⟩, Fin.cast (by simp [b', h1]) c₁⟩)
        ⟨⟨i₂.1, h2⟩, Fin.cast (by simp [b', h2]) c₂⟩
      simp only [Matrix.mul_apply, transpose_apply, blockCols_apply, Matrix.one_apply] at horig
      have hsum : (∑ x : Fin m, Q' i₁ x c₁ * Q' i₂ x c₂) =
          ∑ x : Fin m, Q ⟨i₁.1, h1⟩ x (Fin.cast (by simp [b', h1]) c₁) *
            Q ⟨i₂.1, h2⟩ x (Fin.cast (by simp [b', h2]) c₂) :=
        Finset.sum_congr rfl fun x _ ↦ by simp [Q', h1, h2]
      rw [hsum, horig]
      by_cases hi : i₁ = i₂
      · subst hi
        have heq : (⟨⟨i₁.1, h1⟩, Fin.cast (by simp [b', h1]) c₁⟩ : Σ j : Fin t, Fin (b j)) =
            ⟨⟨i₁.1, h1⟩, Fin.cast (by simp [b', h1]) c₂⟩ ↔ c₁ = c₂ := by simp
        have heq' : (⟨i₁, c₁⟩ : Σ j : Fin (t + 1), Fin (b' j)) = ⟨i₁, c₂⟩ ↔ c₁ = c₂ := by simp
        simp [heq, heq']
      · have hne : (⟨⟨i₁.1, h1⟩, Fin.cast (by simp [b', h1]) c₁⟩ : Σ j : Fin t, Fin (b j)) ≠
            ⟨⟨i₂.1, h2⟩, Fin.cast (by simp [b', h2]) c₂⟩ := fun e ↦
          hi (Fin.ext (congrArg (fun p ↦ (p.1 : ℕ)) e))
        have hne' : (⟨i₁, c₁⟩ : Σ j : Fin (t + 1), Fin (b' j)) ≠ ⟨i₂, c₂⟩ := fun e ↦
          hi (congrArg Sigma.fst e)
        simp [hne, hne']
    · have hz := congrFun (congrFun horth ⟨⟨i₁.1, h1⟩, Fin.cast (by simp [b', h1]) c₁⟩)
        (Fin.cast (by simp [b', h2]) c₂)
      simp only [Matrix.mul_apply, transpose_apply, blockCols_apply, Matrix.zero_apply] at hz
      have hne' : (⟨i₁, c₁⟩ : Σ j : Fin (t + 1), Fin (b' j)) ≠ ⟨i₂, c₂⟩ := fun e ↦ by
        have hv := congrArg (fun p ↦ (p.1 : ℕ)) e; dsimp at hv; omega
      simp only [hne', ↓reduceIte]
      rw [← hz]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [Q', h1, h2]
    · have hz := congrFun (congrFun horth ⟨⟨i₂.1, h2⟩, Fin.cast (by simp [b', h2]) c₂⟩)
        (Fin.cast (by simp [b', h1]) c₁)
      simp only [Matrix.mul_apply, transpose_apply, blockCols_apply, Matrix.zero_apply] at hz
      have hne' : (⟨i₁, c₁⟩ : Σ j : Fin (t + 1), Fin (b' j)) ≠ ⟨i₂, c₂⟩ := fun e ↦ by
        have hv := congrArg (fun p ↦ (p.1 : ℕ)) e; dsimp at hv; omega
      simp only [hne', ↓reduceIte]
      rw [← hz]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [Q', h1, h2, mul_comm]
    · have hi1 : i₁ = Fin.last t := Fin.ext (by have := i₁.isLt; simp only [Fin.val_last]; omega)
      have hi2 : i₂ = Fin.last t := Fin.ext (by have := i₂.isLt; simp only [Fin.val_last]; omega)
      subst hi1; subst hi2
      have hb_last : b' (Fin.last t) = b_new := by simp [b']
      have horig := congrFun (congrFun (isOrthonormalCols_iff.mp hQ_new)
        (Fin.cast hb_last c₁)) (Fin.cast hb_last c₂)
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at horig
      have hsum : (∑ x : Fin m, Q' (Fin.last t) x c₁ * Q' (Fin.last t) x c₂) =
          ∑ x : Fin m, Q_new x (Fin.cast hb_last c₁) * Q_new x (Fin.cast hb_last c₂) :=
        Finset.sum_congr rfl fun x _ ↦ by simp [Q']
      rw [hsum, horig]
      have heq1 : Fin.cast hb_last c₁ = Fin.cast hb_last c₂ ↔ c₁ = c₂ := by
        simp [Fin.ext_iff]
      have heq2 : (⟨Fin.last t, c₁⟩ : Σ j : Fin (t + 1), Fin (b' j)) =
          ⟨Fin.last t, c₂⟩ ↔ c₁ = c₂ := by simp
      simp [heq1, heq2]
  have hB'_eq : ∀ i : Fin (t + 1), B' i = (Q' i)ᵀ * A := fun i ↦ by
    ext r c
    by_cases hlt : i.1 < t
    · have hi := congrFun (congrFun (h.2 ⟨i.1, hlt⟩) (Fin.cast (by simp [b', hlt]) r)) c
      simp only [Matrix.mul_apply, transpose_apply] at hi ⊢
      simpa [B', Q', hlt] using hi
    · have hi := congrFun (congrFun hB_new (Fin.cast (by simp [b', hlt]) r)) c
      simp only [Matrix.mul_apply, transpose_apply] at hi ⊢
      simpa [B', Q', hlt] using hi
  have hstate' : IsExactRandQBEI A Q' B' := (isExactRandQBEI_iff).mpr ⟨hQ'_orth, hB'_eq⟩
  refine ⟨hstate', ?_⟩
  rw [hstate'.frobenius_norm_sq_sub_eq, (isExactRandQBEI_iff.mpr h).frobenius_norm_sq_sub_eq]
  have hsumB : (∑ i : Fin (t + 1), ‖B' i‖ ^ 2) = (∑ i : Fin t, ‖B i‖ ^ 2) + ‖B_new‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb_cast : b' i.castSucc = b i := by simp [b', i.isLt]
      rw [frobenius_norm_sq_real, frobenius_norm_sq_real]
      let e : Fin (b' i.castSucc) ≃ Fin (b i) := (Fin.castOrderIso hb_cast).toEquiv
      have hterm : ∀ x : Fin (b' i.castSucc),
          (∑ y : Fin n, (B' i.castSucc x y) ^ 2) = ∑ y : Fin n, (B i (e x) y) ^ 2 := fun x ↦
        Finset.sum_congr rfl fun y _ ↦ by simp [B', i.isLt, e]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
      exact Equiv.sum_comp e (fun x ↦ ∑ y : Fin n, (B i x y) ^ 2)
    · have hb_last : b' (Fin.last t) = b_new := by simp [b']
      rw [frobenius_norm_sq_real, frobenius_norm_sq_real]
      let e : Fin (b' (Fin.last t)) ≃ Fin b_new := (Fin.castOrderIso hb_last).toEquiv
      have hterm : ∀ x : Fin (b' (Fin.last t)),
          (∑ y : Fin n, (B' (Fin.last t) x y) ^ 2) = ∑ y : Fin n, (B_new (e x) y) ^ 2 := fun x ↦
        Finset.sum_congr rfl fun y _ ↦ by simp [B', e]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
      exact Equiv.sum_comp e (fun x ↦ ∑ y : Fin n, (B_new x y) ^ 2)
  rw [hsumB]
  ring

end ExactQBEI

/-! ### 2. Exact `bGKL` properties, recurrence bridge, and Krylov spans -/

section ExactBGKL

/-- Projection identity for `randUBVPrefixB` in an exact $k$-step block Golub–Kahan
decomposition. -/
theorem isExactRandUBV_projection_eq {m n k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ}
    {U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ}
    {V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ}
    {R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ}
    {L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ}
    (h : IsBlockGolubKahan A V₁ (fun i : Fin k ↦ U i.castSucc) V (randUBVPrefixB R_blk L_blk)) :
    blockCols (fun i : Fin k ↦ U i.castSucc) * randUBVPrefixB R_blk L_blk * (blockCols V)ᵀ =
      blockCols (fun i : Fin k ↦ U i.castSucc) *
        ((blockCols (fun i : Fin k ↦ U i.castSucc))ᵀ * A) :=
  h.mul_mul_transpose_eq

/-- Exact-arithmetic Frobenius error formula for `bGKL`:
`‖A - U_{(k)} B_k V_{(k+1)}ᵀ‖_F^2 = randUBVErrorEst A B_k`. -/
theorem isExactRandUBV_errorEstimate {m n k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ}
    {U : ∀ i : Fin (k + 1), Matrix (Fin m) (Fin (r i)) ℝ}
    {V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ}
    {R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ}
    {L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ}
    (h : IsBlockGolubKahan A V₁ (fun i : Fin k ↦ U i.castSucc) V (randUBVPrefixB R_blk L_blk)) :
    ‖A - blockCols (fun i : Fin k ↦ U i.castSucc) * randUBVPrefixB R_blk L_blk *
        (blockCols V)ᵀ‖ ^ 2 =
      randUBVErrorEst A (randUBVPrefixB R_blk L_blk) := by
  rw [randUBVErrorEst_def]
  exact h.frobenius_norm_sq_sub_eq

/-- Squared Frobenius norm of `randUBVPrefixB R_blk L_blk` equals the sum of squared Frobenius
norms of its diagonal blocks `R_blk i.castSucc` and superdiagonal blocks `L_blk i`. -/
theorem frobenius_norm_sq_randUBVPrefixB {k : ℕ} {r : Fin (k + 1) → ℕ} {c : Fin (k + 1) → ℕ}
    (R_blk : ∀ i : Fin (k + 1), Matrix (Fin (r i)) (Fin (c i)) ℝ)
    (L_blk : ∀ i : Fin k, Matrix (Fin (r i.castSucc)) (Fin (c i.succ)) ℝ) :
    ‖randUBVPrefixB R_blk L_blk‖ ^ 2 =
      (∑ i : Fin k, ‖R_blk i.castSucc‖ ^ 2) + ∑ i : Fin k, ‖L_blk i‖ ^ 2 := by
  rw [randUBVPrefixB_def, frobenius_norm_sq_blockUpperBidiag]

/-- **Construction of `IsBlockGolubKahan` from the three-term `bGKL` recurrences**: if `V 0 = V₁`,
`U` and `V` have globally orthonormal columns, and at each step `i : Fin k` the two QR recurrences
`A * V i.castSucc = (if i = 0 then 0 else U_{i-1} * L_i) + U_i * R_i` and
`Aᵀ * U_i = V i.castSucc * R_iᵀ + V i.succ * L_{i+1}ᵀ` hold, then
`IsBlockGolubKahan A V₁ U V (blockUpperBidiag R_blk L_blk)`. -/
theorem isBlockGolubKahan_of_recurrence {m n k : ℕ} {r : Fin k → ℕ} {c : Fin (k + 1) → ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {V₁ : Matrix (Fin n) (Fin (c ⟨0, Nat.succ_pos k⟩)) ℝ}
    {U : ∀ i : Fin k, Matrix (Fin m) (Fin (r i)) ℝ}
    {V : ∀ j : Fin (k + 1), Matrix (Fin n) (Fin (c j)) ℝ}
    {R_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.castSucc)) ℝ}
    {L_blk : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (c i.succ)) ℝ}
    (hV0 : V ⟨0, Nat.succ_pos k⟩ = V₁)
    (hU : (blockCols U).IsOrthonormalCols)
    (hV : (blockCols V).IsOrthonormalCols)
    (hrec1 : ∀ i : Fin k,
      A * V i.castSucc =
        (if h0 : (i : ℕ) = 0 then 0
          else
            let prev : Fin k := ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt i.isLt⟩
            let hc : c prev.succ = c i.castSucc :=
              congrArg c (Fin.ext (by simp [prev]; omega))
            U prev * (L_blk prev).submatrix id (Fin.cast hc.symm)) +
          U i * R_blk i)
    (hrec2 : ∀ i : Fin k,
      Aᵀ * U i = V i.castSucc * (R_blk i)ᵀ + V i.succ * (L_blk i)ᵀ) :
    IsBlockGolubKahan A V₁ U V (blockUpperBidiag R_blk L_blk) := by
  let B := blockUpperBidiag R_blk L_blk
  have hB : IsBlockUpperBidiag B := isBlockUpperBidiag_blockUpperBidiag R_blk L_blk
  refine ⟨hV0, hU, hV, hB, ?_, ?_⟩
  · ext row ⟨q, b⟩
    have hLhs : (A * firstBlockCols (Nat.le_succ k) (blockCols V)) row ⟨q, b⟩ =
        (A * V q.castSucc) row b := by
      simp [Matrix.mul_apply]; rfl
    have hRhsCol :=
      (IsBlockUpperBidiag.firstBlockCols (Nat.le_succ k) hB).blockCol_blockCols_mul U q
    have hRhs : (blockCols U * firstBlockCols (Nat.le_succ k) B) row ⟨q, b⟩ =
        (blockCol (blockCols U * firstBlockCols (Nat.le_succ k) B) q) row b := rfl
    rw [hLhs, hRhs, hRhsCol]
    have hrec := congrFun (congrFun (hrec1 q) row) b
    rw [hrec]
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
    have hqlt : (q : ℕ) < k := q.isLt
    by_cases hq0 : (q : ℕ) = 0
    · have hqeq : q = ⟨0, hk⟩ := Fin.ext hq0
      subst hqeq
      simp only [hk, ↓reduceIte, ↓reduceDIte, zero_add]
      have hentry : blockEntry (firstBlockCols (Nat.le_succ k) B) ⟨0, hk⟩ ⟨0, hk⟩ =
          R_blk ⟨0, hk⟩ := by
        ext x y
        have hR0 := congrFun (congrFun (blockEntry_blockUpperBidiag_castSucc R_blk L_blk ⟨0, hk⟩) x)
          y
        exact hR0
      rw [hentry]
    · simp only [hq0, hqlt, ↓reduceIte, ↓reduceDIte]
      let prev : Fin k := ⟨(q : ℕ) - 1, Nat.sub_lt_of_lt hqlt⟩
      have hprev : prev.succ = q.castSucc := Fin.ext (by simp [prev]; omega)
      have hc : c prev.succ = c q.castSucc := congrArg c hprev
      have hEntry1 : blockEntry (firstBlockCols (Nat.le_succ k) B) prev q =
          (L_blk prev).submatrix id (Fin.cast hc.symm) := by
        have hL := blockEntry_blockUpperBidiag_succ R_blk L_blk prev
        ext x y
        have hLxy := congrFun (congrFun hL x) (Fin.cast hc.symm y)
        simp only [blockEntry_apply] at hLxy
        simp only [blockEntry_apply, firstBlockCols_apply, submatrix_apply, id_eq, B, ← hLxy]
        congr 1
        refine Sigma.ext hprev.symm ?_
        exact (Fin.heq_ext_iff hc.symm).mpr rfl
      have hEntry2 : blockEntry (firstBlockCols (Nat.le_succ k) B) q q = R_blk q := by
        ext x y
        have hRq := congrFun (congrFun (blockEntry_blockUpperBidiag_castSucc R_blk L_blk q) x) y
        exact hRq
      rw [hEntry1, hEntry2]
  · ext row ⟨i, b⟩
    have hLhs : (Aᵀ * blockCols U) row ⟨i, b⟩ = (Aᵀ * U i) row b := by
      simp [Matrix.mul_apply]
    have hRhs : (blockCols V * Bᵀ) row ⟨i, b⟩ =
        ∑ q : Fin (k + 1), (V q * (blockEntry B i q)ᵀ) row b := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.mul_apply]; rfl
    have hsub : ∀ q ∈ (Finset.univ : Finset (Fin (k + 1))),
        q ∉ ({i.castSucc, i.succ} : Finset (Fin (k + 1))) →
        (V q * (blockEntry B i q)ᵀ) row b = 0 := by
      intro q _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      have h0 : blockEntry B i q = 0 :=
        hB i q ⟨fun hv ↦ hq.1 (Fin.ext hv), fun hv ↦ hq.2 (Fin.ext hv)⟩
      rw [h0, transpose_zero, Matrix.mul_zero, Matrix.zero_apply]
    rw [hLhs, hRhs, ← Finset.sum_subset (Finset.subset_univ {i.castSucc, i.succ}) hsub,
      Finset.sum_pair (Fin.castSucc_lt_succ (i := i)).ne]
    have hrec := congrFun (congrFun (hrec2 i) row) b
    rw [hrec]
    simp [B]

/-- **Exact block Krylov subspace equality for `bGKL`**: when all blocks have uniform size `b` and
all diagonal blocks `R_blk i.castSucc` and superdiagonal blocks `L_blk i` are invertible,
`blockCols V` spans `blockRightKrylovSubmodule A V₁ k` and
`blockCols (fun i : Fin k ↦ U i.castSucc)` spans `blockLeftKrylovSubmodule A V₁ (k - 1)` for
`k > 0`. -/
theorem isExactRandUBV_krylov_eq {m n k b : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {V₁ : Matrix (Fin n) (Fin b) ℝ}
    {U : ∀ _ : Fin (k + 1), Matrix (Fin m) (Fin b) ℝ}
    {V : ∀ _ : Fin (k + 1), Matrix (Fin n) (Fin b) ℝ}
    {R_blk : ∀ _ : Fin (k + 1), Matrix (Fin b) (Fin b) ℝ}
    {L_blk : ∀ _ : Fin k, Matrix (Fin b) (Fin b) ℝ}
    (h : IsBlockGolubKahan A V₁ (fun i : Fin k ↦ U i.castSucc) V (randUBVPrefixB R_blk L_blk))
    (hR : ∀ i : Fin k, IsUnit (R_blk i.castSucc))
    (hL : ∀ i : Fin k, IsUnit (L_blk i)) :
    LinearMap.range (blockCols V).mulVecLin = blockRightKrylovSubmodule A V₁ k ∧
      (0 < k →
        LinearMap.range (blockCols (fun i : Fin k ↦ U i.castSucc)).mulVecLin =
          blockLeftKrylovSubmodule A V₁ (k - 1)) := by
  refine h.range_eq_krylov (fun i ↦ ?_) (fun i ↦ ?_)
  · simpa [randUBVPrefixB_def] using hR i
  · simpa [randUBVPrefixB_def] using hL i

end ExactBGKL

/-! ### 3. Deflated QR (`deflQR`) properties and constructive existence -/

section DeflQRTheory

/-- Any `Q` produced by `Matrix.IsDeflQR` has orthonormal columns (`Qᵀ * Q = 1`). -/
theorem IsDeflQR.isOrthonormalCols {m p s : ℕ} {X : Matrix (Fin m) (Fin p) ℝ} {δ : ℝ}
    {Q : Matrix (Fin m) (Fin s) ℝ} {R : Matrix (Fin s) (Fin p) ℝ} (h : IsDeflQR X δ Q R) :
    Q.IsOrthonormalCols := by
  rcases h with ⟨hs_m, _, _, Q_full, _, _, hQf, _, _, _, _, hQ, _⟩
  rw [isOrthonormalCols_iff]
  ext i j
  have hgram := congrFun (congrFun (mem_unitaryGroup_iff'.mp hQf) ⟨i.1, lt_of_lt_of_le i.isLt hs_m⟩)
    ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
    transpose_apply, Matrix.one_apply] at hgram
  rw [Matrix.mul_apply]
  have hsum : (∑ x : Fin m, Qᵀ i x * Q x j) =
      ∑ x : Fin m, Q_full x ⟨i.1, lt_of_lt_of_le i.isLt hs_m⟩ *
        Q_full x ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩ :=
    Finset.sum_congr rfl fun x _ ↦ by simp [hQ]
  rw [hsum, hgram]
  have heq : (⟨i.1, lt_of_lt_of_le i.isLt hs_m⟩ : Fin m) =
      ⟨j.1, lt_of_lt_of_le j.isLt hs_m⟩ ↔ i = j := by simp [Fin.ext_iff]
  simp [Matrix.one_apply, heq]

/-- The retained rank `s` in `Matrix.IsDeflQR` satisfies `s ≤ min m p`. -/
theorem IsDeflQR.rank_le {m p s : ℕ} {X : Matrix (Fin m) (Fin p) ℝ} {δ : ℝ}
    {Q : Matrix (Fin m) (Fin s) ℝ} {R : Matrix (Fin s) (Fin p) ℝ} (h : IsDeflQR X δ Q R) :
    s ≤ min m p := by
  rcases h with ⟨hs_m, hs_p, _⟩
  exact le_min hs_m hs_p

private lemma frobenius_norm_sq_submatrix_perm {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    ‖M.submatrix id π‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_real, frobenius_norm_sq_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Equiv.sum_comp π (fun j ↦ (M i j) ^ 2)

/-- **Squared Frobenius error bound for `deflQR`**:
`‖deflQRError X Q R‖_F^2 ≤ δ^2 * (p - s)`. -/
theorem IsDeflQR.frobenius_norm_sq_deflQRError_le {m p s : ℕ} {X : Matrix (Fin m) (Fin p) ℝ}
    {δ : ℝ} {Q : Matrix (Fin m) (Fin s) ℝ} {R : Matrix (Fin s) (Fin p) ℝ}
    (h : IsDeflQR X δ Q R) :
    ‖deflQRError X Q R‖ ^ 2 ≤ δ ^ 2 * ((p - s : ℕ) : ℝ) := by
  rcases h with ⟨hs_m, hs_p, π, Q_full, R_full, _, hQf, hRf, _, htail, hXR, hQ, hR⟩
  let R_tail : Matrix (Fin m) (Fin p) ℝ :=
    Matrix.of fun k j ↦ if s ≤ (k : ℕ) then R_full k j else 0
  have hsub_eq : (deflQRError X Q R).submatrix id π = Q_full * R_tail := by
    ext i j
    simp only [deflQRError_def, submatrix_apply, id_eq, Matrix.sub_apply]
    have hXij := congrFun (congrFun hXR i) j
    simp only [submatrix_apply, id_eq] at hXij
    rw [hXij, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hsplit : (∑ k : Fin m, Q_full i k * R_full k j) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < s), Q_full i k * R_full k j) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ s ≤ (k : ℕ)), Q_full i k * R_full k j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ (k : ℕ) < s)]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
      ext k; simp [not_lt]
    have hlt_sum : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < s),
          Q_full i k * R_full k j) =
        ∑ t : Fin s, Q i t * R t (π j) := by
      refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ heq ↦ Fin.ext (Fin.mk.inj heq))
        (fun t _ ↦ ⟨⟨t.1, lt_of_lt_of_le t.isLt hs_m⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, by ext; rfl⟩)
        (fun k hk ↦ by simp [hQ, hR])
    have hge_sum : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ s ≤ (k : ℕ)),
          Q_full i k * R_full k j) =
        ∑ k : Fin m, Q_full i k * R_tail k j := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ s ≤ (k : ℕ))]
      have hz : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ s ≤ (k : ℕ)),
          Q_full i k * R_tail k j) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hns := (Finset.mem_filter.mp hk).2
          simp [R_tail, hns]
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [R_tail, (Finset.mem_filter.mp hk).2]
    rw [hsplit, hlt_sum, hge_sum]
    ring
  have hQ_orth : Q_full.IsUnitaryCols := by
    rw [isUnitaryCols_iff, ← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hQf
  have hnorm_eq : ‖deflQRError X Q R‖ ^ 2 = ‖R_tail‖ ^ 2 := by
    rw [← frobenius_norm_sq_submatrix_perm (deflQRError X Q R) π, hsub_eq,
      hQ_orth.frobenius_norm_mul_left]
  rw [hnorm_eq, frobenius_norm_sq_real, Finset.sum_comm]
  have hcol_le : ∀ j : Fin p,
      (∑ k : Fin m, (R_tail k j) ^ 2) ≤ if s ≤ (j : ℕ) then δ ^ 2 else 0 := by
    intro j
    by_cases hj : s ≤ (j : ℕ)
    · simp only [hj, ↓reduceIte]
      have hsplit : (∑ k : Fin m, (R_tail k j) ^ 2) =
          ∑ a : Fin (m - s), (R_full ⟨s + a.1, by omega⟩ j) ^ 2 := by
        have hflt : (∑ k : Fin m, (R_tail k j) ^ 2) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ s ≤ (k : ℕ)), (R_full k j) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ s ≤ (k : ℕ))]
          have hz : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ s ≤ (k : ℕ)),
              (R_tail k j) ^ 2) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hns := (Finset.mem_filter.mp hk).2
              simp [R_tail, hns]
          rw [hz, add_zero]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [R_tail, (Finset.mem_filter.mp hk).2]
        rw [hflt]
        refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - s, by
            have hk_le := (Finset.mem_filter.mp hk).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            have hv := Fin.mk.inj heq; omega))
          (fun a _ ↦ ⟨⟨s + a.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
          (fun k hk ↦ by
            have hkge := (Finset.mem_filter.mp hk).2
            congr 2; ext; simp; omega)
      rw [hsplit]
      have hvec := htail j hj
      have hsq : ‖WithLp.toLp 2 (fun a : Fin (m - s) ↦ R_full ⟨s + a.1, by omega⟩ j)‖ ^ 2 ≤
          δ ^ 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun a : Fin (m - s) ↦ R_full ⟨s + a.1, by omega⟩ j))]
      simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
    · simp only [hj, ↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_)
      by_cases hk : s ≤ (k : ℕ)
      · have h0 : R_full k j = 0 := isUpperTrapezoidal_iff.mp hRf k j (by omega)
        simp [R_tail, hk, h0]
      · simp [R_tail, hk]
  calc (∑ j : Fin p, ∑ k : Fin m, (R_tail k j) ^ 2)
      ≤ ∑ j : Fin p, if s ≤ (j : ℕ) then δ ^ 2 else 0 :=
        Finset.sum_le_sum fun j _ ↦ hcol_le j
    _ = ∑ _ ∈ Finset.univ.filter (fun j : Fin p ↦ s ≤ (j : ℕ)), δ ^ 2 := by
        rw [Finset.sum_filter]
    _ = δ ^ 2 * ((Finset.univ.filter (fun j : Fin p ↦ s ≤ (j : ℕ))).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = δ ^ 2 * ((p - s : ℕ) : ℝ) := by
        congr 2
        have hcard : (Finset.univ.filter (fun j : Fin p ↦ s ≤ (j : ℕ))).card = p - s := by
          have heq : Finset.univ.filter (fun j : Fin p ↦ s ≤ (j : ℕ)) =
              Finset.image (fun a : Fin (p - s) ↦ ⟨s + a.1, by omega⟩) Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.1 - s, by omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨a, rfl⟩; simp
          rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
              have hv := congrArg Fin.val hab; dsimp at hv; omega)),
            Finset.card_univ, Fintype.card_fin]
        rw [hcard]

/-- **Frobenius error bound for `deflQR`**:
`‖deflQRError X Q R‖_F ≤ δ * √(p - s)`. -/
theorem IsDeflQR.frobenius_norm_deflQRError_le {m p s : ℕ} {X : Matrix (Fin m) (Fin p) ℝ}
    {δ : ℝ} {Q : Matrix (Fin m) (Fin s) ℝ} {R : Matrix (Fin s) (Fin p) ℝ}
    (h : IsDeflQR X δ Q R) :
    ‖deflQRError X Q R‖ ≤ δ * Real.sqrt ((p - s : ℕ) : ℝ) := by
  have hδ : 0 ≤ δ := by rcases h with ⟨_, _, _, _, _, hδ, _⟩; exact hδ
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h.frobenius_norm_sq_deflQRError_le

private def liftUnitaryReal {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

private lemma liftUnitaryReal_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ unitaryGroup (Fin m) ℝ) : liftUnitaryReal U ∈ unitaryGroup (Fin (m + 1)) ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have hUgram := mem_unitaryGroup_iff'.mp hU
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hUgram
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [liftUnitaryReal]
    | succ j' =>
      simp only [liftUnitaryReal, Matrix.of_apply, transpose_apply, Fin.cases_zero, Fin.cases_succ,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      exact (Matrix.one_apply_ne (Fin.succ_ne_zero j').symm).symm
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      simp only [liftUnitaryReal, Matrix.of_apply, transpose_apply, Fin.cases_zero, Fin.cases_succ,
        mul_one, mul_zero, Finset.sum_const_zero, add_zero]
      exact (Matrix.one_apply_ne (Fin.succ_ne_zero i')).symm
    | succ j' =>
      have hij := congrFun (congrFun hUgram i') j'
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at hij
      simpa [liftUnitaryReal, Matrix.one_apply] using hij

private def liftPermSucc {p : ℕ} (π : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (π j).succ)
  invFun := Fin.cases 0 (fun j ↦ (π.symm j).succ)
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv x := by cases x using Fin.cases <;> simp

/-- **Constructive existence of `deflQR`**: for every `m, p : ℕ`, `X : Matrix (Fin m) (Fin p) ℝ`,
and tolerance `0 ≤ δ`, there exist `s`, `Q`, `R` satisfying `IsDeflQR X δ Q R`. -/
theorem exists_isDeflQR :
    ∀ (p m : ℕ) (X : Matrix (Fin m) (Fin p) ℝ) {δ : ℝ}, 0 ≤ δ →
      ∃ (s : ℕ) (Q : Matrix (Fin m) (Fin s) ℝ) (R : Matrix (Fin s) (Fin p) ℝ),
        IsDeflQR X δ Q R
  | 0, m, X, δ, hδ => by
    refine ⟨0, 0, 0, Nat.zero_le m, le_rfl, Equiv.refl _, 1, X, hδ, Submonoid.one_mem _,
      isUpperTrapezoidal_iff.mpr fun _ j _ ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, by ext i j; exact Fin.elim0 j,
      by ext i j; exact Fin.elim0 j, by ext i j; exact Fin.elim0 i⟩
  | p + 1, m, X, δ, hδ => by
    by_cases hall : ∀ j : Fin (p + 1), ‖WithLp.toLp 2 (fun i : Fin m ↦ X i j)‖ ≤ δ
    · obtain ⟨Qf, hQf, Rf, hRf, _, hX⟩ := exists_qr_factorization X
      have hQf_cols : Qf.IsUnitaryCols := by
        rw [isUnitaryCols_iff, ← star_eq_conjTranspose]
        exact mem_unitaryGroup_iff'.mp hQf
      refine ⟨0, 0, 0, Nat.zero_le m, Nat.zero_le _, Equiv.refl _, Qf, Rf, hδ, hQf, hRf,
        fun j ↦ Fin.elim0 j, fun j _ ↦ ?_, by simpa using hX,
        by ext i j; exact Fin.elim0 j, by ext i j; exact Fin.elim0 i⟩
      have hv_eq : Qf.toEuclideanLin (WithLp.toLp 2 (fun i : Fin m ↦ Rf i j)) =
          WithLp.toLp 2 (fun i : Fin m ↦ X i j) := by
        apply WithLp.ofLp_injective 2; ext i
        have hXij := congrFun (congrFun hX i) j
        simp only [toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply] at hXij ⊢
        exact hXij.symm
      have hnorm : ‖WithLp.toLp 2 (fun a : Fin (m - 0) ↦ Rf ⟨0 + a.1, by omega⟩ j)‖ =
          ‖WithLp.toLp 2 (fun i : Fin m ↦ Rf i j)‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        let e : Fin (m - 0) ≃ Fin m := (Fin.castOrderIso (Nat.sub_zero m)).toEquiv
        have hterm : ∀ a : Fin (m - 0), (Rf ⟨0 + a.1, by omega⟩ j) ^ 2 = (Rf (e a) j) ^ 2 :=
          fun a ↦ by congr 2; ext; simp [e]
        rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
        exact Equiv.sum_comp e (fun i ↦ (Rf i j) ^ 2)
      rw [hnorm, ← hQf_cols.norm_toEuclideanLin, hv_eq]
      exact hall j
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      cases m with
      | zero =>
        have hz : ‖WithLp.toLp 2 (fun i : Fin 0 ↦ X i j₀)‖ = 0 := by
          rw [EuclideanSpace.norm_eq]; simp
        linarith
      | succ m' =>
        let σ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 j₀
        let X_perm : Matrix (Fin (m' + 1)) (Fin (p + 1)) ℝ := X.submatrix id σ
        have hcol0 : δ < ‖WithLp.toLp 2 (fun i : Fin (m' + 1) ↦ X_perm i 0)‖ := by
          simpa [X_perm, σ] using hj₀
        let v : Matrix (Fin (m' + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ X_perm i 0
        obtain ⟨U₀, hU₀, R₀, hR₀_trap, hR₀_diag, hv_eq⟩ := exists_qr_factorization v
        have hU₀_cols : U₀.IsUnitaryCols := by
          rw [isUnitaryCols_iff, ← star_eq_conjTranspose]
          exact mem_unitaryGroup_iff'.mp hU₀
        let M : Matrix (Fin (m' + 1)) (Fin (p + 1)) ℝ := U₀ᵀ * X_perm
        have hM_col0 : ∀ i : Fin (m' + 1), M i 0 = R₀ i 0 := fun i ↦ by
          have hUR : U₀ᵀ * v = R₀ := by
            rw [hv_eq, ← Matrix.mul_assoc, ← conjTranspose_eq_transpose_of_trivial,
              ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU₀, Matrix.one_mul]
          have hi := congrFun (congrFun hUR i) 0
          simp only [M, v, Matrix.mul_apply, transpose_apply, Matrix.of_apply] at hi ⊢
          exact hi
        have hM0_succ : ∀ i : Fin m', M i.succ 0 = 0 := fun i ↦ by
          rw [hM_col0 i.succ]
          exact isUpperTrapezoidal_iff.mp hR₀_trap i.succ 0 (by simp)
        have hM00_nonneg : 0 ≤ M 0 0 := by
          rw [hM_col0 0]; exact hR₀_diag 0 0 rfl
        have hM00_gt : δ < M 0 0 := by
          have hv_lin : U₀.toEuclideanLin (WithLp.toLp 2 (fun i ↦ M i 0)) =
              WithLp.toLp 2 (fun i ↦ X_perm i 0) := by
            apply WithLp.ofLp_injective 2; ext i
            have hUM : (U₀ * M) i 0 = X_perm i 0 := by
              rw [show U₀ * M = (U₀ * U₀ᵀ) * X_perm by simp [M, Matrix.mul_assoc],
                ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
                mem_unitaryGroup_iff.mp hU₀, Matrix.one_mul]
            simpa [toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply] using hUM
          have hnorm_M : ‖WithLp.toLp 2 (fun i : Fin (m' + 1) ↦ M i 0)‖ = M 0 0 := by
            have hsq : ‖WithLp.toLp 2 (fun i : Fin (m' + 1) ↦ M i 0)‖ ^ 2 = (M 0 0) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
              have hrest : (∑ i : Fin m', ‖M i.succ 0‖ ^ 2) = 0 :=
                Finset.sum_eq_zero fun i _ ↦ by simp [hM0_succ i]
              rw [hrest, add_zero, Real.norm_eq_abs, sq_abs]
            exact (sq_eq_sq₀ (norm_nonneg _) hM00_nonneg).mp hsq
          rwa [← hnorm_M, ← hU₀_cols.norm_toEuclideanLin, hv_lin]
        let B₁ : Matrix (Fin m') (Fin p) ℝ := Matrix.of fun i j ↦ M i.succ j.succ
        obtain ⟨s₁, Q₁, R₁, hs₁_m, hs₁_p, π₁, Q₁f, R₁f, _, hQ₁f, hR₁f, hdiag₁,
          htail₁, hB₁R, _, _⟩ := exists_isDeflQR p m' B₁ hδ
        let π_tail : Equiv.Perm (Fin (p + 1)) := liftPermSucc π₁
        let π : Equiv.Perm (Fin (p + 1)) := σ * π_tail
        let Qf : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ := U₀ * liftUnitaryReal Q₁f
        let Rf : Matrix (Fin (m' + 1)) (Fin (p + 1)) ℝ :=
          (liftUnitaryReal Q₁f)ᵀ * (M.submatrix id π_tail)
        have hQf_mem : Qf ∈ unitaryGroup (Fin (m' + 1)) ℝ :=
          Submonoid.mul_mem _ hU₀ (liftUnitaryReal_mem_unitaryGroup hQ₁f)
        have hX_eq : X.submatrix id π = Qf * Rf := by
          have h1 : Qf * Rf = U₀ * ((liftUnitaryReal Q₁f * (liftUnitaryReal Q₁f)ᵀ) *
              M.submatrix id π_tail) := by
            simp [Qf, Rf, Matrix.mul_assoc]
          have hU_lift : liftUnitaryReal Q₁f * (liftUnitaryReal Q₁f)ᵀ = 1 := by
            rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
            exact mem_unitaryGroup_iff.mp (liftUnitaryReal_mem_unitaryGroup hQ₁f)
          rw [h1, hU_lift, Matrix.one_mul]
          ext i j
          have hUM : (U₀ * M) i (π_tail j) = X_perm i (π_tail j) := by
            rw [show U₀ * M = (U₀ * U₀ᵀ) * X_perm by simp [M, Matrix.mul_assoc],
              ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
              mem_unitaryGroup_iff.mp hU₀, Matrix.one_mul]
          simpa [π, Equiv.Perm.mul_apply, X_perm, Matrix.mul_apply] using hUM.symm
        have hRf_00 : Rf 0 0 = M 0 0 := by
          simp only [Rf, Matrix.mul_apply, transpose_apply, liftUnitaryReal, Fin.sum_univ_succ]
          simp [π_tail, liftPermSucc]
        have hRf_succ_0 : ∀ i : Fin m', Rf i.succ 0 = 0 := fun i ↦ by
          simp only [Rf, Matrix.mul_apply, transpose_apply, liftUnitaryReal, Fin.sum_univ_succ]
          simp [π_tail, liftPermSucc, hM0_succ]
        have hRf_succ_succ : ∀ (i : Fin m') (j : Fin p), Rf i.succ j.succ = R₁f i j := fun i j ↦ by
          have hQ₁_inv : Q₁fᵀ * B₁.submatrix id π₁ = R₁f := by
            rw [hB₁R, ← Matrix.mul_assoc, ← conjTranspose_eq_transpose_of_trivial,
              ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ₁f, Matrix.one_mul]
          have hij := congrFun (congrFun hQ₁_inv i) j
          rw [← hij]
          simp only [Rf, Matrix.mul_apply, transpose_apply, liftUnitaryReal, submatrix_apply, id_eq,
            Fin.sum_univ_succ]
          simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [B₁, π_tail, liftPermSucc]
        have hRf_trap : Rf.IsUpperTrapezoidal := by
          rw [isUpperTrapezoidal_iff]
          intro i j hji
          cases i using Fin.cases with
          | zero => simp at hji
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact hRf_succ_0 i'
            | succ j' =>
              rw [hRf_succ_succ]
              exact isUpperTrapezoidal_iff.mp hR₁f i' j' (Nat.succ_lt_succ_iff.mp hji)
        let Q := Matrix.of fun (i : Fin (m' + 1)) (j : Fin (s₁ + 1)) ↦
          Qf i ⟨j.1, lt_of_lt_of_le j.isLt (Nat.succ_le_succ hs₁_m)⟩
        let R := Matrix.of fun (i : Fin (s₁ + 1)) (j : Fin (p + 1)) ↦
          Rf ⟨i.1, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hs₁_m)⟩ (π.symm j)
        refine ⟨s₁ + 1, Q, R, Nat.succ_le_succ hs₁_m, Nat.succ_le_succ hs₁_p, π, Qf, Rf, hδ,
          hQf_mem, hRf_trap, ?_, ?_, hX_eq, rfl, rfl⟩
        · intro j
          cases j using Fin.cases with
          | zero =>
            change δ ≤ |Rf 0 0|
            rw [hRf_00, abs_of_nonneg hM00_nonneg]
            exact hM00_gt.le
          | succ j' =>
            have hj1 := hdiag₁ j'
            have hcast_l : (⟨j'.succ.1, lt_of_lt_of_le j'.succ.isLt (Nat.succ_le_succ hs₁_m)⟩ :
                Fin (m' + 1)) = (⟨j'.1, lt_of_lt_of_le j'.isLt hs₁_m⟩ : Fin m').succ := rfl
            have hcast_r : (⟨j'.succ.1, lt_of_lt_of_le j'.succ.isLt (Nat.succ_le_succ hs₁_p)⟩ :
                Fin (p + 1)) = (⟨j'.1, lt_of_lt_of_le j'.isLt hs₁_p⟩ : Fin p).succ := rfl
            rw [hcast_l, hcast_r, hRf_succ_succ]
            exact hj1
        · intro j hj
          cases j using Fin.cases with
          | zero => simp at hj
          | succ j' =>
            have hj' : s₁ ≤ (j' : ℕ) := Nat.succ_le_succ_iff.mp hj
            have hvec := htail₁ j' hj'
            have hnorm_eq :
                ‖WithLp.toLp 2 (fun a : Fin ((m' + 1) - (s₁ + 1)) ↦
                    Rf ⟨(s₁ + 1) + a.1, by omega⟩ j'.succ)‖ =
                  ‖WithLp.toLp 2 (fun a : Fin (m' - s₁) ↦
                    R₁f ⟨s₁ + a.1, by omega⟩ j')‖ := by
              refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
              simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
              let e : Fin ((m' + 1) - (s₁ + 1)) ≃ Fin (m' - s₁) :=
                (Fin.castOrderIso (Nat.succ_sub_succ m' s₁)).toEquiv
              have hterm : ∀ a : Fin ((m' + 1) - (s₁ + 1)),
                  (Rf ⟨(s₁ + 1) + a.1, by omega⟩ j'.succ) ^ 2 =
                    (R₁f ⟨s₁ + (e a).1, by omega⟩ j') ^ 2 := fun a ↦ by
                have hidx : (⟨(s₁ + 1) + a.1, by omega⟩ : Fin (m' + 1)) =
                    (⟨s₁ + (e a).1, by omega⟩ : Fin m').succ := Fin.ext (by simp [e]; omega)
                rw [hidx, hRf_succ_succ]
              rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
              exact Equiv.sum_comp e (fun a : Fin (m' - s₁) ↦ (R₁f ⟨s₁ + a.1, by omega⟩ j') ^ 2)
            rwa [hnorm_eq]

end DeflQRTheory

/-! ### 4. Low-dimensional intended-domain witnesses -/

section Witnesses

/-- Concrete `2 × 2` exact QB error witness confirming `‖A - Q * B‖_F^2 = ‖A‖_F^2 - ‖B‖_F^2`. -/
theorem exists_isExactQB_error_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 1) ℝ)
      (B : Matrix (Fin 1) (Fin 2) ℝ),
      IsExactQB A Q B ∧ ‖A - Q * B‖ ^ 2 = 9 ∧ ‖A‖ ^ 2 - ‖B‖ ^ 2 = 9 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 3]]
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Qᵀ * A
  have hQ : Q.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply]
  have hQB : IsExactQB A Q B := ⟨hQ, rfl⟩
  have hA : ‖A‖ ^ 2 = 14 := by
    rw [frobenius_norm_sq_real, Fin.sum_univ_two, Fin.sum_univ_two]; simp [A]; norm_num
  have hB : ‖B‖ ^ 2 = 5 := by
    rw [frobenius_norm_sq_real, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [B, Q, A, Matrix.mul_apply]; norm_num
  refine ⟨A, Q, B, hQB, ?_, by rw [hA, hB]; norm_num⟩
  rw [hQB.frobenius_norm_sq_sub_eq, hA, hB]; norm_num

/-- Concrete `2 × 2` incremental `randQB_EI` step witness extending a rank-1 QB factorization to a
rank-2 exact factorization with zero residual. -/
theorem exists_isExactRandQBEI_step_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 1) ℝ)
      (B : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 2) ℝ)
      (Q_new : Matrix (Fin 2) (Fin 1) ℝ)
      (B_new : Matrix (Fin 1) (Fin 2) ℝ),
      IsExactRandQBEI A Q B ∧ Q_new.IsOrthonormalCols ∧ (blockCols Q)ᵀ * Q_new = 0 ∧
        B_new = Q_newᵀ * A ∧ ‖A - (∑ i : Fin 1, Q i * B i + Q_new * B_new)‖ ^ 2 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 3]]
  let e0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let e1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ e0
  let B : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ e0ᵀ * A
  let B_new : Matrix (Fin 1) (Fin 2) ℝ := e1ᵀ * A
  have hQ : (blockCols Q).IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a; fin_cases b
    simp [Q, e0, Matrix.mul_apply]
  have hQnew : e1.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [e1, Matrix.mul_apply]
  have horth : (blockCols Q)ᵀ * e1 = 0 := by
    ext ⟨i, a⟩ j; fin_cases i; fin_cases a; fin_cases j
    simp [Q, e0, e1, Matrix.mul_apply]
  refine ⟨A, Q, B, e1, B_new, ⟨hQ, fun _ ↦ rfl⟩, hQnew, horth, rfl, ?_⟩
  have hsum : A - (∑ i : Fin 1, Q i * B i + e1 * B_new) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q, B, B_new, e0, e1, Matrix.mul_apply]
  rw [hsum, norm_zero, zero_pow two_ne_zero]

/-- Concrete `2 × 2` rank-dropping `IsDeflQR` witness (`s = 1 < p = 2`, `δ = 1`) attaining the
sharp residual error `‖deflQRError X Q R‖_F = 1 = δ √(2 - 1)`. -/
theorem exists_isDeflQR_rank_drop_fin_two :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 1) ℝ)
      (R : Matrix (Fin 1) (Fin 2) ℝ),
      IsDeflQR X 1 Q R ∧ ‖deflQRError X Q R‖ = 1 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 0]]
  refine ⟨X, Q, R, ?_, ?_⟩
  · refine ⟨by decide, by decide, Equiv.refl _, (1 : Matrix (Fin 2) (Fin 2) ℝ), X, by norm_num,
      Submonoid.one_mem _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isUpperTrapezoidal_iff]; intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [X]
    · intro j; fin_cases j; simp [X]
    · intro j hj
      have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1
      rw [EuclideanSpace.norm_eq]; simp [X]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.one_apply]
    · ext i j; fin_cases i; fin_cases j <;> simp [R, X]
  · have hsq : ‖deflQRError X Q R‖ ^ 2 = 1 ^ 2 := by
      rw [frobenius_norm_sq_real, Fin.sum_univ_two]
      simp [X, Q, R, Matrix.mul_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

end Witnesses

end Papers.arxiv_2101_01247
