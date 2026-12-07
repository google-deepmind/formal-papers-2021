module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Nathan Mankovich, Jacob D.
   Moorman, "Randomized Extended Kaczmarz is a Limit Point of Sketch-and-Project",
   arXiv:2110.05605, https://arxiv.org/abs/2110.05605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2110_05605.BackgroundKaczmarz
public import Papers.arxiv_2110_05605.SketchAndProject

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Order.Field

/-!
# Surrogate Expectation, Singular-Value Block Spectrum, and Asymptotic Rates for SAP-REK($\epsilon$)

This module formalizes the surrogate expectation matrix $\mathbf{W}'_\epsilon$, its block-by-block
closed form, its full singular-value decomposition into $2 \times 2$ spectral blocks, the algebraic
monotonicity and smallest positive eigenvalue formulas, and the asymptotic rate limits as
$\epsilon \to \infty$ and $\epsilon \to 0^+$ from Section 4 of Jarman, Mankovich, and Moorman,
*Randomized Extended Kaczmarz is a Limit Point of Sketch-and-Project* (`arXiv:2110.05605v2`),
proved under standard Lean axioms.

## Main declarations

- **Surrogate expectation (`sapRekSurrogateProj`, `sapRekWPrime`)**: `sapRekRowWeight`,
  `sapRekSurrogateProj`, `posSemidef_sapRekSurrogateProj`, `sapRekWPrime`,
  `posSemidef_sapRekWPrime`, `sapRekProws`, `sapRekPcols`, `sapRekDrows`, `sapRekDcols`,
  `sapRekWPrime_eq_block`, `sapRekWPrime_eq_block_of_frobNormSq_one`,
  `sapRekWPrime_mulVec_eq_zero_iff`.
- **$2 \times 2$ singular-value blocks (`sapRekBlockMatrix`, `sapRekBlockMinEig`,
  `sapRekRateFormula`)**: `sapRekBlockDisc_eq_sum_sq`, `spectrum_sapRekBlockMatrix`,
  `posDef_sapRekBlockMatrix`, `sapRekBlockMinEig_pos`, `minPosEigenvalue_sapRekBlockMatrix`,
  `minPosEigenvalue_sapRekBlockMatrix_zero_sigma`, `sapRekBlockMinEig_monotone`.
- **Full-SVD block diagonalization, `minPosEigenvalue`, and counterexample**: `sapRekSVDMiddle`,
  `sapRekWPrime_eq_isFullSVD_conj`, `sapRekWPrime_eq_fullSVD_conj`, `spectrum_sapRekWPrime`,
  `minPosEigenvalue_sapRekWPrime_of_rank_lt`, `minPosEigenvalue_sapRekWPrime_of_lt`,
  `minPosEigenvalue_sapRekWPrime_of_rank_eq`, `sapRekRateFormula_le_minPosEigenvalue_sapRekWPrime`,
  `counterexample_minPosEigenvalue_sapRekWPrime_full_row_rank`.
- **Asymptotic rate limits**: `tendsto_sapRekBlockMinEig_atTop`, `tendsto_sapRekRateFormula_atTop`,
  `tendsto_minPosEigenvalue_sapRekWPrime_atTop`, `tendsto_sapRekBlockMinEig_nhdsWithin_zero`,
  `tendsto_sapRekRateFormula_nhdsWithin_zero`,
  `tendsto_minPosEigenvalue_sapRekWPrime_nhdsWithin_zero_of_rank_lt`,
  `tendsto_minPosEigenvalue_sapRekWPrime_nhdsWithin_zero_of_rank_eq`.

## Source correspondence

- `main.tex`, Section 4 (`\label{SAP-REKanalysis}`):
  Eq. `\label{eqn:bigwmatrix}` (lines 834–884), SVD block spectrum and monotonicity (lines 780–783
  and 886–914), and Remark 4.3 (lines 928–930).

## Formalization notes

1. **Theorem 4.1 (`\label{SAP-REKanalysis}`, lines 780–783 and 897–914 of `arXiv:2110.05605v2`)**:
   $\lambda_{\min}^+(\mathbf{W}'_\epsilon) = \min(1 / (m + 1 / \epsilon),
   \lambda_-(\sigma_{\min}(\mathbf{A})))$ holds with equality whenever $\mathrm{rank}(\mathbf{A}) <
   m$ (`minPosEigenvalue_sapRekWPrime_of_rank_lt`, including all $n < m$ via
   `minPosEigenvalue_sapRekWPrime_of_lt`) and as a lower bound unconditionally
   (`sapRekRateFormula_le_minPosEigenvalue_sapRekWPrime`). When $\mathrm{rank}(\mathbf{A}) = m$,
   $\lambda_{\min}^+(\mathbf{W}'_\epsilon) = \lambda_-(\sigma_{\min}(\mathbf{A}))$
   (`minPosEigenvalue_sapRekWPrime_of_rank_eq`), which can strictly exceed the minimum
   (`counterexample_minPosEigenvalue_sapRekWPrime_full_row_rank` on
   $\frac{1}{\sqrt{2}}\mathbf{I}_2$, $\epsilon = \frac{1}{10}$).
2. **Remark 4.3 (lines 928–930 of `arXiv:2110.05605v2`)**: as $\epsilon \to 0^+$, the $2 \times 2$
   block eigenvalue $\lambda_-(\sigma)$ tends to $\sigma^2$
   (`tendsto_sapRekBlockMinEig_nhdsWithin_zero`), whereas $\min(1 / (m + 1 / \epsilon),
   \lambda_-(\sigma))$ tends to $0$ (`tendsto_sapRekRateFormula_nhdsWithin_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2110_05605
noncomputable section
open scoped Matrix

/-! ### 1. Surrogate Projection Matrix, Auxiliary Diagonals, and Closed-Form Expectation -/

section SurrogateExpectation
variable {m n : ℕ}

/-- Row sampling weight `(1 + ε⁻¹ * ‖A_{i:}‖²) / (m + ε⁻¹ * ‖A‖_F²)` of SAP-REK($\epsilon$). -/
def sapRekRowWeight (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (i : Fin m) : ℝ :=
  (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) / ((m : ℝ) + ε⁻¹ * frobNormSq A)
/-- Definitional formula for `sapRekRowWeight`. -/
theorem sapRekRowWeight_def (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (i : Fin m) :
    sapRekRowWeight A ε i =
      (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) / ((m : ℝ) + ε⁻¹ * frobNormSq A) := rfl

private lemma wprime_dotProduct_self_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (u k)
private lemma wprime_dotProduct_self_eq_zero {d : ℕ} {u : Fin d → ℝ} (h : u ⬝ᵥ u = 0) : u = 0 := by
  ext i; exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (u k)).mp h i (Finset.mem_univ i))
private lemma wprime_entry_sq_le_colVec_dot (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : (A i j) ^ 2 ≤ colVec A j ⬝ᵥ colVec A j := by
  rw [show colVec A j ⬝ᵥ colVec A j = ∑ k : Fin m, (A k j) ^ 2 by simp [dotProduct, sq]]
  exact Finset.single_le_sum (f := fun k : Fin m ↦ (A k j) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)
private lemma wprime_entry_sq_le_rowVec_dot (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : (A i j) ^ 2 ≤ rowVec A i ⬝ᵥ rowVec A i := by
  rw [show rowVec A i ⬝ᵥ rowVec A i = ∑ l : Fin n, (A i l) ^ 2 by simp [dotProduct, sq]]
  exact Finset.single_le_sum (f := fun l : Fin n ↦ (A i l) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)

/-- Nonnegativity of `sapRekRowWeight A ε i` whenever `0 ≤ ε`. -/
theorem sapRekRowWeight_nonneg (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (i : Fin m) : 0 ≤ sapRekRowWeight A ε i := by
  rw [sapRekRowWeight_def]
  have := wprime_dotProduct_self_nonneg (rowVec A i); have := frobNormSq_nonneg A; positivity
/-- Strict positivity of `sapRekRowWeight A ε i` when `A ≠ 0` and `0 < ε`. -/
theorem sapRekRowWeight_pos {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (i : Fin m) : 0 < sapRekRowWeight A ε i := by
  rw [sapRekRowWeight_def]
  have := wprime_dotProduct_self_nonneg (rowVec A i); have := frobNormSq_pos_iff.mpr hA; positivity
/-- The row weights `sapRekRowWeight A ε i` sum to `1` whenever `A ≠ 0` and `0 < ε`. -/
theorem sum_sapRekRowWeight_eq_one {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∑ i : Fin m, sapRekRowWeight A ε i = 1 := by
  have hF := frobNormSq_pos_iff.mpr hA; simp_rw [sapRekRowWeight_def, ← Finset.sum_div]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, sum_rowVec_dotProduct_eq_frobNormSq, div_self (by positivity)]

/-- Surrogate $(m + n) \times (m + n)$ block matrix obtained from the normalized SAP-REK($\epsilon$)
projection matrix by dropping $-A_{ij}^2$ from the scalar denominator. -/
def sapRekSurrogateProj (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  let e_i : Fin m → ℝ := Pi.single i 1
  let c_j : Fin m → ℝ := colVec A j
  let r_i : Fin n → ℝ := rowVec A i
  let B11 :=
    (1 + ε⁻¹ * (r_i ⬝ᵥ r_i)) • Matrix.vecMulVec c_j c_j - A i j • Matrix.vecMulVec c_j e_i -
      A i j • Matrix.vecMulVec e_i c_j + (c_j ⬝ᵥ c_j) • Matrix.vecMulVec e_i e_i
  let B12 := (Real.sqrt ε)⁻¹ •
    (-A i j • Matrix.vecMulVec c_j r_i + (c_j ⬝ᵥ c_j) • Matrix.vecMulVec e_i r_i)
  ((c_j ⬝ᵥ c_j) * (1 + ε⁻¹ * (r_i ⬝ᵥ r_i)))⁻¹ •
    Matrix.fromBlocks B11 B12 B12ᵀ (ε⁻¹ • ((c_j ⬝ᵥ c_j) • Matrix.vecMulVec r_i r_i))
/-- Definitional formula for `sapRekSurrogateProj`. -/
theorem sapRekSurrogateProj_def (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (i : Fin m) (j : Fin n) :
    sapRekSurrogateProj A ε i j =
      let e_i : Fin m → ℝ := Pi.single i 1
      let c_j : Fin m → ℝ := colVec A j
      let r_i : Fin n → ℝ := rowVec A i
      let B11 :=
        (1 + ε⁻¹ * (r_i ⬝ᵥ r_i)) • Matrix.vecMulVec c_j c_j - A i j • Matrix.vecMulVec c_j e_i -
          A i j • Matrix.vecMulVec e_i c_j + (c_j ⬝ᵥ c_j) • Matrix.vecMulVec e_i e_i
      let B12 := (Real.sqrt ε)⁻¹ •
        (-A i j • Matrix.vecMulVec c_j r_i + (c_j ⬝ᵥ c_j) • Matrix.vecMulVec e_i r_i)
      ((c_j ⬝ᵥ c_j) * (1 + ε⁻¹ * (r_i ⬝ᵥ r_i)))⁻¹ •
        Matrix.fromBlocks B11 B12 B12ᵀ (ε⁻¹ • ((c_j ⬝ᵥ c_j) • Matrix.vecMulVec r_i r_i)) := rfl
/-- When column `j` is zero, `sapRekSurrogateProj A ε i j` vanishes identically. -/
theorem sapRekSurrogateProj_of_colVec_eq_zero {A : Matrix (Fin m) (Fin n) ℝ} (ε : ℝ)
    (i : Fin m) {j : Fin n} (hj : colVec A j = 0) :
    sapRekSurrogateProj A ε i j = 0 := by simp [sapRekSurrogateProj_def, hj]

private def wprime_surrogateNumerator (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (i : Fin m) (j : Fin n) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  let e_i : Fin m → ℝ := Pi.single i 1
  let c_j : Fin m → ℝ := colVec A j
  let r_i : Fin n → ℝ := rowVec A i
  let B11 :=
    (1 + ε⁻¹ * (r_i ⬝ᵥ r_i)) • Matrix.vecMulVec c_j c_j - A i j • Matrix.vecMulVec c_j e_i -
      A i j • Matrix.vecMulVec e_i c_j + (c_j ⬝ᵥ c_j) • Matrix.vecMulVec e_i e_i
  let B12 := (Real.sqrt ε)⁻¹ •
    (-A i j • Matrix.vecMulVec c_j r_i + (c_j ⬝ᵥ c_j) • Matrix.vecMulVec e_i r_i)
  Matrix.fromBlocks B11 B12 B12ᵀ (ε⁻¹ • ((c_j ⬝ᵥ c_j) • Matrix.vecMulVec r_i r_i))
private lemma wprime_surrogateProj_eq_smul_numerator (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (i : Fin m) (j : Fin n) :
    sapRekSurrogateProj A ε i j =
      ((colVec A j ⬝ᵥ colVec A j) * (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)))⁻¹ •
        wprime_surrogateNumerator A ε i j := rfl
private lemma wprime_vecMulVec_transpose {α β : Type*} (u : α → ℝ) (v : β → ℝ) :
    (Matrix.vecMulVec u v)ᵀ = Matrix.vecMulVec v u := by
  ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
private lemma wprime_dotProduct_vecMulVec_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (x u : α → ℝ) (v y : β → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u v *ᵥ y) = (x ⬝ᵥ u) * (v ⬝ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
private lemma wprime_sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (z u : α → ℝ) (x v : β → ℝ) :
    Sum.elim z x ⬝ᵥ Sum.elim u v = z ⬝ᵥ u + x ⬝ᵥ v := by simp [dotProduct]
private lemma wprime_inv_sqrt_sq {ε : ℝ} (hε : 0 ≤ ε) : ((Real.sqrt ε)⁻¹) ^ 2 = ε⁻¹ := by
  rw [inv_pow, Real.sq_sqrt hε]

private lemma wprime_quadForm_surrogateNumerator (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (i : Fin m) (j : Fin n) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    Sum.elim z x ⬝ᵥ (wprime_surrogateNumerator A ε i j *ᵥ Sum.elim z x) =
      (z ⬝ᵥ colVec A j - A i j * (z i + (Real.sqrt ε)⁻¹ * (rowVec A i ⬝ᵥ x))) ^ 2 +
        ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i) * (z ⬝ᵥ colVec A j) ^ 2 +
        (colVec A j ⬝ᵥ colVec A j - (A i j) ^ 2) *
          (z i + (Real.sqrt ε)⁻¹ * (rowVec A i ⬝ᵥ x)) ^ 2 := by
  have hc1 : Sum.elim z x ∘ Sum.inl = z := rfl
  have hc2 : Sum.elim z x ∘ Sum.inr = x := rfl
  have hze : z ⬝ᵥ (Pi.single i (1 : ℝ)) = z i := by simp
  have hez : (Pi.single i (1 : ℝ)) ⬝ᵥ z = z i := by simp
  rw [wprime_surrogateNumerator, Matrix.fromBlocks_mulVec, hc1, hc2, wprime_sum_elim_dotProduct]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.transpose_add,
    Matrix.transpose_smul, wprime_vecMulVec_transpose, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, wprime_dotProduct_vecMulVec_mulVec, hze, hez,
    dotProduct_comm (colVec A j) z, dotProduct_comm x (rowVec A i)]
  linear_combination -(colVec A j ⬝ᵥ colVec A j) * (rowVec A i ⬝ᵥ x) ^ 2 * wprime_inv_sqrt_sq hε

/-- Symmetry of `sapRekSurrogateProj A ε i j`. -/
theorem isSymm_sapRekSurrogateProj (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (i : Fin m) (j : Fin n) : (sapRekSurrogateProj A ε i j).IsSymm := by
  rw [Matrix.IsSymm, wprime_surrogateProj_eq_smul_numerator, Matrix.transpose_smul,
    wprime_surrogateNumerator, Matrix.fromBlocks_transpose, Matrix.transpose_transpose]
  congr 2
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      wprime_vecMulVec_transpose]; abel
  · simp only [Matrix.transpose_smul, wprime_vecMulVec_transpose]
/-- Positive semidefiniteness of `sapRekSurrogateProj A ε i j` for `0 ≤ ε`. -/
theorem posSemidef_sapRekSurrogateProj (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (i : Fin m) (j : Fin n) : (sapRekSurrogateProj A ε i j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_sapRekSurrogateProj A ε i j)) fun u ↦ ?_
  rw [star_trivial, ← Sum.elim_comp_inl_inr u, wprime_surrogateProj_eq_smul_numerator,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    wprime_quadForm_surrogateNumerator A hε i j (u ∘ Sum.inl) (u ∘ Sum.inr)]
  have := wprime_dotProduct_self_nonneg (colVec A j)
  have := wprime_dotProduct_self_nonneg (rowVec A i)
  have := sub_nonneg.mpr (wprime_entry_sq_le_colVec_dot A i j); positivity

/-- Closed-form surrogate expectation matrix $\mathbf{W}'_\epsilon$ of SAP-REK($\epsilon$) under
independent row-weight and column-norm sampling. -/
def sapRekWPrime (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  ∑ i : Fin m, ∑ j : Fin n,
    (sapRekRowWeight A ε i * ((colVec A j ⬝ᵥ colVec A j) / frobNormSq A)) •
      sapRekSurrogateProj A ε i j
/-- Definitional formula for `sapRekWPrime`. -/
theorem sapRekWPrime_def (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    sapRekWPrime A ε = ∑ i : Fin m, ∑ j : Fin n,
      (sapRekRowWeight A ε i * ((colVec A j ⬝ᵥ colVec A j) / frobNormSq A)) •
        sapRekSurrogateProj A ε i j := rfl
/-- Symmetry of `sapRekWPrime A ε`. -/
theorem isSymm_sapRekWPrime (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    (sapRekWPrime A ε).IsSymm := by
  rw [Matrix.IsSymm, sapRekWPrime_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_smul, (isSymm_sapRekSurrogateProj A ε i j).eq]
/-- Positive semidefiniteness of `sapRekWPrime A ε` for `0 ≤ ε`. -/
theorem posSemidef_sapRekWPrime (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (sapRekWPrime A ε).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_sapRekWPrime A ε)) fun u ↦ ?_
  rw [star_trivial, sapRekWPrime_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]; refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (sapRekRowWeight_nonneg A hε i)
    (div_nonneg (wprime_dotProduct_self_nonneg (colVec A j)) (frobNormSq_nonneg A)))
    (by simpa only [star_trivial] using
      (posSemidef_sapRekSurrogateProj A hε i j).dotProduct_mulVec_nonneg u)

/-- Diagonal matrix $\mathbf{D}_{\mathrm{rows}} = \mathrm{diag}(1 + \epsilon^{-1} \|A_{i:}\|^2)$. -/
def sapRekDrows (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ 1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)
/-- Definitional formula for `sapRekDrows`. -/
theorem sapRekDrows_def (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    sapRekDrows A ε = Matrix.diagonal fun i ↦ 1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i) := rfl
/-- Diagonal row-sampling probability matrix
$\mathbf{P}_{\mathrm{rows}} = (m + \epsilon^{-1} \|A\|_F^2)^{-1} \mathbf{D}_{\mathrm{rows}}$. -/
def sapRekProws (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((m : ℝ) + ε⁻¹ * frobNormSq A)⁻¹ • sapRekDrows A ε
/-- Definitional formula for `sapRekProws`. -/
theorem sapRekProws_def (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    sapRekProws A ε = ((m : ℝ) + ε⁻¹ * frobNormSq A)⁻¹ • sapRekDrows A ε := rfl
/-- Diagonal matrix $\mathbf{D}_{\mathrm{cols}} = \mathrm{diag}(\|A_{:j}\|^2)$. -/
def sapRekDcols (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ colVec A j ⬝ᵥ colVec A j
/-- Definitional formula for `sapRekDcols`. -/
theorem sapRekDcols_def (A : Matrix (Fin m) (Fin n) ℝ) :
    sapRekDcols A = Matrix.diagonal fun j ↦ colVec A j ⬝ᵥ colVec A j := rfl
/-- Diagonal column-sampling probability matrix
$\mathbf{P}_{\mathrm{cols}} = \|A\|_F^{-2} \mathbf{D}_{\mathrm{cols}}$. -/
def sapRekPcols (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (frobNormSq A)⁻¹ • sapRekDcols A
/-- Definitional formula for `sapRekPcols`. -/
theorem sapRekPcols_def (A : Matrix (Fin m) (Fin n) ℝ) :
    sapRekPcols A = (frobNormSq A)⁻¹ • sapRekDcols A := rfl
/-- Cancellation identity $\mathbf{P}_{\mathrm{rows}} \mathbf{D}_{\mathrm{rows}}^{-1} =
(m + \epsilon^{-1} \|A\|_F^2)^{-1} \mathbf{I}$ for `0 ≤ ε`. -/
theorem sapRekProws_mul_inv_sapRekDrows (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    sapRekProws A ε * (sapRekDrows A ε)⁻¹ = ((m : ℝ) + ε⁻¹ * frobNormSq A)⁻¹ • 1 := by
  have hu : IsUnit (sapRekDrows A ε) := by
    rw [sapRekDrows_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i; have := wprime_dotProduct_self_nonneg (rowVec A i)
    exact isUnit_iff_ne_zero.mpr (by positivity)
  rw [sapRekProws_def, Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
/-- Cancellation identity $\mathbf{P}_{\mathrm{cols}} \mathbf{D}_{\mathrm{cols}}^{-1} =
\|A\|_F^{-2} \mathbf{I}$ when all columns of `A` are nonzero. -/
theorem sapRekPcols_mul_inv_sapRekDcols {A : Matrix (Fin m) (Fin n) ℝ}
    (hcols : ∀ j : Fin n, colVec A j ≠ 0) :
    sapRekPcols A * (sapRekDcols A)⁻¹ = (frobNormSq A)⁻¹ • 1 := by
  have hu : IsUnit (sapRekDcols A) := by
    rw [sapRekDcols_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun j ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦ hcols j (wprime_dotProduct_self_eq_zero h0))
  rw [sapRekPcols_def, Matrix.smul_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]

private lemma wprime_weighted_surrogateProj_eq {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (i : Fin m) (j : Fin n) :
    (sapRekRowWeight A ε i * ((colVec A j ⬝ᵥ colVec A j) / frobNormSq A)) •
        sapRekSurrogateProj A ε i j =
      (((m : ℝ) + ε⁻¹ * frobNormSq A) * frobNormSq A)⁻¹ • wprime_surrogateNumerator A ε i j := by
  by_cases hj : colVec A j = 0
  · have haij : A i j = 0 := by simpa [colVec_apply] using congrFun hj i
    simp [sapRekSurrogateProj_of_colVec_eq_zero ε i hj, wprime_surrogateNumerator, hj, haij]
  · have hnj : colVec A j ⬝ᵥ colVec A j ≠ 0 := fun h0 ↦ hj (wprime_dotProduct_self_eq_zero h0)
    have hni := wprime_dotProduct_self_nonneg (rowVec A i)
    have h1ni : 1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i) ≠ 0 := by positivity
    have hF := frobNormSq_pos_iff.mpr hA
    have hden : (m : ℝ) + ε⁻¹ * frobNormSq A ≠ 0 := by positivity
    rw [wprime_surrogateProj_eq_smul_numerator, smul_smul, sapRekRowWeight_def]
    congr 1; field_simp [hnj, h1ni, hF.ne', hden]
private lemma wprime_sum_vecMulVec_colVec (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ j : Fin n, Matrix.vecMulVec (colVec A j) (colVec A j)) = A * Aᵀ := by
  ext a b; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
private lemma wprime_sum_vecMulVec_rowVec (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, Matrix.vecMulVec (rowVec A i) (rowVec A i)) = Aᵀ * A := by
  ext a b; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
private lemma wprime_sum_vecMulVec_single :
    (∑ i : Fin m, Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ))) =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp [Matrix.vecMulVec_apply]
    · rw [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul, Pi.single_eq_of_ne (Ne.symm hab),
        Matrix.one_apply_ne hab]
  · intro i _ hia; rw [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Ne.symm hia), zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha
private lemma wprime_sum_aij_colVec_single (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, ∑ j : Fin n,
      A i j • Matrix.vecMulVec (colVec A j) (Pi.single i (1 : ℝ))) = A * Aᵀ := by
  ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single b]
  · simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, mul_comm]
  · intro i _ hib; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Ne.symm hib), mul_zero,
        smul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb
private lemma wprime_sum_aij_single_colVec (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, ∑ j : Fin n,
      A i j • Matrix.vecMulVec (Pi.single i (1 : ℝ)) (colVec A j)) = A * Aᵀ := by
  simpa only [Matrix.transpose_sum, Matrix.transpose_smul, wprime_vecMulVec_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose] using
    congrArg Matrix.transpose (wprime_sum_aij_colVec_single A)
private lemma wprime_sum_aij_colVec_rowVec (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, ∑ j : Fin n,
      A i j • Matrix.vecMulVec (colVec A j) (rowVec A i)) = A * (Aᵀ * A) := by
  ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, colVec_apply,
    rowVec_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma wprime_sum_single_rowVec (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, Matrix.vecMulVec (Pi.single i (1 : ℝ)) (rowVec A i)) = A := by
  ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · simp [Matrix.vecMulVec_apply]
  · intro i _ hia; rw [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Ne.symm hia), zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha
private lemma wprime_sum_fromBlocks {m₁ m₂ n₁ n₂ α : Type*} [AddCommMonoid α] {ι : Type*}
    (s : Finset ι) (f₁₁ : ι → Matrix m₁ n₁ α) (f₁₂ : ι → Matrix m₁ n₂ α)
    (f₂₁ : ι → Matrix m₂ n₁ α) (f₂₂ : ι → Matrix m₂ n₂ α) :
    (∑ x ∈ s, Matrix.fromBlocks (f₁₁ x) (f₁₂ x) (f₂₁ x) (f₂₂ x)) =
      Matrix.fromBlocks (∑ x ∈ s, f₁₁ x) (∑ x ∈ s, f₁₂ x)
        (∑ x ∈ s, f₂₁ x) (∑ x ∈ s, f₂₂ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.fromBlocks_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, ih, Matrix.fromBlocks_add]

/-- **Exact block-by-block closed form for $\mathbf{W}'_\epsilon$**: for any nonzero matrix `A`
and `0 < ε`, `sapRekWPrime A ε` equals the explicit $2 \times 2$ block formula in terms of
`A * Aᵀ`, `Aᵀ * A`, and `frobNormSq A`. -/
theorem sapRekWPrime_eq_block {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    sapRekWPrime A ε = ((m : ℝ) + ε⁻¹ * frobNormSq A)⁻¹ •
      Matrix.fromBlocks ((((m : ℝ) - 2 + ε⁻¹ * frobNormSq A) / frobNormSq A) • (A * Aᵀ) + 1)
        ((Real.sqrt ε)⁻¹ • (A * (1 - (frobNormSq A)⁻¹ • (Aᵀ * A))))
        ((Real.sqrt ε)⁻¹ • ((1 - (frobNormSq A)⁻¹ • (Aᵀ * A)) * Aᵀ)) (ε⁻¹ • (Aᵀ * A)) := by
  have hFne : frobNormSq A ≠ 0 := (frobNormSq_pos_iff.mpr hA).ne'
  rw [sapRekWPrime_def]; simp_rw [wprime_weighted_surrogateProj_eq hA hε, ← Finset.smul_sum]
  dsimp only [wprime_surrogateNumerator]; simp_rw [wprime_sum_fromBlocks]
  have hrow_sum : (∑ i : Fin m, (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i))) =
      (m : ℝ) + ε⁻¹ * frobNormSq A := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, sum_rowVec_dotProduct_eq_frobNormSq]
  have hB11 : (∑ i : Fin m, ∑ j : Fin n,
        ((1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)) • Matrix.vecMulVec (colVec A j) (colVec A j) -
          A i j • Matrix.vecMulVec (colVec A j) (Pi.single i 1) -
          A i j • Matrix.vecMulVec (Pi.single i 1) (colVec A j) +
          (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1))) =
      ((m : ℝ) - 2 + ε⁻¹ * frobNormSq A) • (A * Aᵀ) + frobNormSq A • 1 := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
      wprime_sum_vecMulVec_colVec, hrow_sum, wprime_sum_aij_colVec_single,
      wprime_sum_aij_single_colVec, sum_colVec_dotProduct_eq_frobNormSq, ← Finset.smul_sum,
      wprime_sum_vecMulVec_single]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hB12 : (∑ i : Fin m, ∑ j : Fin n, (Real.sqrt ε)⁻¹ •
          (-A i j • Matrix.vecMulVec (colVec A j) (rowVec A i) +
            (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (Pi.single i 1) (rowVec A i))) =
      frobNormSq A • ((Real.sqrt ε)⁻¹ • (A * (1 - (frobNormSq A)⁻¹ • (Aᵀ * A)))) := by
    have hinner : (∑ i : Fin m, ∑ j : Fin n,
          (-A i j • Matrix.vecMulVec (colVec A j) (rowVec A i) +
            (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (Pi.single i 1) (rowVec A i))) =
        frobNormSq A • (A * (1 - (frobNormSq A)⁻¹ • (Aᵀ * A))) := by
      simp_rw [Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib, ← Finset.sum_smul,
        sum_colVec_dotProduct_eq_frobNormSq, ← Finset.smul_sum, wprime_sum_aij_colVec_rowVec,
        wprime_sum_single_rowVec]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_sub, smul_smul,
        mul_inv_cancel₀ hFne, one_smul]; abel
    simp_rw [← Finset.smul_sum]; rw [hinner, smul_comm]
  have hB21 : (∑ i : Fin m, ∑ j : Fin n, ((Real.sqrt ε)⁻¹ •
          (-A i j • Matrix.vecMulVec (colVec A j) (rowVec A i) +
            (colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (Pi.single i 1) (rowVec A i)))ᵀ) =
      frobNormSq A • ((Real.sqrt ε)⁻¹ • ((1 - (frobNormSq A)⁻¹ • (Aᵀ * A)) * Aᵀ)) := by
    simp_rw [← Matrix.transpose_sum]
    rw [hB12, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hB22 : (∑ i : Fin m, ∑ j : Fin n,
        ε⁻¹ • ((colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (rowVec A i) (rowVec A i))) =
      frobNormSq A • (ε⁻¹ • (Aᵀ * A)) := by
    have hinner : ∀ i : Fin m, (∑ j : Fin n,
          ε⁻¹ • ((colVec A j ⬝ᵥ colVec A j) • Matrix.vecMulVec (rowVec A i) (rowVec A i))) =
        ε⁻¹ • (frobNormSq A • Matrix.vecMulVec (rowVec A i) (rowVec A i)) := fun i ↦ by
      rw [← Finset.smul_sum, ← Finset.sum_smul, sum_colVec_dotProduct_eq_frobNormSq]
    simp_rw [hinner]
    rw [← Finset.smul_sum, ← Finset.smul_sum, wprime_sum_vecMulVec_rowVec, smul_comm]
  rw [hB11, hB12, hB21, hB22, mul_inv, ← smul_smul]
  congr 1; rw [Matrix.fromBlocks_smul]; congr 1
  · rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hFne, one_smul, div_eq_inv_mul]
  · rw [smul_smul, inv_mul_cancel₀ hFne, one_smul]
  · rw [smul_smul, inv_mul_cancel₀ hFne, one_smul]
  · rw [smul_smul, inv_mul_cancel₀ hFne, one_smul]
/-- Specialization of `sapRekWPrime_eq_block` under unit Frobenius normalization
`frobNormSq A = 1`. -/
theorem sapRekWPrime_eq_block_of_frobNormSq_one {A : Matrix (Fin m) (Fin n) ℝ}
    (hfrob : frobNormSq A = 1) {ε : ℝ} (hε : 0 < ε) :
    sapRekWPrime A ε = ((m : ℝ) + ε⁻¹)⁻¹ • Matrix.fromBlocks (((m : ℝ) - 2 + ε⁻¹) • (A * Aᵀ) + 1)
      ((Real.sqrt ε)⁻¹ • (A * (1 - Aᵀ * A))) ((Real.sqrt ε)⁻¹ • ((1 - Aᵀ * A) * Aᵀ))
      (ε⁻¹ • (Aᵀ * A)) := by
  have hA : A ≠ 0 := fun h0 ↦ by rw [h0, frobNormSq_zero] at hfrob; norm_num at hfrob
  rw [sapRekWPrime_eq_block hA hε, hfrob]; simp

/-- **Nullspace characterization of $\mathbf{W}'_\epsilon$**: for `A ≠ 0` and `0 < ε`, a block
vector `Sum.elim z x` lies in `ker (sapRekWPrime A ε)` if and only if `z = 0` and `A *ᵥ x = 0`. -/
theorem sapRekWPrime_mulVec_eq_zero_iff {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    sapRekWPrime A ε *ᵥ Sum.elim z x = 0 ↔ z = 0 ∧ A *ᵥ x = 0 := by
  have hF : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
  have hden : (m : ℝ) + ε⁻¹ * frobNormSq A ≠ 0 := by positivity
  constructor
  · intro hzero
    let y : Fin m ⊕ Fin n → ℝ := Sum.elim z x
    have hquad_zero : y ⬝ᵥ (sapRekWPrime A ε *ᵥ y) = 0 := by simp [y, hzero]
    rw [sapRekWPrime_def, Matrix.sum_mulVec, dotProduct_sum] at hquad_zero
    have hterm_nn : ∀ (i : Fin m) (j : Fin n),
        0 ≤ y ⬝ᵥ (((sapRekRowWeight A ε i * ((colVec A j ⬝ᵥ colVec A j) / frobNormSq A)) •
          sapRekSurrogateProj A ε i j) *ᵥ y) := fun i j ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (mul_nonneg (sapRekRowWeight_nonneg A hε.le i)
        (div_nonneg (wprime_dotProduct_self_nonneg (colVec A j)) hF.le))
        (by simpa only [star_trivial] using
          (posSemidef_sapRekSurrogateProj A hε.le i j).dotProduct_mulVec_nonneg y)
    have hATz : Aᵀ *ᵥ z = 0 := by
      ext j; change colVec A j ⬝ᵥ z = 0
      by_cases hj : colVec A j = 0
      · simp [hj]
      · obtain ⟨i, hij⟩ : ∃ i : Fin m, A i j ≠ 0 := by
          by_contra hall; push Not at hall; exact hj (funext hall)
        have hi_sum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          Finset.sum_nonneg fun l _ ↦ hterm_nn k l).mp
          (by simpa only [Matrix.sum_mulVec, dotProduct_sum] using hquad_zero) i
          (Finset.mem_univ i)
        have hij_term := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hterm_nn i l).mp hi_sum j
          (Finset.mem_univ j)
        rw [wprime_weighted_surrogateProj_eq hA hε i j, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul] at hij_term
        have hnum0 := (mul_eq_zero.mp hij_term).resolve_left
          (by positivity : (((m : ℝ) + ε⁻¹ * frobNormSq A) * frobNormSq A)⁻¹ ≠ 0)
        rw [wprime_quadForm_surrogateNumerator A hε.le i j z x] at hnum0
        have hni_pos := lt_of_lt_of_le (sq_pos_of_ne_zero hij) (wprime_entry_sq_le_rowVec_dot A i j)
        have hdiff_nn := sub_nonneg.mpr (wprime_entry_sq_le_colVec_dot A i j)
        let s_ij : ℝ := z i + (Real.sqrt ε)⁻¹ * (rowVec A i ⬝ᵥ x)
        have hmid_le : ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i) * (z ⬝ᵥ colVec A j) ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg (z ⬝ᵥ colVec A j - A i j * s_ij),
            mul_nonneg hdiff_nn (sq_nonneg s_ij), hnum0]
        rw [dotProduct_comm]
        exact sq_eq_zero_iff.mp
          (le_antisymm (nonpos_of_mul_nonpos_right hmid_le (by positivity)) (sq_nonneg _))
    rw [sapRekWPrime_eq_block hA hε, Matrix.smul_mulVec,
      smul_eq_zero_iff_right (inv_ne_zero hden)] at hzero
    have hc1 : Sum.elim z x ∘ Sum.inl = z := rfl
    have hc2 : Sum.elim z x ∘ Sum.inr = x := rfl
    rw [Matrix.fromBlocks_mulVec, hc1, hc2] at hzero
    have hbot : ((Real.sqrt ε)⁻¹ • ((1 - (frobNormSq A)⁻¹ • (Aᵀ * A)) * Aᵀ)) *ᵥ z +
        (ε⁻¹ • (Aᵀ * A)) *ᵥ x = 0 := by simpa using congrArg (· ∘ Sum.inr) hzero
    have htop : ((((m : ℝ) - 2 + ε⁻¹ * frobNormSq A) / frobNormSq A) • (A * Aᵀ) + 1) *ᵥ z +
        ((Real.sqrt ε)⁻¹ • (A * (1 - (frobNormSq A)⁻¹ • (Aᵀ * A)))) *ᵥ x = 0 := by
      simpa using congrArg (· ∘ Sum.inl) hzero
    have hATAx : (Aᵀ * A) *ᵥ x = 0 := by
      have hbot' : (ε⁻¹ • (Aᵀ * A)) *ᵥ x = 0 := by
        simpa [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hATz] using hbot
      rwa [Matrix.smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero hε.ne')] at hbot'
    have hAx : A *ᵥ x = 0 := wprime_dotProduct_self_eq_zero <| by
      calc (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
          = ((A *ᵥ x) ᵥ* Aᵀᵀ) ⬝ᵥ x := by rw [Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
        _ = ((Aᵀ * A) *ᵥ x) ⬝ᵥ x := by rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
        _ = 0 := by simp [hATAx]
    exact ⟨by simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul, ← Matrix.mulVec_mulVec, hATz, hAx] using htop, hAx⟩
  · rintro ⟨rfl, hAx⟩
    have hc1 : Sum.elim (0 : Fin m → ℝ) x ∘ Sum.inl = 0 := rfl
    have hc2 : Sum.elim (0 : Fin m → ℝ) x ∘ Sum.inr = x := rfl
    rw [sapRekWPrime_eq_block hA hε, Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, hc1, hc2]
    simp [Matrix.smul_mulVec, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, hAx]

end SurrogateExpectation

/-! ### 2. $2 \times 2$ Singular-Value Block Spectrum, Positivity, and Monotonicity -/

section SingularValueBlocks

/-- The $2 \times 2$ spectral block of $\mathbf{W}'_\epsilon$ associated to a singular value `σ`
of a unit-Frobenius-norm matrix with `m` rows. -/
def sapRekBlockMatrix (m : ℕ) (ε σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((m : ℝ) + ε⁻¹)⁻¹ • Matrix.of ![![((m : ℝ) - 2 + ε⁻¹) * σ ^ 2 + 1, (Real.sqrt ε)⁻¹ * (σ - σ ^ 3)],
    ![(Real.sqrt ε)⁻¹ * (σ - σ ^ 3), ε⁻¹ * σ ^ 2]]
/-- Definitional formula for `sapRekBlockMatrix`. -/
theorem sapRekBlockMatrix_def (m : ℕ) (ε σ : ℝ) :
    sapRekBlockMatrix m ε σ = ((m : ℝ) + ε⁻¹)⁻¹ •
      Matrix.of ![![((m : ℝ) - 2 + ε⁻¹) * σ ^ 2 + 1, (Real.sqrt ε)⁻¹ * (σ - σ ^ 3)],
        ![(Real.sqrt ε)⁻¹ * (σ - σ ^ 3), ε⁻¹ * σ ^ 2]] := rfl
/-- Symmetry of `sapRekBlockMatrix m ε σ`. -/
theorem isSymm_sapRekBlockMatrix (m : ℕ) (ε σ : ℝ) : (sapRekBlockMatrix m ε σ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sapRekBlockMatrix_def]
/-- Unscaled quadratic discriminant of the characteristic polynomial of `sapRekBlockMatrix m ε σ`.
-/
def sapRekBlockDisc (m : ℕ) (ε σ : ℝ) : ℝ :=
  (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) ^ 2 / 4 - ε⁻¹ * σ ^ 4 * (((m : ℝ) + ε⁻¹) - σ ^ 2)
/-- Definitional formula for `sapRekBlockDisc`. -/
theorem sapRekBlockDisc_def (m : ℕ) (ε σ : ℝ) :
    sapRekBlockDisc m ε σ = (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) ^ 2 / 4 -
      ε⁻¹ * σ ^ 4 * (((m : ℝ) + ε⁻¹) - σ ^ 2) := rfl
/-- Exact sum-of-squares identity for `sapRekBlockDisc m ε σ`. -/
theorem sapRekBlockDisc_eq_sum_sq (m : ℕ) (ε σ : ℝ) :
    sapRekBlockDisc m ε σ = ((((m : ℝ) - 2) * σ ^ 2 + 1) / 2) ^ 2 + ε⁻¹ * (σ - σ ^ 3) ^ 2 := by
  rw [sapRekBlockDisc_def]; ring
/-- Nonnegativity of `sapRekBlockDisc m ε σ` for `0 ≤ ε`. -/
theorem sapRekBlockDisc_nonneg (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (σ : ℝ) :
    0 ≤ sapRekBlockDisc m ε σ := by rw [sapRekBlockDisc_eq_sum_sq]; positivity
/-- At `σ = 0`, `sapRekBlockDisc m ε 0 = 1 / 4`. -/
@[simp, grind =] theorem sapRekBlockDisc_zero_sigma (m : ℕ) (ε : ℝ) :
    sapRekBlockDisc m ε 0 = 1 / 4 := by rw [sapRekBlockDisc_def]; ring
/-- Smaller eigenvalue $\lambda_-(m, \epsilon, \sigma)$ of `sapRekBlockMatrix m ε σ`. -/
def sapRekBlockMinEig (m : ℕ) (ε σ : ℝ) : ℝ :=
  (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) / (2 * ((m : ℝ) + 1 / ε)) -
    1 / ((m : ℝ) + 1 / ε) * Real.sqrt (sapRekBlockDisc m ε σ)
/-- Definitional formula for `sapRekBlockMinEig`. -/
theorem sapRekBlockMinEig_def (m : ℕ) (ε σ : ℝ) :
    sapRekBlockMinEig m ε σ = (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) / (2 * ((m : ℝ) + 1 / ε)) -
      1 / ((m : ℝ) + 1 / ε) * Real.sqrt (sapRekBlockDisc m ε σ) := rfl
/-- Larger eigenvalue $\lambda_+(m, \epsilon, \sigma)$ of `sapRekBlockMatrix m ε σ`. -/
def sapRekBlockMaxEig (m : ℕ) (ε σ : ℝ) : ℝ :=
  (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) / (2 * ((m : ℝ) + 1 / ε)) +
    1 / ((m : ℝ) + 1 / ε) * Real.sqrt (sapRekBlockDisc m ε σ)
/-- Definitional formula for `sapRekBlockMaxEig`. -/
theorem sapRekBlockMaxEig_def (m : ℕ) (ε σ : ℝ) :
    sapRekBlockMaxEig m ε σ = (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) / (2 * ((m : ℝ) + 1 / ε)) +
      1 / ((m : ℝ) + 1 / ε) * Real.sqrt (sapRekBlockDisc m ε σ) := rfl
/-- Theoretical rate formula `min (1 / (m + 1 / ε)) (sapRekBlockMinEig m ε σ)` of
SAP-REK($\epsilon$). -/
def sapRekRateFormula (m : ℕ) (ε σ : ℝ) : ℝ :=
  min (1 / ((m : ℝ) + 1 / ε)) (sapRekBlockMinEig m ε σ)
/-- Definitional formula for `sapRekRateFormula`. -/
theorem sapRekRateFormula_def (m : ℕ) (ε σ : ℝ) :
    sapRekRateFormula m ε σ = min (1 / ((m : ℝ) + 1 / ε)) (sapRekBlockMinEig m ε σ) := rfl
/-- Ordering `sapRekBlockMinEig m ε σ ≤ sapRekBlockMaxEig m ε σ` for `0 ≤ ε`. -/
theorem sapRekBlockMinEig_le_sapRekBlockMaxEig (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (σ : ℝ) :
    sapRekBlockMinEig m ε σ ≤ sapRekBlockMaxEig m ε σ := by
  rw [sapRekBlockMinEig_def, sapRekBlockMaxEig_def]
  linarith [show 0 ≤ 1 / ((m : ℝ) + 1 / ε) * Real.sqrt (sapRekBlockDisc m ε σ) by positivity]
private lemma wprime_sqrt_one_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
/-- At `σ = 0`, `sapRekBlockMinEig m ε 0 = 0`. -/
@[simp, grind =] theorem sapRekBlockMinEig_zero_sigma (m : ℕ) (ε : ℝ) :
    sapRekBlockMinEig m ε 0 = 0 := by
  rw [sapRekBlockMinEig_def, sapRekBlockDisc_zero_sigma, wprime_sqrt_one_quarter]
  simp only [div_eq_mul_inv, mul_inv]; ring
/-- At `σ = 0`, `sapRekBlockMaxEig m ε 0 = 1 / (m + 1 / ε)`. -/
@[simp, grind =] theorem sapRekBlockMaxEig_zero_sigma (m : ℕ) (ε : ℝ) :
    sapRekBlockMaxEig m ε 0 = 1 / ((m : ℝ) + 1 / ε) := by
  rw [sapRekBlockMaxEig_def, sapRekBlockDisc_zero_sigma, wprime_sqrt_one_quarter]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Exact real spectrum `{sapRekBlockMinEig m ε σ, sapRekBlockMaxEig m ε σ}` of
`sapRekBlockMatrix m ε σ` for `0 < ε`. -/
theorem spectrum_sapRekBlockMatrix (m : ℕ) {ε : ℝ} (hε : 0 < ε) (σ : ℝ) :
    spectrum ℝ (sapRekBlockMatrix m ε σ) =
      {sapRekBlockMinEig m ε σ, sapRekBlockMaxEig m ε σ} := by
  have hsq_sqrt := Real.sq_sqrt (sapRekBlockDisc_nonneg m hε.le σ)
  have hsq_eps := wprime_inv_sqrt_sq hε.le
  have hdisc_eq : sapRekBlockDisc m ε σ = (((m : ℝ) - 2 + 2 * ε⁻¹) * σ ^ 2 + 1) ^ 2 * 4⁻¹ -
      ε⁻¹ * σ ^ 4 * ((m : ℝ) + ε⁻¹ - σ ^ 2) := by
    rw [sapRekBlockDisc_def]; simp only [div_eq_mul_inv]
  ext μ; simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdet : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) μ - sapRekBlockMatrix m ε σ).det =
      (μ - sapRekBlockMinEig m ε σ) * (μ - sapRekBlockMaxEig m ε σ) := by
    rw [Matrix.det_fin_two]
    simp only [Algebra.algebraMap_eq_smul_one, sapRekBlockMatrix_def, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero, zero_ne_one,
      smul_eq_mul, mul_one, mul_zero, zero_sub, sapRekBlockMinEig_def, sapRekBlockMaxEig_def]
    simp only [div_eq_mul_inv, one_mul, mul_inv]
    linear_combination -((m : ℝ) + ε⁻¹)⁻¹ ^ 2 * (σ - σ ^ 3) ^ 2 * hsq_eps +
      ((m : ℝ) + ε⁻¹)⁻¹ ^ 2 * hsq_sqrt + ((m : ℝ) + ε⁻¹)⁻¹ ^ 2 * hdisc_eq
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]
/-- At `σ = 0` (`0 < ε`), `minPosEigenvalue (sapRekBlockMatrix m ε 0) = 1 / (m + 1 / ε)`. -/
theorem minPosEigenvalue_sapRekBlockMatrix_zero_sigma (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    minPosEigenvalue (sapRekBlockMatrix m ε 0) = 1 / ((m : ℝ) + 1 / ε) := by
  have hpos : 0 < 1 / ((m : ℝ) + 1 / ε) := by positivity
  have hset : {μ ∈ spectrum ℝ (sapRekBlockMatrix m ε 0) | 0 < μ} = {1 / ((m : ℝ) + 1 / ε)} := by
    ext μ; rw [spectrum_sapRekBlockMatrix m hε 0, sapRekBlockMinEig_zero_sigma,
      sapRekBlockMaxEig_zero_sigma]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hp⟩ ↦ h.resolve_left (by linarith), fun h ↦ ⟨Or.inr h, h ▸ hpos⟩⟩
  rw [minPosEigenvalue_def, hset, csInf_singleton]

/-- Strict positive definiteness of `sapRekBlockMatrix m ε σ` for `1 ≤ m`, `0 < ε`, and
`0 < σ ≤ 1`. -/
theorem posDef_sapRekBlockMatrix {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) : (sapRekBlockMatrix m ε σ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_sapRekBlockMatrix m ε σ)) fun u hu ↦ ?_
  rw [star_trivial, sapRekBlockMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_pos (by positivity) ?_
  let a : ℝ := ((m : ℝ) - 2 + ε⁻¹) * σ ^ 2 + 1
  let b : ℝ := (Real.sqrt ε)⁻¹ * (σ - σ ^ 3)
  let d : ℝ := ε⁻¹ * σ ^ 2
  change 0 < u ⬝ᵥ (Matrix.of ![![a, b], ![b, d]] *ᵥ u)
  rw [show u ⬝ᵥ (Matrix.of ![![a, b], ![b, d]] *ᵥ u) =
      a * (u 0) ^ 2 + 2 * b * (u 0) * (u 1) + d * (u 1) ^ 2 by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
  have hd : 0 < d := by dsimp [d]; positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  have hdet_pos : 0 < a * d - b ^ 2 := by
    rw [show a * d - b ^ 2 = ε⁻¹ * σ ^ 4 * ((m : ℝ) + ε⁻¹ - σ ^ 2) by
      dsimp [a, b, d]; linear_combination -(σ - σ ^ 3) ^ 2 * wprime_inv_sqrt_sq hε.le]
    have hsub : 0 < (m : ℝ) + ε⁻¹ - σ ^ 2 := by have := inv_pos.mpr hε; linarith
    positivity
  refine pos_of_mul_pos_right ?_ hd.le
  rw [show d * (a * (u 0) ^ 2 + 2 * b * (u 0) * (u 1) + d * (u 1) ^ 2) =
      (d * u 1 + b * u 0) ^ 2 + (a * d - b ^ 2) * (u 0) ^ 2 by ring]
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := fun hu1 ↦ hu (by ext i; fin_cases i <;> assumption)
    rw [hu0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]; exact sq_pos_of_ne_zero (mul_ne_zero hd.ne' hu1)
  · linarith [mul_pos hdet_pos (sq_pos_of_ne_zero hu0), sq_nonneg (d * u 1 + b * u 0)]

private lemma wprime_half_trace_pos {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) : 0 < (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) / 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  rw [show ((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1 =
      ((m : ℝ) - 1) * σ ^ 2 + (1 - σ ^ 2) + (2 / ε) * σ ^ 2 by ring]
  have := mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 1) (sq_nonneg σ)
  have : 0 < (2 / ε) * σ ^ 2 := by positivity
  linarith
/-- Strict positivity `0 < sapRekBlockMinEig m ε σ` for `1 ≤ m`, `0 < ε`, and `0 < σ ≤ 1`. -/
theorem sapRekBlockMinEig_pos {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) : 0 < sapRekBlockMinEig m ε σ := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  let H : ℝ := (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) / 2
  have hH_pos : 0 < H := wprime_half_trace_pos hm hε hσ0 hσ1
  have hdiff_pos : 0 < H ^ 2 - sapRekBlockDisc m ε σ := by
    rw [show H ^ 2 - sapRekBlockDisc m ε σ = ε⁻¹ * σ ^ 4 * ((m : ℝ) + ε⁻¹ - σ ^ 2) by
      dsimp [H]; rw [sapRekBlockDisc_def]; ring]
    have hsub : 0 < (m : ℝ) + ε⁻¹ - σ ^ 2 := by have := inv_pos.mpr hε; linarith
    positivity
  have hsqrt_lt : Real.sqrt (sapRekBlockDisc m ε σ) < H := by
    rw [← Real.sqrt_sq hH_pos.le]
    exact Real.sqrt_lt_sqrt (sapRekBlockDisc_nonneg m hε.le σ) (by linarith)
  rw [show sapRekBlockMinEig m ε σ =
      (H - Real.sqrt (sapRekBlockDisc m ε σ)) / ((m : ℝ) + 1 / ε) by
    dsimp [H]; rw [sapRekBlockMinEig_def]; simp only [div_eq_mul_inv, mul_inv]; ring]
  exact div_pos (by linarith) (by positivity)
/-- Nonnegativity `0 ≤ sapRekBlockMinEig m ε σ` for `1 ≤ m`, `0 < ε`, and `0 ≤ σ ≤ 1`. -/
theorem sapRekBlockMinEig_nonneg {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) : 0 ≤ sapRekBlockMinEig m ε σ := by
  rcases eq_or_lt_of_le hσ0 with rfl | hpos
  · simp
  · exact (sapRekBlockMinEig_pos hm hε hpos hσ1).le
/-- Exact `minPosEigenvalue` of `sapRekBlockMatrix m ε σ` for `1 ≤ m`, `0 < ε`, and `0 < σ ≤ 1`. -/
theorem minPosEigenvalue_sapRekBlockMatrix {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    minPosEigenvalue (sapRekBlockMatrix m ε σ) = sapRekBlockMinEig m ε σ := by
  have hleast : IsLeast {μ ∈ spectrum ℝ (sapRekBlockMatrix m ε σ) | 0 < μ}
      (sapRekBlockMinEig m ε σ) := by
    rw [spectrum_sapRekBlockMatrix m hε σ]
    refine ⟨⟨Or.inl rfl, sapRekBlockMinEig_pos hm hε hσ0 hσ1⟩, ?_⟩
    rintro μ ⟨rfl | rfl, _⟩
    · exact le_rfl
    · exact sapRekBlockMinEig_le_sapRekBlockMaxEig m hε.le σ
  rw [minPosEigenvalue_def, hleast.csInf_eq]

private def wprime_quadT (m : ℕ) (c s : ℝ) : ℝ := ((m : ℝ) - 2 + 2 * c) * s + 1
private def wprime_quadD (m : ℕ) (c s : ℝ) : ℝ := c * s ^ 2 * ((m : ℝ) + c - s)
private def wprime_quadDelta (m : ℕ) (c s : ℝ) : ℝ :=
  (wprime_quadT m c s) ^ 2 / 4 - wprime_quadD m c s
private def wprime_quadRoot (m : ℕ) (c s : ℝ) : ℝ :=
  wprime_quadT m c s / 2 - Real.sqrt (wprime_quadDelta m c s)
private def wprime_quadPoly (m : ℕ) (c s x : ℝ) : ℝ :=
  x ^ 2 - wprime_quadT m c s * x + wprime_quadD m c s
private lemma wprime_quadDelta_nonneg (m : ℕ) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    0 ≤ wprime_quadDelta m c s := by
  rw [show wprime_quadDelta m c s = ((((m : ℝ) - 2) * s + 1) / 2) ^ 2 + c * s * (1 - s) ^ 2 by
    dsimp [wprime_quadDelta, wprime_quadT, wprime_quadD]; ring]; positivity
private lemma wprime_quadPoly_eq_sq_sub_delta (m : ℕ) (c s x : ℝ) :
    wprime_quadPoly m c s x = (wprime_quadT m c s / 2 - x) ^ 2 - wprime_quadDelta m c s := by
  dsimp [wprime_quadPoly, wprime_quadDelta]; ring
private lemma wprime_le_quadRoot_of_poly_nonneg (m : ℕ) {c s x : ℝ}
    (hx_half : x ≤ wprime_quadT m c s / 2) (hx_poly : 0 ≤ wprime_quadPoly m c s x) :
    x ≤ wprime_quadRoot m c s := by
  rw [wprime_quadPoly_eq_sq_sub_delta] at hx_poly
  have hsqrt := (Real.sqrt_le_sqrt (by linarith : wprime_quadDelta m c s ≤
    (wprime_quadT m c s / 2 - x) ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
  dsimp [wprime_quadRoot]; linarith
private lemma wprime_quadPoly_quadRoot (m : ℕ) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    wprime_quadPoly m c s (wprime_quadRoot m c s) = 0 := by
  rw [wprime_quadPoly_eq_sq_sub_delta,
    show wprime_quadT m c s / 2 - wprime_quadRoot m c s = Real.sqrt (wprime_quadDelta m c s) by
      dsimp [wprime_quadRoot]; ring,
    Real.sq_sqrt (wprime_quadDelta_nonneg m hc hs), sub_self]
private lemma wprime_quadRoot_le_mul (m : ℕ) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    wprime_quadRoot m c s ≤ c * s := by
  have hle0 : wprime_quadPoly m c s (c * s) ≤ 0 := by
    rw [show wprime_quadPoly m c s (c * s) = -c * s * (1 - s) ^ 2 by
      dsimp [wprime_quadPoly, wprime_quadT, wprime_quadD]; ring]
    linarith [show 0 ≤ c * s * (1 - s) ^ 2 by positivity]
  rw [wprime_quadPoly_eq_sq_sub_delta] at hle0
  have hsqrt : wprime_quadT m c s / 2 - c * s ≤ Real.sqrt (wprime_quadDelta m c s) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
  dsimp [wprime_quadRoot]; linarith
private lemma wprime_mul_le_half_quadT {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : c * s ≤ wprime_quadT m c s / 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hdiff : wprime_quadT m c s / 2 - c * s = (((m : ℝ) - 1) * s + (1 - s)) / 2 := by
    dsimp [wprime_quadT]; ring
  linarith [mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 1) hs0]
private lemma wprime_mul_sq_le_quadRoot {m : ℕ} (hm : 1 ≤ m) {c s : ℝ} (hc : 0 ≤ c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : c * s ^ 2 ≤ wprime_quadRoot m c s := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hs_sq_le : s ^ 2 ≤ s := by nlinarith
  refine wprime_le_quadRoot_of_poly_nonneg m
    ((mul_le_mul_of_nonneg_left hs_sq_le hc).trans (wprime_mul_le_half_quadT hm c hs0 hs1)) ?_
  rw [show wprime_quadPoly m c s (c * s ^ 2) =
      c * s ^ 2 * (c * (1 - s) ^ 2 + ((m : ℝ) - 1) * (1 - s)) by
    dsimp [wprime_quadPoly, wprime_quadT, wprime_quadD]; ring]
  have : 0 ≤ 1 - s := by linarith
  have : 0 ≤ (m : ℝ) - 1 := by linarith
  positivity
private lemma wprime_quadRoot_monotone {m : ℕ} (hm : 1 ≤ m) {c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    wprime_quadRoot m c s₁ ≤ wprime_quadRoot m c s₂ := by
  let μ : ℝ := wprime_quadRoot m c s₁
  have hs₂0 : 0 ≤ s₂ := hs₁.trans hs₁₂
  have hμ_le : μ ≤ c * s₁ := wprime_quadRoot_le_mul m hc.le hs₁
  have hμ_ge : c * s₁ ^ 2 ≤ μ := wprime_mul_sq_le_quadRoot hm hc.le hs₁ (hs₁₂.trans hs₂)
  refine wprime_le_quadRoot_of_poly_nonneg m (hμ_le.trans
    ((mul_le_mul_of_nonneg_left hs₁₂ hc.le).trans (wprime_mul_le_half_quadT hm c hs₂0 hs₂))) ?_
  have h0 : wprime_quadPoly m c s₁ μ = 0 := wprime_quadPoly_quadRoot m hc.le hs₁
  have hdiff : wprime_quadPoly m c s₂ μ - wprime_quadPoly m c s₁ μ =
      (s₂ - s₁) * (-((m : ℝ) - 2 + 2 * c) * μ +
        c * (((m : ℝ) + c) * (s₁ + s₂) - (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2))) := by
    dsimp [wprime_quadPoly, wprime_quadT, wprime_quadD]; ring
  suffices hlin : 0 ≤ -((m : ℝ) - 2 + 2 * c) * μ +
      c * (((m : ℝ) + c) * (s₁ + s₂) - (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) by
    linarith [show 0 ≤ wprime_quadPoly m c s₂ μ - wprime_quadPoly m c s₁ μ by
      rw [hdiff]; exact mul_nonneg (by linarith) hlin]
  by_cases hcoef : 0 ≤ (m : ℝ) - 2 + 2 * c
  · have hsub_le : -((m : ℝ) - 2 + 2 * c) * (c * s₁) ≤ -((m : ℝ) - 2 + 2 * c) * μ := by nlinarith
    have hval : -((m : ℝ) - 2 + 2 * c) * (c * s₁) +
          c * (((m : ℝ) + c) * (s₁ + s₂) - (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) =
        c * (c * (s₂ - s₁) + ((m : ℝ) - 1) * s₂ +
          s₁ * (1 - s₁) + s₁ * (1 - s₂) + s₂ * (1 - s₂)) := by ring
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have : 0 ≤ s₂ - s₁ := by linarith
    have : 0 ≤ (m : ℝ) - 1 := by linarith
    have : 0 ≤ 1 - s₁ := by linarith
    have : 0 ≤ 1 - s₂ := by linarith
    linarith [show 0 ≤ c * (c * (s₂ - s₁) + ((m : ℝ) - 1) * s₂ +
      s₁ * (1 - s₁) + s₁ * (1 - s₂) + s₂ * (1 - s₂)) by positivity]
  · push Not at hcoef
    have hm_lt_two : m < 2 := by
      by_contra hge2; push Not at hge2; linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hge2]
    have hm_eq : m = 1 := by omega
    subst hm_eq
    have hsub_ge : -(((1 : ℕ) : ℝ) - 2 + 2 * c) * (c * s₁ ^ 2) ≤
        -(((1 : ℕ) : ℝ) - 2 + 2 * c) * μ := by nlinarith
    have hval : -(((1 : ℕ) : ℝ) - 2 + 2 * c) * (c * s₁ ^ 2) +
          c * ((((1 : ℕ) : ℝ) + c) * (s₁ + s₂) - (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) =
        c * (c * (s₁ * (1 - s₁) + (s₂ - s₁ ^ 2)) + s₁ * (1 - s₂) + s₂ * (1 - s₂)) := by
      norm_num; ring
    have : 0 ≤ 1 - s₁ := by linarith
    have : 0 ≤ s₂ - s₁ ^ 2 := by nlinarith
    have : 0 ≤ 1 - s₂ := by linarith
    linarith [show 0 ≤ c * (c * (s₁ * (1 - s₁) + (s₂ - s₁ ^ 2)) +
      s₁ * (1 - s₂) + s₂ * (1 - s₂)) by positivity]
private lemma wprime_sapRekBlockMinEig_eq_quadRoot (m : ℕ) (ε σ : ℝ) :
    sapRekBlockMinEig m ε σ = wprime_quadRoot m ε⁻¹ (σ ^ 2) / ((m : ℝ) + ε⁻¹) := by
  rw [sapRekBlockMinEig_def, show sapRekBlockDisc m ε σ = wprime_quadDelta m ε⁻¹ (σ ^ 2) by
    rw [sapRekBlockDisc_def]; dsimp [wprime_quadDelta, wprime_quadT, wprime_quadD]; ring]
  dsimp [wprime_quadRoot, wprime_quadT]; simp only [div_eq_mul_inv, one_mul, mul_inv]; ring
/-- **Monotonicity of `sapRekBlockMinEig m ε σ` in `σ ∈ [0, 1]`**: for `1 ≤ m` and `0 < ε`,
`0 ≤ σ₁ ≤ σ₂ ≤ 1` implies `sapRekBlockMinEig m ε σ₁ ≤ sapRekBlockMinEig m ε σ₂`. -/
theorem sapRekBlockMinEig_monotone {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ ≤ 1) :
    sapRekBlockMinEig m ε σ₁ ≤ sapRekBlockMinEig m ε σ₂ := by
  rw [wprime_sapRekBlockMinEig_eq_quadRoot, wprime_sapRekBlockMinEig_eq_quadRoot]
  exact div_le_div_of_nonneg_right (wprime_quadRoot_monotone hm (inv_pos.mpr hε) (sq_nonneg σ₁)
    (pow_le_pow_left₀ hσ₁ hσ₁₂ 2) (by nlinarith)) (by positivity)

end SingularValueBlocks

/-! ### 3. Full-SVD Factorization, Exact `minPosEigenvalue`, and Full-Row-Rank Counterexample -/

section SVDFactorizationAndSpectrum
variable {m n : ℕ}

/-- Middle block matrix of $\mathbf{W}'_\epsilon$ in the full singular value coordinate system of
`D : Matrix.FullSVD m n`. -/
def sapRekSVDMiddle (D : Matrix.FullSVD m n) (ε : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  let Smat := D.sigmaMatrix
  ((m : ℝ) + ε⁻¹)⁻¹ • Matrix.fromBlocks (((m : ℝ) - 2 + ε⁻¹) • (Smat * Smatᵀ) + 1)
    ((Real.sqrt ε)⁻¹ • (Smat - Smat * Smatᵀ * Smat))
    ((Real.sqrt ε)⁻¹ • (Smatᵀ - Smatᵀ * Smat * Smatᵀ)) (ε⁻¹ • (Smatᵀ * Smat))
/-- Definitional formula for `sapRekSVDMiddle`. -/
theorem sapRekSVDMiddle_def (D : Matrix.FullSVD m n) (ε : ℝ) :
    sapRekSVDMiddle D ε = let Smat := D.sigmaMatrix
      ((m : ℝ) + ε⁻¹)⁻¹ • Matrix.fromBlocks (((m : ℝ) - 2 + ε⁻¹) • (Smat * Smatᵀ) + 1)
        ((Real.sqrt ε)⁻¹ • (Smat - Smat * Smatᵀ * Smat))
        ((Real.sqrt ε)⁻¹ • (Smatᵀ - Smatᵀ * Smat * Smatᵀ)) (ε⁻¹ • (Smatᵀ * Smat)) := rfl
/-- Right orthogonality of `Matrix.fromBlocks D.U 0 0 D.V` for any full SVD `D.IsFullSVD A`. -/
theorem fromBlocks_fullSVD_mul_transpose {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD A) :
    Matrix.fromBlocks D.U (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) D.V *
        (Matrix.fromBlocks D.U (0 : Matrix (Fin m) (Fin n) ℝ)
          (0 : Matrix (Fin n) (Fin m) ℝ) D.V)ᵀ = 1 := by
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply]
  simp [(Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hD.1,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.2.1, Matrix.fromBlocks_one]
/-- Left orthogonality of `Matrix.fromBlocks D.U 0 0 D.V` for any full SVD `D.IsFullSVD A`. -/
theorem transpose_mul_fromBlocks_fullSVD {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD A) :
    (Matrix.fromBlocks D.U (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) D.V)ᵀ *
        Matrix.fromBlocks D.U (0 : Matrix (Fin m) (Fin n) ℝ)
          (0 : Matrix (Fin n) (Fin m) ℝ) D.V = 1 := by
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply]
  simp [(Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1, Matrix.fromBlocks_one]

/-- **Orthogonal block-SVD factorization of $\mathbf{W}'_\epsilon$** for any full SVD
`D.IsFullSVD A` when `frobNormSq A = 1` and `0 < ε`. -/
theorem sapRekWPrime_eq_isFullSVD_conj {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD A) (hfrob : frobNormSq A = 1) {ε : ℝ} (hε : 0 < ε) :
    sapRekWPrime A ε =
      Matrix.fromBlocks D.U 0 0 D.V * sapRekSVDMiddle D ε *
        (Matrix.fromBlocks D.U 0 0 D.V)ᵀ := by
  have hUU' : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hD.1
  have hU'U : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hV'V : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  let Smat := D.sigmaMatrix
  have hAeq : A = D.U * Smat * D.Vᵀ := hD.2.2.2.2.trans D.eval_def
  have hAAT : A * Aᵀ = D.U * (Smat * Smatᵀ) * D.Uᵀ := by
    rw [hAeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc D.U * Smat * D.Vᵀ * (D.V * (Smatᵀ * D.Uᵀ))
        = D.U * Smat * (D.Vᵀ * D.V) * Smatᵀ * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (Smat * Smatᵀ) * D.Uᵀ := by rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hATA : Aᵀ * A = D.V * (Smatᵀ * Smat) * D.Vᵀ := by
    rw [hAeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc D.V * (Smatᵀ * D.Uᵀ) * (D.U * Smat * D.Vᵀ)
        = D.V * Smatᵀ * (D.Uᵀ * D.U) * Smat * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * (Smatᵀ * Smat) * D.Vᵀ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hA12 : A * (1 - Aᵀ * A) = D.U * (Smat - Smat * Smatᵀ * Smat) * D.Vᵀ := by
    calc A * (1 - Aᵀ * A)
        = D.U * Smat * D.Vᵀ - (D.U * Smat * D.Vᵀ) * (D.V * (Smatᵀ * Smat) * D.Vᵀ) := by
            rw [Matrix.mul_sub, Matrix.mul_one, hATA, ← hAeq]
      _ = D.U * Smat * D.Vᵀ - D.U * (Smat * Smatᵀ * Smat) * D.Vᵀ := by
            congr 1
            calc D.U * Smat * D.Vᵀ * (D.V * (Smatᵀ * Smat) * D.Vᵀ)
                = D.U * Smat * (D.Vᵀ * D.V) * Smatᵀ * Smat * D.Vᵀ := by simp only [Matrix.mul_assoc]
              _ = D.U * (Smat * Smatᵀ * Smat) * D.Vᵀ := by
                    rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * (Smat - Smat * Smatᵀ * Smat) * D.Vᵀ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hA21 : (1 - Aᵀ * A) * Aᵀ = D.V * (Smatᵀ - Smatᵀ * Smat * Smatᵀ) * D.Uᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.mul_assoc] using congrArg Matrix.transpose hA12
  rw [sapRekWPrime_eq_block_of_frobNormSq_one hfrob hε, sapRekSVDMiddle_def,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1; simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]; congr 1
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU', Matrix.mul_smul, Matrix.smul_mul,
      hAAT]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hA12]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hA21]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hATA]
/-- **Orthogonal block-SVD factorization of $\mathbf{W}'_\epsilon$** via
`Matrix.canonicalFullSVD A`. -/
theorem sapRekWPrime_eq_fullSVD_conj {A : Matrix (Fin m) (Fin n) ℝ} (hfrob : frobNormSq A = 1)
    {ε : ℝ} (hε : 0 < ε) : let D := Matrix.canonicalFullSVD A
    sapRekWPrime A ε =
      Matrix.fromBlocks D.U 0 0 D.V * sapRekSVDMiddle D ε *
        (Matrix.fromBlocks D.U 0 0 D.V)ᵀ :=
  sapRekWPrime_eq_isFullSVD_conj (Matrix.isFullSVD_canonicalFullSVD A) hfrob hε

private def wprime_finTwoProdEquiv (p : ℕ) : Fin 2 × Fin p ≃ Fin p ⊕ Fin p where
  toFun rk := if rk.1 = 0 then Sum.inl rk.2 else Sum.inr rk.2
  invFun := Sum.elim (fun k ↦ (0, k)) (fun k ↦ (1, k))
  left_inv := by rintro ⟨r, k⟩; fin_cases r <;> rfl
  right_inv := by rintro (k | k) <;> rfl
private def wprime_svdBlockEquiv (m n : ℕ) :
    (Fin 2 × Fin (min m n)) ⊕ (Fin (m - min m n) ⊕ Fin (n - min m n)) ≃ Fin m ⊕ Fin n :=
  let p := min m n
  let em := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (min_le_left m n)))
  let en := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (min_le_right m n)))
  (Equiv.sumCongr (wprime_finTwoProdEquiv p) (Equiv.refl _)).trans
    ((Equiv.sumSumSumComm (Fin p) (Fin (m - p)) (Fin p) (Fin (n - p))).symm.trans
      (Equiv.sumCongr em en))
private lemma wprime_svdBlockEquiv_inl_zero (k : Fin (min m n)) :
    wprime_svdBlockEquiv m n (Sum.inl (0, k)) =
      Sum.inl ⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ := rfl
private lemma wprime_svdBlockEquiv_inl_one (k : Fin (min m n)) :
    wprime_svdBlockEquiv m n (Sum.inl (1, k)) =
      Sum.inr ⟨k.1, lt_of_lt_of_le k.2 (min_le_right m n)⟩ := rfl
private lemma wprime_svdBlockEquiv_inr_inl (a : Fin (m - min m n)) :
    wprime_svdBlockEquiv m n (Sum.inr (Sum.inl a)) =
      Sum.inl ⟨min m n + a.1,
        (Nat.add_lt_add_left a.2 (min m n)).trans_eq (Nat.add_sub_of_le (min_le_left m n))⟩ := rfl
private lemma wprime_svdBlockEquiv_inr_inr (b : Fin (n - min m n)) :
    wprime_svdBlockEquiv m n (Sum.inr (Sum.inr b)) =
      Sum.inr ⟨min m n + b.1,
        (Nat.add_lt_add_left b.2 (min m n)).trans_eq (Nat.add_sub_of_le (min_le_right m n))⟩ := rfl
private lemma wprime_sigmaMatrix_mul_transpose_apply (D : Matrix.FullSVD m n) (i₁ i₂ : Fin m) :
    (D.sigmaMatrix * D.sigmaMatrixᵀ) i₁ i₂ =
      if i₁ = i₂ then if h : i₁.1 < min m n then (D.s ⟨i₁.1, h⟩) ^ 2 else 0 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hlt : i₁.1 < min m n
    · rw [dite_eq_left hlt, Finset.sum_eq_single ⟨i₁.1, lt_of_lt_of_le hlt (min_le_right m n)⟩]
      · simp [sq]
      · intro j _ hj; simp [show i₁.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hlt]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show i₁.1 ≠ j.1 from fun h ↦ hlt (Nat.lt_min.mpr ⟨i₁.2, h ▸ j.2⟩)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
    by_cases h1 : i₁.1 = j.1
    · simp [h1, show i₂.1 ≠ j.1 from fun h ↦ hi (Fin.ext (h1.trans h.symm))]
    · simp [h1]
private lemma wprime_transpose_mul_sigmaMatrix_apply (D : Matrix.FullSVD m n) (j₁ j₂ : Fin n) :
    (D.sigmaMatrixᵀ * D.sigmaMatrix) j₁ j₂ =
      if j₁ = j₂ then if h : j₁.1 < min m n then (D.s ⟨j₁.1, h⟩) ^ 2 else 0 else 0 := by
  have hT := wprime_sigmaMatrix_mul_transpose_apply D.transpose j₁ j₂
  rw [Matrix.FullSVD.transpose_sigmaMatrix, Matrix.transpose_transpose] at hT; rw [hT]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte, Matrix.FullSVD.transpose_s, Function.comp_apply]
    by_cases hlt : j₁.1 < min m n
    · rw [dite_eq_left hlt, dite_eq_left (by rwa [min_comm] : j₁.1 < min n m)]; rfl
    · rw [dite_eq_right hlt, dite_eq_right (by rwa [min_comm] : ¬ j₁.1 < min n m)]
  · simp [hj]
private lemma wprime_sigmaMatrix_prod_apply (D : Matrix.FullSVD m n) (i : Fin m) (j : Fin n) :
    (D.sigmaMatrix * D.sigmaMatrixᵀ * D.sigmaMatrix) i j =
      if h : i.1 = j.1 then (D.s ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩) ^ 3 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hij : i.1 = j.1
    · have hlt : i.1 < min m n := Nat.lt_min.mpr ⟨i.2, hij ▸ j.2⟩
      rw [wprime_sigmaMatrix_mul_transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
      simp only [↓reduceIte]; rw [dite_eq_left hlt, dite_eq_left hij, dite_eq_left hij]; ring
    · rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_right hij, dite_eq_right hij, mul_zero]
  · intro i' _ hi'; simp [wprime_sigmaMatrix_mul_transpose_apply, hi'.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma wprime_submatrix_sapRekSVDMiddle (D : Matrix.FullSVD m n) (ε : ℝ) :
    (sapRekSVDMiddle D ε).submatrix (wprime_svdBlockEquiv m n) (wprime_svdBlockEquiv m n) =
      Matrix.fromBlocks
        (Matrix.blockDiagonal fun k : Fin (min m n) ↦ sapRekBlockMatrix m ε (D.s k)) 0 0
        (Matrix.fromBlocks
          (((m : ℝ) + ε⁻¹)⁻¹ • (1 : Matrix (Fin (m - min m n)) (Fin (m - min m n)) ℝ)) 0 0
          (0 : Matrix (Fin (n - min m n)) (Fin (n - min m n)) ℝ)) := by
  have h21_eq : ∀ (j : Fin n) (i : Fin m),
      (D.sigmaMatrixᵀ - D.sigmaMatrixᵀ * D.sigmaMatrix * D.sigmaMatrixᵀ) j i =
        (D.sigmaMatrix - D.sigmaMatrix * D.sigmaMatrixᵀ * D.sigmaMatrix) i j := fun j i ↦ by
    rw [← show (D.sigmaMatrix - D.sigmaMatrix * D.sigmaMatrixᵀ * D.sigmaMatrix)ᵀ =
        D.sigmaMatrixᵀ - D.sigmaMatrixᵀ * D.sigmaMatrix * D.sigmaMatrixᵀ by
      simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc], Matrix.transpose_apply]
  ext (⟨r₁, k₁⟩ | (a₁ | b₁)) (⟨r₂, k₂⟩ | (a₂ | b₂))
  · fin_cases r₁ <;> fin_cases r₂
    · simp only [Matrix.submatrix_apply, Fin.zero_eta, wprime_svdBlockEquiv_inl_zero,
        sapRekSVDMiddle_def, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
        wprime_sigmaMatrix_mul_transpose_apply, Matrix.one_apply, Fin.mk.injEq, k₁.2, ↓reduceDIte,
        smul_eq_mul, Matrix.blockDiagonal_apply, sapRekBlockMatrix_def, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero]
      by_cases hk : k₁ = k₂
      · subst hk; simp
      · simp [hk, show k₁.1 ≠ k₂.1 from fun h ↦ hk (Fin.ext h)]
    · simp only [Matrix.submatrix_apply, Fin.zero_eta, Fin.mk_one, wprime_svdBlockEquiv_inl_zero,
        wprime_svdBlockEquiv_inl_one, sapRekSVDMiddle_def, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.FullSVD.sigmaMatrix_apply,
        wprime_sigmaMatrix_prod_apply, smul_eq_mul]
      by_cases hk : k₁ = k₂
      · subst hk; simp [Matrix.blockDiagonal_apply, sapRekBlockMatrix_def]
      · simp [Matrix.blockDiagonal_apply, hk, show k₁.1 ≠ k₂.1 from fun h ↦ hk (Fin.ext h)]
    · simp only [Matrix.submatrix_apply, Fin.zero_eta, Fin.mk_one, wprime_svdBlockEquiv_inl_one,
        wprime_svdBlockEquiv_inl_zero, sapRekSVDMiddle_def, Matrix.smul_apply,
        Matrix.fromBlocks_apply₂₁, h21_eq, Matrix.sub_apply, Matrix.FullSVD.sigmaMatrix_apply,
        wprime_sigmaMatrix_prod_apply, smul_eq_mul]
      by_cases hk : k₁ = k₂
      · subst hk; simp [Matrix.blockDiagonal_apply, sapRekBlockMatrix_def]
      · simp [Matrix.blockDiagonal_apply, hk, show k₂.1 ≠ k₁.1 from fun h ↦ hk (Fin.ext h.symm)]
    · simp only [Matrix.submatrix_apply, Fin.mk_one, wprime_svdBlockEquiv_inl_one,
        sapRekSVDMiddle_def, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
        wprime_transpose_mul_sigmaMatrix_apply, Fin.mk.injEq, k₁.2, ↓reduceDIte, smul_eq_mul]
      by_cases hk : k₁ = k₂
      · subst hk; simp [Matrix.blockDiagonal_apply, sapRekBlockMatrix_def]
      · simp [Matrix.blockDiagonal_apply, hk, show k₁.1 ≠ k₂.1 from fun h ↦ hk (Fin.ext h)]
  · fin_cases r₁
    · simp [Matrix.submatrix_apply, wprime_svdBlockEquiv_inl_zero, wprime_svdBlockEquiv_inr_inl,
        sapRekSVDMiddle_def, wprime_sigmaMatrix_mul_transpose_apply, Fin.ext_iff,
        show k₁.1 ≠ min m n + a₂.1 by have := k₁.2; omega]
    · simp [Matrix.submatrix_apply, wprime_svdBlockEquiv_inl_one, wprime_svdBlockEquiv_inr_inl,
        sapRekSVDMiddle_def, h21_eq, Matrix.FullSVD.sigmaMatrix_apply,
        wprime_sigmaMatrix_prod_apply, show min m n + a₂.1 ≠ k₁.1 by have := k₁.2; omega]
  · fin_cases r₁
    · simp [Matrix.submatrix_apply, wprime_svdBlockEquiv_inl_zero, wprime_svdBlockEquiv_inr_inr,
        sapRekSVDMiddle_def, Matrix.FullSVD.sigmaMatrix_apply, wprime_sigmaMatrix_prod_apply,
        show k₁.1 ≠ min m n + b₂.1 by have := k₁.2; omega]
    · simp [Matrix.submatrix_apply, wprime_svdBlockEquiv_inl_one, wprime_svdBlockEquiv_inr_inr,
        sapRekSVDMiddle_def, wprime_transpose_mul_sigmaMatrix_apply, Fin.ext_iff,
        show k₁.1 ≠ min m n + b₂.1 by have := k₁.2; omega]
  · fin_cases r₂
    · simp [Matrix.submatrix_apply, wprime_svdBlockEquiv_inr_inl, wprime_svdBlockEquiv_inl_zero,
        sapRekSVDMiddle_def, wprime_sigmaMatrix_mul_transpose_apply, Fin.ext_iff,
        show min m n + a₁.1 ≠ k₂.1 by have := k₂.2; omega]
    · simp [Matrix.submatrix_apply, wprime_svdBlockEquiv_inr_inl, wprime_svdBlockEquiv_inl_one,
        sapRekSVDMiddle_def, Matrix.FullSVD.sigmaMatrix_apply, wprime_sigmaMatrix_prod_apply,
        show min m n + a₁.1 ≠ k₂.1 by have := k₂.2; omega]
  · have hge : ¬ min m n + a₁.1 < min m n := by omega
    simp only [Matrix.submatrix_apply, wprime_svdBlockEquiv_inr_inl, sapRekSVDMiddle_def,
      Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      wprime_sigmaMatrix_mul_transpose_apply, add_right_inj, hge, ↓reduceDIte, Matrix.one_apply,
      Fin.ext_iff, smul_eq_mul]
    by_cases ha : a₁.1 = a₂.1 <;> simp [ha]
  · exfalso; have := a₁.2; have := b₂.2; omega
  · fin_cases r₂
    · simp [Matrix.submatrix_apply, wprime_svdBlockEquiv_inr_inr, wprime_svdBlockEquiv_inl_zero,
        sapRekSVDMiddle_def, h21_eq, Matrix.FullSVD.sigmaMatrix_apply,
        wprime_sigmaMatrix_prod_apply, show k₂.1 ≠ min m n + b₁.1 by have := k₂.2; omega]
    · simp [Matrix.submatrix_apply, wprime_svdBlockEquiv_inr_inr, wprime_svdBlockEquiv_inl_one,
        sapRekSVDMiddle_def, wprime_transpose_mul_sigmaMatrix_apply, Fin.ext_iff,
        show min m n + b₁.1 ≠ k₂.1 by have := k₂.2; omega]
  · exfalso; have := b₁.2; have := a₂.2; omega
  · have hge : ¬ min m n + b₁.1 < min m n := by omega
    simp only [Matrix.submatrix_apply, wprime_svdBlockEquiv_inr_inr, sapRekSVDMiddle_def,
      Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, wprime_transpose_mul_sigmaMatrix_apply,
      Fin.mk.injEq, add_right_inj, hge, ↓reduceDIte, smul_eq_mul, Matrix.zero_apply]
    by_cases hb : b₁.1 = b₂.1 <;> simp [hb]

private lemma wprime_spectrum_blockDiagonal {o d : Type*} [Fintype o] [DecidableEq o]
    [Fintype d] [DecidableEq d] (M : o → Matrix d d ℝ) :
    spectrum ℝ (Matrix.blockDiagonal M) = ⋃ k : o, spectrum ℝ (M k) := by
  ext μ; simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Set.mem_iUnion]
  have hshift : algebraMap ℝ (Matrix (d × o) (d × o) ℝ) μ - Matrix.blockDiagonal M =
      Matrix.blockDiagonal fun k ↦ algebraMap ℝ (Matrix d d ℝ) μ - M k := by
    ext ⟨r₁, k₁⟩ ⟨r₂, k₂⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, Matrix.blockDiagonal_apply, smul_eq_mul]
    by_cases hk : k₁ = k₂
    · subst hk; by_cases hr : r₁ = r₂ <;> simp [hr]
    · simp [hk]
  rw [hshift, Matrix.det_blockDiagonal, Finset.prod_eq_zero_iff]; simp
private lemma wprime_spectrum_smul_one (d : ℕ) (c : ℝ) :
    spectrum ℝ (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = ⋃ _ : Fin d, {c} := by
  ext μ; simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Set.mem_iUnion, Set.mem_singleton_iff]
  have hshift : algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) μ - c • 1 =
      Matrix.diagonal fun _ : Fin d ↦ μ - c := by
    ext i j; simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> ring
  rw [hshift, Matrix.det_diagonal, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]

/-- Exact real spectrum decomposition of `sapRekSVDMiddle D ε` into its `min m n` $2 \times 2$
singular-value blocks, `m - min m n` copies of `1 / (m + 1 / ε)`, and `n - min m n` zeros. -/
theorem spectrum_sapRekSVDMiddle (D : Matrix.FullSVD m n) {ε : ℝ} (hε : 0 < ε) :
    spectrum ℝ (sapRekSVDMiddle D ε) =
      (⋃ k : Fin (min m n), {sapRekBlockMinEig m ε (D.s k), sapRekBlockMaxEig m ε (D.s k)}) ∪
      ((⋃ _ : Fin (m - min m n), {1 / ((m : ℝ) + 1 / ε)}) ∪
        (⋃ _ : Fin (n - min m n), {(0 : ℝ)})) := by
  rw [← spectrum_reindex (wprime_svdBlockEquiv m n).symm (sapRekSVDMiddle D ε)]
  change spectrum ℝ ((sapRekSVDMiddle D ε).submatrix
      (wprime_svdBlockEquiv m n) (wprime_svdBlockEquiv m n)) = _
  rw [wprime_submatrix_sapRekSVDMiddle, spectrum_fromBlocks_zero, spectrum_fromBlocks_zero,
    wprime_spectrum_blockDiagonal, wprime_spectrum_smul_one,
    show ((m : ℝ) + ε⁻¹)⁻¹ = 1 / ((m : ℝ) + 1 / ε) by rw [one_div, one_div],
    show (0 : Matrix (Fin (n - min m n)) (Fin (n - min m n)) ℝ) =
      (0 : ℝ) • (1 : Matrix (Fin (n - min m n)) (Fin (n - min m n)) ℝ) by simp,
    wprime_spectrum_smul_one]
  congr 1; exact Set.iUnion_congr fun k ↦ spectrum_sapRekBlockMatrix m hε (D.s k)
/-- Exact real spectrum of `sapRekWPrime A ε` when `frobNormSq A = 1` and `0 < ε`. -/
theorem spectrum_sapRekWPrime {A : Matrix (Fin m) (Fin n) ℝ} (hfrob : frobNormSq A = 1)
    {ε : ℝ} (hε : 0 < ε) : let D := Matrix.canonicalFullSVD A
    spectrum ℝ (sapRekWPrime A ε) =
      (⋃ k : Fin (min m n), {sapRekBlockMinEig m ε (D.s k), sapRekBlockMaxEig m ε (D.s k)}) ∪
      ((⋃ _ : Fin (m - min m n), {1 / ((m : ℝ) + 1 / ε)}) ∪
        (⋃ _ : Fin (n - min m n), {(0 : ℝ)})) := by
  let D := Matrix.canonicalFullSVD A; have hD := Matrix.isFullSVD_canonicalFullSVD A
  change spectrum ℝ (sapRekWPrime A ε) = _
  rw [sapRekWPrime_eq_isFullSVD_conj hD hfrob hε,
    spectrum_conj_of_orthogonal (fromBlocks_fullSVD_mul_transpose hD)
      (transpose_mul_fromBlocks_fullSVD hD), spectrum_sapRekSVDMiddle D hε]

private lemma wprime_basic_of_frobNormSq_one {A : Matrix (Fin m) (Fin n) ℝ}
    (hfrob : frobNormSq A = 1) :
    A ≠ 0 ∧ 1 ≤ m ∧ 1 ≤ n ∧ 0 < A.rank ∧ A.rank ≤ min m n ∧
      0 < A.minPosSingularValue ∧ A.minPosSingularValue ≤ 1 := by
  have hA : A ≠ 0 := fun h0 ↦ by rw [h0, frobNormSq_zero] at hfrob; norm_num at hfrob
  have hm : 1 ≤ m := by
    by_contra hm0; have hm0' : m = 0 := by omega
    subst hm0'; simp [frobNormSq_def] at hfrob
  have hn : 1 ≤ n := by
    by_contra hn0; have hn0' : n = 0 := by omega
    subst hn0'; simp [frobNormSq_def] at hfrob
  have hpos_sv : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hrank_pos : 0 < A.rank := by
    have h := hpos_sv
    rw [Matrix.minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin] at h; omega
  have hrank_le : A.rank ≤ min m n :=
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  have hsv_le1 : A.minPosSingularValue ≤ 1 := by
    have hsq : A.minPosSingularValue ^ 2 ≤ 1 := by
      simpa [hfrob] using sq_minPosSingularValue_le_frobNormSq A
    nlinarith
  exact ⟨hA, hm, hn, hrank_pos, hrank_le, hpos_sv, hsv_le1⟩
private lemma wprime_fullSVD_s_le_one {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) (hfrob : frobNormSq A = 1) (k : Fin (min m n)) : D.s k ≤ 1 := by
  have hsum : ∑ i : Fin (min m n), (D.s i) ^ 2 = 1 := by
    rw [← D.toThin_s, hD.toOrderedThinSVD.1.sum_sq_eq_sum_sq_entries, ← frobNormSq_def, hfrob]
  have hsq : (D.s k) ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun i : Fin (min m n) ↦ (D.s i) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
  have hnn : 0 ≤ D.s k := hD.2.2.1 k; nlinarith

/-- **Exact `minPosEigenvalue` of $\mathbf{W}'_\epsilon$ when `A.rank < m`**: for unit-Frobenius
`A` (`frobNormSq A = 1`) with `A.rank < m` and `0 < ε`,
`minPosEigenvalue (sapRekWPrime A ε) = sapRekRateFormula m ε A.minPosSingularValue`. -/
theorem minPosEigenvalue_sapRekWPrime_of_rank_lt {A : Matrix (Fin m) (Fin n) ℝ}
    (hfrob : frobNormSq A = 1) (hrank : A.rank < m) {ε : ℝ} (hε : 0 < ε) :
    minPosEigenvalue (sapRekWPrime A ε) = sapRekRateFormula m ε A.minPosSingularValue := by
  obtain ⟨_, hm, _, hrank_pos, hrank_le, hσ_pos, hσ_le1⟩ := wprime_basic_of_frobNormSq_one hfrob
  let D := Matrix.canonicalFullSVD A; have hD := Matrix.isFullSVD_canonicalFullSVD A
  let k_min : Fin (min m n) := ⟨A.rank - 1, by omega⟩
  have hk_min_s : D.s k_min = A.minPosSingularValue := by
    rw [hD.singularValues_eq k_min, Matrix.minPosSingularValue_def]
  have hleast : IsLeast {μ ∈ spectrum ℝ (sapRekWPrime A ε) | 0 < μ}
      (sapRekRateFormula m ε A.minPosSingularValue) := by
    refine ⟨?_, ?_⟩
    · rw [sapRekRateFormula_def]
      rcases min_cases (1 / ((m : ℝ) + 1 / ε)) (sapRekBlockMinEig m ε A.minPosSingularValue) with
        ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
      · rw [hmin_eq]; refine ⟨?_, by positivity⟩; rw [spectrum_sapRekWPrime hfrob hε]
        rcases lt_or_ge (min m n) m with hlt_m | hge_m
        · right; left; exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, rfl⟩
        · left; let k₀ : Fin (min m n) := ⟨A.rank, by omega⟩
          have hk₀_zero : D.s k₀ = 0 := by
            have hnot_pos : ¬ 0 < D.s k₀ := by
              rw [← D.toThin_s, hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank k₀]; simp [k₀]
            linarith [hD.2.2.1 k₀]
          refine Set.mem_iUnion.mpr ⟨k₀, ?_⟩
          rw [hk₀_zero, sapRekBlockMaxEig_zero_sigma]; exact Or.inr rfl
      · rw [hmin_eq]; refine ⟨?_, sapRekBlockMinEig_pos hm hε hσ_pos hσ_le1⟩
        rw [spectrum_sapRekWPrime hfrob hε]; left
        refine Set.mem_iUnion.mpr ⟨k_min, ?_⟩; rw [hk_min_s]; exact Or.inl rfl
    · rintro μ ⟨hμ_mem, hμ_pos⟩
      rw [spectrum_sapRekWPrime hfrob hε] at hμ_mem; rw [sapRekRateFormula_def]
      rcases hμ_mem with h1 | (h2 | h3)
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h1
        by_cases hk_lt : (k : ℕ) < A.rank
        · have hk_le : k ≤ k_min := by change (k : ℕ) ≤ A.rank - 1; omega
          have hsk_ge : A.minPosSingularValue ≤ D.s k := by rw [← hk_min_s]; exact hD.2.2.2.1 hk_le
          have hmono := sapRekBlockMinEig_monotone hm hε hσ_pos.le hsk_ge
            (wprime_fullSVD_s_le_one hD hfrob k)
          rcases hk with rfl | rfl
          · exact (min_le_right _ _).trans hmono
          · exact (min_le_right _ _).trans
              (hmono.trans (sapRekBlockMinEig_le_sapRekBlockMaxEig m hε.le (D.s k)))
        · have hsk0 : D.s k = 0 := by
            have hnot_pos : ¬ 0 < D.s k := by
              rw [← D.toThin_s, hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank k]; exact hk_lt
            linarith [hD.2.2.1 k]
          rw [hsk0, sapRekBlockMinEig_zero_sigma, sapRekBlockMaxEig_zero_sigma] at hk
          rcases hk with rfl | rfl
          · linarith
          · exact min_le_left _ _
      · obtain ⟨_, rfl⟩ := Set.mem_iUnion.mp h2; exact min_le_left _ _
      · obtain ⟨_, rfl⟩ := Set.mem_iUnion.mp h3; linarith
  rw [minPosEigenvalue_def, hleast.csInf_eq]
/-- **Tall-matrix `minPosEigenvalue` formula**: whenever `frobNormSq A = 1`, `n < m`, and `0 < ε`,
`minPosEigenvalue (sapRekWPrime A ε) = sapRekRateFormula m ε A.minPosSingularValue`. -/
theorem minPosEigenvalue_sapRekWPrime_of_lt {A : Matrix (Fin m) (Fin n) ℝ}
    (hfrob : frobNormSq A = 1) (hnm : n < m) {ε : ℝ} (hε : 0 < ε) :
    minPosEigenvalue (sapRekWPrime A ε) = sapRekRateFormula m ε A.minPosSingularValue :=
  minPosEigenvalue_sapRekWPrime_of_rank_lt hfrob
    (lt_of_le_of_lt (by simpa using A.rank_le_card_width) hnm) hε
/-- **Exact `minPosEigenvalue` of $\mathbf{W}'_\epsilon$ when `A.rank = m` (full row rank)**: for
unit-Frobenius `A` (`frobNormSq A = 1`) with `A.rank = m` and `0 < ε`,
`minPosEigenvalue (sapRekWPrime A ε) = sapRekBlockMinEig m ε A.minPosSingularValue`. -/
theorem minPosEigenvalue_sapRekWPrime_of_rank_eq {A : Matrix (Fin m) (Fin n) ℝ}
    (hfrob : frobNormSq A = 1) (hrank : A.rank = m) {ε : ℝ} (hε : 0 < ε) :
    minPosEigenvalue (sapRekWPrime A ε) = sapRekBlockMinEig m ε A.minPosSingularValue := by
  obtain ⟨_, hm, _, hrank_pos, hrank_le, hσ_pos, hσ_le1⟩ := wprime_basic_of_frobNormSq_one hfrob
  have hmin_eq_m : min m n = m := by omega
  let D := Matrix.canonicalFullSVD A; have hD := Matrix.isFullSVD_canonicalFullSVD A
  let k_min : Fin (min m n) := ⟨A.rank - 1, by omega⟩
  have hk_min_s : D.s k_min = A.minPosSingularValue := by
    rw [hD.singularValues_eq k_min, Matrix.minPosSingularValue_def]
  have hleast : IsLeast {μ ∈ spectrum ℝ (sapRekWPrime A ε) | 0 < μ}
      (sapRekBlockMinEig m ε A.minPosSingularValue) := by
    refine ⟨⟨?_, sapRekBlockMinEig_pos hm hε hσ_pos hσ_le1⟩, ?_⟩
    · rw [spectrum_sapRekWPrime hfrob hε]; left
      refine Set.mem_iUnion.mpr ⟨k_min, ?_⟩; rw [hk_min_s]; exact Or.inl rfl
    · rintro μ ⟨hμ_mem, hμ_pos⟩; rw [spectrum_sapRekWPrime hfrob hε] at hμ_mem
      rcases hμ_mem with h1 | (h2 | h3)
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h1
        have hk_le : k ≤ k_min := by change (k : ℕ) ≤ A.rank - 1; omega
        have hsk_ge : A.minPosSingularValue ≤ D.s k := by rw [← hk_min_s]; exact hD.2.2.2.1 hk_le
        have hmono := sapRekBlockMinEig_monotone hm hε hσ_pos.le hsk_ge
          (wprime_fullSVD_s_le_one hD hfrob k)
        rcases hk with rfl | rfl
        · exact hmono
        · exact hmono.trans (sapRekBlockMinEig_le_sapRekBlockMaxEig m hε.le (D.s k))
      · obtain ⟨a, _⟩ := Set.mem_iUnion.mp h2; exfalso; have := a.2; omega
      · obtain ⟨_, rfl⟩ := Set.mem_iUnion.mp h3; linarith
  rw [minPosEigenvalue_def, hleast.csInf_eq]
/-- Strict positivity `0 < sapRekRateFormula m ε A.minPosSingularValue` whenever
`frobNormSq A = 1` and `0 < ε`. -/
theorem sapRekRateFormula_pos {A : Matrix (Fin m) (Fin n) ℝ} (hfrob : frobNormSq A = 1)
    {ε : ℝ} (hε : 0 < ε) : 0 < sapRekRateFormula m ε A.minPosSingularValue := by
  obtain ⟨_, hm, _, _, _, hσ_pos, hσ_le1⟩ := wprime_basic_of_frobNormSq_one hfrob
  rw [sapRekRateFormula_def]
  exact lt_min (by positivity) (sapRekBlockMinEig_pos hm hε hσ_pos hσ_le1)
/-- **Unconditional rate lower bound**: for any unit-Frobenius matrix `A` (`frobNormSq A = 1`) and
`0 < ε`, `sapRekRateFormula m ε A.minPosSingularValue ≤ minPosEigenvalue (sapRekWPrime A ε)`. -/
theorem sapRekRateFormula_le_minPosEigenvalue_sapRekWPrime {A : Matrix (Fin m) (Fin n) ℝ}
    (hfrob : frobNormSq A = 1) {ε : ℝ} (hε : 0 < ε) :
    sapRekRateFormula m ε A.minPosSingularValue ≤ minPosEigenvalue (sapRekWPrime A ε) := by
  rcases lt_or_eq_of_le (by simpa using A.rank_le_card_height : A.rank ≤ m) with hlt | heq
  · rw [minPosEigenvalue_sapRekWPrime_of_rank_lt hfrob hlt hε]
  · rw [minPosEigenvalue_sapRekWPrime_of_rank_eq hfrob heq hε, sapRekRateFormula_def]
    exact min_le_right _ _
/-- Strict positivity `0 < minPosEigenvalue (sapRekWPrime A ε)` for any nonzero `A` and `0 < ε`. -/
theorem minPosEigenvalue_sapRekWPrime_pos {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : 0 < minPosEigenvalue (sapRekWPrime A ε) := by
  rw [minPosEigenvalue_pos_iff (posSemidef_sapRekWPrime A hε.le)]; intro hzero
  obtain ⟨i, _, _⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (Matrix.ext hall)
  have hz0 := ((sapRekWPrime_mulVec_eq_zero_iff hA hε (Pi.single i 1) 0).mp
    (by rw [hzero, Matrix.zero_mulVec])).1
  have h10 : (1 : ℝ) = 0 := by simpa using congrFun hz0 i
  norm_num at h10

/-- **Full-row-rank discrepancy witness**: on `m = 2, n = 2`,
`A = (1 / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)`, and `ε = 1 / 10`, `frobNormSq A = 1`
and `A.rank = 2`, while `minPosEigenvalue (sapRekWPrime A (1 / 10)) = (11 - Real.sqrt 6) / 24`
strictly exceeds `sapRekRateFormula 2 (1 / 10) A.minPosSingularValue = 1 / 12`. -/
theorem counterexample_minPosEigenvalue_sapRekWPrime_full_row_rank :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    frobNormSq A = 1 ∧ A.rank = 2 ∧
      minPosEigenvalue (sapRekWPrime A (1 / 10)) = (11 - Real.sqrt 6) / 24 ∧
      sapRekRateFormula 2 (1 / 10) A.minPosSingularValue = 1 / 12 ∧
      sapRekRateFormula 2 (1 / 10) A.minPosSingularValue <
        minPosEigenvalue (sapRekWPrime A (1 / 10)) ∧
      minPosEigenvalue (sapRekWPrime A (1 / 10)) ≠
        sapRekRateFormula 2 (1 / 10) A.minPosSingularValue := by
  intro A; have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfrob : frobNormSq A = 1 := by
    rw [frobNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, smul_eq_mul, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      div_pow, one_pow, hsq2]; norm_num
  let D : Matrix.FullSVD 2 2 := ⟨1, fun _ ↦ 1 / Real.sqrt 2, 1⟩
  have hD : D.IsFullSVD A := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, fun _ ↦ by positivity, antitone_const, ?_⟩
    rw [Matrix.FullSVD.eval_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, D, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : A.rank = 2 := by
    rw [← hD.toOrderedThinSVD.card_pos_eq_rank]
    have hpos : ∀ i : Fin (min 2 2), 0 < D.toThin.s i := fun _ ↦ by dsimp [D]; positivity
    rw [Finset.filter_true_of_mem fun i _ ↦ hpos i, Finset.card_univ, Fintype.card_fin]; decide
  have hsv : A.minPosSingularValue = 1 / Real.sqrt 2 := by
    rw [Matrix.minPosSingularValue_def, hrank]; exact (hD.singularValues_eq ⟨1, by decide⟩).symm
  have hdisc : sapRekBlockDisc 2 (1 / 10) (1 / Real.sqrt 2) = 3 / 2 := by
    have h4 : (1 / Real.sqrt 2) ^ 4 = (1 / 4 : ℝ) := by
      rw [show (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 by ring, div_pow, one_pow, hsq2]
      norm_num
    rw [sapRekBlockDisc_def, div_pow, one_pow, hsq2, h4]; norm_num
  have hsqrt_disc : Real.sqrt (sapRekBlockDisc 2 (1 / 10) (1 / Real.sqrt 2)) =
      Real.sqrt 6 / 2 := by
    rw [hdisc, show (3 / 2 : ℝ) = 6 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hblock_eig : sapRekBlockMinEig 2 (1 / 10) A.minPosSingularValue =
      (11 - Real.sqrt 6) / 24 := by
    rw [hsv, sapRekBlockMinEig_def, hsqrt_disc, div_pow, one_pow, hsq2]; norm_num; ring
  have hmin_eig : minPosEigenvalue (sapRekWPrime A (1 / 10)) = (11 - Real.sqrt 6) / 24 := by
    rw [minPosEigenvalue_sapRekWPrime_of_rank_eq hfrob hrank (by norm_num), hblock_eig]
  have hlt_rate : (1 / 12 : ℝ) < (11 - Real.sqrt 6) / 24 := by
    have hsqrt6_lt3 : Real.sqrt 6 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hrate : sapRekRateFormula 2 (1 / 10) A.minPosSingularValue = 1 / 12 := by
    rw [sapRekRateFormula_def, hblock_eig,
      show (1 : ℝ) / ((2 : ℕ) + 1 / (1 / 10 : ℝ)) = 1 / 12 by norm_num]
    exact min_eq_left hlt_rate.le
  exact ⟨hfrob, hrank, hmin_eig, hrate, by rw [hrate, hmin_eig]; exact hlt_rate,
    by rw [hrate, hmin_eig]; exact hlt_rate.ne'⟩
end SVDFactorizationAndSpectrum

/-! ### 4. Asymptotic Rate Limits as $\epsilon \to \infty$ and $\epsilon \to 0^+$ -/
section AsymptoticLimits

/-- As `ε → +∞`, the $2 \times 2$ block eigenvalue `sapRekBlockMinEig m ε σ` tends to `0` for
`1 ≤ m` and `0 ≤ σ ≤ 1`. -/
theorem tendsto_sapRekBlockMinEig_atTop {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) : Filter.Tendsto (fun ε ↦ sapRekBlockMinEig m ε σ) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    exact sapRekBlockMinEig_nonneg hm hε hσ0 hσ1
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    rw [wprime_sapRekBlockMinEig_eq_quadRoot]
    have hroot_le := wprime_quadRoot_le_mul m (inv_nonneg.mpr hε.le) (sq_nonneg σ)
    have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hden_ge1 : 1 ≤ (m : ℝ) + ε⁻¹ := by have := inv_nonneg.mpr hε.le; linarith
    calc wprime_quadRoot m ε⁻¹ (σ ^ 2) / ((m : ℝ) + ε⁻¹)
        ≤ (ε⁻¹ * σ ^ 2) / ((m : ℝ) + ε⁻¹) := div_le_div_of_nonneg_right hroot_le (by linarith)
      _ ≤ (ε⁻¹ * 1) / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hσ2 (inv_nonneg.mpr hε.le)) zero_lt_one hden_ge1
      _ = ε⁻¹ := by ring
/-- As `ε → +∞`, `sapRekRateFormula m ε σ` tends to `0` for `1 ≤ m` and `0 ≤ σ ≤ 1`. -/
theorem tendsto_sapRekRateFormula_atTop {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) : Filter.Tendsto (fun ε ↦ sapRekRateFormula m ε σ) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sapRekBlockMinEig_atTop hm hσ0 hσ1) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    rw [sapRekRateFormula_def]
    exact le_min (by positivity) (sapRekBlockMinEig_nonneg hm hε hσ0 hσ1)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε _
    rw [sapRekRateFormula_def]; exact min_le_right _ _
/-- As `ε → +∞`, `minPosEigenvalue (sapRekWPrime A ε)` tends to `0` for any unit-Frobenius matrix
`frobNormSq A = 1`. -/
theorem tendsto_minPosEigenvalue_sapRekWPrime_atTop {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hfrob : frobNormSq A = 1) :
    Filter.Tendsto (fun ε ↦ minPosEigenvalue (sapRekWPrime A ε)) Filter.atTop (nhds 0) := by
  obtain ⟨_, hm, _, _, _, hσ_pos, hσ_le1⟩ := wprime_basic_of_frobNormSq_one hfrob
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sapRekBlockMinEig_atTop hm hσ_pos.le hσ_le1) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε _; exact minPosEigenvalue_nonneg _
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    rcases lt_or_eq_of_le (by simpa using A.rank_le_card_height : A.rank ≤ m) with hlt | heq
    · rw [minPosEigenvalue_sapRekWPrime_of_rank_lt hfrob hlt hε, sapRekRateFormula_def]
      exact min_le_right _ _
    · rw [minPosEigenvalue_sapRekWPrime_of_rank_eq hfrob heq hε]

/-- As `ε → 0⁺`, the $2 \times 2$ block eigenvalue `sapRekBlockMinEig m ε σ` tends to `σ ^ 2` for
`1 ≤ m` and `0 ≤ σ ≤ 1`. -/
theorem tendsto_sapRekBlockMinEig_nhdsWithin_zero {m : ℕ} (hm : 1 ≤ m) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    Filter.Tendsto (fun ε ↦ sapRekBlockMinEig m ε σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2)) := by
  rcases eq_or_lt_of_le hσ0 with rfl | hσ_pos
  · simp
  · let g : ℝ → ℝ := fun ε ↦ (σ ^ 4 * (1 + ((m : ℝ) - σ ^ 2) * ε)) /
      ((1 + (m : ℝ) * ε) * (σ ^ 2 + (((m : ℝ) - 2) * σ ^ 2 + 1) * ε / 2 +
        Real.sqrt (((((m : ℝ) - 2) * σ ^ 2 + 1) * ε / 2) ^ 2 + ε * (σ - σ ^ 3) ^ 2)))
    have hg0 : g 0 = σ ^ 2 := by
      dsimp [g]; have hne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ_pos.ne'
      simp only [mul_zero, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, Real.sqrt_zero, one_mul]; field_simp [hne]
    have hg_cont : ContinuousAt g 0 := by
      have hnum : Continuous fun ε : ℝ ↦ σ ^ 4 * (1 + ((m : ℝ) - σ ^ 2) * ε) := by fun_prop
      have hden : Continuous fun ε : ℝ ↦
          (1 + (m : ℝ) * ε) * (σ ^ 2 + (((m : ℝ) - 2) * σ ^ 2 + 1) * ε / 2 +
            Real.sqrt (((((m : ℝ) - 2) * σ ^ 2 + 1) * ε / 2) ^ 2 + ε * (σ - σ ^ 3) ^ 2)) := by
        fun_prop
      exact ContinuousAt.div hnum.continuousAt hden.continuousAt
        (by simp [pow_ne_zero 2 hσ_pos.ne'])
    have hcongr : ∀ ε ∈ Set.Ioi (0 : ℝ), sapRekBlockMinEig m ε σ = g ε := by
      intro ε (hε : 0 < ε)
      let H : ℝ := (((m : ℝ) - 2 + 2 / ε) * σ ^ 2 + 1) / 2
      let Δ : ℝ := sapRekBlockDisc m ε σ
      have hH_pos : 0 < H := wprime_half_trace_pos hm hε hσ_pos hσ1
      have hΔ_nn : 0 ≤ Δ := sapRekBlockDisc_nonneg m hε.le σ
      have hconj_ne : H + Real.sqrt Δ ≠ 0 := by have := Real.sqrt_nonneg Δ; linarith
      have hdiff_sq : (H - Real.sqrt Δ) * (H + Real.sqrt Δ) =
          ε⁻¹ * σ ^ 4 * ((m : ℝ) + ε⁻¹ - σ ^ 2) := by
        rw [show (H - Real.sqrt Δ) * (H + Real.sqrt Δ) = H ^ 2 - (Real.sqrt Δ) ^ 2 by ring,
          Real.sq_sqrt hΔ_nn]; dsimp [H, Δ]; rw [sapRekBlockDisc_def]; ring
      have heps_H : ε * H = σ ^ 2 + (((m : ℝ) - 2) * σ ^ 2 + 1) * ε / 2 := by
        dsimp [H]; field_simp [hε.ne']; ring
      have heps_sqrt : ε * Real.sqrt Δ =
          Real.sqrt (((((m : ℝ) - 2) * σ ^ 2 + 1) * ε / 2) ^ 2 + ε * (σ - σ ^ 3) ^ 2) := by
        nth_rw 1 [(Real.sqrt_sq hε.le).symm]; rw [← Real.sqrt_mul (sq_nonneg ε)]; congr 1
        dsimp [Δ]; rw [sapRekBlockDisc_eq_sum_sq]; field_simp [hε.ne']
      rw [show sapRekBlockMinEig m ε σ = (H - Real.sqrt Δ) / ((m : ℝ) + 1 / ε) by
        dsimp [H, Δ]; rw [sapRekBlockMinEig_def]; simp only [div_eq_mul_inv, mul_inv]; ring]
      dsimp [g]; rw [← heps_H, ← heps_sqrt, ← mul_add ε H (Real.sqrt Δ)]
      have hmul_num : (H - Real.sqrt Δ) * ((H + Real.sqrt Δ) * ε ^ 2) =
          σ ^ 4 * (1 + ((m : ℝ) - σ ^ 2) * ε) := by
        calc (H - Real.sqrt Δ) * ((H + Real.sqrt Δ) * ε ^ 2)
            = ((H - Real.sqrt Δ) * (H + Real.sqrt Δ)) * ε ^ 2 := by ring
          _ = (ε⁻¹ * σ ^ 4 * ((m : ℝ) + ε⁻¹ - σ ^ 2)) * ε ^ 2 := by rw [hdiff_sq]
          _ = σ ^ 4 * (1 + ((m : ℝ) - σ ^ 2) * ε) := by field_simp [hε.ne']; ring
      have hmul_den : ((m : ℝ) + 1 / ε) * ((H + Real.sqrt Δ) * ε ^ 2) =
          (1 + (m : ℝ) * ε) * (ε * (H + Real.sqrt Δ)) := by field_simp [hε.ne']; ring
      rw [← hmul_num, ← hmul_den,
        mul_div_mul_right _ _ (mul_ne_zero hconj_ne (pow_ne_zero 2 hε.ne'))]
    have hlim := hg_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [hg0] at hlim; exact hlim.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hcongr ε hε).symm)
/-- As `ε → 0⁺`, `sapRekRateFormula m ε σ` tends to `0` for `1 ≤ m` and `0 ≤ σ ≤ 1`. -/
theorem tendsto_sapRekRateFormula_nhdsWithin_zero {m : ℕ} (hm : 1 ≤ m) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    Filter.Tendsto (fun ε ↦ sapRekRateFormula m ε σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hbranch1 : Filter.Tendsto (fun ε : ℝ ↦ 1 / ((m : ℝ) + 1 / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    let f : ℝ → ℝ := fun ε ↦ ε / (1 + (m : ℝ) * ε)
    have hf_cont : ContinuousAt f 0 := ContinuousAt.div continuousAt_id (by fun_prop) (by simp)
    have hlim := hf_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [show f 0 = 0 by simp [f]] at hlim; refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); dsimp [f]
    have hden1 : (m : ℝ) + 1 / ε ≠ 0 := by positivity
    have hden2 : 1 + (m : ℝ) * ε ≠ 0 := by positivity
    field_simp [hε.ne', hden1, hden2]; ring
  have hcomb := hbranch1.min (tendsto_sapRekBlockMinEig_nhdsWithin_zero hm hσ0 hσ1)
  rwa [min_eq_left (sq_nonneg σ)] at hcomb
/-- When `frobNormSq A = 1`, `A.rank < m`, `minPosEigenvalue (sapRekWPrime A ε) → 0` as `ε → 0⁺`. -/
theorem tendsto_minPosEigenvalue_sapRekWPrime_nhdsWithin_zero_of_rank_lt {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hfrob : frobNormSq A = 1) (hrank : A.rank < m) :
    Filter.Tendsto (fun ε ↦ minPosEigenvalue (sapRekWPrime A ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨_, hm, _, _, _, hσ_pos, hσ_le1⟩ := wprime_basic_of_frobNormSq_one hfrob
  refine (tendsto_sapRekRateFormula_nhdsWithin_zero hm hσ_pos.le hσ_le1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (minPosEigenvalue_sapRekWPrime_of_rank_lt hfrob hrank hε).symm
/-- When `frobNormSq A = 1` and `A.rank = m`, `minPosEigenvalue (sapRekWPrime A ε)` tends to
`A.minPosSingularValue ^ 2` as `ε → 0⁺`. -/
theorem tendsto_minPosEigenvalue_sapRekWPrime_nhdsWithin_zero_of_rank_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hfrob : frobNormSq A = 1) (hrank : A.rank = m) :
    Filter.Tendsto (fun ε ↦ minPosEigenvalue (sapRekWPrime A ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.minPosSingularValue ^ 2)) := by
  obtain ⟨_, hm, _, _, _, hσ_pos, hσ_le1⟩ := wprime_basic_of_frobNormSq_one hfrob
  refine (tendsto_sapRekBlockMinEig_nhdsWithin_zero hm hσ_pos.le hσ_le1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (minPosEigenvalue_sapRekWPrime_of_rank_eq hfrob hrank hε).symm
end AsymptoticLimits
end
end Papers.arxiv_2110_05605
