module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Conditional
   Distributions for Quantum Systems", arXiv:2102.01529 (v3), https://arxiv.org/abs/2102.01529,
   DOI: https://doi.org/10.4204/EPTCS.343.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_01529.PetzRecovery
public import «Papers».arxiv_2102_01529.PositiveConditionals

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bohm's EPR Singlet Example (Example 4.8)

This module formalizes Example 4.8 (`ex:EPRconditionals`, Eqs. 4.9–4.12) of Arthur J. Parzygnat,
*Conditional Distributions for Quantum Systems* (`arXiv:2102.01529v3`):

* Bohm's EPR singlet density matrix $\nu_{\mathrm{EPR}}$ and its maximally mixed marginals
  $\rho = \sigma = \frac{1}{2}\mathds{1}_2$ (`eprDensity`, `eprDensity_posSemidef`,
  `eprDensity_trace`, `eprDensity_partialTraceRight`, `eprDensity_partialTraceLeft`).
* Explicit formulas and categorical uniqueness (`eprConditional_isUnique` via
  `matrix_conditional_unique`) for both quantum conditionals $F$ (`eprConditionalLin`) and $G$
  (`eprConditionalXLin`), showing both equal transposed spin-flip conjugation
  $\begin{bmatrix}a & b \\ c & d\end{bmatrix} \mapsto \begin{bmatrix}d & -b \\ -c & a\end{bmatrix}$
  and are positive unital (PU) yet **not** completely positive (not CPU)
  (`eprConditionalLin_apply`, `eprConditionalXLin_apply`, `eprConditionalLin_pu_not_cpu`,
  `eprConditionalXLin_pu_not_cpu`).
* The Petz recovery map $\mathfrak{R}$ associated to $\iota_{\mathcal{A}}(A) = A \otimes
  \mathds{1}_2$ and $\nu_{\mathrm{EPR}}$ (`eprPetzRecoveryLin`), proving the repaired factor-$2$
  formula $\mathfrak{R}(X) = 2\,\mathrm{Tr}_{\mathcal{B}}(\nu_{\mathrm{EPR}} X
  \nu_{\mathrm{EPR}})$ (`eprPetzRecoveryLin_apply`) and refuting the factor-$4$ typo in Eq. 4.10
  (`eprPetzRecoveryLin_paper_factor_four_false`).
* Precomposition $F' = \mathfrak{R} \circ \iota_{\mathcal{B}}$ (`eprPetzComparisonLin`), proving
  $F'(B) = \frac{\mathrm{Tr}(B)}{2}\mathds{1}_2$ (`eprPetzComparisonLin_apply`), complete
  positivity (`eprPetzComparisonLin_isCompletelyPositiveMap`), and unitality
  (`eprPetzComparisonLin_unital`).
* Alice-to-Bob pullback state comparisons on spin-up (`epr_spinUp_pullback_comparison`, Eq. 4.12)
  and on arbitrary unit spinor states (`epr_generalSpin_pullback_comparison`).
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open scoped ComplexOrder Kronecker Matrix MatrixOrder

/-! ### Helper Constructors for `2 × 2` Matrices -/

/-- Explicit `2 × 2` complex matrix constructor `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; c, d]

theorem mat2_def : mat2 = fun a b c d => !![a, b; c, d] :=
  rfl

@[simp] theorem mat2_apply (a b c d : ℂ) (i j : Fin 2) :
    mat2 a b c d i j = !![a, b; c, d] i j :=
  rfl

@[simp] theorem mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

theorem mat2_eq (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B = mat2 (B 0 0) (B 0 1) (B 1 0) (B 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mat2_mul_eq_one {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : A * B = 1) :
    IsUnit A.det ∧ A⁻¹ = B := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hu : IsUnit A.det := IsUnit.of_mul_eq_one B.det hdet
  have hinv : A⁻¹ = B := by
    calc
      A⁻¹ = A⁻¹ * (A * B) := by rw [h1, mul_one]
      _ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc]
      _ = B := by rw [Matrix.nonsing_inv_mul _ hu, one_mul]
  exact ⟨hu, hinv⟩

/-! ### Bohm's EPR Singlet Density Matrix (`ex:EPRconditionals`) -/

/-- Bohm's EPR singlet density matrix $\nu_{\mathrm{EPR}} = \frac{1}{2}
\begin{bmatrix}0 & 0 & 0 & 0 \\ 0 & 1 & -1 & 0 \\ 0 & -1 & 1 & 0 \\ 0 & 0 & 0 & 0\end{bmatrix}$
(Example 4.8). -/
noncomputable def eprDensity : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p = (0, 1) ∧ q = (0, 1) then (1 / 2 : ℂ)
    else if p = (0, 1) ∧ q = (1, 0) then (-1 / 2 : ℂ)
    else if p = (1, 0) ∧ q = (0, 1) then (-1 / 2 : ℂ)
    else if p = (1, 0) ∧ q = (1, 0) then (1 / 2 : ℂ)
    else 0

theorem eprDensity_def :
    eprDensity = Matrix.of fun p q =>
      if p = (0, 1) ∧ q = (0, 1) then (1 / 2 : ℂ)
      else if p = (0, 1) ∧ q = (1, 0) then (-1 / 2 : ℂ)
      else if p = (1, 0) ∧ q = (0, 1) then (-1 / 2 : ℂ)
      else if p = (1, 0) ∧ q = (1, 0) then (1 / 2 : ℂ)
      else 0 :=
  rfl

@[simp]
theorem eprDensity_apply (p q : Fin 2 × Fin 2) :
    eprDensity p q =
      if p = (0, 1) ∧ q = (0, 1) then (1 / 2 : ℂ)
      else if p = (0, 1) ∧ q = (1, 0) then (-1 / 2 : ℂ)
      else if p = (1, 0) ∧ q = (0, 1) then (-1 / 2 : ℂ)
      else if p = (1, 0) ∧ q = (1, 0) then (1 / 2 : ℂ)
      else 0 :=
  rfl

theorem eprDensity_posSemidef : eprDensity.PosSemidef := by
  let v : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 1) then (1 / Real.sqrt 2 : ℂ)
    else if p = (1, 0) then (-1 / Real.sqrt 2 : ℂ)
    else 0
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have houter : eprDensity = Matrix.vecMulVec v (star v) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [eprDensity_apply, Matrix.vecMulVec_apply, Pi.star_apply, v,
        Prod.mk.injEq, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self,
        and_false, false_and, ↓reduceIte, star_zero, star_div₀, star_one, star_neg,
        Complex.star_def, Complex.conj_ofReal, mul_zero, zero_mul] <;>
      field_simp [show (Real.sqrt 2 : ℂ) ≠ 0 from
        by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)] <;>
      simp only [hsq]
  rw [houter]
  exact Matrix.posSemidef_vecMulVec_self_star v

theorem eprDensity_trace : eprDensity.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
    eprDensity_apply]
  norm_num

theorem eprDensity_partialTraceRight :
    Matrix.partialTraceRight eprDensity = ((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.partialTraceRight_apply, Fin.sum_univ_two]

theorem eprDensity_partialTraceLeft :
    Matrix.partialTraceLeft eprDensity = ((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.partialTraceLeft_apply, Fin.sum_univ_two]

/-! ### Explicit EPR Conditionals `F` and `G` and PU vs CPU (`ex:EPRconditionals`, Eq. 4.9) -/

/-- Explicit EPR $A$-conditional $F_{\mathrm{EPR}}\left(\begin{bmatrix}a & b \\ c & d\end{bmatrix}
\right) = \begin{bmatrix}d & -b \\ -c & a\end{bmatrix}$ (Example 4.8, Eq. 4.9). -/
noncomputable def eprConditionalLin :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  matrixConditionalYLin eprDensity (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem eprConditionalLin_def :
    eprConditionalLin =
      matrixConditionalYLin eprDensity (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  rfl

/-- Explicit EPR $B$-conditional $G_{\mathrm{EPR}}\left(\begin{bmatrix}a & b \\ c & d\end{bmatrix}
\right) = \begin{bmatrix}d & -b \\ -c & a\end{bmatrix}$ (Example 4.8). -/
noncomputable def eprConditionalXLin :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  matrixConditionalXLin eprDensity (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem eprConditionalXLin_def :
    eprConditionalXLin =
      matrixConditionalXLin eprDensity (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  rfl

private theorem half_one_inv :
    (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine (mat2_mul_eq_one ?_).2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem epr_transpose_conj_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    mat2 0 1 (-1) 0 * M.transpose * mat2 0 (-1) 1 0 =
      mat2 (M 1 1) (-M 0 1) (-M 1 0) (M 0 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11,
      Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one, zero_mul, one_mul, neg_mul,
      zero_add, add_zero] <;>
    ring

/-- **Example 4.8 (formula for $F$)** (`ex:EPRconditionals`, Eq. 4.9):
$F_{\mathrm{EPR}}\left(\begin{bmatrix}a & b \\ c & d\end{bmatrix}\right) =
\begin{bmatrix}d & -b \\ -c & a\end{bmatrix} =
\begin{bmatrix}0 & 1 \\ -1 & 0\end{bmatrix}
\begin{bmatrix}a & b \\ c & d\end{bmatrix}^T
\begin{bmatrix}0 & -1 \\ 1 & 0\end{bmatrix}$. -/
theorem eprConditionalLin_apply (B : Matrix (Fin 2) (Fin 2) ℂ) :
    eprConditionalLin B = mat2 (B 1 1) (-B 0 1) (-B 1 0) (B 0 0) ∧
    eprConditionalLin B = mat2 0 1 (-1) 0 * B.transpose * mat2 0 (-1) 1 0 := by
  have h1 : eprConditionalLin B = mat2 (B 1 1) (-B 0 1) (-B 1 0) (B 0 0) := by
    rw [eprConditionalLin_def, matrixConditionalYLin_apply, half_one_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring
  exact ⟨h1, h1.trans (epr_transpose_conj_eq B).symm⟩

/-- **Example 4.8 (formula for $G$, line 1369)** (`ex:EPRconditionals`): the same formula is
obtained for $G_{\mathrm{EPR}}\left(\begin{bmatrix}a & b \\ c & d\end{bmatrix}\right) =
\begin{bmatrix}d & -b \\ -c & a\end{bmatrix} =
\begin{bmatrix}0 & 1 \\ -1 & 0\end{bmatrix}
\begin{bmatrix}a & b \\ c & d\end{bmatrix}^T
\begin{bmatrix}0 & -1 \\ 1 & 0\end{bmatrix}$. -/
theorem eprConditionalXLin_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    eprConditionalXLin A = mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) ∧
    eprConditionalXLin A = mat2 0 1 (-1) 0 * A.transpose * mat2 0 (-1) 1 0 := by
  have h1 : eprConditionalXLin A = mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) := by
    rw [eprConditionalXLin_def, matrixConditionalXLin_apply, half_one_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.partialTraceLeft_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring
  exact ⟨h1, h1.trans (epr_transpose_conj_eq A).symm⟩

private theorem eprFormula_pu_not_cpu
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hΦ : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      Φ M = mat2 (M 1 1) (-M 0 1) (-M 1 0) (M 0 0) ∧
      Φ M = mat2 0 1 (-1) 0 * M.transpose * mat2 0 (-1) 1 0) :
    Matrix.IsPositiveMap Φ ∧ Φ 1 = 1 ∧ ¬ Matrix.IsCompletelyPositiveMap Φ := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rw [(hΦ B).2]
    have hconj : (mat2 0 1 (-1) 0)ᴴ = mat2 0 (-1) 1 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [← hconj]
    exact hB.transpose.mul_mul_conjTranspose_same (mat2 0 1 (-1) 0)
  · rw [(hΦ 1).1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro hcpu
    let v : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0
    let choi : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.vecMulVec v (star v)
    have hchoi : choi.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
    have hamp : (Matrix.idTensorMap (Fin 2) Φ choi).PosSemidef := hcpu 2 hchoi
    let w : Fin 2 × Fin 2 → ℂ :=
      fun p => if p = (0, 0) then 1 else if p = (1, 1) then 1 else 0
    have hquad : 0 ≤ star w ⬝ᵥ (Matrix.idTensorMap (Fin 2) Φ choi) *ᵥ w :=
      hamp.dotProduct_mulVec_nonneg w
    have hval : star w ⬝ᵥ (Matrix.idTensorMap (Fin 2) Φ choi) *ᵥ w = (-2 : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.idTensorMap_apply, (hΦ _).1, Matrix.submatrix_apply, choi,
        Matrix.vecMulVec_apply, v, w, mat2_00, mat2_01, mat2_10, mat2_11]
      norm_num
    rw [hval] at hquad
    have hre := Complex.nonneg_iff.mp hquad
    norm_num at hre

/-- **Example 4.8 (PU vs CPU for $F$)**: $F_{\mathrm{EPR}}$ is positive and unital (PU), but
**not** completely positive (not CPU). -/
theorem eprConditionalLin_pu_not_cpu :
    Matrix.IsPositiveMap eprConditionalLin ∧
    eprConditionalLin 1 = 1 ∧
    ¬ Matrix.IsCompletelyPositiveMap eprConditionalLin :=
  eprFormula_pu_not_cpu eprConditionalLin eprConditionalLin_apply

/-- **Example 4.8 (PU vs CPU for $G$)**: $G_{\mathrm{EPR}}$ is positive and unital (PU), but
**not** completely positive (not CPU). -/
theorem eprConditionalXLin_pu_not_cpu :
    Matrix.IsPositiveMap eprConditionalXLin ∧
    eprConditionalXLin 1 = 1 ∧
    ¬ Matrix.IsCompletelyPositiveMap eprConditionalXLin :=
  eprFormula_pu_not_cpu eprConditionalXLin eprConditionalXLin_apply

section

open CategoryTheory MonoidalCategory

/-- **Example 4.8 (uniqueness of $F$ and $G$)**: since the reduced density matrices
$\rho = \sigma = \frac{1}{2}\mathds{1}_2$ are invertible, `matrix_conditional_unique`
(Corollary 4.5) identifies `eprConditionalLin` and `eprConditionalXLin` as the underlying linear
maps of the unique $A$- and $B$-conditionals of the EPR singlet state
$\zeta = \mathrm{Tr}(\nu_{\mathrm{EPR}}\,\cdot\,)$. -/
theorem eprConditional_isUnique :
    let A : MatrixAlgOpObj.{0} := MatrixAlgOpObj.mk (Fin 2)
    let ζ := stateOfDensity (A ⊗ A) eprDensity eprDensity_trace
    ∃ (F G : A ⟶ A),
      F.toLinearMap = eprConditionalLin ∧
      G.toLinearMap = eprConditionalXLin ∧
      (∀ F' : A ⟶ A, IsXConditional ζ F' ↔ F' = F) ∧
      (∀ G' : A ⟶ A, IsYConditional ζ G' ↔ G' = G) := by
  intro A ζ
  have hmul :
      (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : IsUnit (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det :=
    (mat2_mul_eq_one hmul).1
  have hρ : IsUnit (Matrix.partialTraceRight eprDensity).det := by
    rw [eprDensity_partialTraceRight]
    exact hdet
  have hσ : IsUnit (Matrix.partialTraceLeft eprDensity).det := by
    rw [eprDensity_partialTraceLeft]
    exact hdet
  obtain ⟨F, G, hF, hG, hFu, hGu⟩ :=
    matrix_conditional_unique A A eprDensity eprDensity_trace hρ hσ
  rw [eprDensity_partialTraceRight] at hF
  rw [eprDensity_partialTraceLeft] at hG
  exact ⟨F, G, hF.trans eprConditionalLin_def.symm, hG.trans eprConditionalXLin_def.symm,
    hFu, hGu⟩

end

/-! ### Petz Recovery Map and Eq. 4.10 Factor-4 Note (`ex:EPRconditionals`) -/

/-- Petz recovery map $\mathfrak{R} : \mathcal{A} \otimes \mathcal{B} \to \mathcal{A}$
associated to the inclusion $\iota_{\mathcal{A}}(A) = A \otimes \mathds{1}_2$ and the EPR state
$\nu_{\mathrm{EPR}}$ (Example 4.8, Eq. 4.10). -/
noncomputable def eprPetzRecoveryLin :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  petzRecoveryLin (iotaALin (m := Fin 2) (n := Fin 2)) (((1 / 2 : ℂ)) • 1) eprDensity

theorem eprPetzRecoveryLin_def :
    eprPetzRecoveryLin =
      petzRecoveryLin (iotaALin (m := Fin 2) (n := Fin 2)) (((1 / 2 : ℂ)) • 1) eprDensity :=
  rfl

/-- **Example 4.8 (repaired Petz recovery formula, Eq. 4.10)**: since $\rho = \frac{1}{2}
\mathds{1}_2$ (so $\sqrt{\rho^{-1}} = \sqrt{2}\mathds{1}_2$) and $\nu_{\mathrm{EPR}}^2 =
\nu_{\mathrm{EPR}}$, the Petz recovery map simplifies to
$\mathfrak{R}(X) = 2\,\mathrm{Tr}_{\mathcal{B}}(\nu_{\mathrm{EPR}} X \nu_{\mathrm{EPR}})$. -/
@[simp]
theorem eprPetzRecoveryLin_apply (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    eprPetzRecoveryLin X =
      (2 : ℂ) • Matrix.partialTraceRight (eprDensity * X * eprDensity) := by
  have hepr_idem : eprDensity ^ 2 = eprDensity := by
    rw [sq]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  have hsqrt_epr : CFC.sqrt eprDensity = eprDensity := by
    have h := CFC.sqrt_sq eprDensity (Matrix.nonneg_iff_posSemidef.mpr eprDensity_posSemidef)
    rwa [hepr_idem] at h
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let S : Matrix (Fin 2) (Fin 2) ℂ := (Real.sqrt 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hS_psd : S.PosSemidef :=
    (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)).smul
      (Complex.zero_le_real.mpr (Real.sqrt_nonneg 2))
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hS_sq : S ^ 2 = ρ⁻¹ := by
    rw [sq, half_one_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, hsq2]
  have hsqrt_ρinv : CFC.sqrt ρ⁻¹ = S := by
    have h := CFC.sqrt_sq S (Matrix.nonneg_iff_posSemidef.mpr hS_psd)
    rwa [hS_sq] at h
  rw [eprPetzRecoveryLin_def, petzRecoveryLin_apply]
  change CFC.sqrt ρ⁻¹ *
      Matrix.adjointMap (iotaALin (m := Fin 2) (n := Fin 2))
        (CFC.sqrt eprDensity * X * CFC.sqrt eprDensity) *
      CFC.sqrt ρ⁻¹ = _
  rw [hsqrt_ρinv, hsqrt_epr, adjointMap_iotaALin, partialTraceRightLin_apply]
  set M := Matrix.partialTraceRight (eprDensity * X * eprDensity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [S, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
    calc
      (Real.sqrt 2 : ℂ) * M _ _ * (Real.sqrt 2 : ℂ) =
          ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * M _ _ := by ring
      _ = 2 * M _ _ := by rw [hsq2]

/-- **Formalization note (Eq. 4.10)**: Eq. 4.10 in `conditionals_arXiv_v3.tex:1371`
(`arXiv:2102.01529v3`) prints a prefactor of $4$ instead of $2$ in
$\mathfrak{R}(X) = 2\,\mathrm{Tr}_{\mathcal{B}}(\nu X \nu)$ because
$\sqrt{\rho^{-1}} = \sqrt{2}\mathds{1}_2$ multiplies twice to $2$, not $4$ (the paper
subsequently uses the true factor $2$ in Eq. 4.11). Evaluating on $X = \mathds{1}_4$ gives
$\mathfrak{R}(\mathds{1}_4) = \mathds{1}_2 \ne 2\mathds{1}_2$. -/
theorem eprPetzRecoveryLin_paper_factor_four_false :
    eprPetzRecoveryLin (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ≠
      (4 : ℂ) • Matrix.partialTraceRight (eprDensity * 1 * eprDensity) := by
  intro h
  rw [eprPetzRecoveryLin_apply] at h
  have h00 := congrFun (congrFun h 0) 0
  have hidem : eprDensity * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * eprDensity =
      eprDensity := by
    rw [mul_one]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  rw [hidem, eprDensity_partialTraceRight] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-! ### Petz Comparison Channel `F'` and Pullback Comparisons (Eqs. 4.11–4.12) -/

/-- Precomposition $F'_{\mathrm{EPR}} := \mathfrak{R} \circ \iota_{\mathcal{B}}$ of the Petz
recovery map with $\iota_{\mathcal{B}}(B) = \mathds{1}_2 \otimes B$ (Example 4.8, Eq. 4.11). -/
noncomputable def eprPetzComparisonLin :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  eprPetzRecoveryLin.comp (iotaBLin (m := Fin 2) (n := Fin 2))

theorem eprPetzComparisonLin_def :
    eprPetzComparisonLin =
      eprPetzRecoveryLin.comp (iotaBLin (m := Fin 2) (n := Fin 2)) :=
  rfl

/-- **Example 4.8 (Petz comparison formula, Eq. 4.11)**:
$F'_{\mathrm{EPR}}(B) = \frac{\mathrm{Tr}(B)}{2} \mathds{1}_2$. -/
@[simp]
theorem eprPetzComparisonLin_apply (B : Matrix (Fin 2) (Fin 2) ℂ) :
    eprPetzComparisonLin B = ((B.trace / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [eprPetzComparisonLin_def, LinearMap.comp_apply, iotaBLin_apply, eprPetzRecoveryLin_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.kroneckerMap_apply,
      Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring

/-- **Example 4.8 (complete positivity of $F'_{\mathrm{EPR}}$, line 1381)**: unlike
$F_{\mathrm{EPR}}$, the Petz recovery composition $F'_{\mathrm{EPR}} = \mathfrak{R} \circ
\iota_{\mathcal{B}}$ is completely positive. -/
theorem eprPetzComparisonLin_isCompletelyPositiveMap :
    Matrix.IsCompletelyPositiveMap eprPetzComparisonLin := by
  have hρ_pos : (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℂ) < 1 / 2)
  have hR_cp : Matrix.IsCompletelyPositiveMap eprPetzRecoveryLin :=
    petzRecoveryLin_isCompletelyPositiveMap
      (iotaALin_isCompletelyPositiveMap (m := Fin 2) (n := Fin 2))
      hρ_pos eprDensity_posSemidef
  intro k X hX
  rw [eprPetzComparisonLin_def, Matrix.idTensorMap_comp, LinearMap.comp_apply]
  exact hR_cp k (iotaBLin_isCompletelyPositiveMap (m := Fin 2) (n := Fin 2) k hX)

/-- **Example 4.8 (unitality of $F'_{\mathrm{EPR}}$, line 1381)**: $F'_{\mathrm{EPR}}$ is
unital ($F'_{\mathrm{EPR}}(\mathds{1}_2) = \mathds{1}_2$), so it is CPU. -/
theorem eprPetzComparisonLin_unital :
    eprPetzComparisonLin 1 = 1 := by
  have hρ_pos : (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℂ) < 1 / 2)
  have hstate : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (eprDensity * iotaALin (m := Fin 2) (n := Fin 2) A).trace =
        ((((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A).trace := by
    intro A
    rw [iotaALin_apply, ← trace_partialTraceRight_mul, eprDensity_partialTraceRight]
  have hR1 : eprPetzRecoveryLin 1 = 1 :=
    petzRecoveryLin_unital (iotaALin (m := Fin 2) (n := Fin 2))
      hρ_pos eprDensity_posSemidef hstate
  rw [eprPetzComparisonLin_def, LinearMap.comp_apply, iotaBLin_one, hR1]

/-- **Example 4.8 (entanglement breaking property of $F'_{\mathrm{EPR}}$, line 1395)**: for any
auxiliary system $\mathcal{M}_k(\mathbb{C})$, $(\mathrm{id}_k \otimes F'_{\mathrm{EPR}})(X) =
\mathrm{Tr}_{\mathcal{B}}(X) \otimes \frac{1}{2}\mathds{1}_2$, so $F'_{\mathrm{EPR}}$ breaks
all entanglement. -/
theorem eprPetzComparisonLin_entanglementBreaking (k : Type*)
    (X : Matrix (k × Fin 2) (k × Fin 2) ℂ) :
    Matrix.idTensorMap k eprPetzComparisonLin X =
      Matrix.partialTraceRight X ⊗ₖ (((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, eprPetzComparisonLin_apply, Matrix.partialTraceRight_apply,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Example 4.8 (Alice-to-Bob spin-up pullback comparison, Eq. 4.12)**: on spin-up evidence
$\varphi(X) = X_{00}$, $F_{\mathrm{EPR}}$ predicts spin-down $(\varphi \circ F_{\mathrm{EPR}})(B)
= B_{11}$, whereas $F'_{\mathrm{EPR}}$ predicts the totally mixed state
$(\varphi \circ F'_{\mathrm{EPR}})(B) = \frac{\mathrm{Tr}(B)}{2}$. -/
theorem epr_spinUp_pullback_comparison (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (eprConditionalLin B) 0 0 = B 1 1 ∧
    (eprPetzComparisonLin B) 0 0 = B.trace / 2 := by
  refine ⟨?_, ?_⟩
  · rw [(eprConditionalLin_apply B).1]
    rfl
  · rw [eprPetzComparisonLin_apply]
    simp

/-- **Example 4.8 (general spin pullback comparison, line 1395)**: for any unit spinor
$\psi \in \mathbb{C}^2$ with $\psi_0^* \psi_0 + \psi_1^* \psi_1 = 1$, the orthogonal spinor
$\psi_\perp = (\psi_1^*, -\psi_0^*)$ is a unit vector orthogonal to $\psi$ such that
$\langle \psi, F_{\mathrm{EPR}}(B) \psi \rangle = \langle \psi_\perp, B \psi_\perp \rangle$
(opposite spin) whereas $\langle \psi, F'_{\mathrm{EPR}}(B) \psi \rangle = \frac{\mathrm{Tr}(B)}{2}$
(totally mixed state). -/
theorem epr_generalSpin_pullback_comparison (ψ : Fin 2 → ℂ)
    (hψ : star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 = 1)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    let ψ_perp : Fin 2 → ℂ := ![star (ψ 1), -star (ψ 0)]
    (star (ψ_perp 0) * ψ_perp 0 + star (ψ_perp 1) * ψ_perp 1 = 1) ∧
    (star (ψ 0) * ψ_perp 0 + star (ψ 1) * ψ_perp 1 = 0) ∧
    (dotProduct (star ψ) ((eprConditionalLin B).mulVec ψ) =
      dotProduct (star ψ_perp) (B.mulVec ψ_perp)) ∧
    (dotProduct (star ψ) ((eprPetzComparisonLin B).mulVec ψ) = B.trace / 2) := by
  intro ψ_perp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ψ_perp, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]
    linear_combination hψ
  · simp only [ψ_perp, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [(eprConditionalLin_apply B).1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      mat2_00, mat2_01, mat2_10, mat2_11, ψ_perp, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_neg, star_star]
    ring
  · rw [eprPetzComparisonLin_apply]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, mul_one, Pi.star_apply]
    calc
      star (ψ 0) * (B.trace / 2 * ψ 0 + 0 * ψ 1) +
          star (ψ 1) * (0 * ψ 0 + B.trace / 2 * ψ 1) =
          (star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1) * (B.trace / 2) := by ring
      _ = B.trace / 2 := by rw [hψ, one_mul]

end Papers.arxiv_2102_01529
