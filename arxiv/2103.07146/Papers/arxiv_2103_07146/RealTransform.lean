module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Sanda Lefteriu, "An
   efficient, memory-saving approach for the Loewner framework", arXiv:2103.07146 (v1),
   https://arxiv.org/abs/2103.07146. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07146.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Real Arithmetic Change of Basis and Squared Sylvester Theory (`arXiv:2103.07146v1`)

Formalization of the real-arithmetic Loewner change of basis, entrywise reality, squared Sylvester
equations, and `Odd&Even (Real)` Cauchy rank halving from Palitta and Lefteriu (*An efficient,
memory-saving approach for the Loewner framework*, `arXiv:2103.07146v1`,
`main.tex`) over standard Lean axioms:

1. Unitary change-of-basis matrices (Eq. (22)): `piBlock` and `realBasisMatrix`.
2. Real-transformed Loewner operators, determinant/unit invariance, joint entrywise reality of all
   eight Loewner matrices, complex/real Sylvester & shift equations, and transfer invariance.
3. Block skew-symmetry of `Λ_r`, squared diagonal identities, and existence/uniqueness for the
   squared Sylvester equations (Eq. (26), Eq. (27)).
4. Cauchy rank halving: complex rank `2 * m` versus real squared rank `m` for `Odd&Even (Real)`.
-/

public section

namespace Papers.arxiv_2103_07146

open scoped Matrix Kronecker

/-! ### 1. Unitary Change-of-Basis Matrices (`piBlock`, `realBasisMatrix`) -/

section ChangeOfBasis

/-- The `2 × 2` unitary change-of-basis block `(√2)⁻¹ • [[1, -I], [1, I]]`. -/
noncomputable def piBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else -Complex.I) else (if j = 0 then 1 else Complex.I)
/-- Definitional expansion of `piBlock`. -/
theorem piBlock_def : piBlock = (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else -Complex.I) else (if j = 0 then 1 else Complex.I) := by rfl
@[simp, grind =] theorem piBlock_apply (i j : Fin 2) : piBlock i j = (Real.sqrt 2 : ℂ)⁻¹ *
    if i = 0 then (if j = 0 then 1 else -Complex.I) else (if j = 0 then 1 else Complex.I) := by rfl

private lemma piBlock_conjTranspose_mul_diag_mul_self (a b : ℂ) :
    piBlockᴴ * Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then a else b) * piBlock =
      (2 : ℂ)⁻¹ • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then a + b else (-a + b) * Complex.I)
        else (if j = 0 then (a - b) * Complex.I else a + b) := by
  have hstar_s : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hstar_I : star Complex.I = -Complex.I := by simp
  have hs2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.conjTranspose_apply, piBlock_apply,
      star_neg, star_mul', star_one, hstar_s, hstar_I, h10, ↓reduceIte]
  · linear_combination (a + b) * hs2
  · linear_combination (-a + b) * Complex.I * hs2
  · linear_combination (a - b) * Complex.I * hs2
  · linear_combination -(a + b) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * Complex.I_mul_I +
      (a + b) * hs2

/-- Left unitarity `piBlockᴴ * piBlock = 1`. -/
@[simp] theorem piBlock_conjTranspose_mul_self : piBlockᴴ * piBlock = 1 := by
  have h := piBlock_conjTranspose_mul_diag_mul_self 1 1
  simp only [ite_self, show Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ)) = 1 from Matrix.diagonal_one,
    Matrix.mul_one] at h
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
/-- Right unitarity `piBlock * piBlockᴴ = 1`. -/
@[simp] theorem piBlock_mul_conjTranspose_self : piBlock * piBlockᴴ = 1 :=
  mul_eq_one_comm.mpr piBlock_conjTranspose_mul_self
/-- `piBlock` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem piBlock_mem_unitaryGroup : piBlock ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr piBlock_mul_conjTranspose_self
/-- `piBlock` is invertible in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_piBlock : IsUnit piBlock :=
  ⟨⟨piBlock, piBlockᴴ, piBlock_mul_conjTranspose_self, piBlock_conjTranspose_mul_self⟩, rfl⟩
/-- The inverse of `piBlock` is its conjugate transpose `piBlockᴴ`. -/
theorem piBlock_inv : piBlock⁻¹ = piBlockᴴ := Matrix.inv_eq_left_inv piBlock_conjTranspose_mul_self
/-- Swapping the two rows of `piBlock` conjugates every entry. -/
theorem piBlock_swap_apply (i j : Fin 2) :
    piBlock (if i = 0 then 1 else 0) j = star (piBlock i j) := by
      fin_cases i <;> fin_cases j <;> simp

/-- The `2m × 2m` block-diagonal unitary change-of-basis matrix `P = blkdiag(Π, …, Π)`. -/
noncomputable def realBasisMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j ↦ if i.1 / 2 = j.1 / 2 then
    piBlock ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩ else 0
/-- Definitional expansion of `realBasisMatrix`. -/
theorem realBasisMatrix_def (m : ℕ) : realBasisMatrix m = Matrix.of fun i j ↦
    if i.1 / 2 = j.1 / 2 then
      piBlock ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩ else 0 := by rfl
@[simp, grind =] theorem realBasisMatrix_apply (m : ℕ) (i j : Fin (2 * m)) :
    realBasisMatrix m i j = if i.1 / 2 = j.1 / 2 then
      piBlock ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩ else 0 := by rfl

private def finTwoMulEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m × Fin 2 where
  toFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩)
  invFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv := fun ⟨r, a⟩ ↦ by ext <;> dsimp <;> omega

/-- `realBasisMatrix m` belongs to `Matrix.unitaryGroup (Fin (2 * m)) ℂ`. -/
theorem realBasisMatrix_mem_unitaryGroup (m : ℕ) :
    realBasisMatrix m ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
  have heq : realBasisMatrix m = ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ piBlock).submatrix
      (finTwoMulEquiv m) (finTwoMulEquiv m) := by
    ext i j; simp only [realBasisMatrix_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      finTwoMulEquiv, Equiv.coe_fn_mk, Matrix.one_apply, Fin.ext_iff, ite_mul, one_mul, zero_mul]
  rw [heq, Matrix.submatrix_equiv_mem_unitary]
  exact Matrix.kronecker_mem_unitary (Submonoid.one_mem _) piBlock_mem_unitaryGroup
/-- Left unitarity `(realBasisMatrix m)ᴴ * realBasisMatrix m = 1`. -/
@[simp] theorem realBasisMatrix_conjTranspose_mul_self (m : ℕ) :
    (realBasisMatrix m)ᴴ * realBasisMatrix m = 1 :=
  (Unitary.mem_iff.mp (realBasisMatrix_mem_unitaryGroup m)).1
/-- Right unitarity `realBasisMatrix m * (realBasisMatrix m)ᴴ = 1`. -/
@[simp] theorem realBasisMatrix_mul_conjTranspose_self (m : ℕ) :
    realBasisMatrix m * (realBasisMatrix m)ᴴ = 1 :=
  (Unitary.mem_iff.mp (realBasisMatrix_mem_unitaryGroup m)).2
/-- `realBasisMatrix m` is invertible in `Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ`. -/
theorem isUnit_realBasisMatrix (m : ℕ) : IsUnit (realBasisMatrix m) :=
  ⟨⟨realBasisMatrix m, (realBasisMatrix m)ᴴ, realBasisMatrix_mul_conjTranspose_self m,
    realBasisMatrix_conjTranspose_mul_self m⟩, rfl⟩
/-- The inverse of `realBasisMatrix m` is its conjugate transpose `(realBasisMatrix m)ᴴ`. -/
theorem realBasisMatrix_inv (m : ℕ) : (realBasisMatrix m)⁻¹ = (realBasisMatrix m)ᴴ :=
  Matrix.inv_eq_left_inv (realBasisMatrix_conjTranspose_mul_self m)

/-- Permuting rows by `pairPerm m` conjugates every entry of `realBasisMatrix m`. -/
theorem realBasisMatrix_pairPerm_apply (m : ℕ) (i j : Fin (2 * m)) :
    realBasisMatrix m (pairPerm m i) j = star (realBasisMatrix m i j) := by
  have hval : (pairPerm m i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by rw [pairPerm_def]
  have hdiv : (pairPerm m i).1 / 2 = i.1 / 2 := by split_ifs at hval <;> omega
  have hmod : (⟨(pairPerm m i).1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) =
      if (⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 then 1 else 0 := by
    ext; by_cases h : i.1 % 2 = 0
    · simp [hval, h]; omega
    · simp [show (⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) ≠ 0 from
        fun e ↦ h (congr_arg Fin.val e), hval, h]; omega
  by_cases hij : i.1 / 2 = j.1 / 2
  · simp only [realBasisMatrix_apply, hdiv, hij, ↓reduceIte, hmod]; exact piBlock_swap_apply _ _
  · simp only [realBasisMatrix_apply, hdiv, hij, ↓reduceIte, star_zero]
/-- Matrix form `(realBasisMatrix m).submatrix (pairPerm m) id = (realBasisMatrix m).map star`. -/
theorem realBasisMatrix_submatrix_pairPerm (m : ℕ) :
    (realBasisMatrix m).submatrix (pairPerm m) id = (realBasisMatrix m).map star :=
  Matrix.ext fun i j ↦ realBasisMatrix_pairPerm_apply m i j
end ChangeOfBasis

/-! ### 2. Real-Transformed Operators, Entrywise Reality, and Realization Invariance -/

section RealTransformedOperators
/-- Unitary similarity transform `Pᴴ * A * P` in the basis `realBasisMatrix m`. -/
noncomputable def realConj (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (realBasisMatrix m)ᴴ * A * realBasisMatrix m
/-- Definitional expansion of `realConj`. -/
theorem realConj_def (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    realConj m A = (realBasisMatrix m)ᴴ * A * realBasisMatrix m := by rfl
@[simp, grind =] theorem realConj_zero (m : ℕ) :
    realConj m (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) = 0 := by simp [realConj_def]
/-- Subtraction preservation for `realConj m`. -/
theorem realConj_sub (m : ℕ) (A B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    realConj m (A - B) = realConj m A - realConj m B := by
  simp only [realConj_def, Matrix.mul_sub, Matrix.sub_mul]
/-- Scalar linearity of `realConj m`. -/
theorem realConj_smul (m : ℕ) (c : ℂ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    realConj m (c • A) = c • realConj m A := by
  simp only [realConj_def, Matrix.mul_smul, Matrix.smul_mul]
/-- Multiplicativity `realConj m (A * B) = realConj m A * realConj m B`. -/
theorem realConj_mul (m : ℕ) (A B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    realConj m (A * B) = realConj m A * realConj m B := by
  simp only [realConj_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (realBasisMatrix m), realBasisMatrix_mul_conjTranspose_self,
    Matrix.one_mul]
@[simp, grind =] theorem realConj_one (m : ℕ) :
    realConj m (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) = 1 := by
  rw [realConj_def, Matrix.mul_one, realBasisMatrix_conjTranspose_mul_self]
/-- Power preservation `realConj m A ^ n = realConj m (A ^ n)`. -/
theorem realConj_pow (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (n : ℕ) :
    realConj m A ^ n = realConj m (A ^ n) := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ih, realConj_mul]
/-- Determinant invariance `(realConj m A).det = A.det`. -/
theorem det_realConj (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    (realConj m A).det = A.det := by
  have h1 : ((realBasisMatrix m)ᴴ).det * (realBasisMatrix m).det = 1 := by
    rw [← Matrix.det_mul, realBasisMatrix_conjTranspose_mul_self, Matrix.det_one]
  rw [realConj_def, Matrix.det_mul, Matrix.det_mul, mul_right_comm, h1, one_mul]
/-- Invertibility invariance `IsUnit (realConj m A) ↔ IsUnit A`. -/
theorem isUnit_realConj_iff (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    IsUnit (realConj m A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_realConj]
/-- Unconditional nonsingular-inverse compatibility `(realConj m A)⁻¹ = realConj m A⁻¹`. -/
theorem realConj_inv (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    (realConj m A)⁻¹ = realConj m A⁻¹ := by
  by_cases hdet : IsUnit A.det
  · exact Matrix.inv_eq_right_inv
      (by rw [← realConj_mul, Matrix.mul_nonsing_inv A hdet, realConj_one])
  · have hdet' : ¬ IsUnit (realConj m A).det := by rwa [det_realConj]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet', Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      realConj_zero]
/-- Left change-of-basis transform `Pᴴ * B` on a `2m × κ` complex matrix `B`. -/
noncomputable def realLeft (m : ℕ) {κ : Type*} (B : Matrix (Fin (2 * m)) κ ℂ) :
    Matrix (Fin (2 * m)) κ ℂ := (realBasisMatrix m)ᴴ * B
/-- Definitional expansion of `realLeft`. -/
theorem realLeft_def (m : ℕ) {κ : Type*} (B : Matrix (Fin (2 * m)) κ ℂ) :
    realLeft m B = (realBasisMatrix m)ᴴ * B := by rfl
/-- Right change-of-basis transform `C * P` on a `κ × 2m` complex matrix `C`. -/
noncomputable def realRight (m : ℕ) {κ : Type*} (C : Matrix κ (Fin (2 * m)) ℂ) :
    Matrix κ (Fin (2 * m)) ℂ := C * realBasisMatrix m
/-- Definitional expansion of `realRight`. -/
theorem realRight_def (m : ℕ) {κ : Type*} (C : Matrix κ (Fin (2 * m)) ℂ) :
    realRight m C = C * realBasisMatrix m := by rfl
/-- Outer-product compatibility `realLeft m B * realRight m C = realConj m (B * C)`. -/
theorem realLeft_mul_realRight (m : ℕ) {κ : Type*} [Fintype κ]
    (B : Matrix (Fin (2 * m)) κ ℂ) (C : Matrix κ (Fin (2 * m)) ℂ) :
    realLeft m B * realRight m C = realConj m (B * C) := by
  simp only [realLeft_def, realRight_def, realConj_def, Matrix.mul_assoc]
/-- Genuine `Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ` extraction of `realConj m A` via `Complex.re`. -/
noncomputable def realConjRe (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (realConj m A).map Complex.re
/-- Definitional expansion of `realConjRe`. -/
theorem realConjRe_def (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    realConjRe m A = (realConj m A).map Complex.re := by rfl
@[simp, grind =] theorem realConjRe_apply (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (i j : Fin (2 * m)) : realConjRe m A i j = (realConj m A i j).re := by rfl
/-- Genuine `Matrix (Fin (2 * m)) κ ℝ` extraction of `realLeft m B` via `Complex.re`. -/
noncomputable def realLeftRe (m : ℕ) {κ : Type*} (B : Matrix (Fin (2 * m)) κ ℂ) :
    Matrix (Fin (2 * m)) κ ℝ := (realLeft m B).map Complex.re
/-- Definitional expansion of `realLeftRe`. -/
theorem realLeftRe_def (m : ℕ) {κ : Type*} (B : Matrix (Fin (2 * m)) κ ℂ) :
    realLeftRe m B = (realLeft m B).map Complex.re := by rfl
@[simp, grind =] theorem realLeftRe_apply (m : ℕ) {κ : Type*} (B : Matrix (Fin (2 * m)) κ ℂ)
    (i : Fin (2 * m)) (j : κ) : realLeftRe m B i j = (realLeft m B i j).re := by rfl
/-- Genuine `Matrix κ (Fin (2 * m)) ℝ` extraction of `realRight m C` via `Complex.re`. -/
noncomputable def realRightRe (m : ℕ) {κ : Type*} (C : Matrix κ (Fin (2 * m)) ℂ) :
    Matrix κ (Fin (2 * m)) ℝ := (realRight m C).map Complex.re
/-- Definitional expansion of `realRightRe`. -/
theorem realRightRe_def (m : ℕ) {κ : Type*} (C : Matrix κ (Fin (2 * m)) ℂ) :
    realRightRe m C = (realRight m C).map Complex.re := by rfl
@[simp, grind =] theorem realRightRe_apply (m : ℕ) {κ : Type*} (C : Matrix κ (Fin (2 * m)) ℂ)
    (i : κ) (j : Fin (2 * m)) : realRightRe m C i j = (realRight m C i j).re := by rfl

private lemma map_star_mul {α β γ : Type*} [Fintype β] (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) :
    (X * Y).map star = X.map star * Y.map star := by
  ext i k; simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
private lemma map_star_conjTranspose_realBasisMatrix (m : ℕ) :
    ((realBasisMatrix m)ᴴ).map star = (realBasisMatrix m)ᴴ.submatrix id (pairPerm m) := by
  ext i h; change star (star (realBasisMatrix m h i)) = star (realBasisMatrix m (pairPerm m h) i)
  rw [realBasisMatrix_pairPerm_apply, star_star]
private lemma im_eq_zero_of_map_star_eq {α β : Type*} {M : Matrix α β ℂ}
    (hM : M.map star = M) (i : α) (j : β) : (M i j).im = 0 :=
  Complex.conj_eq_iff_im.mp (congr_fun (congr_fun hM i) j)
private lemma map_ofReal_re_of_map_star_eq {α β : Type*} {M : Matrix α β ℂ}
    (hM : M.map star = M) : (M.map Complex.re).map Complex.ofReal = M :=
  Matrix.ext fun i j ↦ Complex.conj_eq_iff_re.mp (congr_fun (congr_fun hM i) j)

/-- **Entrywise reality of `realConj m A`** under conjugate-pair symmetry via `pairPerm m`. -/
theorem map_star_realConj_eq_self {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hA : ∀ h k, A (pairPerm m h) (pairPerm m k) = star (A h k)) :
    (realConj m A).map star = realConj m A := by
  have hAm : A.map star = A.submatrix (pairPerm m) (pairPerm m) :=
    Matrix.ext fun h k ↦ (hA h k).symm
  rw [realConj_def, map_star_mul, map_star_mul, map_star_conjTranspose_realBasisMatrix, hAm,
    ← realBasisMatrix_submatrix_pairPerm, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]; rfl
/-- Vanishing imaginary parts of `realConj m A` under conjugate-pair symmetry. -/
theorem im_realConj_apply_eq_zero {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hA : ∀ h k, A (pairPerm m h) (pairPerm m k) = star (A h k)) (i j : Fin (2 * m)) :
    (realConj m A i j).im = 0 := im_eq_zero_of_map_star_eq (map_star_realConj_eq_self hA) i j
/-- Exact reconstruction `(realConjRe m A).map Complex.ofReal = realConj m A`. -/
theorem map_ofReal_realConjRe_eq_realConj {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hA : ∀ h k, A (pairPerm m h) (pairPerm m k) = star (A h k)) :
    (realConjRe m A).map Complex.ofReal = realConj m A :=
  map_ofReal_re_of_map_star_eq (map_star_realConj_eq_self hA)
/-- Invertibility equivalence `IsUnit (realConjRe m A) ↔ IsUnit A` under conjugate-pair symmetry
`∀ h k, A (pairPerm m h) (pairPerm m k) = star (A h k)`. -/
theorem isUnit_realConjRe_iff {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hA : ∀ h k, A (pairPerm m h) (pairPerm m k) = star (A h k)) :
    IsUnit (realConjRe m A) ↔ IsUnit A := by
  have hdet : ((realConjRe m A).det : ℂ) = A.det := by
    have hmap : ((realConjRe m A).map Complex.ofRealHom).det = ((realConjRe m A).det : ℂ) :=
      (Complex.ofRealHom.map_det (realConjRe m A)).symm
    rw [← hmap, ← det_realConj m A, ← map_ofReal_realConjRe_eq_realConj hA]; rfl
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← hdet,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
/-- **Entrywise reality of `realLeft m B`** under row conjugate-pair symmetry via `pairPerm m`. -/
theorem map_star_realLeft_eq_self {m : ℕ} {κ : Type*} {B : Matrix (Fin (2 * m)) κ ℂ}
    (hB : ∀ h j, B (pairPerm m h) j = star (B h j)) :
    (realLeft m B).map star = realLeft m B := by
  have hBm : B.map star = B.submatrix (pairPerm m) id := Matrix.ext fun h j ↦ (hB h j).symm
  rw [realLeft_def, map_star_mul, map_star_conjTranspose_realBasisMatrix, hBm,
    Matrix.submatrix_mul_equiv]; rfl
/-- Vanishing imaginary parts of `realLeft m B` under row conjugate-pair symmetry. -/
theorem im_realLeft_apply_eq_zero {m : ℕ} {κ : Type*} {B : Matrix (Fin (2 * m)) κ ℂ}
    (hB : ∀ h j, B (pairPerm m h) j = star (B h j)) (i : Fin (2 * m)) (j : κ) :
    (realLeft m B i j).im = 0 := im_eq_zero_of_map_star_eq (map_star_realLeft_eq_self hB) i j
/-- Exact reconstruction `(realLeftRe m B).map Complex.ofReal = realLeft m B`. -/
theorem map_ofReal_realLeftRe_eq_realLeft {m : ℕ} {κ : Type*} {B : Matrix (Fin (2 * m)) κ ℂ}
    (hB : ∀ h j, B (pairPerm m h) j = star (B h j)) :
    (realLeftRe m B).map Complex.ofReal = realLeft m B :=
  map_ofReal_re_of_map_star_eq (map_star_realLeft_eq_self hB)
/-- **Entrywise reality of `realRight m C`** under column conjugate-pair symmetry via `pairPerm m`.
-/
theorem map_star_realRight_eq_self {m : ℕ} {κ : Type*} {C : Matrix κ (Fin (2 * m)) ℂ}
    (hC : ∀ i k, C i (pairPerm m k) = star (C i k)) :
    (realRight m C).map star = realRight m C := by
  have hCm : C.map star = C.submatrix id (pairPerm m) := Matrix.ext fun i k ↦ (hC i k).symm
  rw [realRight_def, map_star_mul, hCm, ← realBasisMatrix_submatrix_pairPerm,
    Matrix.submatrix_mul_equiv]; rfl
/-- Vanishing imaginary parts of `realRight m C` under column conjugate-pair symmetry. -/
theorem im_realRight_apply_eq_zero {m : ℕ} {κ : Type*} {C : Matrix κ (Fin (2 * m)) ℂ}
    (hC : ∀ i k, C i (pairPerm m k) = star (C i k)) (i : κ) (j : Fin (2 * m)) :
    (realRight m C i j).im = 0 := im_eq_zero_of_map_star_eq (map_star_realRight_eq_self hC) i j
/-- Exact reconstruction `(realRightRe m C).map Complex.ofReal = realRight m C`. -/
theorem map_ofReal_realRightRe_eq_realRight {m : ℕ} {κ : Type*} {C : Matrix κ (Fin (2 * m)) ℂ}
    (hC : ∀ i k, C i (pairPerm m k) = star (C i k)) :
    (realRightRe m C).map Complex.ofReal = realRight m C :=
  map_ofReal_re_of_map_star_eq (map_star_realRight_eq_self hC)
end RealTransformedOperators

section ConjugatePairLoewnerData
/-- Conjugate-pair symmetry of `Matrix.diagonal d` under `pairPerm m`. -/
theorem diagonal_pairPerm_apply {m : ℕ} {d : Fin (2 * m) → ℂ}
    (hd : ∀ k, d (pairPerm m k) = star (d k)) (h k : Fin (2 * m)) :
    Matrix.diagonal d (pairPerm m h) (pairPerm m k) = star (Matrix.diagonal d h k) := by
  by_cases hhk : h = k
  · subst hhk; simp [hd]
  · rw [Matrix.diagonal_apply_ne _ (fun e ↦ hhk ((pairPerm m).injective e)),
      Matrix.diagonal_apply_ne _ hhk, star_zero]
/-- Forward conjugate-pair symmetry of `oddEvenRightFreq ω` under `pairPerm m`. -/
theorem oddEvenRightFreq_pairPerm {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    oddEvenRightFreq ω (pairPerm m k) = star (oddEvenRightFreq ω k) := by
  rw [← star_oddEvenRightFreq_pairPerm ω k, star_star]
/-- Forward conjugate-pair symmetry of `oddEvenLeftFreq ω` under `pairPerm m`. -/
theorem oddEvenLeftFreq_pairPerm {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    oddEvenLeftFreq ω (pairPerm m h) = star (oddEvenLeftFreq ω h) := by
  rw [← star_oddEvenLeftFreq_pairPerm ω h, star_star]
/-- Column conjugate-pair symmetry of `rightTangentialVal H lam R` when
`∀ s, H (star s) = (H s).map star`. -/
theorem rightTangentialVal_pairPerm {m : ℕ} {κ_p κ_q : Type*} [Fintype κ_q]
    {H : ℂ → Matrix κ_p κ_q ℂ} {lam : Fin (2 * m) → ℂ} {R : Matrix κ_q (Fin (2 * m)) ℂ}
    (hH : ∀ s, H (star s) = (H s).map star) (hlam : ∀ k, lam (pairPerm m k) = star (lam k))
    (hR : ∀ j k, R j (pairPerm m k) = star (R j k)) (i : κ_p) (k : Fin (2 * m)) :
    rightTangentialVal H lam R i (pairPerm m k) = star (rightTangentialVal H lam R i k) := by
  have h1 : star (lam (pairPerm m k)) = lam k := by rw [hlam k, star_star]
  have h2 : star (R.col (pairPerm m k)) = R.col k := funext fun j ↦ by
    change star (R j (pairPerm m k)) = R j k; rw [hR j k, star_star]
  rw [← star_rightTangentialVal_pairPerm hH h1 h2 i, star_star]
/-- Row conjugate-pair symmetry of `leftTangentialVal H mu L` when
`∀ s, H (star s) = (H s).map star`. -/
theorem leftTangentialVal_pairPerm {m : ℕ} {κ_p κ_q : Type*} [Fintype κ_p]
    {H : ℂ → Matrix κ_p κ_q ℂ} {mu : Fin (2 * m) → ℂ} {L : Matrix (Fin (2 * m)) κ_p ℂ}
    (hH : ∀ s, H (star s) = (H s).map star) (hmu : ∀ h, mu (pairPerm m h) = star (mu h))
    (hL : ∀ h i, L (pairPerm m h) i = star (L h i)) (h : Fin (2 * m)) (j : κ_q) :
    leftTangentialVal H mu L (pairPerm m h) j = star (leftTangentialVal H mu L h j) := by
  have h1 : star (mu (pairPerm m h)) = mu h := by rw [hmu h, star_star]
  have h2 : star (L.row (pairPerm m h)) = L.row h := funext fun i ↦ by
    change star (L (pairPerm m h) i) = L h i; rw [hL h i, star_star]
  rw [← star_leftTangentialVal_pairPerm hH h1 h2 j, star_star]
end ConjugatePairLoewnerData

section TransformedSylvesterAndTransfer

private lemma eq_of_map_ofReal_eq {α β : Type*} {A B : Matrix α β ℝ}
    (h : A.map Complex.ofReal = B.map Complex.ofReal) : A = B :=
  Matrix.ext fun i j ↦ Complex.ofReal_injective (congr_fun (congr_fun h i) j)
private lemma map_ofReal_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i k; simp [Matrix.mul_apply]
private lemma map_ofReal_sub {α β : Type*} (A B : Matrix α β ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by ext i j; simp
private lemma map_ofReal_smul {α β : Type*} (s : ℝ) (A : Matrix α β ℝ) :
    (s • A).map Complex.ofReal = (s : ℂ) • A.map Complex.ofReal := by ext i j; simp
private lemma map_ofReal_inv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (A⁻¹).map Complex.ofReal = (A.map Complex.ofReal)⁻¹ := by
  by_cases hdet : IsUnit A.det
  · symm; apply Matrix.inv_eq_right_inv; rw [← map_ofReal_mul, Matrix.mul_nonsing_inv A hdet]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hdet' : ¬ IsUnit (A.map Complex.ofReal).det := by
      rw [show (A.map Complex.ofReal).det = (A.det : ℂ) from (Complex.ofRealHom.map_det A).symm]
      simpa [isUnit_iff_ne_zero] using hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.nonsing_inv_apply_not_isUnit _ hdet']
    ext i j; simp

section ComplexTransformedEquations
variable {m : ℕ} {κ_q κ_p : Type*} [Fintype κ_q] [Fintype κ_p] {mu lam : Fin (2 * m) → ℂ}
  (hdisj : ∀ h k, mu h ≠ lam k) (V : Matrix (Fin (2 * m)) κ_q ℂ) (R : Matrix κ_q (Fin (2 * m)) ℂ)
  (L : Matrix (Fin (2 * m)) κ_p ℂ) (W : Matrix κ_p (Fin (2 * m)) ℂ)
include hdisj
/-- Transformed Loewner Sylvester equation over `ℂ`. -/
theorem sylvester_realConj_loewnerMatrix :
    realConj m (Matrix.diagonal mu) * realConj m (loewnerMatrix mu lam V R L W) -
        realConj m (loewnerMatrix mu lam V R L W) * realConj m (Matrix.diagonal lam) =
      realLeft m V * realRight m R - realLeft m L * realRight m W := by
  rw [← realConj_mul, ← realConj_mul, ← realConj_sub, sylvester_loewnerMatrix hdisj V R L W,
    realConj_sub, realLeft_mul_realRight, realLeft_mul_realRight]
/-- Transformed shifted Loewner Sylvester equation over `ℂ`. -/
theorem sylvester_realConj_shiftedLoewnerMatrix :
    realConj m (Matrix.diagonal mu) * realConj m (shiftedLoewnerMatrix mu lam V R L W) -
        realConj m (shiftedLoewnerMatrix mu lam V R L W) * realConj m (Matrix.diagonal lam) =
      realConj m (Matrix.diagonal mu) * realLeft m V * realRight m R -
        realLeft m L * realRight m W * realConj m (Matrix.diagonal lam) := by
  rw [← realConj_mul, ← realConj_mul, ← realConj_sub, sylvester_shiftedLoewnerMatrix hdisj V R L W,
    realConj_sub, Matrix.mul_assoc (realConj m (Matrix.diagonal mu)), realLeft_mul_realRight,
    realLeft_mul_realRight, ← realConj_mul, ← realConj_mul, Matrix.mul_assoc]
/-- First transformed shift relation over `ℂ`: `𝕊_r - 𝕃_r * Λ_r = V_r * R_r`. -/
theorem realConj_shiftedLoewnerMatrix_sub_mul :
    realConj m (shiftedLoewnerMatrix mu lam V R L W) -
        realConj m (loewnerMatrix mu lam V R L W) * realConj m (Matrix.diagonal lam) =
      realLeft m V * realRight m R := by
  rw [← realConj_mul, ← realConj_sub, shiftedLoewnerMatrix_sub_mul_diagonal hdisj V R L W,
    realLeft_mul_realRight]
/-- Second transformed shift relation over `ℂ`: `𝕊_r - M_r * 𝕃_r = L_r * W_r`. -/
theorem realConj_shiftedLoewnerMatrix_sub_left_mul :
    realConj m (shiftedLoewnerMatrix mu lam V R L W) -
        realConj m (Matrix.diagonal mu) * realConj m (loewnerMatrix mu lam V R L W) =
      realLeft m L * realRight m W := by
  rw [← realConj_mul, ← realConj_sub, shiftedLoewnerMatrix_sub_diagonal_mul hdisj V R L W,
    realLeft_mul_realRight]
end ComplexTransformedEquations

section LoewnerSystemSymmetry
variable {m : ℕ} {κ_q κ_p : Type*} [Fintype κ_q] [Fintype κ_p] {mu lam : Fin (2 * m) → ℂ}
  {V : Matrix (Fin (2 * m)) κ_q ℂ} {R : Matrix κ_q (Fin (2 * m)) ℂ}
  {L : Matrix (Fin (2 * m)) κ_p ℂ} {W : Matrix κ_p (Fin (2 * m)) ℂ}
  (hdisj : ∀ h k, mu h ≠ lam k)
  (hmu : ∀ h, mu (pairPerm m h) = star (mu h)) (hlam : ∀ k, lam (pairPerm m k) = star (lam k))
  (hV : ∀ h j, V (pairPerm m h) j = star (V h j)) (hR : ∀ j k, R j (pairPerm m k) = star (R j k))
  (hL : ∀ h i, L (pairPerm m h) i = star (L h i)) (hW : ∀ i k, W i (pairPerm m k) = star (W i k))

section PairPermEntrywise
include hmu hlam hV hR hL hW
/-- Conjugate-pair symmetry of `loewnerMatrix mu lam V R L W` under `pairPerm m`. -/
theorem loewnerMatrix_pairPerm_apply (h k : Fin (2 * m)) :
    loewnerMatrix mu lam V R L W (pairPerm m h) (pairPerm m k) =
      star (loewnerMatrix mu lam V R L W h k) := by
  simp only [loewnerMatrix_apply, Matrix.mul_apply, hmu h, hlam k, hV h, hR _ k, hL h, hW _ k,
    star_div₀, star_sub, star_sum, star_mul']
/-- Conjugate-pair symmetry of `shiftedLoewnerMatrix mu lam V R L W` under `pairPerm m`. -/
theorem shiftedLoewnerMatrix_pairPerm_apply (h k : Fin (2 * m)) :
    shiftedLoewnerMatrix mu lam V R L W (pairPerm m h) (pairPerm m k) =
      star (shiftedLoewnerMatrix mu lam V R L W h k) := by
  simp only [shiftedLoewnerMatrix_apply, Matrix.mul_apply, hmu h, hlam k, hV h, hR _ k, hL h,
    hW _ k, star_div₀, star_sub, star_sum, star_mul']
/-- **Joint entrywise reality of all eight transformed Loewner matrices** (`Λ_r`, `M_r`, `L_r`,
`V_r`, `R_r`, `W_r`, `𝕃_r`, `𝕊_r`) under conjugate-pair symmetry of `(mu, lam, V, R, L, W)`. -/
theorem real_entries_all_eight_loewner_matrices :
    (realConjRe m (Matrix.diagonal lam)).map Complex.ofReal = realConj m (Matrix.diagonal lam) ∧
      (realConjRe m (Matrix.diagonal mu)).map Complex.ofReal = realConj m (Matrix.diagonal mu) ∧
      (realLeftRe m L).map Complex.ofReal = realLeft m L ∧
      (realLeftRe m V).map Complex.ofReal = realLeft m V ∧
      (realRightRe m R).map Complex.ofReal = realRight m R ∧
      (realRightRe m W).map Complex.ofReal = realRight m W ∧
      (realConjRe m (loewnerMatrix mu lam V R L W)).map Complex.ofReal =
        realConj m (loewnerMatrix mu lam V R L W) ∧
      (realConjRe m (shiftedLoewnerMatrix mu lam V R L W)).map Complex.ofReal =
        realConj m (shiftedLoewnerMatrix mu lam V R L W) :=
  ⟨map_ofReal_realConjRe_eq_realConj (diagonal_pairPerm_apply hlam),
    map_ofReal_realConjRe_eq_realConj (diagonal_pairPerm_apply hmu),
    map_ofReal_realLeftRe_eq_realLeft hL, map_ofReal_realLeftRe_eq_realLeft hV,
    map_ofReal_realRightRe_eq_realRight hR, map_ofReal_realRightRe_eq_realRight hW,
    map_ofReal_realConjRe_eq_realConj (loewnerMatrix_pairPerm_apply hmu hlam hV hR hL hW),
    map_ofReal_realConjRe_eq_realConj (shiftedLoewnerMatrix_pairPerm_apply hmu hlam hV hR hL hW)⟩

section RealExtractedEquations
include hdisj
/-- **Sylvester equation in `Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ`** for `𝕃_r`. -/
theorem sylvester_realConjRe_loewnerMatrix :
    realConjRe m (Matrix.diagonal mu) * realConjRe m (loewnerMatrix mu lam V R L W) -
        realConjRe m (loewnerMatrix mu lam V R L W) * realConjRe m (Matrix.diagonal lam) =
      realLeftRe m V * realRightRe m R - realLeftRe m L * realRightRe m W := by
  obtain ⟨hΛ, hM, hLr, hVr, hRr, hWr, hLL, _⟩ :=
    real_entries_all_eight_loewner_matrices hmu hlam hV hR hL hW
  apply eq_of_map_ofReal_eq; simp only [map_ofReal_sub, map_ofReal_mul, hM, hLL, hΛ, hVr, hRr,
    hLr, hWr]; exact sylvester_realConj_loewnerMatrix hdisj V R L W
/-- **Sylvester equation in `Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ`** for `𝕊_r`. -/
theorem sylvester_realConjRe_shiftedLoewnerMatrix :
    realConjRe m (Matrix.diagonal mu) * realConjRe m (shiftedLoewnerMatrix mu lam V R L W) -
        realConjRe m (shiftedLoewnerMatrix mu lam V R L W) * realConjRe m (Matrix.diagonal lam) =
      realConjRe m (Matrix.diagonal mu) * realLeftRe m V * realRightRe m R -
        realLeftRe m L * realRightRe m W * realConjRe m (Matrix.diagonal lam) := by
  obtain ⟨hΛ, hM, hLr, hVr, hRr, hWr, _, hSL⟩ :=
    real_entries_all_eight_loewner_matrices hmu hlam hV hR hL hW
  apply eq_of_map_ofReal_eq; simp only [map_ofReal_sub, map_ofReal_mul, hM, hSL, hΛ, hVr, hRr,
    hLr, hWr]; exact sylvester_realConj_shiftedLoewnerMatrix hdisj V R L W
/-- **First shift relation in `Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ`**. -/
theorem realConjRe_shiftedLoewnerMatrix_sub_mul :
    realConjRe m (shiftedLoewnerMatrix mu lam V R L W) -
        realConjRe m (loewnerMatrix mu lam V R L W) * realConjRe m (Matrix.diagonal lam) =
      realLeftRe m V * realRightRe m R := by
  obtain ⟨hΛ, _, _, hVr, hRr, _, hLL, hSL⟩ :=
    real_entries_all_eight_loewner_matrices hmu hlam hV hR hL hW
  apply eq_of_map_ofReal_eq; simp only [map_ofReal_sub, map_ofReal_mul, hSL, hLL, hΛ, hVr, hRr]
  exact realConj_shiftedLoewnerMatrix_sub_mul hdisj V R L W
/-- **Second shift relation in `Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ`**. -/
theorem realConjRe_shiftedLoewnerMatrix_sub_left_mul :
    realConjRe m (shiftedLoewnerMatrix mu lam V R L W) -
        realConjRe m (Matrix.diagonal mu) * realConjRe m (loewnerMatrix mu lam V R L W) =
      realLeftRe m L * realRightRe m W := by
  obtain ⟨_, hM, hLr, _, _, hWr, hLL, hSL⟩ :=
    real_entries_all_eight_loewner_matrices hmu hlam hV hR hL hW
  apply eq_of_map_ofReal_eq; simp only [map_ofReal_sub, map_ofReal_mul, hSL, hM, hLL, hLr, hWr]
  exact realConj_shiftedLoewnerMatrix_sub_left_mul hdisj V R L W
end RealExtractedEquations
end PairPermEntrywise
end LoewnerSystemSymmetry

/-- **Invariance of `loewnerTransfer` under the real change of basis** for all `s : ℂ`. -/
@[simp] theorem loewnerTransfer_realConj (m : ℕ) {κ_p κ_q : Type*}
    (L_mat S_mat : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (V : Matrix (Fin (2 * m)) κ_q ℂ) (W : Matrix κ_p (Fin (2 * m)) ℂ) (s : ℂ) :
    loewnerTransfer (realConj m L_mat) (realConj m S_mat) (realLeft m V) (realRight m W) s =
      loewnerTransfer L_mat S_mat V W s := by
  rw [loewnerTransfer_def, loewnerTransfer_def, ← realConj_smul, ← realConj_sub, realConj_inv]
  simp only [realRight_def, realConj_def, realLeft_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (realBasisMatrix m), realBasisMatrix_mul_conjTranspose_self,
    Matrix.one_mul, ← Matrix.mul_assoc (realBasisMatrix m),
    realBasisMatrix_mul_conjTranspose_self, Matrix.one_mul]

section TransferRe
variable {m : ℕ} {κ_p κ_q : Type*} {L_mat S_mat : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
  {V : Matrix (Fin (2 * m)) κ_q ℂ} {W : Matrix κ_p (Fin (2 * m)) ℂ}
  (hL_mat : ∀ h k, L_mat (pairPerm m h) (pairPerm m k) = star (L_mat h k))
  (hS_mat : ∀ h k, S_mat (pairPerm m h) (pairPerm m k) = star (S_mat h k))
  (hV : ∀ h j, V (pairPerm m h) j = star (V h j)) (hW : ∀ i k, W i (pairPerm m k) = star (W i k))
include hL_mat hS_mat hV hW
/-- **Complex-frequency transfer-function invariance of the `ℝ`-valued realization**. -/
theorem loewnerTransfer_map_ofReal_realConjRe (s : ℂ) :
    loewnerTransfer ((realConjRe m L_mat).map Complex.ofReal)
        ((realConjRe m S_mat).map Complex.ofReal) ((realLeftRe m V).map Complex.ofReal)
        ((realRightRe m W).map Complex.ofReal) s = loewnerTransfer L_mat S_mat V W s := by
  rw [map_ofReal_realConjRe_eq_realConj hL_mat, map_ofReal_realConjRe_eq_realConj hS_mat,
    map_ofReal_realLeftRe_eq_realLeft hV, map_ofReal_realRightRe_eq_realRight hW,
    loewnerTransfer_realConj]
/-- **Real-frequency transfer-function compatibility** in `Matrix κ_p κ_q ℝ`. -/
theorem map_ofReal_loewnerTransfer_realConjRe (s : ℝ) :
    (loewnerTransfer (realConjRe m L_mat) (realConjRe m S_mat)
        (realLeftRe m V) (realRightRe m W) s).map Complex.ofReal =
      loewnerTransfer L_mat S_mat V W (s : ℂ) := by
  rw [loewnerTransfer_def, map_ofReal_mul, map_ofReal_mul, map_ofReal_inv, map_ofReal_sub,
    map_ofReal_smul, ← loewnerTransfer_def,
    loewnerTransfer_map_ofReal_realConjRe hL_mat hS_mat hV hW]
end TransferRe
end TransformedSylvesterAndTransfer

/-! ### 3. Block Skew-Symmetry, Diagonal Squares, and Squared Sylvester Equations -/

section DiagonalSquaresAndSquaredSylvester

/-- Conjugating `diag(I * ω, -I * ω)` by `piBlock` yields `[[0, ω], [-ω, 0]]`. -/
theorem piBlock_conjTranspose_mul_diagonal_mul_piBlock (ω : ℝ) :
    piBlockᴴ * Matrix.diagonal (fun i : Fin 2 ↦
      if i = 0 then Complex.I * (ω : ℂ) else -Complex.I * (ω : ℂ)) * piBlock =
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (ω : ℂ) else if i = 1 ∧ j = 0 then -(ω : ℂ) else 0 := by
  rw [piBlock_conjTranspose_mul_diag_mul_self]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul]
  · linear_combination -(ω : ℂ) * Complex.I_mul_I
  · linear_combination (ω : ℂ) * Complex.I_mul_I

/-- The `(0, 1)` off-diagonal entry of `realConj m (Matrix.diagonal (oddEvenRightFreq ω))` equals
`ω 0` whenever `0 < m`. -/
theorem realConj_diagonal_oddEvenRightFreq_zero_one {m : ℕ} (hm : 0 < m)
    (ω : Fin (2 * m) → ℝ) :
    realConj m (Matrix.diagonal (oddEvenRightFreq ω)) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      (ω ⟨0, by omega⟩ : ℂ) := by
  let i0 : Fin (2 * m) := ⟨0, by omega⟩; let i1 : Fin (2 * m) := ⟨1, by omega⟩
  change realConj m (Matrix.diagonal (oddEvenRightFreq ω)) i0 i1 = (ω i0 : ℂ)
  rw [realConj_def, Matrix.mul_apply, ← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _),
    Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega)]
  · have hblk := congr_fun (congr_fun (piBlock_conjTranspose_mul_diagonal_mul_piBlock (ω i0)) 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hblk
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, and_self, ↓reduceIte] at hblk
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, show oddEvenRightFreq ω i0 = Complex.I * (ω i0 : ℂ) by
        simpa [i0] using oddEvenRightFreq_two_mul hm ω,
      show oddEvenRightFreq ω i1 = -Complex.I * (ω i0 : ℂ) by
        simpa [i0, i1] using oddEvenRightFreq_two_mul_add_one hm ω]
    simpa [i0, i1, realBasisMatrix_apply, show (⟨0, Nat.mod_lt 0 two_pos⟩ : Fin 2) = 0 from rfl,
      show (⟨1, Nat.mod_lt 1 two_pos⟩ : Fin 2) = 1 from rfl] using hblk
  · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hk1 : k.1 ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
    simp [realBasisMatrix_apply, show k.1 / 2 ≠ i1.1 / 2 by dsimp [i1]; omega]

/-- Witness that `Λ_r = realConj m (Matrix.diagonal (oddEvenRightFreq ω))` is **not diagonal**
whenever `0 < m` and `ω 0 ≠ 0`. -/
theorem exists_offDiag_ne_zero_realConj_oddEvenRightFreq {m : ℕ} (hm : 0 < m)
    {ω : Fin (2 * m) → ℝ} (hω : ω ⟨0, by omega⟩ ≠ 0) :
    ∃ i j : Fin (2 * m), i ≠ j ∧ realConj m (Matrix.diagonal (oddEvenRightFreq ω)) i j ≠ 0 :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, by
    rw [realConj_diagonal_oddEvenRightFreq_zero_one hm ω]; exact Complex.ofReal_ne_zero.mpr hω⟩

/-- Real squared right-frequency vector `[-ω_1², -ω_1², …, -ω_{2m-1}², -ω_{2m-1}²]`. -/
def oddEvenRealRightSq {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) : ℝ :=
  -(ω ⟨2 * (k.1 / 2), by omega⟩ ^ 2)
/-- Definitional formula for `oddEvenRealRightSq`. -/
theorem oddEvenRealRightSq_def {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    oddEvenRealRightSq ω k = -(ω ⟨2 * (k.1 / 2), by omega⟩ ^ 2) := by rfl
/-- Real squared left-frequency vector `[-ω_2², -ω_2², …, -ω_{2m}², -ω_{2m}²]`. -/
def oddEvenRealLeftSq {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) : ℝ :=
  -(ω ⟨2 * (h.1 / 2) + 1, by omega⟩ ^ 2)
/-- Definitional formula for `oddEvenRealLeftSq`. -/
theorem oddEvenRealLeftSq_def {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    oddEvenRealLeftSq ω h = -(ω ⟨2 * (h.1 / 2) + 1, by omega⟩ ^ 2) := by rfl
/-- Real squared right-frequency vector `[-ω_1², -ω_1², …, -ω_m², -ω_m²]` for real `Half&Half`. -/
def halfHalfRealRightSq {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) : ℝ :=
  -(ω ⟨k.1 / 2, by omega⟩ ^ 2)
/-- Definitional formula for `halfHalfRealRightSq`. -/
theorem halfHalfRealRightSq_def {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    halfHalfRealRightSq ω k = -(ω ⟨k.1 / 2, by omega⟩ ^ 2) := by rfl
/-- Real squared left-frequency vector `[-ω_{m+1}², -ω_{m+1}², …, -ω_{2m}², -ω_{2m}²]`. -/
def halfHalfRealLeftSq {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) : ℝ :=
  -(ω ⟨m + h.1 / 2, by omega⟩ ^ 2)
/-- Definitional formula for `halfHalfRealLeftSq`. -/
theorem halfHalfRealLeftSq_def {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    halfHalfRealLeftSq ω h = -(ω ⟨m + h.1 / 2, by omega⟩ ^ 2) := by rfl

private lemma diagonal_sq_pair {m : ℕ} (f : Fin (2 * m) → ℂ) (sqv : Fin (2 * m) → ℝ)
    (hf : ∀ k, f k ^ 2 = (sqv k : ℂ))
    (hdiv : ∀ i j : Fin (2 * m), i.1 / 2 = j.1 / 2 → sqv i = sqv j)
    (hpair : ∀ k, f (pairPerm m k) = star (f k)) :
    realConj m (Matrix.diagonal f) ^ 2 = Matrix.diagonal (fun k ↦ (sqv k : ℂ)) ∧
      realConjRe m (Matrix.diagonal f) ^ 2 = Matrix.diagonal sqv := by
  have hcomm : Matrix.diagonal (fun k ↦ (sqv k : ℂ)) * realBasisMatrix m =
      realBasisMatrix m * Matrix.diagonal (fun k ↦ (sqv k : ℂ)) := by
    ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal, realBasisMatrix_apply]
    split_ifs with h <;> simp [hdiv i j, h, mul_comm]
  have h1 : realConj m (Matrix.diagonal f) ^ 2 = Matrix.diagonal (fun k ↦ (sqv k : ℂ)) := by
    rw [realConj_pow, Matrix.diagonal_pow, show f ^ 2 = fun k ↦ (sqv k : ℂ) from funext hf,
      realConj_def, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
      realBasisMatrix_conjTranspose_mul_self, Matrix.one_mul]
  refine ⟨h1, eq_of_map_ofReal_eq ?_⟩
  rw [sq, map_ofReal_mul, map_ofReal_realConjRe_eq_realConj (diagonal_pairPerm_apply hpair),
    ← sq, h1]
  ext i j; by_cases hij : i = j <;> simp [hij]
private lemma ite_I_mul_ofReal_sq (P : Prop) [Decidable P] (r : ℝ) :
    ((if P then Complex.I else -Complex.I) * (r : ℂ)) ^ 2 = (-(r ^ 2) : ℝ) := by
  split_ifs <;> simp [mul_pow, Complex.I_sq]

/-- Diagonal square identity for `realConj m (diagonal (oddEvenRightFreq ω))` over `ℂ`. -/
@[simp] theorem realConj_diagonal_oddEvenRightFreq_sq {m : ℕ} (ω : Fin (2 * m) → ℝ) :
    realConj m (Matrix.diagonal (oddEvenRightFreq ω)) ^ 2 =
      Matrix.diagonal (fun k ↦ (oddEvenRealRightSq ω k : ℂ)) :=
  (diagonal_sq_pair (oddEvenRightFreq ω) (oddEvenRealRightSq ω)
    (fun _ ↦ by rw [oddEvenRightFreq_def, oddEvenRealRightSq_def]; exact ite_I_mul_ofReal_sq _ _)
    (fun _ _ h ↦ by simp [oddEvenRealRightSq_def, h]) (oddEvenRightFreq_pairPerm ω)).1
/-- Diagonal square identity for `realConjRe m (diagonal (oddEvenRightFreq ω))` over `ℝ`. -/
@[simp] theorem realConjRe_diagonal_oddEvenRightFreq_sq {m : ℕ} (ω : Fin (2 * m) → ℝ) :
    realConjRe m (Matrix.diagonal (oddEvenRightFreq ω)) ^ 2 =
      Matrix.diagonal (oddEvenRealRightSq ω) :=
  (diagonal_sq_pair (oddEvenRightFreq ω) (oddEvenRealRightSq ω)
    (fun _ ↦ by rw [oddEvenRightFreq_def, oddEvenRealRightSq_def]; exact ite_I_mul_ofReal_sq _ _)
    (fun _ _ h ↦ by simp [oddEvenRealRightSq_def, h]) (oddEvenRightFreq_pairPerm ω)).2
/-- Diagonal square identity for `realConj m (diagonal (oddEvenLeftFreq ω))` over `ℂ`. -/
@[simp] theorem realConj_diagonal_oddEvenLeftFreq_sq {m : ℕ} (ω : Fin (2 * m) → ℝ) :
    realConj m (Matrix.diagonal (oddEvenLeftFreq ω)) ^ 2 =
      Matrix.diagonal (fun h ↦ (oddEvenRealLeftSq ω h : ℂ)) :=
  (diagonal_sq_pair (oddEvenLeftFreq ω) (oddEvenRealLeftSq ω)
    (fun _ ↦ by rw [oddEvenLeftFreq_def, oddEvenRealLeftSq_def]; exact ite_I_mul_ofReal_sq _ _)
    (fun _ _ h ↦ by simp [oddEvenRealLeftSq_def, h]) (oddEvenLeftFreq_pairPerm ω)).1
/-- Diagonal square identity for `realConjRe m (diagonal (oddEvenLeftFreq ω))` over `ℝ`. -/
@[simp] theorem realConjRe_diagonal_oddEvenLeftFreq_sq {m : ℕ} (ω : Fin (2 * m) → ℝ) :
    realConjRe m (Matrix.diagonal (oddEvenLeftFreq ω)) ^ 2 =
      Matrix.diagonal (oddEvenRealLeftSq ω) :=
  (diagonal_sq_pair (oddEvenLeftFreq ω) (oddEvenRealLeftSq ω)
    (fun _ ↦ by rw [oddEvenLeftFreq_def, oddEvenRealLeftSq_def]; exact ite_I_mul_ofReal_sq _ _)
    (fun _ _ h ↦ by simp [oddEvenRealLeftSq_def, h]) (oddEvenLeftFreq_pairPerm ω)).2
/-- Diagonal square identity for `realConjRe m (diagonal (halfHalfRightFreq ω))` over `ℝ`. -/
@[simp] theorem realConjRe_diagonal_halfHalfRightFreq_sq {m : ℕ} (ω : Fin (2 * m) → ℝ) :
    realConjRe m (Matrix.diagonal (halfHalfRightFreq ω)) ^ 2 =
      Matrix.diagonal (halfHalfRealRightSq ω) :=
  (diagonal_sq_pair (halfHalfRightFreq ω) (halfHalfRealRightSq ω)
    (fun _ ↦ by rw [halfHalfRightFreq_def, halfHalfRealRightSq_def]; exact ite_I_mul_ofReal_sq _ _)
    (fun _ _ h ↦ by simp [halfHalfRealRightSq_def, h])
    (fun k ↦ by rw [← star_halfHalfRightFreq_pairPerm ω k, star_star])).2
/-- Diagonal square identity for `realConjRe m (diagonal (halfHalfLeftFreq ω))` over `ℝ`. -/
@[simp] theorem realConjRe_diagonal_halfHalfLeftFreq_sq {m : ℕ} (ω : Fin (2 * m) → ℝ) :
    realConjRe m (Matrix.diagonal (halfHalfLeftFreq ω)) ^ 2 =
      Matrix.diagonal (halfHalfRealLeftSq ω) :=
  (diagonal_sq_pair (halfHalfLeftFreq ω) (halfHalfRealLeftSq ω)
    (fun _ ↦ by rw [halfHalfLeftFreq_def, halfHalfRealLeftSq_def]; exact ite_I_mul_ofReal_sq _ _)
    (fun _ _ h ↦ by simp [halfHalfRealLeftSq_def, h])
    (fun h ↦ by rw [← star_halfHalfLeftFreq_pairPerm ω h, star_star])).2

/-- **Algebraic squared Sylvester identity for `L_r`**. -/
private lemma sq_sylvester_of_sylvester {ι κ_q κ_p R : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
    [Fintype κ_q] [Fintype κ_p] {M_r Lam_r L_r : Matrix ι ι R} {V_r : Matrix ι κ_q R}
    {R_r : Matrix κ_q ι R} {L_dir : Matrix ι κ_p R} {W_r : Matrix κ_p ι R}
    (hSylv : M_r * L_r - L_r * Lam_r = V_r * R_r - L_dir * W_r) :
    M_r ^ 2 * L_r - L_r * Lam_r ^ 2 =
      M_r * (V_r * R_r - L_dir * W_r) + (V_r * R_r - L_dir * W_r) * Lam_r := by
  rw [← hSylv]; simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
/-- **Algebraic squared Sylvester identity for `S_r`**. -/
private lemma sq_sylvester_shifted_of_sylvester {ι κ_q κ_p R : Type*} [Ring R] [Fintype ι]
    [DecidableEq ι] [Fintype κ_q] [Fintype κ_p] {M_r Lam_r S_r : Matrix ι ι R}
    {V_r : Matrix ι κ_q R} {R_r : Matrix κ_q ι R} {L_dir : Matrix ι κ_p R} {W_r : Matrix κ_p ι R}
    (hSylv : M_r * S_r - S_r * Lam_r = M_r * V_r * R_r - L_dir * W_r * Lam_r) :
    M_r ^ 2 * S_r - S_r * Lam_r ^ 2 =
      M_r * (M_r * V_r * R_r - L_dir * W_r * Lam_r) +
        (M_r * V_r * R_r - L_dir * W_r * Lam_r) * Lam_r := by
  rw [← hSylv]; simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

private lemma neg_sq_val_eq {n : ℕ} {ω : Fin n → ℝ} (hpos : ∀ i, 0 < ω i)
    (hinj : Function.Injective ω) {i j : Fin n} (heq : -(ω i ^ 2) = -(ω j ^ 2)) : i.1 = j.1 := by
  rw [neg_inj, sq_eq_sq₀ (hpos _).le (hpos _).le] at heq; exact congr_arg Fin.val (hinj heq)
/-- Mutual disjointness of `oddEvenRealLeftSq ω` and `oddEvenRealRightSq ω`. -/
theorem oddEvenRealLeftSq_ne_oddEvenRealRightSq {m : ℕ} {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) (h k : Fin (2 * m)) :
    oddEvenRealLeftSq ω h ≠ oddEvenRealRightSq ω k := fun heq ↦ by
  rw [oddEvenRealLeftSq_def, oddEvenRealRightSq_def] at heq
  have hv := neg_sq_val_eq hpos hinj heq; dsimp at hv; omega
/-- Closed-form Cauchy–Hadamard solution `X = cauchyDiffMatrix mu lam ⊙ B` to a diagonal-coefficient
Sylvester equation `diagonal mu * X - X * diagonal lam = B` under `∀ h k, mu h ≠ lam k`. -/
theorem eq_cauchy_hadamard_of_diagonal_sylvester {ι ι' K : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    {X B : Matrix ι ι' K} (hX : Matrix.diagonal mu * X - X * Matrix.diagonal lam = B) :
    X = cauchyDiffMatrix mu lam ⊙ B := by
  ext h k; have hne : mu h - lam k ≠ 0 := sub_ne_zero.mpr (hdisj h k)
  have hhk := congr_fun (congr_fun hX h) k
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hhk
  rw [Matrix.hadamard_apply, cauchyDiffMatrix_apply, inv_mul_eq_div, eq_div_iff hne, mul_comm]
  linear_combination hhk
private lemma existsUnique_of_diagonal_sylvester {ι ι' K : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {mu : ι → K} {lam : ι' → K} (hdisj : ∀ h k, mu h ≠ lam k)
    {X₀ B : Matrix ι ι' K} (hsol : Matrix.diagonal mu * X₀ - X₀ * Matrix.diagonal lam = B) :
    ∃! X : Matrix ι ι' K, Matrix.diagonal mu * X - X * Matrix.diagonal lam = B :=
  ⟨X₀, hsol, fun _ hX ↦ (eq_cauchy_hadamard_of_diagonal_sylvester hdisj hX).trans
    (eq_cauchy_hadamard_of_diagonal_sylvester hdisj hsol).symm⟩

section OddEvenRealSylvester
variable {m : ℕ} {κ_q κ_p : Type*} [Fintype κ_q] [Fintype κ_p] {ω : Fin (2 * m) → ℝ}
  {V : Matrix (Fin (2 * m)) κ_q ℂ} {R : Matrix κ_q (Fin (2 * m)) ℂ}
  {L : Matrix (Fin (2 * m)) κ_p ℂ} {W : Matrix κ_p (Fin (2 * m)) ℂ}
  (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω)
  (hV : ∀ h j, V (pairPerm m h) j = star (V h j)) (hR : ∀ j k, R j (pairPerm m k) = star (R j k))
  (hL : ∀ h i, L (pairPerm m h) i = star (L h i)) (hW : ∀ i k, W i (pairPerm m k) = star (W i k))
include hpos hinj hV hR hL hW
/-- **Real diagonal-coefficient squared Sylvester equation** for `𝕃_r` under `Odd&Even (Real)`. -/
theorem sylvester_sq_realConjRe_loewnerMatrix_oddEven :
    let M_r := realConjRe m (Matrix.diagonal (oddEvenLeftFreq ω))
    let Lam_r := realConjRe m (Matrix.diagonal (oddEvenRightFreq ω))
    let L_r := realConjRe m (loewnerMatrix (oddEvenLeftFreq ω) (oddEvenRightFreq ω) V R L W)
    let D := realLeftRe m V * realRightRe m R - realLeftRe m L * realRightRe m W
    Matrix.diagonal (oddEvenRealLeftSq ω) * L_r - L_r * Matrix.diagonal (oddEvenRealRightSq ω) =
      M_r * D + D * Lam_r := by
  dsimp only; rw [← realConjRe_diagonal_oddEvenLeftFreq_sq ω,
    ← realConjRe_diagonal_oddEvenRightFreq_sq ω]
  exact sq_sylvester_of_sylvester (sylvester_realConjRe_loewnerMatrix
    (oddEvenLeftFreq_ne_oddEvenRightFreq hpos hinj)
    (oddEvenLeftFreq_pairPerm ω) (oddEvenRightFreq_pairPerm ω) hV hR hL hW)
/-- **Real diagonal-coefficient squared Sylvester equation** for `𝕊_r` under `Odd&Even (Real)`. -/
theorem sylvester_sq_realConjRe_shiftedLoewnerMatrix_oddEven :
    let M_r := realConjRe m (Matrix.diagonal (oddEvenLeftFreq ω))
    let Lam_r := realConjRe m (Matrix.diagonal (oddEvenRightFreq ω))
    let S_r := realConjRe m (shiftedLoewnerMatrix (oddEvenLeftFreq ω) (oddEvenRightFreq ω) V R L W)
    let D_S := M_r * realLeftRe m V * realRightRe m R - realLeftRe m L * realRightRe m W * Lam_r
    Matrix.diagonal (oddEvenRealLeftSq ω) * S_r - S_r * Matrix.diagonal (oddEvenRealRightSq ω) =
      M_r * D_S + D_S * Lam_r := by
  dsimp only; rw [← realConjRe_diagonal_oddEvenLeftFreq_sq ω,
    ← realConjRe_diagonal_oddEvenRightFreq_sq ω]
  exact sq_sylvester_shifted_of_sylvester (sylvester_realConjRe_shiftedLoewnerMatrix
    (oddEvenLeftFreq_ne_oddEvenRightFreq hpos hinj)
    (oddEvenLeftFreq_pairPerm ω) (oddEvenRightFreq_pairPerm ω) hV hR hL hW)
/-- **Existence and uniqueness** for `𝕃_r` solving the `Odd&Even (Real)` squared Sylvester
equation in `Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ`. -/
theorem existsUnique_sylvester_sq_realConjRe_loewnerMatrix_oddEven :
    let M_r := realConjRe m (Matrix.diagonal (oddEvenLeftFreq ω))
    let Lam_r := realConjRe m (Matrix.diagonal (oddEvenRightFreq ω))
    let D := realLeftRe m V * realRightRe m R - realLeftRe m L * realRightRe m W
    ∃! X : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
      Matrix.diagonal (oddEvenRealLeftSq ω) * X - X * Matrix.diagonal (oddEvenRealRightSq ω) =
        M_r * D + D * Lam_r :=
  existsUnique_of_diagonal_sylvester (oddEvenRealLeftSq_ne_oddEvenRealRightSq hpos hinj)
    (sylvester_sq_realConjRe_loewnerMatrix_oddEven hpos hinj hV hR hL hW)
/-- **Existence and uniqueness** for `𝕊_r` solving the `Odd&Even (Real)` shifted squared Sylvester
equation in `Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ`. -/
theorem existsUnique_sylvester_sq_realConjRe_shiftedLoewnerMatrix_oddEven :
    let M_r := realConjRe m (Matrix.diagonal (oddEvenLeftFreq ω))
    let Lam_r := realConjRe m (Matrix.diagonal (oddEvenRightFreq ω))
    let D_S := M_r * realLeftRe m V * realRightRe m R - realLeftRe m L * realRightRe m W * Lam_r
    ∃! X : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
      Matrix.diagonal (oddEvenRealLeftSq ω) * X - X * Matrix.diagonal (oddEvenRealRightSq ω) =
        M_r * D_S + D_S * Lam_r :=
  existsUnique_of_diagonal_sylvester (oddEvenRealLeftSq_ne_oddEvenRealRightSq hpos hinj)
    (sylvester_sq_realConjRe_shiftedLoewnerMatrix_oddEven hpos hinj hV hR hL hW)
end OddEvenRealSylvester
end DiagonalSquaresAndSquaredSylvester

/-! ### 4. Cauchy Rank Halving (`Odd&Even` vs. `Odd&Even (Real)`) -/

section CauchyRankHalving
/-- Complex `Odd&Even` Cauchy matrix rank theorem: full rank `2 * m` for strictly positive
injective `ω`. -/
theorem rank_cauchyDiffMatrix_oddEvenFreq_eq {m : ℕ} {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) :
    (cauchyDiffMatrix (oddEvenLeftFreq ω) (oddEvenRightFreq ω)).rank = 2 * m := by
  simpa using Matrix.rank_of_isUnit _ ((isUnit_cauchyDiffMatrix_iff
    (oddEvenLeftFreq_ne_oddEvenRightFreq hpos hinj)).mpr
      ⟨injective_oddEvenLeftFreq hpos hinj, injective_oddEvenRightFreq hpos hinj⟩)
/-- **Exact `Odd&Even (Real)` Cauchy rank theorem (`rank = m`)**: squaring the `2 * m` conjugate
frequencies collapses each `2 × 2` pair, halving the exact Cauchy rank from `2 * m` to `m`. -/
theorem rank_cauchyDiffMatrix_oddEvenRealSq_eq {m : ℕ} {ω : Fin (2 * m) → ℝ}
    (hpos : ∀ i, 0 < ω i) (hinj : Function.Injective ω) :
    (cauchyDiffMatrix (oddEvenRealLeftSq ω) (oddEvenRealRightSq ω)).rank = m := by
  let M_core : Matrix (Fin m) (Fin m) ℝ := cauchyDiffMatrix
    (fun r : Fin m ↦ -(ω ⟨2 * r.1 +
      1, by omega⟩ ^ 2)) (fun s : Fin m ↦ -(ω ⟨2 * s.1, by omega⟩ ^ 2))
  have hrank : M_core.rank = m := by
    simpa using Matrix.rank_of_isUnit M_core ((isUnit_cauchyDiffMatrix_iff fun r s heq ↦ by
      have hv := neg_sq_val_eq hpos hinj heq; dsimp at hv; omega).mpr
      ⟨fun r₁ r₂ heq ↦ by have hv := neg_sq_val_eq hpos hinj heq; ext; dsimp at hv; omega,
       fun s₁ s₂ heq ↦ by have hv := neg_sq_val_eq hpos hinj heq; ext; dsimp at hv; omega⟩)
  let π : Fin (2 * m) → Fin m := fun i ↦ ⟨i.1 / 2, by omega⟩
  let σ : Fin m → Fin (2 * m) := fun r ↦ ⟨2 * r.1, by omega⟩
  have hsub : cauchyDiffMatrix (oddEvenRealLeftSq ω) (oddEvenRealRightSq ω) =
      M_core.submatrix π π := by
    ext h k; simp [M_core, π, oddEvenRealLeftSq_def, oddEvenRealRightSq_def, sub_eq_add_neg]
  have hsec : (M_core.submatrix π π).submatrix σ σ = M_core := by
    ext r s; simp [π, σ, show 2 * r.1 / 2 = r.1 by omega, show 2 * s.1 / 2 = s.1 by omega]
  rw [hsub]; refine le_antisymm ((Matrix.rank_submatrix_le M_core π π).trans_eq hrank) ?_
  calc m = ((M_core.submatrix π π).submatrix σ σ).rank := by rw [hsec, hrank]
    _ ≤ (M_core.submatrix π π).rank := Matrix.rank_submatrix_le _ σ σ
end CauchyRankHalving

end Papers.arxiv_2103_07146
