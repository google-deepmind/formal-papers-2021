module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Ling, Jinjie Liu, Chen Ouyang, Liqun
   Qi, "ST-SVD Factorization and s-Diagonal Tensors", arXiv:2104.05329 (v3),
   https://arxiv.org/abs/2104.05329. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.TensorProduct.TProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Discrete Fourier Transform Matrices, Conjugate-Symmetric SVD, and Entrywise Singular-Value Bounds

Discrete Fourier Transform (DFT) matrix algebra, bridges to `Matrix.posDFTMatrix` and
`Matrix.blockCirculantFreq`, Kronecker block-circulant diagonalization (`Matrix.blockDiagRect`)
and inverse synthesis, conjugate-even reality and one-dimensional Parseval identities,
conjugate-symmetric unitary singular value decompositions, and partial squared-entry singular-value
bounds under standard Lean axioms for `arXiv:2104.05329v3`.

## Main declarations

* `Papers.arxiv_2104_05329.omegaRoot`: primitive root `\omega_p = \exp(2\pi i/p)`, modular
  powers (`omegaRoot_pow_mod`, `omegaRoot_pow_add_fin`), conjugation (`star_omegaRoot`,
  `star_omegaRoot_pow_fin`, `pow_star_omegaRoot_fin`), and `p = 2, 3, 4` evaluations
  (`omegaRoot_two`, `omegaRoot_three_eq`, `omegaRoot_three_sq`, `omegaRoot_three_add_sq`,
  `omegaRoot_four`, `omegaRoot_four_sq`, `omegaRoot_four_cube`).
* `Papers.arxiv_2104_05329.dftMatrix`, `Papers.arxiv_2104_05329.invDftMatrix`: unnormalized DFT
  matrix `F_p` and inverse `F_p^{-1} = p^{-1} F_p^{\mathrm{H}}`, bridges to `Matrix.posDFTMatrix`
  (`dftMatrix_eq_sqrt_smul_posDFTMatrix`,
    `invDftMatrix_eq_inv_sqrt_smul_conjTranspose_posDFTMatrix`),
  `sum_omegaRoot_mul_star`, `dftMatrix_mul_invDftMatrix`, `invDftMatrix_mul_dftMatrix`,
  `dftMatrix_inv`.
* `Papers.arxiv_2104_05329.blockDiagMatrix`: rectangular `p`-block diagonal matrix alias for
  `Matrix.blockDiagRect`, `sum_omegaRoot_smul_eq_blockCirculantFreq`,
  `kronecker_dftMatrix_mul_blockCirculant_mul`, `kronecker_invDftMatrix_mul_blockDiagMatrix_mul`,
  `dft_map_ofReal_neg`, `idft_im_eq_zero_of_conjSymm`, `map_ofReal_map_re_idft_of_conjSymm`,
  `sum_norm_sq_dft_real`, `sum_norm_sq_idft_real`.
* `Papers.arxiv_2104_05329.singularValues_map_star`,
  `Papers.arxiv_2104_05329.exists_conjSymm_unitary_full_svd`,
  `Papers.arxiv_2104_05329.sum_norm_sq_apply_le_sum_singularValues_sq`: conjugation invariance of
  singular values, conjugate-symmetric full unitary SVDs, and Ky Fan entrywise dominance.

## Source correspondence

* `LLOQnew.tex` (`arXiv:2104.05329v3`):
  - Section 3 (equations (3.1)–(3.3)): `omegaRoot`, `dftMatrix`, `invDftMatrix`, `blockDiagMatrix`,
    `kronecker_dftMatrix_mul_blockCirculant_mul`, `kronecker_invDftMatrix_mul_blockDiagMatrix_mul`,
    `dft_map_ofReal_neg`, `idft_im_eq_zero_of_conjSymm`, `map_ofReal_map_re_idft_of_conjSymm`,
    `sum_norm_sq_dft_real`, `sum_norm_sq_idft_real`, `singularValues_map_star`,
    `exists_conjSymm_unitary_full_svd`.
  - Section 4, Proposition 4.1 (`\label{p4.5}`, matrix core):
    `sum_norm_sq_apply_le_sum_singularValues_sq`.
  - Section 7 (`p = 2, 3, 4` roots): `omegaRoot_two`, `omegaRoot_three_eq`, `omegaRoot_three_sq`,
    `omegaRoot_three_add_sq`, `omegaRoot_four`, `omegaRoot_four_sq`, `omegaRoot_four_cube`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_05329

open scoped BigOperators Kronecker Matrix
open Matrix (unitaryGroup)

/-! ### 1. Primitive root of unity `omegaRoot` -/

section OmegaRoot

/-- The primitive `p`-th root of unity `\omega_p = \exp(2\pi i / p)` (equal to `1` when `p = 0`
under Lean's division-by-zero convention). -/
noncomputable def omegaRoot (p : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))

/-- Definitional expansion of `omegaRoot`. -/
theorem omegaRoot_def (p : ℕ) :
    omegaRoot p = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) := rfl

@[simp] theorem omegaRoot_zero : omegaRoot 0 = 1 := by simp [omegaRoot_def]
@[simp] theorem omegaRoot_one : omegaRoot 1 = 1 := by simp [omegaRoot_def]

/-- Every root `omegaRoot p` lies on the complex unit circle. -/
@[simp] theorem norm_omegaRoot (p : ℕ) : ‖omegaRoot p‖ = 1 := by
  rw [omegaRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / (p : ℂ) =
      ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `omegaRoot p` is nonzero for every `p : ℕ`. -/
theorem omegaRoot_ne_zero (p : ℕ) : omegaRoot p ≠ 0 := Complex.exp_ne_zero _

private lemma omegaRoot_pow_eq_exp (p n : ℕ) :
    omegaRoot p ^ n = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (p : ℂ)) := by
  rw [omegaRoot_def, ← Complex.exp_nat_mul]; congr 1; ring

/-- The `p`-th power of `omegaRoot p` equals `1`. -/
theorem omegaRoot_pow_self (p : ℕ) : omegaRoot p ^ p = 1 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [omegaRoot_pow_eq_exp, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp)]
    exact Complex.exp_two_pi_mul_I

/-- Powers of `omegaRoot p` depend only on the exponent modulo `p`. -/
theorem omegaRoot_pow_mod {p : ℕ} (a : ℕ) : omegaRoot p ^ (a % p) = omegaRoot p ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a p]
  rw [pow_add, pow_mul, omegaRoot_pow_self, one_pow, one_mul]

/-- Character additivity of `omegaRoot p` with respect to addition in `Fin p`. -/
theorem omegaRoot_pow_add_fin {p : ℕ} (k a b : Fin p) :
    omegaRoot p ^ ((k : ℕ) * ((a + b : Fin p) : ℕ)) =
      omegaRoot p ^ ((k : ℕ) * (a : ℕ)) * omegaRoot p ^ ((k : ℕ) * (b : ℕ)) := by
  rw [Fin.val_add, ← omegaRoot_pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    omegaRoot_pow_mod, mul_add, pow_add]

/-- Complex conjugation inverts `omegaRoot p`. -/
theorem star_omegaRoot (p : ℕ) : star (omegaRoot p) = (omegaRoot p)⁻¹ := by
  rw [omegaRoot_def, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]; ring

/-- Conjugating `\omega_p^{k l}` replaces `l : Fin p` by `-l : Fin p`. -/
theorem star_omegaRoot_pow_fin {p : ℕ} [NeZero p] (k l : Fin p) :
    star (omegaRoot p ^ ((k : ℕ) * (l : ℕ))) = omegaRoot p ^ ((k : ℕ) * ((-l : Fin p) : ℕ)) := by
  apply mul_right_cancel₀ (pow_ne_zero ((k : ℕ) * (l : ℕ)) (omegaRoot_ne_zero p))
  rw [star_pow, star_omegaRoot, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (omegaRoot_ne_zero p)),
    ← omegaRoot_pow_add_fin k (-l) l, neg_add_cancel, Fin.val_zero, mul_zero, pow_zero]

/-- Raising `\overline{\omega_p}` to `k l` replaces `k : Fin p` by `-k : Fin p`. -/
theorem pow_star_omegaRoot_fin {p : ℕ} [NeZero p] (k l : Fin p) :
    star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) = omegaRoot p ^ (((-k : Fin p) : ℕ) * (l : ℕ)) := by
  rw [← star_pow, mul_comm (k : ℕ) (l : ℕ), star_omegaRoot_pow_fin l k, mul_comm]

/-- Evaluation `\omega_2 = -1`. -/
theorem omegaRoot_two : omegaRoot 2 = -1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [omegaRoot_def, harg]; exact Complex.exp_pi_mul_I

/-- Rectangular-form evaluation `\omega_3 = -1/2 + (\sqrt{3}/2) i`. -/
theorem omegaRoot_three_eq : omegaRoot 3 = -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ) =
      (((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [omegaRoot_def, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- Rectangular-form evaluation `\omega_3^2 = -1/2 - (\sqrt{3}/2) i`. -/
theorem omegaRoot_three_sq : omegaRoot 3 ^ 2 = -1 / 2 - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have hconj : omegaRoot 3 ^ 2 = star (omegaRoot 3) := by
    simpa using (star_omegaRoot_pow_fin (1 : Fin 3) (1 : Fin 3)).symm
  rw [hconj, omegaRoot_three_eq, RCLike.star_def, map_add, map_div₀, map_neg, map_one, map_ofNat,
    map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Cyclotomic sum `\omega_3 + \omega_3^2 = -1`. -/
theorem omegaRoot_three_add_sq : omegaRoot 3 + omegaRoot 3 ^ 2 = -1 := by
  rw [omegaRoot_three_sq, omegaRoot_three_eq]; ring

/-- Evaluation `\omega_4 = i`. -/
theorem omegaRoot_four : omegaRoot 4 = Complex.I := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [omegaRoot_def, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- Evaluation `\omega_4^2 = -1`. -/
theorem omegaRoot_four_sq : omegaRoot 4 ^ 2 = -1 := by rw [omegaRoot_four, Complex.I_sq]

/-- Evaluation `\omega_4^3 = -i`. -/
theorem omegaRoot_four_cube : omegaRoot 4 ^ 3 = -Complex.I := by
  rw [pow_succ, omegaRoot_four_sq, omegaRoot_four]; ring

end OmegaRoot

/-! ### 2. Unnormalized DFT matrix `dftMatrix` and inverse `invDftMatrix` -/

section DFTMatrix

/-- The `p \times p` unnormalized Discrete Fourier Transform matrix `F_p` with `(r, c)`-entry
`\omega_p^{r c}`. -/
noncomputable def dftMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r c ↦ omegaRoot p ^ ((r : ℕ) * (c : ℕ))

/-- Definitional expansion of `dftMatrix`. -/
theorem dftMatrix_def (p : ℕ) :
    dftMatrix p = Matrix.of fun (r c : Fin p) ↦ omegaRoot p ^ ((r : ℕ) * (c : ℕ)) := rfl

@[simp, grind =] theorem dftMatrix_apply (p : ℕ) (r c : Fin p) :
    dftMatrix p r c = omegaRoot p ^ ((r : ℕ) * (c : ℕ)) := rfl

@[simp] theorem dftMatrix_transpose (p : ℕ) : (dftMatrix p)ᵀ = dftMatrix p := by
  ext r c; simp [mul_comm]

/-- The inverse Discrete Fourier Transform matrix `F_p^{-1} = p^{-1} F_p^{\mathrm{H}}`. -/
noncomputable def invDftMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℂ := (p : ℂ)⁻¹ • (dftMatrix p)ᴴ

/-- Definitional expansion of `invDftMatrix`. -/
theorem invDftMatrix_def (p : ℕ) : invDftMatrix p = (p : ℂ)⁻¹ • (dftMatrix p)ᴴ := rfl

@[simp, grind =] theorem invDftMatrix_apply (p : ℕ) (r c : Fin p) :
    invDftMatrix p r c = (p : ℂ)⁻¹ * star (omegaRoot p) ^ ((r : ℕ) * (c : ℕ)) := by
  simp [invDftMatrix_def, Matrix.conjTranspose_apply, star_pow, mul_comm (c : ℕ) (r : ℕ)]

/-- Bridge from the unnormalized `dftMatrix p` to the unitary `Matrix.posDFTMatrix p` (`p ≠ 0`). -/
theorem dftMatrix_eq_sqrt_smul_posDFTMatrix {p : ℕ} [NeZero p] :
    dftMatrix p = (Real.sqrt p : ℂ) • Matrix.posDFTMatrix p := by
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  ext r c
  rw [dftMatrix_apply, Matrix.smul_apply, Matrix.posDFTMatrix_apply, smul_eq_mul,
    mul_inv_cancel_left₀ hsqrt_ne, omegaRoot_pow_eq_exp]
  congr 1; push_cast; ring

/-- Bridge from `invDftMatrix p` to `(Matrix.posDFTMatrix p)ᴴ` (`p ≠ 0`). -/
theorem invDftMatrix_eq_inv_sqrt_smul_conjTranspose_posDFTMatrix {p : ℕ} [NeZero p] :
    invDftMatrix p = (Real.sqrt p : ℂ)⁻¹ • (Matrix.posDFTMatrix p)ᴴ := by
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  have hsqrt_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [invDftMatrix_def, dftMatrix_eq_sqrt_smul_posDFTMatrix, Matrix.conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, smul_smul, ← hsqrt_sq, mul_inv,
    inv_mul_cancel_right₀ hsqrt_ne]

private lemma omegaRoot_pow_ne_one_of_pos_of_lt {p m : ℕ} (hm0 : 0 < m) (hmp : m < p) :
    omegaRoot p ^ m ≠ 1 := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [omegaRoot_pow_eq_exp]; intro hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hmul : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
      (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (p : ℂ)) := by
    calc (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (m : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) * (p : ℂ) := by
          rw [div_mul_cancel₀ _ hpC]
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ) := by rw [hk]
      _ = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (p : ℂ)) := by ring
  have hint : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast mul_left_cancel₀ h2piI hmul
  rcases le_or_gt k 0 with hk0 | hk0 <;> nlinarith

/-- Discrete Fourier character orthogonality over `Fin p`. -/
theorem sum_omegaRoot_mul_star {p : ℕ} [NeZero p] (r s : Fin p) :
    (∑ c : Fin p, omegaRoot p ^ ((r : ℕ) * (c : ℕ)) * star (omegaRoot p) ^ ((s : ℕ) * (c : ℕ))) =
      if r = s then (p : ℂ) else 0 := by
  have hterm (c : Fin p) :
      omegaRoot p ^ ((r : ℕ) * (c : ℕ)) * star (omegaRoot p) ^ ((s : ℕ) * (c : ℕ)) =
        (omegaRoot p ^ ((r - s : Fin p) : ℕ)) ^ (c : ℕ) := by
    rw [pow_star_omegaRoot_fin s c, mul_comm (r : ℕ) (c : ℕ), mul_comm ((-s : Fin p) : ℕ) (c : ℕ),
      ← omegaRoot_pow_add_fin c r (-s), ← sub_eq_add_neg, mul_comm (c : ℕ), pow_mul]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ (omegaRoot p ^ ((r - s : Fin p) : ℕ)) ^ c) p]
  split_ifs with hrs
  · subst hrs; simp
  · set m : ℕ := ((r - s : Fin p) : ℕ)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr hrs))
    have hne1 : omegaRoot p ^ m ≠ 1 := omegaRoot_pow_ne_one_of_pos_of_lt hm0 (r - s).isLt
    have hgeom : (∑ c ∈ Finset.range p, (omegaRoot p ^ m) ^ c) * (omegaRoot p ^ m - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, mul_comm m p, pow_mul, omegaRoot_pow_self, one_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)

/-- Right inverse property `F_p * F_p^{-1} = I_p`. -/
@[simp] theorem dftMatrix_mul_invDftMatrix {p : ℕ} [NeZero p] :
    dftMatrix p * invDftMatrix p = 1 := by
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  rw [dftMatrix_eq_sqrt_smul_posDFTMatrix,
    invDftMatrix_eq_inv_sqrt_smul_conjTranspose_posDFTMatrix,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul,
    Matrix.posDFTMatrix_mul_conjTranspose_self]

/-- Left inverse property `F_p^{-1} * F_p = I_p`. -/
@[simp] theorem invDftMatrix_mul_dftMatrix {p : ℕ} [NeZero p] :
    invDftMatrix p * dftMatrix p = 1 := by
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  rw [dftMatrix_eq_sqrt_smul_posDFTMatrix,
    invDftMatrix_eq_inv_sqrt_smul_conjTranspose_posDFTMatrix,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul,
    Matrix.posDFTMatrix_conjTranspose_mul_self]

/-- Matrix inverse formula `F_p^{-1} = invDftMatrix p`. -/
theorem dftMatrix_inv {p : ℕ} [NeZero p] : (dftMatrix p)⁻¹ = invDftMatrix p :=
  Matrix.inv_eq_right_inv dftMatrix_mul_invDftMatrix

end DFTMatrix

/-! ### 3. Block-diagonal matrices, Kronecker DFT diagonalization, reality, and Parseval -/

section BlockDiagAndKroneckerDFT

/-- Construct the `(Fin p × Fin m) × (Fin p × Fin n)` block-diagonal matrix with `k`-th diagonal
block `D k` (definitional alias of `Matrix.blockDiagRect`). -/
abbrev blockDiagMatrix {p m n : ℕ} {R : Type*} [Zero R]
    (D : Fin p → Matrix (Fin m) (Fin n) R) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) R :=
  Matrix.blockDiagRect D

/-- Definitional expansion of `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {p m n : ℕ} {R : Type*} [Zero R]
    (D : Fin p → Matrix (Fin m) (Fin n) R) :
    blockDiagMatrix D = Matrix.of fun x y ↦ if x.1 = y.1 then D x.1 x.2 y.2 else 0 :=
  Matrix.blockDiagRect_def D

@[grind =] theorem blockDiagMatrix_apply {p m n : ℕ} {R : Type*} [Zero R]
    (D : Fin p → Matrix (Fin m) (Fin n) R) (x : Fin p × Fin m) (y : Fin p × Fin n) :
    blockDiagMatrix D x y = if x.1 = y.1 then D x.1 x.2 y.2 else 0 :=
  Matrix.blockDiagRect_apply D x.1 y.1 x.2 y.2

theorem blockDiagMatrix_zero {p m n : ℕ} {R : Type*} [Zero R] :
    blockDiagMatrix (0 : Fin p → Matrix (Fin m) (Fin n) R) = 0 :=
  Matrix.blockDiagRect_zero

/-- Blockwise multiplication of compatible `blockDiagMatrix` matrices. -/
theorem blockDiagMatrix_mul {p m k n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (D₁ : Fin p → Matrix (Fin m) (Fin k) R) (D₂ : Fin p → Matrix (Fin k) (Fin n) R) :
    blockDiagMatrix D₁ * blockDiagMatrix D₂ = blockDiagMatrix (fun l ↦ D₁ l * D₂ l) :=
  Matrix.blockDiagRect_mul D₁ D₂

/-- Blockwise conjugate transpose of `blockDiagMatrix`. -/
theorem blockDiagMatrix_conjTranspose {p m n : ℕ} {R : Type*} [AddMonoid R]
    [StarAddMonoid R] (D : Fin p → Matrix (Fin m) (Fin n) R) :
    (blockDiagMatrix D)ᴴ = blockDiagMatrix (fun l ↦ (D l)ᴴ) :=
  Matrix.blockDiagRect_conjTranspose D

theorem blockDiagMatrix_transpose {p m n : ℕ} {R : Type*} [Zero R]
    (D : Fin p → Matrix (Fin m) (Fin n) R) :
    (blockDiagMatrix D)ᵀ = blockDiagMatrix (fun l ↦ (D l)ᵀ) :=
  Matrix.blockDiagRect_transpose D

/-- The block-diagonal matrix of identity blocks is the identity matrix. -/
theorem blockDiagMatrix_one {p n : ℕ} {R : Type*} [Zero R] [One R] :
    blockDiagMatrix (fun _ : Fin p ↦ (1 : Matrix (Fin n) (Fin n) R)) = 1 :=
  Matrix.blockDiagRect_one

@[simp] theorem blockDiagMatrix_inj {p m n : ℕ} {R : Type*} [Zero R]
    {D₁ D₂ : Fin p → Matrix (Fin m) (Fin n) R} :
    blockDiagMatrix D₁ = blockDiagMatrix D₂ ↔ D₁ = D₂ :=
  ⟨fun h ↦ by ext k i j; simpa using congrFun (congrFun h (k, i)) (k, j), fun h ↦ h ▸ rfl⟩

/-- Bridge identifying the unnormalized Fourier sum `∑ l, omegaRoot p ^ (l * k) • B l` with
`Matrix.blockCirculantFreq B k`. -/
theorem sum_omegaRoot_smul_eq_blockCirculantFreq {p : ℕ} {α β : Type*}
    (B : Fin p → Matrix α β ℂ) (k : Fin p) :
    (∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) • B l) = Matrix.blockCirculantFreq B k := by
  rw [Matrix.blockCirculantFreq_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [omegaRoot_pow_eq_exp]
  congr 2; push_cast; ring

/-- Kronecker DFT block-diagonalization of a rectangular `Fin p`-block circulant matrix. -/
theorem kronecker_dftMatrix_mul_blockCirculant_mul {p m n : ℕ} [NeZero p]
    (B : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    (dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Matrix.blockCirculant B *
        (invDftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      blockDiagMatrix (fun k ↦ ∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) • B l) := by
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  rw [dftMatrix_eq_sqrt_smul_posDFTMatrix,
    invDftMatrix_eq_inv_sqrt_smul_conjTranspose_posDFTMatrix,
    Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hsqrt_ne,
    one_smul, Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose]
  congr 1; funext k; exact (sum_omegaRoot_smul_eq_blockCirculantFreq B k).symm

/-- Inverse Kronecker DFT synthesis mapping a `Fin p`-block diagonal matrix to a block circulant
matrix. -/
theorem kronecker_invDftMatrix_mul_blockDiagMatrix_mul {p m n : ℕ} [NeZero p]
    (M : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    (invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * blockDiagMatrix M *
        (dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      Matrix.blockCirculant
        (fun k ↦ (p : ℂ)⁻¹ • ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) • M l) := by
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let B : Fin p → Matrix (Fin m) (Fin n) ℂ :=
    fun k ↦ (p : ℂ)⁻¹ • ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) • M l
  have hfreq : Matrix.blockCirculantFreq B = M := by
    funext r
    rw [← sum_omegaRoot_smul_eq_blockCirculantFreq]
    ext i j
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hswap :
        (∑ k : Fin p, omegaRoot p ^ ((k : ℕ) * (r : ℕ)) *
            ((p : ℂ)⁻¹ * ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * M l i j)) =
          (p : ℂ)⁻¹ * ∑ l : Fin p, (∑ k : Fin p, omegaRoot p ^ ((k : ℕ) * (r : ℕ)) *
            (star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * M l i j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hswap]
    have hinner (l : Fin p) :
        (∑ k : Fin p, omegaRoot p ^ ((k : ℕ) * (r : ℕ)) *
            (star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * M l i j)) =
          (if r = l then (p : ℂ) else 0) * M l i j := by
      rw [← sum_omegaRoot_mul_star r l, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm (r : ℕ) (k : ℕ), mul_comm (l : ℕ) (k : ℕ)]; ring
    simp_rw [hinner]
    simp [hpC]
  rw [invDftMatrix_eq_inv_sqrt_smul_conjTranspose_posDFTMatrix,
    dftMatrix_eq_sqrt_smul_posDFTMatrix,
    Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
  change ((Matrix.posDFTMatrix p)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      Matrix.blockDiagRect M *
      (Matrix.posDFTMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
    Matrix.blockCirculant B
  rw [← hfreq, ← Matrix.blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect B]

private lemma star_complex_ofReal (x : ℝ) : star (x : ℂ) = (x : ℂ) := by simp
private lemma star_complex_natCast (n : ℕ) : star (n : ℂ) = (n : ℂ) := by simp

/-- Conjugate-even symmetry of the forward DFT of a real matrix family. -/
theorem dft_map_ofReal_neg {p m n : ℕ} [NeZero p]
    (B : Fin p → Matrix (Fin m) (Fin n) ℝ) (k : Fin p) :
    (∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * ((-k : Fin p) : ℕ)) • (B l).map Complex.ofReal) =
      (∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) • (B l).map Complex.ofReal).map star := by
  ext i j; simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
    star_mul', star_complex_ofReal, star_omegaRoot_pow_fin]

private lemma idft_eq_map_star_of_conjSymm {p m n : ℕ} [NeZero p]
    {M : Fin p → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ l : Fin p, M (-l) = (M l).map star)
    (k : Fin p) :
    ((p : ℂ)⁻¹ • ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) • M l).map star =
      (p : ℂ)⁻¹ • ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) • M l := by
  ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, star_mul',
    star_inv₀, star_complex_natCast, star_sum, star_pow, star_star]
  congr 1; refine Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun l ↦ ?_
  have hMl : M (-l) i j = star (M l i j) := by
    simpa [Matrix.map_apply] using congrFun (congrFun (hM l) i) j
  rw [Equiv.neg_apply, hMl, ← star_pow, star_omegaRoot_pow_fin k (-l), neg_neg]

/-- Vanishing imaginary part of the inverse DFT of any conjugate-symmetric matrix family. -/
theorem idft_im_eq_zero_of_conjSymm {p m n : ℕ} [NeZero p]
    {M : Fin p → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ l : Fin p, M (-l) = (M l).map star)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    (((p : ℂ)⁻¹ • ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) • M l) i j).im = 0 := by
  have hconj := congrFun (congrFun (idft_eq_map_star_of_conjSymm hM k) i) j
  rw [Matrix.map_apply, RCLike.star_def] at hconj; exact Complex.conj_eq_iff_im.mp hconj

private lemma map_ofReal_map_re_of_eq_map_star {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : A.map star = A) : (A.map Complex.re).map Complex.ofReal = A := by
  ext i j; have hij := congrFun (congrFun hA i) j
  rw [Matrix.map_apply, RCLike.star_def] at hij
  apply Complex.ext <;> simp [Complex.conj_eq_iff_im.mp hij]

/-- Exact reconstruction of the inverse DFT of a conjugate-symmetric matrix family from its
entrywise real part. -/
theorem map_ofReal_map_re_idft_of_conjSymm {p m n : ℕ} [NeZero p]
    {M : Fin p → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ l : Fin p, M (-l) = (M l).map star)
    (k : Fin p) :
    (((p : ℂ)⁻¹ • ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) • M l).map
        Complex.re).map Complex.ofReal =
      (p : ℂ)⁻¹ • ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) • M l :=
  map_ofReal_map_re_of_eq_map_star (idft_eq_map_star_of_conjSymm hM k)

/-- One-dimensional Parseval identity for the unnormalized forward DFT of a real vector. -/
theorem sum_norm_sq_dft_real {p : ℕ} [NeZero p] (x : Fin p → ℝ) :
    ∑ k : Fin p, ‖∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * (x l : ℂ)‖ ^ 2 =
      (p : ℝ) * ∑ l : Fin p, (x l) ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hnorm_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj]
  simp_rw [hnorm_sq]
  have hexpand (k : Fin p) :
      (∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * (x l : ℂ)) *
          star (∑ m : Fin p, omegaRoot p ^ ((m : ℕ) * (k : ℕ)) * (x m : ℂ)) =
        ∑ l : Fin p, ∑ m : Fin p, (x l : ℂ) * (x m : ℂ) *
          (omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * star (omegaRoot p) ^ ((m : ℕ) * (k : ℕ))) := by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [star_mul', star_pow, star_complex_ofReal]; ring
  simp_rw [hexpand]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  have hinner (l : Fin p) :
      (∑ m : Fin p, ∑ k : Fin p, (x l : ℂ) * (x m : ℂ) *
          (omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * star (omegaRoot p) ^ ((m : ℕ) * (k : ℕ)))) =
        (p : ℂ) * (x l : ℂ) ^ 2 := by
    have hm (m : Fin p) :
        (∑ k : Fin p, (x l : ℂ) * (x m : ℂ) *
            (omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * star (omegaRoot p) ^ ((m : ℕ) * (k : ℕ)))) =
          (x l : ℂ) * (x m : ℂ) * if l = m then (p : ℂ) else 0 := by
      rw [← Finset.mul_sum, sum_omegaRoot_mul_star]
    simp_rw [hm]; rw [Finset.sum_eq_single l]
    · simp [sq, mul_comm]
    · intro m _ hml; simp [hml.symm]
    · exact fun hm' ↦ absurd (Finset.mem_univ l) hm'
  simp_rw [hinner, ← Finset.mul_sum]

/-- One-dimensional Parseval identity for the inverse DFT of a real vector. -/
theorem sum_norm_sq_idft_real {p : ℕ} [NeZero p] (d : Fin p → ℝ) :
    ∑ k : Fin p,
        ‖(p : ℂ)⁻¹ * ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (d l : ℂ)‖ ^ 2 =
      (p : ℝ)⁻¹ * ∑ l : Fin p, (d l) ^ 2 := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hterm (k : Fin p) :
      ‖(p : ℂ)⁻¹ * ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (d l : ℂ)‖ ^ 2 =
        ((p : ℝ)⁻¹) ^ 2 * ‖∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * (d l : ℂ)‖ ^ 2 := by
    have hconj :
        (∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (d l : ℂ)) =
          star (∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * (d l : ℂ)) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_mul', star_pow, star_complex_ofReal, mul_comm (k : ℕ)]
    rw [hconj, norm_mul, norm_inv, Complex.norm_natCast, norm_star, mul_pow]
  simp_rw [hterm, ← Finset.mul_sum, sum_norm_sq_dft_real]; field_simp [hpR]

end BlockDiagAndKroneckerDFT

/-! ### 4. Conjugate-symmetric full unitary SVD and partial squared-entry singular-value bound -/

section ConjSymmSVDAndEntryBound

/-- Entrywise complex conjugation of a matrix preserves its singular-value sequence. -/
theorem singularValues_map_star {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.toEuclideanLin (M.map star)).singularValues =
      (Matrix.toEuclideanLin M).singularValues :=
  Matrix.TProduct.singularValues_toEuclideanLin_map_star M

private lemma map_ofReal_mem_unitaryGroup {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal ∈ unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hconj : ((U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)ᴴ =
      ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ).map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hmul :
      (U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal *
          ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ).map Complex.ofReal =
        ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [Matrix.star_eq_conjTranspose, hconj, hmul, hU]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma exists_real_lifted_unitary_full_svd {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : unitaryGroup (Fin m) ℂ) (V : unitaryGroup (Fin n) ℂ),
      Matrix.IsUnitaryFullSVD (R.map Complex.ofReal) U
        (fun i ↦ (Matrix.toEuclideanLin (R.map Complex.ofReal)).singularValues i) V ∧
      (U : Matrix (Fin m) (Fin m) ℂ).map star = U ∧
      (V : Matrix (Fin n) (Fin n) ℂ).map star = V := by
  obtain ⟨U₀, V₀, σ₀, hSVD₀, -⟩ := Matrix.exists_unitary_full_svd R
  obtain ⟨hσ₀, hanti₀, hR⟩ := (Matrix.isUnitaryFullSVD_def R U₀ σ₀ V₀).mp hSVD₀
  let U : unitaryGroup (Fin m) ℂ :=
    ⟨(U₀ : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal, map_ofReal_mem_unitaryGroup U₀⟩
  let V : unitaryGroup (Fin n) ℂ :=
    ⟨(V₀ : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal, map_ofReal_mem_unitaryGroup V₀⟩
  have hSVD : Matrix.IsUnitaryFullSVD (R.map Complex.ofReal) U σ₀ V := by
    refine (Matrix.isUnitaryFullSVD_def _ U σ₀ V).mpr ⟨hσ₀, hanti₀, ?_⟩
    ext i j; have hij := congrFun (congrFun hR i) j
    simp only [Matrix.map_apply, U, V]; rw [hij]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.rectDiagMatrix_apply,
      Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul, star_trivial, star_complex_ofReal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> simp
  have hσ_eq : σ₀ = fun i : Fin (min m n) ↦
      (Matrix.toEuclideanLin (R.map Complex.ofReal)).singularValues i :=
    funext (Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD)
  refine ⟨U, V, hσ_eq ▸ hSVD, ?_, ?_⟩
  · ext i j; simp [U]
  · ext i j; simp [V]

private def conjSymmSelect {p n : ℕ}
    (U_c U_r : Fin p → unitaryGroup (Fin n) ℂ) (l : Fin p) : unitaryGroup (Fin n) ℂ :=
  if (l : ℕ) < ((-l : Fin p) : ℕ) then U_c l
  else if ((-l : Fin p) : ℕ) < (l : ℕ) then Matrix.UnitaryGroup.map_star (U_c (-l))
  else U_r l

private lemma coe_conjSymmSelect {p n : ℕ}
    (U_c U_r : Fin p → unitaryGroup (Fin n) ℂ) (k : Fin p) :
    (conjSymmSelect U_c U_r k : Matrix (Fin n) (Fin n) ℂ) =
      if (k : ℕ) < ((-k : Fin p) : ℕ) then (U_c k : Matrix (Fin n) (Fin n) ℂ)
      else if ((-k : Fin p) : ℕ) < (k : ℕ) then (U_c (-k) : Matrix (Fin n) (Fin n) ℂ).map star
      else (U_r k : Matrix (Fin n) (Fin n) ℂ) := by
  dsimp only [conjSymmSelect]; split_ifs <;> simp

private lemma conjSymmSelect_neg {p n : ℕ}
    {U_c U_r : Fin p → unitaryGroup (Fin n) ℂ}
    (hU_r : ∀ l, (U_r l : Matrix (Fin n) (Fin n) ℂ).map star = U_r l) (l : Fin p) :
    (conjSymmSelect U_c U_r (-l) : Matrix (Fin n) (Fin n) ℂ) =
      (conjSymmSelect U_c U_r l : Matrix (Fin n) (Fin n) ℂ).map star := by
  rw [coe_conjSymmSelect, coe_conjSymmSelect, neg_neg]
  rcases lt_trichotomy (l : ℕ) ((-l : Fin p) : ℕ) with hlt | heq | hgt
  · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
  · have hl_neg : -l = l := Fin.ext heq.symm
    have hlt_f : ¬ (l : ℕ) < ((-l : Fin p) : ℕ) := by omega
    have hgt_f : ¬ ((-l : Fin p) : ℕ) < (l : ℕ) := by omega
    simp only [hlt_f, hgt_f, ↓reduceIte]; rw [hl_neg, hU_r l]
  · simp only [not_lt.mpr hgt.le, hgt, ↓reduceIte]; ext i j; simp

/-- Any conjugate-symmetric family `M : Fin p → Matrix (Fin m) (Fin n) ℂ`
(`M (-l) = (M l).map star`) admits a conjugate-symmetric family of full unitary SVDs across all
modes `l : Fin p`. -/
theorem exists_conjSymm_unitary_full_svd {p m n : ℕ}
    {M : Fin p → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ l : Fin p, M (-l) = (M l).map star) :
    ∃ (Φ : Fin p → unitaryGroup (Fin m) ℂ) (Ψ : Fin p → unitaryGroup (Fin n) ℂ),
      (∀ l : Fin p, Matrix.IsUnitaryFullSVD (M l) (Φ l)
        (fun i ↦ (Matrix.toEuclideanLin (M l)).singularValues i) (Ψ l)) ∧
      (∀ l : Fin p,
        (Φ (-l) : Matrix (Fin m) (Fin m) ℂ) = (Φ l : Matrix (Fin m) (Fin m) ℂ).map star) ∧
      (∀ l : Fin p,
        (Ψ (-l) : Matrix (Fin n) (Fin n) ℂ) = (Ψ l : Matrix (Fin n) (Fin n) ℂ).map star) := by
  have h_cplx (l : Fin p) : ∃ (U : unitaryGroup (Fin m) ℂ) (V : unitaryGroup (Fin n) ℂ),
      Matrix.IsUnitaryFullSVD (M l) U
        (fun i ↦ (Matrix.toEuclideanLin (M l)).singularValues i) V := by
    obtain ⟨U, V, σ, hSVD, hσ⟩ := Matrix.exists_unitary_full_svd (M l)
    exact ⟨U, V, (funext hσ) ▸ hSVD⟩
  choose U_c V_c hSVD_c using h_cplx
  choose U_r V_r hSVD_r hU_r hV_r using
    fun l : Fin p ↦ exists_real_lifted_unitary_full_svd ((M l).map Complex.re)
  refine ⟨conjSymmSelect U_c U_r, conjSymmSelect V_c V_r, ?_,
    conjSymmSelect_neg hU_r, conjSymmSelect_neg hV_r⟩
  intro l
  rcases lt_trichotomy (l : ℕ) ((-l : Fin p) : ℕ) with hlt | heq | hgt
  · simp only [conjSymmSelect, hlt, ↓reduceIte]; exact hSVD_c l
  · have hl_neg : -l = l := Fin.ext heq.symm
    have hlt_f : ¬ (l : ℕ) < ((-l : Fin p) : ℕ) := by omega
    have hgt_f : ¬ ((-l : Fin p) : ℕ) < (l : ℕ) := by omega
    simp only [conjSymmSelect, hlt_f, hgt_f, ↓reduceIte]
    have hM_real : (((M l).map Complex.re).map Complex.ofReal) = M l := by
      apply map_ofReal_map_re_of_eq_map_star; have h := hM l; rw [hl_neg] at h; exact h.symm
    simpa [hM_real] using hSVD_r l
  · simp only [conjSymmSelect, not_lt.mpr hgt.le, hgt, ↓reduceIte]
    obtain ⟨hσ, hanti, hA⟩ := (Matrix.isUnitaryFullSVD_def _ _ _ _).mp (hSVD_c (-l))
    have hσ_eq : (Matrix.toEuclideanLin (M (-l))).singularValues =
        (Matrix.toEuclideanLin (M l)).singularValues := by rw [hM l, singularValues_map_star]
    refine (Matrix.isUnitaryFullSVD_def _ _ _ _).mpr ⟨fun i ↦ hσ_eq ▸ hσ i, hσ_eq ▸ hanti, ?_⟩
    have hM_eq : M l = (M (-l)).map star := by rw [hM l]; ext i j; simp
    rw [← hσ_eq, hM_eq]
    conv_lhs => rw [hA]
    ext i j
    simp only [Matrix.UnitaryGroup.map_star_coe, Matrix.map_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.rectDiagMatrix_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · simp only [RCLike.star_def, RCLike.conj_ofReal]
    · simp only [star_zero]

private lemma sum_ite_lt_eq_sum_castLE {k s : ℕ} (hs : s ≤ k) (f : Fin k → ℝ) :
    (∑ q : Fin k, if (q : ℕ) < s then f q else 0) = ∑ r : Fin s, f (Fin.castLE hs r) := by
  have himg : ∑ r : Fin s, f (Fin.castLE hs r) =
      ∑ q ∈ Finset.univ.image (Fin.castLE hs), if (q : ℕ) < s then f q else 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hs h)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]
  rw [himg]
  refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_).symm
  have hnot : ¬ (q : ℕ) < s := fun hlt ↦
    hq (Finset.mem_image.mpr ⟨⟨q, hlt⟩, Finset.mem_univ _, rfl⟩)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private lemma mul_conjTranspose_diag_re {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) :
    ((A * Aᴴ) i i).re = ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma row_norm_sq_eq_of_isUnitaryFullSVD {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ} {U : unitaryGroup (Fin m) ℂ}
    {σ : Fin (min m n) → ℝ} {V : unitaryGroup (Fin n) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD M U σ V) (i : Fin m) :
    ∑ j : Fin n, ‖M i j‖ ^ 2 =
      ∑ q : Fin (min m n),
        ‖(U : Matrix (Fin m) (Fin m) ℂ) i (Fin.castLE (min_le_left m n) q)‖ ^ 2 * (σ q) ^ 2 := by
  obtain ⟨_, _, hM⟩ := (Matrix.isUnitaryFullSVD_def M U σ V).mp hSVD
  set S : Matrix (Fin m) (Fin n) ℂ := Matrix.rectDiagMatrix (fun q ↦ RCLike.ofReal (σ q))
  have hVV : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
  have hMM : M * Mᴴ = (U : Matrix (Fin m) (Fin m) ℂ) * (S * Sᴴ) *
      (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    calc
      M * Mᴴ = ((U : Matrix (Fin m) (Fin m) ℂ) * S * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
          ((U : Matrix (Fin m) (Fin m) ℂ) * S * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ := by rw [hM]
      _ = (U : Matrix (Fin m) (Fin m) ℂ) * S *
            ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ)) * Sᴴ *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (U : Matrix (Fin m) (Fin m) ℂ) * (S * Sᴴ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
          rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hdiag := congrArg Complex.re (congrFun (congrFun hMM i) i)
  have hrhs :
      (((U : Matrix (Fin m) (Fin m) ℂ) * (S * Sᴴ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) i i).re =
        ∑ k : Fin m, if hk : (k : ℕ) < min m n then
          ‖(U : Matrix (Fin m) (Fin m) ℂ) i k‖ ^ 2 * (σ ⟨k, hk⟩) ^ 2 else 0 := by
    rw [Matrix.rectDiagMatrix_mul_conjTranspose, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    split_ifs with hk
    · have hcoe (x : ℝ) : (RCLike.ofReal x : ℂ) = (x : ℂ) := rfl
      have hmul : (U : Matrix (Fin m) (Fin m) ℂ) i k * star ((U : Matrix (Fin m) (Fin m) ℂ) i k) =
          ((‖(U : Matrix (Fin m) (Fin m) ℂ) i k‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hterm : (U : Matrix (Fin m) (Fin m) ℂ) i k *
            ((RCLike.ofReal (σ ⟨k, hk⟩) : ℂ) * star (RCLike.ofReal (σ ⟨k, hk⟩) : ℂ)) *
            star ((U : Matrix (Fin m) (Fin m) ℂ) i k) =
          (((‖(U : Matrix (Fin m) (Fin m) ℂ) i k‖ ^ 2 * (σ ⟨k, hk⟩) ^ 2 : ℝ) : ℂ)) := by
        rw [hcoe, star_complex_ofReal]
        calc
          (U : Matrix (Fin m) (Fin m) ℂ) i k * ((σ ⟨k, hk⟩ : ℂ) * (σ ⟨k, hk⟩ : ℂ)) *
              star ((U : Matrix (Fin m) (Fin m) ℂ) i k)
              = ((U : Matrix (Fin m) (Fin m) ℂ) i k * star ((U : Matrix (Fin m) (Fin m) ℂ) i k)) *
                  ((σ ⟨k, hk⟩ : ℂ) * (σ ⟨k, hk⟩ : ℂ)) := by ring
          _ = (((‖(U : Matrix (Fin m) (Fin m) ℂ) i k‖ ^ 2 * (σ ⟨k, hk⟩) ^ 2 : ℝ) : ℂ)) := by
              rw [hmul]; push_cast; ring
      rw [hterm, Complex.ofReal_re]
    · simp
  rw [mul_conjTranspose_diag_re, hrhs] at hdiag; rw [hdiag]
  have hconv :
      (∑ k : Fin m, if hk : (k : ℕ) < min m n then
          ‖(U : Matrix (Fin m) (Fin m) ℂ) i k‖ ^ 2 * (σ ⟨k, hk⟩) ^ 2 else 0) =
        ∑ k : Fin m, if (k : ℕ) < min m n then ‖(U : Matrix (Fin m) (Fin m) ℂ) i k‖ ^ 2 *
          (if hk : (k : ℕ) < min m n then (σ ⟨k, hk⟩) ^ 2 else 0) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
  rw [hconv, sum_ite_lt_eq_sum_castLE (min_le_left m n)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Fin.val_castLE, q.isLt, ↓reduceDIte]

/-- The sum of squared moduli of any `s` distinct entries of `M : Matrix (Fin m) (Fin n) ℂ`
(`s ≤ min m n`) is bounded above by the sum of the top `s` squared singular values of `M`. -/
theorem sum_norm_sq_apply_le_sum_singularValues_sq {m n s : ℕ} (hs : s ≤ min m n)
    (M : Matrix (Fin m) (Fin n) ℂ) {idx : Fin s → Fin m × Fin n}
    (hidx : Function.Injective idx) :
    ∑ r : Fin s, ‖M (idx r).1 (idx r).2‖ ^ 2 ≤
      ∑ r : Fin s, ((Matrix.toEuclideanLin M).singularValues r) ^ 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  obtain ⟨U, V, σ, hSVD, hσ⟩ := Matrix.exists_unitary_full_svd M
  obtain ⟨hσ_nonneg, hσ_anti, -⟩ := (Matrix.isUnitaryFullSVD_def M U σ V).mp hSVD
  let I : Finset (Fin m) := Finset.univ.image (fun r : Fin s ↦ (idx r).1)
  have hI_card : I.card ≤ s := by
    simpa using (Finset.card_image_le : I.card ≤ (Finset.univ : Finset (Fin s)).card)
  have hentry_le_rows :
      ∑ r : Fin s, ‖M (idx r).1 (idx r).2‖ ^ 2 ≤ ∑ i ∈ I, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun x : Fin m × Fin n ↦ ‖M x.1 x.2‖ ^ 2)
      (fun a _ b _ hab ↦ hidx hab), ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
    intro x hx; obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), Finset.mem_univ _⟩
  let qCast : Fin (min m n) → Fin m := Fin.castLE (min_le_left m n)
  let w : Fin (min m n) → ℝ := fun q ↦ ∑ i ∈ I, ‖(U : Matrix (Fin m) (Fin m) ℂ) i (qCast q)‖ ^ 2
  have hrows_eq :
      ∑ i ∈ I, ∑ j : Fin n, ‖M i j‖ ^ 2 = ∑ q : Fin (min m n), w q * (σ q) ^ 2 := by
    calc
      ∑ i ∈ I, ∑ j : Fin n, ‖M i j‖ ^ 2
          = ∑ i ∈ I, ∑ q : Fin (min m n),
              ‖(U : Matrix (Fin m) (Fin m) ℂ) i (qCast q)‖ ^ 2 * (σ q) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ row_norm_sq_eq_of_isUnitaryFullSVD hSVD i
      _ = ∑ q : Fin (min m n),
            ∑ i ∈ I, ‖(U : Matrix (Fin m) (Fin m) ℂ) i (qCast q)‖ ^ 2 * (σ q) ^ 2 :=
            Finset.sum_comm
      _ = ∑ q : Fin (min m n), w q * (σ q) ^ 2 :=
            Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
  have hw_nonneg (q : Fin (min m n)) : 0 ≤ w q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_le_one (q : Fin (min m n)) : w q ≤ 1 := by
    have hUU : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hcol : ∑ i : Fin m, ‖(U : Matrix (Fin m) (Fin m) ℂ) i (qCast q)‖ ^ 2 = 1 := by
      have h := congrArg Complex.re (congrFun (congrFun hUU (qCast q)) (qCast q))
      rw [mul_conjTranspose_diag_re, Matrix.one_apply_eq, Complex.one_re] at h
      simpa [Matrix.conjTranspose_apply] using h
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hcol.le
  have hsum_w : ∑ q : Fin (min m n), w q ≤ (s : ℝ) := by
    have hUU' : (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    have hrow (i : Fin m) :
        ∑ q : Fin (min m n), ‖(U : Matrix (Fin m) (Fin m) ℂ) i (qCast q)‖ ^ 2 ≤ 1 := by
      rw [← sum_ite_lt_eq_sum_castLE (min_le_left m n)
        (fun k : Fin m ↦ ‖(U : Matrix (Fin m) (Fin m) ℂ) i k‖ ^ 2)]
      have hfull : ∑ k : Fin m, ‖(U : Matrix (Fin m) (Fin m) ℂ) i k‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (congrFun (congrFun hUU' i) i)
        rwa [mul_conjTranspose_diag_re, Matrix.one_apply_eq, Complex.one_re] at h
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hfull.le
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    calc
      ∑ q : Fin (min m n), w q
          = ∑ i ∈ I, ∑ q : Fin (min m n), ‖(U : Matrix (Fin m) (Fin m) ℂ) i (qCast q)‖ ^ 2 :=
            Finset.sum_comm
      _ ≤ ∑ _i ∈ I, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (I.card : ℝ) := by simp
      _ ≤ (s : ℝ) := Nat.cast_le.mpr hI_card
  let a : Fin (min m n) → ℝ := fun q ↦ (σ q) ^ 2
  have ha_anti : Antitone a := fun x y hxy ↦ pow_le_pow_left₀ (hσ_nonneg y) (hσ_anti hxy) 2
  let q₀ : Fin (min m n) := ⟨s - 1, by omega⟩
  let c : ℝ := a q₀
  have hc_nonneg : 0 ≤ c := sq_nonneg _
  have hpt (q : Fin (min m n)) :
      w q * a q ≤ (if (q : ℕ) < s then a q else 0) + (w q - if (q : ℕ) < s then 1 else 0) * c := by
    split_ifs with hqs
    · have hca : c ≤ a q := ha_anti (Fin.le_def.mpr (by dsimp [q₀]; omega))
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw_le_one q))
        (sub_nonneg.mpr hca)]
    · simpa using mul_le_mul_of_nonneg_left
        (ha_anti (Fin.le_def.mpr (by dsimp [q₀]; omega))) (hw_nonneg q)
  have hkyfan : ∑ q : Fin (min m n), w q * a q ≤
      ∑ r : Fin s, ((Matrix.toEuclideanLin M).singularValues r) ^ 2 := by
    have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦ hpt q
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      sum_ite_lt_eq_sum_castLE hs a, sum_ite_lt_eq_sum_castLE hs (fun _ ↦ (1 : ℝ))] at hsum
    have hones : (∑ _r : Fin s, (1 : ℝ)) = (s : ℝ) := by simp
    rw [hones] at hsum
    have hrem : (∑ q : Fin (min m n), w q - (s : ℝ)) * c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum_w) hc_nonneg
    have htarget : ∑ r : Fin s, a (Fin.castLE hs r) =
        ∑ r : Fin s, ((Matrix.toEuclideanLin M).singularValues r) ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by simp [a, hσ (Fin.castLE hs r)]
    linarith
  exact hentry_le_rows.trans (hrows_eq.le.trans hkyfan)

end ConjSymmSVDAndEntryBound

end Papers.arxiv_2104_05329
