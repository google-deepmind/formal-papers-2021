module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Third-Order T-Product Tensors, DFT Block-Diagonalization, and Real T-Eigenvalue Decomposition

This module formalizes the T-product algebraic and spectral foundations in Section 2.1 of
*T-product Tensor Expander Chernoff Bound* (`arXiv:2109.13831v1`) on third-order tensors
`Tensor3 m n p 𝕜 := Fin p → Matrix (Fin m) (Fin n) 𝕜` using `Matrix.blockCirculant` and
`Matrix.posDFTMatrix` from `PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT`:

1. **T-product algebra**: `bcirc`, `bcircInv`, `unfold`, `fold`, the T-product `C ⋆ₜ D`, identity
   tensor `tOne`, transpose `tTranspose`, conjugate transpose `tConjTranspose`, symmetry
   `IsTSymm` / `IsTHermitian`, orthogonality `IsTOrthogonal`, unitarity `IsTUnitary`, and
   f-diagonality `IsFDiagonal`.
2. **TPD/TPSD & DFT block-diagonalization**: `tInner`, `IsTPD`, `IsTPSD`, Loewner order `tLe`,
   `isTPD_iff_bcirc_posDef`, `isTPSD_iff_bcirc_posSemidef`, and the frequency-block
   characterization (`isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq`).
3. **Trace, determinant, T-eigenvalues, and T-eigenvalue decomposition**: `tTrace` and
   `bcircTrace`, trace linearity/transpose/commutativity (`tTrace_smul_add`, `tTrace_tTranspose`,
   `tTrace_tMul_comm`), `tDet`, real symmetric T-eigenvalue decomposition
   (`exists_tEigenvalue_decomp`), and TPD/TPSD eigenvalue positivity.

Courant–Fischer variational characterizations (Theorem 4) are proved in `CompoundNorms.lean`.

## Main declarations

- `Papers.arxiv_2109_13831.Tensor3`, `bcirc`, `bcircInv`, `unfold`, `fold`, `tMul`, `tOne`,
  `tTranspose`, `tConjTranspose`, `IsTSymm`, `IsTHermitian`, `IsTOrthogonal`, `IsTUnitary`,
  `IsFDiagonal`, `tInner`, `IsTPD`, `IsTPSD`, `tLe`, `tLt`.
- `isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq`, `tTrace`, `bcircTrace`,
  `tTrace_smul_add`, `tTrace_tTranspose`, `tTrace_tMul_comm`, `tDet`, `exists_tEigenvalue_decomp`.

## Source correspondence

- `TProd_Major_Expander_v2.tex` (`arXiv:2109.13831v1`, Section 2.1):
  - Eq. (241)–(273): `bcirc`, `unfold`, `fold`, `tMul`, `tTranspose`, `tConjTranspose`, `tOne`.
  - Eq. (291), Theorem 2:
    `isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq`.
  - Eq. (339), Lemma 1:
    `tTrace`, `tTrace_smul_add`, `tTrace_tTranspose`, `tTrace_tMul_comm`.
  - Eq. (393), Theorem 3:
    `tDet`, `exists_tEigenvalue_decomp`.

## Formalization Notes

- Eq. (437) claims `tTrace C` equals the sum of all T-eigenvalues of `C`; in fact, the sum of all
  T-eigenvalues equals `bcircTrace C = (bcirc C).trace = p * (C 0).trace`, which differs from
  `tTrace C = ∑ k, (C k).trace` for `p ≥ 2` (counterexample in `WitnessesAndErrata.lean`).
- Eq. (241) writes `unfold(C)` for `unfold(D)` on the RHS of `C ⋆ D`, and Eq. (278)/(291) write
  `F_m` / `1/(m*p)` where the Fourier transform acts along the third mode of length `p`.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder InnerProductSpace

namespace Papers.arxiv_2109_13831

/-! ### 1. Third-Order Tensors, Block Circulant, Unfold/Fold, and T-Product -/

/-- A third-order tensor of dimensions `m × n × p` over `𝕜`, stored by its `p` frontal slices
`Fin p → Matrix (Fin m) (Fin n) 𝕜`. -/
abbrev Tensor3 (m n p : ℕ) (𝕜 : Type*) := Fin p → Matrix (Fin m) (Fin n) 𝕜

section BasicOps

/-- Block-circulant matricization `bcirc(C)` of size `(p * m) × (p * n)`. -/
def bcirc {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) 𝕜 :=
  Matrix.blockCirculant C

theorem bcirc_def {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    bcirc C = Matrix.blockCirculant C := rfl

@[simp, grind =]
theorem bcirc_apply {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) (k l : Fin p)
    (i : Fin m) (j : Fin n) :
    bcirc C (k, i) (l, j) = C (k - l) i j := rfl

/-- Left inverse `bcirc⁻¹` recovering the frontal slices from the zeroth block column. -/
def bcircInv {m n p : ℕ} [NeZero p] {𝕜 : Type*}
    (M : Matrix (Fin p × Fin m) (Fin p × Fin n) 𝕜) : Tensor3 m n p 𝕜 :=
  fun k ↦ Matrix.of fun i j ↦ M (k, i) (0, j)

theorem bcircInv_def {m n p : ℕ} [NeZero p] {𝕜 : Type*}
    (M : Matrix (Fin p × Fin m) (Fin p × Fin n) 𝕜) :
    bcircInv M = fun k ↦ Matrix.of fun i j ↦ M (k, i) (0, j) := rfl

@[simp, grind =]
theorem bcircInv_bcirc {m n p : ℕ} [NeZero p] {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    bcircInv (bcirc C) = C := by
  ext k i j; simp [bcircInv_def, bcirc_apply]

theorem bcirc_injective {m n p : ℕ} [NeZero p] {𝕜 : Type*} :
    Function.Injective (bcirc : Tensor3 m n p 𝕜 → _) := by
  intro C D h
  have := congrArg bcircInv h
  simpa only [bcircInv_bcirc] using this

@[simp]
theorem bcirc_inj {m n p : ℕ} [NeZero p] {𝕜 : Type*} {C D : Tensor3 m n p 𝕜} :
    bcirc C = bcirc D ↔ C = D :=
  bcirc_injective.eq_iff

theorem bcirc_bcircInv_of_isBlockCirculant {m n p : ℕ} [NeZero p] {𝕜 : Type*}
    {M : Matrix (Fin p × Fin m) (Fin p × Fin n) 𝕜} (hM : Matrix.IsBlockCirculant M) :
    bcirc (bcircInv M) = M :=
  (Matrix.eq_blockCirculant_of_isBlockCirculant hM).symm

/-- Vertical unfolding `unfold(C)` stacking the `p` frontal slices into a `(p * m) × n` matrix. -/
def unfold {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    Matrix (Fin p × Fin m) (Fin n) 𝕜 :=
  Matrix.of fun p i ↦ C p.1 p.2 i

theorem unfold_def {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    unfold C = Matrix.of fun p i ↦ C p.1 p.2 i := rfl

@[simp, grind =]
theorem unfold_apply {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) (k : Fin p)
    (i : Fin m) (j : Fin n) :
    unfold C (k, i) j = C k i j := rfl

/-- Inverse `fold` of `unfold`, slicing a `(p * m) × n` matrix into `p` frontal slices. -/
def fold {m n p : ℕ} {𝕜 : Type*} (M : Matrix (Fin p × Fin m) (Fin n) 𝕜) :
    Tensor3 m n p 𝕜 :=
  fun k ↦ Matrix.of fun i j ↦ M (k, i) j

theorem fold_def {m n p : ℕ} {𝕜 : Type*} (M : Matrix (Fin p × Fin m) (Fin n) 𝕜) :
    fold M = fun k ↦ Matrix.of fun i j ↦ M (k, i) j := rfl

@[simp, grind =]
theorem fold_apply {m n p : ℕ} {𝕜 : Type*} (M : Matrix (Fin p × Fin m) (Fin n) 𝕜)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    fold M k i j = M (k, i) j := rfl

@[simp]
theorem fold_unfold {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    fold (unfold C) = C := by
  ext k i j; simp [fold_apply, unfold_apply]

@[simp]
theorem unfold_fold {m n p : ℕ} {𝕜 : Type*} (M : Matrix (Fin p × Fin m) (Fin n) 𝕜) :
    unfold (fold M) = M := by
  ext ⟨k, i⟩ j; simp [unfold_apply, fold_apply]

/-- The **T-product** `C ⋆ₜ D := fold (bcirc C * unfold D)`. -/
def tMul {m n l p : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m n p 𝕜) (D : Tensor3 n l p 𝕜) : Tensor3 m l p 𝕜 :=
  fold (bcirc C * unfold D)

/-- Scoped infix notation for the T-product. -/
scoped infixl:70 " ⋆ₜ " => tMul

theorem tMul_def {m n l p : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m n p 𝕜) (D : Tensor3 n l p 𝕜) :
    C ⋆ₜ D = fold (bcirc C * unfold D) := rfl

theorem tMul_apply {m n l p : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m n p 𝕜) (D : Tensor3 n l p 𝕜) (k : Fin p) (i : Fin m) (j : Fin l) :
    (C ⋆ₜ D) k i j = ∑ d : Fin p, (C (k - d) * D d) i j := by
  simp only [tMul_def, fold_apply, Matrix.mul_apply, Fintype.sum_prod_type, unfold_apply,
    bcirc_apply]

theorem tMul_eq_sum_slice {m n l p : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m n p 𝕜) (D : Tensor3 n l p 𝕜) (k : Fin p) :
    (C ⋆ₜ D) k = ∑ d : Fin p, C (k - d) * D d := by
  ext i j; rw [tMul_apply, Matrix.sum_apply]

@[simp]
theorem bcirc_tMul {m n l p : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m n p 𝕜) (D : Tensor3 n l p 𝕜) :
    bcirc (C ⋆ₜ D) = bcirc C * bcirc D := by
  rw [bcirc_def, bcirc_def, bcirc_def, Matrix.blockCirculant_mul]
  ext ⟨k, i⟩ ⟨r, j⟩
  rw [Matrix.blockCirculant_apply, Matrix.blockCirculant_apply, tMul_eq_sum_slice]

@[simp]
theorem bcirc_zero {m n p : ℕ} {𝕜 : Type*} [Zero 𝕜] :
    bcirc (0 : Tensor3 m n p 𝕜) = 0 :=
  Matrix.blockCirculant_zero

@[simp]
theorem bcirc_add {m n p : ℕ} {𝕜 : Type*} [Add 𝕜] (C D : Tensor3 m n p 𝕜) :
    bcirc (C + D) = bcirc C + bcirc D :=
  Matrix.blockCirculant_add C D

@[simp]
theorem bcirc_neg {m n p : ℕ} {𝕜 : Type*} [Neg 𝕜] (C : Tensor3 m n p 𝕜) :
    bcirc (-C) = -bcirc C :=
  Matrix.blockCirculant_neg C

@[simp]
theorem bcirc_sub {m n p : ℕ} {𝕜 : Type*} [Sub 𝕜] (C D : Tensor3 m n p 𝕜) :
    bcirc (C - D) = bcirc C - bcirc D :=
  Matrix.blockCirculant_sub C D

@[simp]
theorem bcirc_smul {m n p : ℕ} {𝕜 R : Type*} [SMul R 𝕜] (r : R) (C : Tensor3 m n p 𝕜) :
    bcirc (r • C) = r • bcirc C :=
  Matrix.blockCirculant_smul r C

/-- The T-product identity tensor `I_{m,m,p}` with identity first frontal slice and zero other
slices. -/
def tOne (m p : ℕ) (𝕜 : Type*) [NeZero p] [Zero 𝕜] [One 𝕜] : Tensor3 m m p 𝕜 :=
  Pi.single (0 : Fin p) (1 : Matrix (Fin m) (Fin m) 𝕜)

theorem tOne_def (m p : ℕ) (𝕜 : Type*) [NeZero p] [Zero 𝕜] [One 𝕜] :
    tOne m p 𝕜 = Pi.single (0 : Fin p) (1 : Matrix (Fin m) (Fin m) 𝕜) := rfl

@[simp]
theorem bcirc_tOne {m p : ℕ} {𝕜 : Type*} [NeZero p] [Zero 𝕜] [One 𝕜] :
    bcirc (tOne m p 𝕜) = 1 :=
  Matrix.blockCirculant_one

@[simp]
theorem tMul_zero {m n l p : ℕ} {𝕜 : Type*} [Semiring 𝕜] (C : Tensor3 m n p 𝕜) :
    C ⋆ₜ (0 : Tensor3 n l p 𝕜) = 0 := by
  ext k i j; simp [tMul_apply]

@[simp]
theorem zero_tMul {m n l p : ℕ} {𝕜 : Type*} [Semiring 𝕜] (D : Tensor3 n l p 𝕜) :
    (0 : Tensor3 m n p 𝕜) ⋆ₜ D = 0 := by
  ext k i j; simp [tMul_apply]

theorem tMul_assoc {m n l r p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (A : Tensor3 m n p 𝕜) (B : Tensor3 n l p 𝕜) (C : Tensor3 l r p 𝕜) :
    (A ⋆ₜ B) ⋆ₜ C = A ⋆ₜ (B ⋆ₜ C) := by
  apply bcirc_injective; simp [Matrix.mul_assoc]

@[simp]
theorem tOne_tMul {m n p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (A : Tensor3 m n p 𝕜) : tOne m p 𝕜 ⋆ₜ A = A := by
  apply bcirc_injective; simp

@[simp]
theorem tMul_tOne {m n p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (A : Tensor3 m n p 𝕜) : A ⋆ₜ tOne n p 𝕜 = A := by
  apply bcirc_injective; simp

theorem tMul_add {m n l p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (A : Tensor3 m n p 𝕜) (B C : Tensor3 n l p 𝕜) :
    A ⋆ₜ (B + C) = A ⋆ₜ B + A ⋆ₜ C := by
  apply bcirc_injective; simp [Matrix.mul_add]

theorem add_tMul {m n l p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (A B : Tensor3 m n p 𝕜) (C : Tensor3 n l p 𝕜) :
    (A + B) ⋆ₜ C = A ⋆ₜ C + B ⋆ₜ C := by
  apply bcirc_injective; simp [Matrix.add_mul]

theorem smul_tMul {m n l p : ℕ} [NeZero p] {𝕜 : Type*} [CommSemiring 𝕜]
    (c : 𝕜) (A : Tensor3 m n p 𝕜) (B : Tensor3 n l p 𝕜) :
    (c • A) ⋆ₜ B = c • (A ⋆ₜ B) := by
  apply bcirc_injective; simp [Matrix.smul_mul]

theorem tMul_smul {m n l p : ℕ} [NeZero p] {𝕜 : Type*} [CommSemiring 𝕜]
    (c : 𝕜) (A : Tensor3 m n p 𝕜) (B : Tensor3 n l p 𝕜) :
    A ⋆ₜ (c • B) = c • (A ⋆ₜ B) := by
  apply bcirc_injective; simp [Matrix.mul_smul]

/-- T-transpose `Cᵀ := bcirc⁻¹ ((bcirc C)ᵀ)`. -/
def tTranspose {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) : Tensor3 n m p 𝕜 :=
  fun k ↦ (C (-k))ᵀ

theorem tTranspose_def {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    tTranspose C = fun k ↦ (C (-k))ᵀ := rfl

@[simp]
theorem bcirc_tTranspose {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    bcirc (tTranspose C) = (bcirc C)ᵀ := by
  rw [bcirc_def, bcirc_def, Matrix.transpose_blockCirculant]; rfl

@[simp]
theorem tTranspose_tTranspose {m n p : ℕ} {𝕜 : Type*} (C : Tensor3 m n p 𝕜) :
    tTranspose (tTranspose C) = C := by
  ext k i j; simp [tTranspose_def]

theorem tTranspose_tMul {m n l p : ℕ} [NeZero p] {𝕜 : Type*} [CommSemiring 𝕜]
    (A : Tensor3 m n p 𝕜) (B : Tensor3 n l p 𝕜) :
    tTranspose (A ⋆ₜ B) = tTranspose B ⋆ₜ tTranspose A := by
  apply bcirc_injective; simp [Matrix.transpose_mul]

/-- T-conjugate-transpose `Cᴴ := bcirc⁻¹ ((bcirc C)ᴴ)`. -/
def tConjTranspose {m n p : ℕ} {𝕜 : Type*} [Star 𝕜] (C : Tensor3 m n p 𝕜) : Tensor3 n m p 𝕜 :=
  fun k ↦ (C (-k))ᴴ

theorem tConjTranspose_def {m n p : ℕ} {𝕜 : Type*} [Star 𝕜] (C : Tensor3 m n p 𝕜) :
    tConjTranspose C = fun k ↦ (C (-k))ᴴ := rfl

@[simp]
theorem bcirc_tConjTranspose {m n p : ℕ} {𝕜 : Type*} [Star 𝕜] (C : Tensor3 m n p 𝕜) :
    bcirc (tConjTranspose C) = (bcirc C)ᴴ := by
  rw [bcirc_def, bcirc_def, Matrix.conjTranspose_blockCirculant]; rfl

@[simp]
theorem tConjTranspose_tConjTranspose {m n p : ℕ} {𝕜 : Type*} [InvolutiveStar 𝕜]
    (C : Tensor3 m n p 𝕜) :
    tConjTranspose (tConjTranspose C) = C := by
  ext k i j; simp [tConjTranspose_def]

theorem tConjTranspose_tMul {m n l p : ℕ} [NeZero p] {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    (A : Tensor3 m n p 𝕜) (B : Tensor3 n l p 𝕜) :
    tConjTranspose (A ⋆ₜ B) = tConjTranspose B ⋆ₜ tConjTranspose A := by
  apply bcirc_injective; simp [Matrix.conjTranspose_mul]

/-- Entrywise map on a third-order tensor. -/
def tMap {m n p : ℕ} {𝕜 𝕜' : Type*} (f : 𝕜 → 𝕜') (C : Tensor3 m n p 𝕜) :
    Tensor3 m n p 𝕜' :=
  fun k ↦ (C k).map f

theorem tMap_def {m n p : ℕ} {𝕜 𝕜' : Type*} (f : 𝕜 → 𝕜') (C : Tensor3 m n p 𝕜) :
    tMap f C = fun k ↦ (C k).map f := rfl

@[simp, grind =]
theorem tMap_apply {m n p : ℕ} {𝕜 𝕜' : Type*} (f : 𝕜 → 𝕜') (C : Tensor3 m n p 𝕜)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    tMap f C k i j = f (C k i j) := rfl

@[simp]
theorem bcirc_tMap {m n p : ℕ} {𝕜 𝕜' : Type*} (f : 𝕜 → 𝕜') (C : Tensor3 m n p 𝕜) :
    bcirc (tMap f C) = (bcirc C).map f := rfl

/-- Canonical embedding of a real third-order tensor into a complex one. -/
abbrev tToComplex {m n p : ℕ} (C : Tensor3 m n p ℝ) : Tensor3 m n p ℂ :=
  tMap Complex.ofReal C

theorem tToComplex_apply {m n p : ℕ} (C : Tensor3 m n p ℝ)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    tToComplex C k i j = Complex.ofReal (C k i j) := rfl

@[simp]
theorem bcirc_tToComplex {m n p : ℕ} (C : Tensor3 m n p ℝ) :
    bcirc (tToComplex C) = (bcirc C).map Complex.ofReal := rfl

theorem tToComplex_tMul {m n l p : ℕ} [NeZero p] (A : Tensor3 m n p ℝ) (B : Tensor3 n l p ℝ) :
    tToComplex (A ⋆ₜ B) = tToComplex A ⋆ₜ tToComplex B := by
  apply bcirc_injective
  simp only [bcirc_tToComplex, bcirc_tMul]
  ext x y
  simp [Matrix.mul_apply]

/-- A square tensor `C` is **T-symmetric** when `Cᵀ = C`. -/
def IsTSymm {m p : ℕ} {𝕜 : Type*} (C : Tensor3 m m p 𝕜) : Prop :=
  tTranspose C = C

/-- A square tensor `C` is **T-Hermitian** when `Cᴴ = C`. -/
def IsTHermitian {m p : ℕ} {𝕜 : Type*} [Star 𝕜] (C : Tensor3 m m p 𝕜) : Prop :=
  tConjTranspose C = C

theorem isTSymm_iff_bcirc_isSymm {m p : ℕ} [NeZero p] {𝕜 : Type*} (C : Tensor3 m m p 𝕜) :
    IsTSymm C ↔ (bcirc C).IsSymm := by
  rw [IsTSymm, Matrix.IsSymm, ← bcirc_inj, bcirc_tTranspose]

theorem isTHermitian_iff_bcirc_isHermitian {m p : ℕ} [NeZero p] {𝕜 : Type*} [Star 𝕜]
    (C : Tensor3 m m p 𝕜) :
    IsTHermitian C ↔ (bcirc C).IsHermitian := by
  rw [IsTHermitian, Matrix.IsHermitian, ← bcirc_inj, bcirc_tConjTranspose]

theorem isTSymm_iff_isTHermitian_real {m p : ℕ} (C : Tensor3 m m p ℝ) :
    IsTSymm C ↔ IsTHermitian C := by
  simp [IsTSymm, IsTHermitian, tTranspose_def, tConjTranspose_def]

/-- A real square tensor `U` is **T-orthogonal** when `Uᵀ ⋆ₜ U = I_{m,m,p}`. -/
def IsTOrthogonal {m p : ℕ} [NeZero p] (U : Tensor3 m m p ℝ) : Prop :=
  tTranspose U ⋆ₜ U = tOne m p ℝ

/-- A complex square tensor `U` is **T-unitary** when `Uᴴ ⋆ₜ U = I_{m,m,p}`. -/
def IsTUnitary {m p : ℕ} [NeZero p] (U : Tensor3 m m p ℂ) : Prop :=
  tConjTranspose U ⋆ₜ U = tOne m p ℂ

theorem isTOrthogonal_iff_bcirc_mem_orthogonalGroup {m p : ℕ} [NeZero p]
    (U : Tensor3 m m p ℝ) :
    IsTOrthogonal U ↔ bcirc U ∈ Matrix.orthogonalGroup (Fin p × Fin m) ℝ := by
  rw [IsTOrthogonal, ← bcirc_inj, bcirc_tMul, bcirc_tTranspose, bcirc_tOne,
    Matrix.mem_orthogonalGroup_iff']

theorem isTUnitary_iff_bcirc_mem_unitaryGroup {m p : ℕ} [NeZero p]
    (U : Tensor3 m m p ℂ) :
    IsTUnitary U ↔ bcirc U ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ := by
  rw [IsTUnitary, ← bcirc_inj, bcirc_tMul, bcirc_tConjTranspose, bcirc_tOne,
    Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]

/-- A tensor `D` is **F-diagonal** when every frontal slice `D k` is a diagonal matrix. -/
def IsFDiagonal {m p : ℕ} {𝕜 : Type*} [Zero 𝕜] (D : Tensor3 m m p 𝕜) : Prop :=
  ∀ k : Fin p, ∀ i j : Fin m, i ≠ j → D k i j = 0

end BasicOps

/-! ### 2. Inner Product, TPD/TPSD, and DFT Block-Diagonalization -/

section InnerAndPD

/-- Frobenius inner product `⟨C, D⟩ = ∑ k i j, star (c_{ijk}) * d_{ijk}` of third-order
tensors. -/
def tInner {m n p : ℕ} {𝕜 : Type*} [Semiring 𝕜] [Star 𝕜]
    (C D : Tensor3 m n p 𝕜) : 𝕜 :=
  ∑ k : Fin p, ∑ i : Fin m, ∑ j : Fin n, star (C k i j) * D k i j

theorem tInner_def {m n p : ℕ} {𝕜 : Type*} [Semiring 𝕜] [Star 𝕜]
    (C D : Tensor3 m n p 𝕜) :
    tInner C D = ∑ k : Fin p, ∑ i : Fin m, ∑ j : Fin n, star (C k i j) * D k i j := rfl

/-- Quadratic form `⟨X, C ⋆ₜ X⟩` of a real `m × 1 × p` tensor expressed as the `bcirc C`
dot product. -/
theorem tInner_tMul_self_eq_dotProduct {m p : ℕ} (C : Tensor3 m m p ℝ) (X : Tensor3 m 1 p ℝ) :
    tInner X (C ⋆ₜ X) =
      (fun q : Fin p × Fin m ↦ X q.1 q.2 0) ⬝ᵥ
        (bcirc C *ᵥ fun q : Fin p × Fin m ↦ X q.1 q.2 0) := by
  simp only [tInner_def, Fin.sum_univ_one, star_trivial, tMul_def, fold_apply, Matrix.mul_apply,
    unfold_apply, bcirc_apply, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]

/-- Identity `⟨X, C ⋆ₜ X⟩ = (1 / p) * Tr((bcirc X)ᴴ * bcirc C * bcirc X)` for `p ≠ 0`. -/
theorem tInner_tMul_self_eq_div_p_trace {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3 m m p 𝕜) (X : Tensor3 m 1 p 𝕜) :
    tInner X (C ⋆ₜ X) =
      ((p : 𝕜)⁻¹) * ((bcirc X)ᴴ * bcirc C * bcirc X).trace := by
  have htr : ((bcirc X)ᴴ * bcirc C * bcirc X).trace =
      (p : 𝕜) * tInner X (C ⋆ₜ X) := by
    let Y : Tensor3 1 1 p 𝕜 := tConjTranspose X ⋆ₜ (C ⋆ₜ X)
    have hY : bcirc Y = (bcirc X)ᴴ * bcirc C * bcirc X := by
      simp [Y, bcirc_tMul, bcirc_tConjTranspose, Matrix.mul_assoc]
    rw [← hY, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, bcirc_apply, sub_self, Fin.sum_univ_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    simp only [Y, tMul_apply, Fin.sum_univ_one, Matrix.mul_apply, tConjTranspose_def,
      Matrix.conjTranspose_apply, zero_sub, neg_neg, tInner_def]
  have hp : (p : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [htr, inv_mul_cancel_left₀ hp]

/-- A real square T-product tensor `C` is **T-positive definite (TPD)** when it is T-symmetric
and `0 < ⟨X, C ⋆ₜ X⟩` for every nonzero `X : Tensor3 m 1 p ℝ`. -/
def IsTPD {m p : ℕ} (C : Tensor3 m m p ℝ) : Prop :=
  IsTSymm C ∧ ∀ X : Tensor3 m 1 p ℝ, X ≠ 0 → 0 < tInner X (C ⋆ₜ X)

/-- A real square T-product tensor `C` is **T-positive semidefinite (TPSD)** when it is
T-symmetric and `0 ≤ ⟨X, C ⋆ₜ X⟩` for every `X : Tensor3 m 1 p ℝ`. -/
def IsTPSD {m p : ℕ} (C : Tensor3 m m p ℝ) : Prop :=
  IsTSymm C ∧ ∀ X : Tensor3 m 1 p ℝ, 0 ≤ tInner X (C ⋆ₜ X)

/-- A complex square T-product tensor `C` is **T-positive definite (TPD)** when `bcirc C` is
positive definite (`IsTHermitian C` and positive quadratic form). -/
def IsTPDC {m p : ℕ} (C : Tensor3 m m p ℂ) : Prop :=
  (bcirc C).PosDef

/-- A complex square T-product tensor `C` is **T-positive semidefinite (TPSD)** when `bcirc C` is
positive semidefinite. -/
def IsTPSDC {m p : ℕ} (C : Tensor3 m m p ℂ) : Prop :=
  (bcirc C).PosSemidef

/-- T-product Loewner partial order `C ⪯ₜ D` (`IsTPSD (D - C)`). -/
def tLe {m p : ℕ} (C D : Tensor3 m m p ℝ) : Prop :=
  IsTPSD (D - C)

/-- Strict T-product Loewner order `C ≺ₜ D` (`IsTPD (D - C)`). -/
def tLt {m p : ℕ} (C D : Tensor3 m m p ℝ) : Prop :=
  IsTPD (D - C)

private lemma isHermitian_map_ofReal_iff {ι : Type*} (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).IsHermitian ↔ M.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have hij := congrFun₂ h i j
    simpa [Matrix.conjTranspose_apply] using hij
  · ext i j
    have hij := congrFun₂ h i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial] at hij ⊢
    rw [RCLike.star_def, Complex.conj_ofReal, hij]

private lemma dotProduct_map_ofReal_eq {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hH : M.IsHermitian) (z : ι → ℂ) :
    star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z) =
      (((fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) : ℝ) : ℂ) := by
  let u : ι → ℝ := fun i ↦ (z i).re
  let v : ι → ℝ := fun i ↦ (z i).im
  have hsymm : ∀ a b : ι → ℝ, a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := fun a b ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Mᵀ = M from Matrix.isHermitian_iff_isSymm.mp hH, dotProduct_comm]
  have hz_eq : z = fun i ↦ (u i : ℂ) + (v i : ℂ) * Complex.I := by
    ext i; exact (Complex.re_add_im (z i)).symm
  conv_lhs => rw [hz_eq]
  have hterm : ∀ i j : ι,
      star ((u i : ℂ) + (v i : ℂ) * Complex.I) *
          ((M i j : ℂ) * ((u j : ℂ) + (v j : ℂ) * Complex.I)) =
        ((u i * (M i j * u j) + v i * (M i j * v j) : ℝ) : ℂ) +
          ((u i * (M i j * v j) - v i * (M i j * u j) : ℝ) : ℂ) * Complex.I := by
    intro i j
    simp only [RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination -((v i : ℂ) * (M i j : ℂ) * (v j : ℂ)) * Complex.I_sq
  change ∑ x : ι, star (u x + v x * Complex.I) *
      ∑ y : ι, (M x y : ℂ) * (u y + v y * Complex.I) = _
  simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Complex.ofReal_sum]
  have him0 : ∑ x : ι, ∑ y : ι, (u x * (M x y * v y) - v x * (M x y * u y)) = 0 := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ x : ι, u x * ∑ y : ι, M x y * v y) = u ⬝ᵥ (M *ᵥ v) := rfl
    have h2 : (∑ x : ι, v x * ∑ y : ι, M x y * u y) = v ⬝ᵥ (M *ᵥ u) := rfl
    rw [h1, h2, hsymm u v, sub_self]
  rw [him0, Complex.ofReal_zero, zero_mul, add_zero]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

private lemma posSemidef_map_ofReal_iff {ι : Type*} [Finite ι]
    (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).PosSemidef ↔ M.PosSemidef := by
  cases nonempty_fintype ι
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    isHermitian_map_ofReal_iff]
  refine and_congr_right fun hH ↦ ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · have hz := h (fun i ↦ (x i : ℂ))
    have heq : star (fun i ↦ (x i : ℂ)) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ fun i ↦ (x i : ℂ)) =
        ((star x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by simp [dotProduct, Matrix.mulVec]
    rw [heq] at hz
    exact RCLike.ofReal_nonneg.mp hz
  · rw [dotProduct_map_ofReal_eq hH z]
    exact RCLike.ofReal_nonneg.mpr (add_nonneg (by simpa using h _) (by simpa using h _))

private lemma posDef_map_ofReal_iff {ι : Type*} [Finite ι]
    (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).PosDef ↔ M.PosDef := by
  cases nonempty_fintype ι
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec,
    isHermitian_map_ofReal_iff]
  refine and_congr_right fun hH ↦ ⟨fun h x hx ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz_ne : (fun i ↦ (x i : ℂ)) ≠ 0 := fun h0 ↦ hx (funext fun i ↦
      Complex.ofReal_eq_zero.mp (congrFun h0 i))
    have hz := h hz_ne
    have heq : star (fun i ↦ (x i : ℂ)) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ fun i ↦ (x i : ℂ)) =
        ((star x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by simp [dotProduct, Matrix.mulVec]
    rw [heq] at hz
    exact RCLike.ofReal_pos.mp hz
  · rw [dotProduct_map_ofReal_eq hH z]
    refine RCLike.ofReal_pos.mpr ?_
    let u : ι → ℝ := fun i ↦ (z i).re
    let v : ι → ℝ := fun i ↦ (z i).im
    have hnot_both : ¬ (u = 0 ∧ v = 0) := fun ⟨hu0, hv0⟩ ↦
      hz (funext fun i ↦ Complex.ext (congrFun hu0 i) (congrFun hv0 i))
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := fun hv ↦ hnot_both ⟨hu0, hv⟩
      have hpos : 0 < v ⬝ᵥ (M *ᵥ v) := by simpa using h hv0
      have hu_zero : u ⬝ᵥ (M *ᵥ u) = 0 := by simp [hu0]
      change 0 < u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v)
      linarith
    · have hpos : 0 < u ⬝ᵥ (M *ᵥ u) := by simpa using h hu0
      by_cases hv0 : v = 0
      · have hv_zero : v ⬝ᵥ (M *ᵥ v) = 0 := by simp [hv0]
        change 0 < u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v)
        linarith
      · have hpos' : 0 < v ⬝ᵥ (M *ᵥ v) := by simpa using h hv0
        change 0 < u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v)
        linarith

theorem isTPD_iff_bcirc_posDef {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℝ) :
    IsTPD C ↔ (bcirc C).PosDef := by
  rw [IsTPD, isTSymm_iff_bcirc_isSymm, ← Matrix.isHermitian_iff_isSymm,
    Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h X hX ↦ ?_⟩
  · let X : Tensor3 m 1 p ℝ := fun k ↦ Matrix.of fun i _ ↦ x (k, i)
    have hX : X ≠ 0 := fun h0 ↦ hx (funext fun q ↦ by
      have := congrFun (congrFun (congrFun h0 q.1) q.2) 0
      simpa [X] using this)
    simpa [tInner_tMul_self_eq_dotProduct, X] using h X hX
  · have hx : (fun q : Fin p × Fin m ↦ X q.1 q.2 0) ≠ 0 := fun h0 ↦ hX (by
      ext k i j; fin_cases j; exact congrFun h0 (k, i))
    simpa only [tInner_tMul_self_eq_dotProduct, star_trivial] using h hx

theorem isTPSD_iff_bcirc_posSemidef {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℝ) :
    IsTPSD C ↔ (bcirc C).PosSemidef := by
  rw [IsTPSD, isTSymm_iff_bcirc_isSymm, ← Matrix.isHermitian_iff_isSymm,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h X ↦ ?_⟩
  · let X : Tensor3 m 1 p ℝ := fun k ↦ Matrix.of fun i _ ↦ x (k, i)
    simpa [tInner_tMul_self_eq_dotProduct, X] using h X
  · simpa only [tInner_tMul_self_eq_dotProduct, star_trivial] using
      h (fun q : Fin p × Fin m ↦ X q.1 q.2 0)

theorem isTPD_iff_bcirc_toComplex_posDef {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℝ) :
    IsTPD C ↔ (bcirc (tToComplex C)).PosDef := by
  rw [isTPD_iff_bcirc_posDef, bcirc_tToComplex, posDef_map_ofReal_iff]

theorem isTPSD_iff_bcirc_toComplex_posSemidef {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℝ) :
    IsTPSD C ↔ (bcirc (tToComplex C)).PosSemidef := by
  rw [isTPSD_iff_bcirc_posSemidef, bcirc_tToComplex, posSemidef_map_ofReal_iff]

/-- The unitary DFT Kronecker matrix `F_p ⊗ₖ I_m` used to block-diagonalize `bcirc C`. -/
def dftKron (p m : ℕ) : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
  Matrix.posDFTMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)

theorem dftKron_def (p m : ℕ) :
    dftKron p m = Matrix.posDFTMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := rfl

theorem dftKron_mem_unitaryGroup (p m : ℕ) [NeZero p] :
    dftKron p m ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, dftKron,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.posDFTMatrix_mul_conjTranspose_self p, Matrix.one_mul, Matrix.one_kronecker_one]

/-- Block-diagonalization of `bcirc C` in the Fourier basis (Eq. 291):
`(F_p ⊗ₖ I_m) * bcirc C * (F_pᴴ ⊗ₖ I_m) = blockDiagRect (blockCirculantFreq C)`. -/
theorem dftKron_mul_bcirc_mul_conjTranspose {m n p : ℕ} [NeZero p]
    (C : Tensor3 m n p ℂ) :
    dftKron p m * bcirc C * (dftKron p n)ᴴ =
      Matrix.blockDiagRect (Matrix.blockCirculantFreq C) := by
  rw [dftKron, dftKron, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, bcirc_def]
  exact Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose C

private lemma blockDiagRect_isHermitian_iff {ι α : Type*} [DecidableEq ι]
    (B : ι → Matrix α α ℂ) :
    (Matrix.blockDiagRect B).IsHermitian ↔ ∀ i : ι, (B i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagRect_conjTranspose]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · ext a b
    have := congrFun₂ h (i, a) (i, b)
    simpa [Matrix.blockDiagRect_apply] using this
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.blockDiagRect_apply]
    split_ifs with hij
    · subst hij; exact congrFun₂ (h i) a b
    · rfl

private lemma blockDiagRect_posDef_iff {ι α : Type*} [Finite ι] [DecidableEq ι]
    [Finite α] (B : ι → Matrix α α ℂ) :
    (Matrix.blockDiagRect B).PosDef ↔ ∀ i : ι, (B i).PosDef := by
  cases nonempty_fintype ι
  cases nonempty_fintype α
  simp_rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨(blockDiagRect_isHermitian_iff B).mp h.1 i, fun x hx ↦ ?_⟩
    let y : ι × α → ℂ := fun q ↦ if q.1 = i then x q.2 else 0
    have hy : y ≠ 0 := fun h0 ↦ hx (funext fun a ↦ by
      have := congrFun h0 (i, a); simpa [y] using this)
    have hq := h.2 hy
    have heq : star y ⬝ᵥ (Matrix.blockDiagRect B *ᵥ y) = star x ⬝ᵥ (B i *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.blockDiagRect_apply]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hyia : star y (i, a) = star (x a) := by simp [y]
        rw [hyia]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [y]
        · intro j _ hj; simp [y, hj]
        · intro hn; exact absurd (Finset.mem_univ i) hn
      · intro j _ hj; simp [y, hj]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rwa [heq] at hq
  · refine ⟨(blockDiagRect_isHermitian_iff B).mpr (fun i ↦ (h i).1), fun y hy ↦ ?_⟩
    have heq : star y ⬝ᵥ (Matrix.blockDiagRect B *ᵥ y) =
        ∑ i : ι, star (fun a ↦ y (i, a)) ⬝ᵥ (B i *ᵥ fun a ↦ y (i, a)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.blockDiagRect_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hya : star y (i, a) = star (y (i, a)) := rfl
      rw [hya]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [heq]
    have hex : ∃ i : ι, (fun a ↦ y (i, a)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (funext fun ⟨i, a⟩ ↦ congrFun (hall i) a)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, (h i₀).2 hi₀⟩
    by_cases h0 : (fun a ↦ y (i, a)) = 0
    · simp [h0]
    · exact ((h i).2 h0).le

private lemma blockDiagRect_posSemidef_iff {ι α : Type*} [Finite ι] [DecidableEq ι]
    [Finite α] (B : ι → Matrix α α ℂ) :
    (Matrix.blockDiagRect B).PosSemidef ↔ ∀ i : ι, (B i).PosSemidef := by
  cases nonempty_fintype ι
  cases nonempty_fintype α
  simp_rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨(blockDiagRect_isHermitian_iff B).mp h.1 i, fun x ↦ ?_⟩
    let y : ι × α → ℂ := fun q ↦ if q.1 = i then x q.2 else 0
    have hq := h.2 y
    have heq : star y ⬝ᵥ (Matrix.blockDiagRect B *ᵥ y) = star x ⬝ᵥ (B i *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.blockDiagRect_apply]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hyia : star y (i, a) = star (x a) := by simp [y]
        rw [hyia]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [y]
        · intro j _ hj; simp [y, hj]
        · intro hn; exact absurd (Finset.mem_univ i) hn
      · intro j _ hj; simp [y, hj]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rwa [heq] at hq
  · refine ⟨(blockDiagRect_isHermitian_iff B).mpr (fun i ↦ (h i).1), fun y ↦ ?_⟩
    have heq : star y ⬝ᵥ (Matrix.blockDiagRect B *ᵥ y) =
        ∑ i : ι, star (fun a ↦ y (i, a)) ⬝ᵥ (B i *ᵥ fun a ↦ y (i, a)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.blockDiagRect_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hya : star y (i, a) = star (y (i, a)) := rfl
      rw [hya]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [heq]
    exact Finset.sum_nonneg fun i _ ↦ (h i).2 _

/-- **Theorem 2**: A real tensor `C` is T-symmetric
(resp. TPD, TPSD) iff all DFT frequency blocks `blockCirculantFreq (tToComplex C) k` are
Hermitian (resp. positive definite, positive semidefinite). -/
theorem isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq {m p : ℕ} [NeZero p]
    (C : Tensor3 m m p ℝ) :
    (IsTSymm C ↔ ∀ k : Fin p, (Matrix.blockCirculantFreq (tToComplex C) k).IsHermitian) ∧
    (IsTPD C ↔ ∀ k : Fin p, (Matrix.blockCirculantFreq (tToComplex C) k).PosDef) ∧
    (IsTPSD C ↔ ∀ k : Fin p, (Matrix.blockCirculantFreq (tToComplex C) k).PosSemidef) := by
  let U := dftKron p m
  have hU : U ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ := dftKron_mem_unitaryGroup p m
  have hU_mul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self ⟨U, hU⟩
  have hdiag : U * bcirc (tToComplex C) * Uᴴ =
      Matrix.blockDiagRect (Matrix.blockCirculantFreq (tToComplex C)) :=
    dftKron_mul_bcirc_mul_conjTranspose (tToComplex C)
  have hback : bcirc (tToComplex C) =
      Uᴴ * Matrix.blockDiagRect (Matrix.blockCirculantFreq (tToComplex C)) * U := by
    calc bcirc (tToComplex C)
        = (Uᴴ * U) * bcirc (tToComplex C) * (Uᴴ * U) := by rw [hU_mul, Matrix.one_mul,
            Matrix.mul_one]
      _ = Uᴴ * (U * bcirc (tToComplex C) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * Matrix.blockDiagRect (Matrix.blockCirculantFreq (tToComplex C)) * U := by
            rw [hdiag]
  refine ⟨?_, ?_, ?_⟩
  · rw [isTSymm_iff_bcirc_isSymm, ← Matrix.isHermitian_iff_isSymm,
      ← isHermitian_map_ofReal_iff, ← bcirc_tToComplex]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← blockDiagRect_isHermitian_iff, ← hdiag]
      exact Matrix.isHermitian_mul_mul_conjTranspose U h
    · rw [hback]
      exact Matrix.isHermitian_conjTranspose_mul_mul U ((blockDiagRect_isHermitian_iff _).mpr h)
  · rw [isTPD_iff_bcirc_toComplex_posDef]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← blockDiagRect_posDef_iff, ← hdiag]
      have hUinj : Function.Injective Uᴴ.mulVec := by
        intro x y hxy
        have := congrArg U.mulVec hxy
        simpa only [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec] using this
      simpa only [Matrix.conjTranspose_conjTranspose] using h.conjTranspose_mul_mul_same hUinj
    · rw [hback]
      have hUinj : Function.Injective U.mulVec := by
        intro x y hxy
        have := congrArg Uᴴ.mulVec hxy
        simpa only [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec] using this
      exact ((blockDiagRect_posDef_iff _).mpr h).conjTranspose_mul_mul_same hUinj
  · rw [isTPSD_iff_bcirc_toComplex_posSemidef]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← blockDiagRect_posSemidef_iff, ← hdiag]
      exact h.mul_mul_conjTranspose_same U
    · rw [hback]
      exact ((blockDiagRect_posSemidef_iff _).mpr h).conjTranspose_mul_mul_same U

end InnerAndPD

/-! ### 3. Trace, Determinant, T-Eigenvalues, and Real T-Eigenvalue Decomposition -/

section TraceDetAndSpectrum

/-- Paper Eq. (339) T-product tensor trace `Tr(C) = ∑ k i, c_{i,i,k}` (sum of traces of all
frontal slices). -/
def tTrace {m p : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜] (C : Tensor3 m m p 𝕜) : 𝕜 :=
  ∑ k : Fin p, (C k).trace

theorem tTrace_def {m p : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜] (C : Tensor3 m m p 𝕜) :
    tTrace C = ∑ k : Fin p, (C k).trace := rfl

/-- Trace of the block-circulant matrix `(bcirc C).trace = p * (C 0).trace`, equal to the sum of
all T-eigenvalues of `C`. -/
def bcircTrace {m p : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜] (C : Tensor3 m m p 𝕜) : 𝕜 :=
  (bcirc C).trace

theorem bcircTrace_def {m p : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜] (C : Tensor3 m m p 𝕜) :
    bcircTrace C = (bcirc C).trace := rfl

theorem bcircTrace_eq {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜] (C : Tensor3 m m p 𝕜) :
    bcircTrace C = (p : 𝕜) * (C 0).trace := by
  rw [bcircTrace, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, bcirc_apply, sub_self, Matrix.trace, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma 1(1)**: linearity of `tTrace`. -/
theorem tTrace_smul_add {m p : ℕ} {𝕜 : Type*} [Semiring 𝕜] (c d : 𝕜)
    (A B : Tensor3 m m p 𝕜) :
    tTrace (c • A + d • B) = c * tTrace A + d * tTrace B := by
  simp only [tTrace_def, Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- **Lemma 1(2)**: transpose invariance of `tTrace`. -/
theorem tTrace_tTranspose {m p : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜] (C : Tensor3 m m p 𝕜) :
    tTrace (tTranspose C) = tTrace C := by
  simp only [tTrace_def, tTranspose_def, Matrix.trace_transpose]
  exact Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun _ ↦ rfl

/-- **Lemma 1(3)**: cyclic commutativity
`tTrace (C ⋆ₜ D) = tTrace (D ⋆ₜ C)`. -/
theorem tTrace_tMul_comm {m p : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (C D : Tensor3 m m p 𝕜) :
    tTrace (C ⋆ₜ D) = tTrace (D ⋆ₜ C) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [tTrace_def]
  · have : NeZero p := ⟨hp.ne'⟩
    simp only [tTrace_def, tMul_eq_sum_slice, Matrix.trace_sum]
    calc ∑ k : Fin p, ∑ d : Fin p, (C (k - d) * D d).trace
        = ∑ d : Fin p, ∑ k : Fin p, (C (k - d) * D d).trace := Finset.sum_comm
      _ = ∑ d : Fin p, ∑ l : Fin p, (D d * C l).trace := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          calc ∑ k : Fin p, (C (k - d) * D d).trace
              = ∑ k : Fin p, (D d * C (k - d)).trace :=
                  Finset.sum_congr rfl fun k _ ↦ Matrix.trace_mul_comm _ _
            _ = ∑ l : Fin p, (D d * C l).trace :=
                  Fintype.sum_equiv (Equiv.subRight d) _ _ fun k ↦ by simp
      _ = ∑ l : Fin p, ∑ d : Fin p, (D d * C l).trace := Finset.sum_comm
      _ = ∑ l : Fin p, ∑ k : Fin p, (D (k - l) * C l).trace := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          exact (Fintype.sum_equiv (Equiv.subRight l)
            (fun k ↦ (D (k - l) * C l).trace) (fun d ↦ (D d * C l).trace)
            fun _ ↦ rfl).symm
      _ = ∑ k : Fin p, ∑ l : Fin p, (D (k - l) * C l).trace := Finset.sum_comm

/-- Cyclic commutativity of `bcircTrace`: `bcircTrace (C ⋆ₜ D) = bcircTrace (D ⋆ₜ C)`. -/
theorem bcircTrace_tMul_comm {m p : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (C D : Tensor3 m m p 𝕜) :
    bcircTrace (C ⋆ₜ D) = bcircTrace (D ⋆ₜ C) := by
  rw [bcircTrace, bcircTrace, bcirc_tMul, bcirc_tMul, Matrix.trace_mul_comm]

/-- T-product determinant `det(C) = det(bcirc C)` (Eq. 393: product of all T-eigenvalues). -/
def tDet {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (C : Tensor3 m m p 𝕜) : 𝕜 :=
  (bcirc C).det

theorem tDet_def {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (C : Tensor3 m m p 𝕜) :
    tDet C = (bcirc C).det := rfl

theorem tDet_tMul {m p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (C D : Tensor3 m m p 𝕜) :
    tDet (C ⋆ₜ D) = tDet C * tDet D := by
  rw [tDet_def, bcirc_tMul, Matrix.det_mul, tDet_def, tDet_def]

/-- Decreasingly sorted T-eigenvalues of a T-symmetric real tensor `C`, defined as the decreasingly
sorted eigenvalues of `bcirc C`. -/
def tEigenvalues {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTSymm C) :
    Fin (Fintype.card (Fin p × Fin m)) → ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm C).mp hC)).eigenvalues₀

theorem tEigenvalues_def {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTSymm C) :
    tEigenvalues hC =
      (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm C).mp hC)).eigenvalues₀ := rfl

theorem tEigenvalues_apply {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTSymm C)
    (i : Fin (Fintype.card (Fin p × Fin m))) :
    tEigenvalues hC i =
      (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm C).mp hC)).eigenvalues₀ i := rfl

/-- Decreasingly sorted T-singular values of any real tensor `C`, defined via
`(bcirc (tToComplex C)).toEuclideanLin`. -/
def tSingularValues {m n p : ℕ} (C : Tensor3 m n p ℝ) :
    Fin (Fintype.card (Fin p × Fin m)) → ℝ :=
  fun i ↦ (bcirc (tToComplex C)).toEuclideanLin.singularValues i

theorem bcircTrace_eq_sum_tEigenvalues {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) :
    bcircTrace C = ∑ i : Fin (Fintype.card (Fin p × Fin m)), tEigenvalues hC i := by
  have hH : (bcirc C).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm C).mp hC)
  rw [bcircTrace, hH.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
  have hsum : (∑ i : Fin (Fintype.card (Fin p × Fin m)), tEigenvalues hC i) =
      ∑ j : Fin p × Fin m, (hH.eigenvalues j : ℝ) :=
    Fintype.sum_equiv e _ _ fun i ↦ by
      have := (hH.eigenvalues_apply_equivOfCardEq i).symm
      simp [tEigenvalues, e]
  simpa using hsum.symm

theorem tDet_eq_prod_tEigenvalues {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) :
    tDet C = ∏ i : Fin (Fintype.card (Fin p × Fin m)), tEigenvalues hC i := by
  have hH : (bcirc C).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm C).mp hC)
  rw [tDet_def, hH.det_eq_prod_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
  have hprod : (∏ i : Fin (Fintype.card (Fin p × Fin m)), tEigenvalues hC i) =
      ∏ j : Fin p × Fin m, (hH.eigenvalues j : ℝ) :=
    Fintype.prod_equiv e _ _ fun i ↦ by
      simp [tEigenvalues, e]
  simpa using hprod.symm

theorem tDet_eq_prod_freq_eigenvalues {m p : ℕ} [NeZero p] (C : Tensor3 m m p ℝ) :
    ((tDet C : ℝ) : ℂ) =
      ∏ k : Fin p, (Matrix.blockCirculantFreq (tToComplex C) k).det := by
  let U := dftKron p m
  have hU : U ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ := dftKron_mem_unitaryGroup p m
  have hU_mul : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self ⟨U, hU⟩
  have hdiag : U * bcirc (tToComplex C) * Uᴴ =
      Matrix.blockDiagRect (Matrix.blockCirculantFreq (tToComplex C)) :=
    dftKron_mul_bcirc_mul_conjTranspose (tToComplex C)
  have hdet_eq : (bcirc (tToComplex C)).det =
      (Matrix.blockDiagRect (Matrix.blockCirculantFreq (tToComplex C))).det := by
    rw [← hdiag, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, one_mul]
  have hcast : ((tDet C : ℝ) : ℂ) = (bcirc (tToComplex C)).det := by
    change Complex.ofRealHom (bcirc C).det = (bcirc (tToComplex C)).det
    rw [RingHom.map_det]
    rfl
  let B := Matrix.blockCirculantFreq (tToComplex C)
  have hbd : Matrix.blockDiagRect B =
      (Matrix.blockDiagonal B).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨k, i⟩ ⟨r, j⟩
    simp [Matrix.blockDiagRect_apply, Matrix.blockDiagonal_apply]
  rw [hcast, hdet_eq, show Matrix.blockCirculantFreq (tToComplex C) = B from rfl, hbd,
    Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

/-- Inverse DFT of a conjugate-symmetric family of complex matrices `B (-k) = (B k).map star`
producing a real `Tensor3 m m p ℝ`. -/
private def invDFTReal {m p : ℕ} (B : Fin p → Matrix (Fin m) (Fin m) ℂ) : Tensor3 m m p ℝ :=
  fun d ↦ (p : ℝ)⁻¹ •
    (∑ k : Fin p, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) •
      B k).map Complex.re

private lemma exp_neg_conj_symm {p : ℕ} [NeZero p] (k d : Fin p) :
    Complex.exp (-(2 * Real.pi * Complex.I * ((-k : Fin p) : ℂ) * (d : ℂ) / (p : ℂ))) =
      starRingEnd ℂ
        (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ)))) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ
      (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ) := by
    simp only [map_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      map_natCast]
    ring
  rw [hconj]
  by_cases hk0 : (k : ℕ) = 0
  · have hneg0 : ((-k : Fin p) : ℕ) = 0 := by rw [Fin.val_neg' k, hk0]; simp
    simp [hk0, hneg0]
  · have hneg : ((-k : Fin p) : ℕ) = p - k := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    rw [hneg, Nat.cast_sub k.isLt.le,
      show -(2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) - (k : ℂ)) * (d : ℂ) / (p : ℂ)) =
        ((-(d : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ) by
        field_simp [hp]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma invDFTReal_toComplex {m p : ℕ} [NeZero p]
    (B : Fin p → Matrix (Fin m) (Fin m) ℂ)
    (hconj : ∀ k : Fin p, B (-k) = (B k).map (starRingEnd ℂ)) (d : Fin p) :
    tToComplex (invDFTReal B) d =
      ((p : ℂ)⁻¹) •
        ∑ k : Fin p, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) •
          B k := by
  let S : Matrix (Fin m) (Fin m) ℂ :=
    ∑ k : Fin p, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) • B k
  have hS_conj : S.map (starRingEnd ℂ) = S := by
    ext i j
    simp only [S, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul]
    refine Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun k ↦ ?_
    have hBk := congrFun₂ (hconj k) i j
    rw [Matrix.map_apply] at hBk
    rw [Equiv.neg_apply, hBk, exp_neg_conj_symm]
  have hS_re : (S.map Complex.re).map Complex.ofReal = S := by
    ext i j
    have hij := congrFun₂ hS_conj i j
    simp only [Matrix.map_apply, Complex.conj_eq_iff_re] at hij ⊢
    exact hij
  ext i j
  have hij := congrFun₂ hS_re i j
  simp only [Matrix.map_apply] at hij
  calc tToComplex (invDFTReal B) d i j
      = (((p : ℝ)⁻¹ * (S i j).re : ℝ) : ℂ) := rfl
    _ = (p : ℂ)⁻¹ * ((S i j).re : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    _ = (((p : ℂ)⁻¹ • S) i j) := by rw [hij]; rfl

private lemma blockCirculantFreq_invDFTReal {m p : ℕ} [NeZero p]
    (B : Fin p → Matrix (Fin m) (Fin m) ℂ)
    (hconj : ∀ k : Fin p, B (-k) = (B k).map (starRingEnd ℂ)) (l : Fin p) :
    Matrix.blockCirculantFreq (tToComplex (invDFTReal B)) l = B l := by
  ext i j
  rw [Matrix.blockCirculantFreq_apply]
  simp_rw [invDFTReal_toComplex B hconj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hinner : ∀ k : Fin p,
      ∑ d : Fin p, Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (d : ℂ) / (p : ℂ)) *
        ((p : ℂ)⁻¹ *
          (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) * B k i j)) =
      ((Matrix.posDFTMatrix p * (Matrix.posDFTMatrix p)ᴴ) l k) * B k i j := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Matrix.posDFTMatrix_apply, Matrix.conjTranspose_apply, Matrix.posDFTMatrix_apply,
      RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj' : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ)) := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
      ring
    rw [hconj']
    have hsqrt : (Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
        Complex.ofReal_natCast]
    set e₁ := Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (d : ℂ) / (p : ℂ))
    set e₂ := Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ)))
    calc e₁ * ((p : ℂ)⁻¹ * (e₂ * B k i j))
        = ((p : ℂ)⁻¹) * (e₁ * e₂ * B k i j) := by ring
      _ = ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) * (e₁ * e₂ * B k i j) := by rw [← hsqrt]
      _ = ((Real.sqrt p : ℂ)⁻¹ * e₁ * ((Real.sqrt p : ℂ)⁻¹ * e₂)) * B k i j := by ring
  calc ∑ d : Fin p, Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (d : ℂ) / (p : ℂ)) *
        ((p : ℂ)⁻¹ * ∑ k : Fin p,
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) * B k i j)
      = ∑ d : Fin p, ∑ k : Fin p,
          Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (d : ℂ) / (p : ℂ)) *
            ((p : ℂ)⁻¹ *
              (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) *
                B k i j)) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ k : Fin p, ∑ d : Fin p,
          Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (d : ℂ) / (p : ℂ)) *
            ((p : ℂ)⁻¹ *
              (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) *
                B k i j)) := Finset.sum_comm
    _ = ∑ k : Fin p, ((Matrix.posDFTMatrix p * (Matrix.posDFTMatrix p)ᴴ) l k) * B k i j := by
        refine Finset.sum_congr rfl fun k _ ↦ hinner k
    _ = B l i j := by
        rw [Matrix.posDFTMatrix_mul_conjTranspose_self p]
        simp [Matrix.one_apply]

private lemma blockCirculantFreq_toComplex_neg {m n p : ℕ} [NeZero p]
    (C : Tensor3 m n p ℝ) (k : Fin p) :
    Matrix.blockCirculantFreq (tToComplex C) (-k) =
      (Matrix.blockCirculantFreq (tToComplex C) k).map (starRingEnd ℂ) := by
  ext i j
  rw [Matrix.map_apply, Matrix.blockCirculantFreq_apply, Matrix.blockCirculantFreq_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_mul]
  congr 1
  · have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [← Complex.exp_conj]
    have hc : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ)) := by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_div]
    rw [hc]
    by_cases hk0 : (k : ℕ) = 0
    · have hneg0 : ((-k : Fin p) : ℕ) = 0 := by rw [Fin.val_neg' k, hk0]; simp
      simp [hk0, hneg0]
    · have hneg : ((-k : Fin p) : ℕ) = p - k := by
        rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      rw [hneg, Nat.cast_sub k.isLt.le,
        show 2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) - (k : ℂ)) * (d : ℂ) / (p : ℂ) =
          ((d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) by
          field_simp [hp]; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · simp [tToComplex]

/-- Every real T-symmetric tensor `C` admits a real T-orthogonal diagonalization
`C = Uᵀ ⋆ₜ D ⋆ₜ U` with `U` T-orthogonal and `D` F-diagonal, such that the diagonal entries of
`(F_p ⊗ₖ I_m) * bcirc(toComplex D) * (F_pᴴ ⊗ₖ I_m)` are the T-eigenvalues of `C` (and are
positive/nonnegative when `C` is TPD/TPSD). -/
theorem exists_tEigenvalue_decomp {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ}
    (hC : IsTSymm C) :
    ∃ (U D : Tensor3 m m p ℝ),
      IsTOrthogonal U ∧ IsFDiagonal D ∧ C = tTranspose U ⋆ₜ D ⋆ₜ U ∧
      (∀ k : Fin p, ∃ d : Fin m → ℝ,
        Matrix.blockCirculantFreq (tToComplex D) k = Matrix.diagonal (fun i ↦ (d i : ℂ)) ∧
        (∀ i : Fin m,
          (dftKron p m * bcirc (tToComplex D) * (dftKron p m)ᴴ) (k, i) (k, i) = (d i : ℂ) ∧
          d i ∈ spectrum ℝ (Matrix.blockCirculantFreq (tToComplex C) k)) ∧
        (IsTPD C → ∀ i, 0 < d i) ∧ (IsTPSD C → ∀ i, 0 ≤ d i)) := by
  let F := Matrix.blockCirculantFreq (tToComplex C)
  have hF_herm : ∀ k : Fin p, (F k).IsHermitian :=
    (isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq C).1.mp hC
  have hF_real_of_eq : ∀ {k : Fin p}, k = -k →
      ((F k).map Complex.re).map Complex.ofReal = F k := by
    intro k hk
    ext i j
    have hc := congrFun₂ (blockCirculantFreq_toComplex_neg C k) i j
    rw [← hk, Matrix.map_apply] at hc
    exact Complex.conj_eq_iff_re.mp hc.symm
  have hFr_herm : ∀ {k : Fin p}, k = -k → ((F k).map Complex.re).IsHermitian := by
    intro k hk
    have h1 : (((F k).map Complex.re).map Complex.ofReal).IsHermitian := by
      rw [hF_real_of_eq hk]; exact hF_herm k
    exact (isHermitian_map_ofReal_iff _).mp h1
  let specPair : Fin p → Matrix (Fin m) (Fin m) ℂ × (Fin m → ℝ) := fun k ↦
    if hk : k = -k then
      (((hFr_herm hk).eigenvectorUnitary.val)ᵀ.map Complex.ofReal, (hFr_herm hk).eigenvalues)
    else if k < -k then
      (((hF_herm k).eigenvectorUnitary.val)ᴴ, (hF_herm k).eigenvalues)
    else
      ((((hF_herm (-k)).eigenvectorUnitary.val)ᴴ).map (starRingEnd ℂ), (hF_herm (-k)).eigenvalues)
  let Uk : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦ (specPair k).1
  let dk : Fin p → (Fin m → ℝ) := fun k ↦ (specPair k).2
  let Dk : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦ Matrix.diagonal (fun i ↦ (dk k i : ℂ))
  have hUk_conj : ∀ k : Fin p, Uk (-k) = (Uk k).map (starRingEnd ℂ) := by
    intro k
    have hspec_eq : ∀ {a : Fin p} (ha : a = -a),
        specPair a = (((hFr_herm ha).eigenvectorUnitary.val)ᵀ.map Complex.ofReal,
          (hFr_herm ha).eigenvalues) := fun ha ↦ by
      dsimp only [specPair]; split_ifs; rfl
    have hspec_lt : ∀ {a : Fin p}, a ≠ -a → a < -a →
        specPair a = (((hF_herm a).eigenvectorUnitary.val)ᴴ, (hF_herm a).eigenvalues) :=
      fun hne hlt ↦ by dsimp only [specPair]; split_ifs <;> first | rfl | contradiction
    have hspec_gt : ∀ {a : Fin p}, a ≠ -a → ¬ (a < -a) →
        specPair a = ((((hF_herm (-a)).eigenvectorUnitary.val)ᴴ).map (starRingEnd ℂ),
          (hF_herm (-a)).eigenvalues) :=
      fun hne hlt ↦ by dsimp only [specPair]; split_ifs <;> first | rfl | contradiction
    by_cases h0 : k = -k
    · rw [← h0]
      dsimp only [Uk]
      rw [hspec_eq h0]
      ext i j; simp
    · have h1 : -k ≠ -(-k) := by rw [neg_neg]; exact Ne.symm h0
      by_cases hlt : k < -k
      · have h2 : ¬ (-k < -(-k)) := by rw [neg_neg]; exact not_lt.mpr hlt.le
        dsimp only [Uk]
        rw [hspec_gt h1 h2, hspec_lt h0 hlt]
        simp only [neg_neg]
      · have hgt : -k < -(-k) := by
          rw [neg_neg]
          exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h0)
        dsimp only [Uk]
        rw [hspec_lt h1 hgt, hspec_gt h0 hlt]
        ext i j; simp
  have hDk_conj : ∀ k : Fin p, Dk (-k) = (Dk k).map (starRingEnd ℂ) := by
    intro k
    have hspec_lt : ∀ {a : Fin p}, a ≠ -a → a < -a →
        (specPair a).2 = (hF_herm a).eigenvalues :=
      fun hne hlt ↦ by dsimp only [specPair]; split_ifs <;> first | rfl | contradiction
    have hspec_gt : ∀ {a : Fin p}, a ≠ -a → ¬ (a < -a) →
        (specPair a).2 = (hF_herm (-a)).eigenvalues :=
      fun hne hlt ↦ by dsimp only [specPair]; split_ifs <;> first | rfl | contradiction
    have hdk : dk (-k) = dk k := by
      by_cases h0 : k = -k
      · rw [← h0]
      · have h1 : -k ≠ -(-k) := by rw [neg_neg]; exact Ne.symm h0
        by_cases hlt : k < -k
        · have h2 : ¬ (-k < -(-k)) := by rw [neg_neg]; exact not_lt.mpr hlt.le
          dsimp only [dk]
          rw [hspec_gt h1 h2, hspec_lt h0 hlt]
          have hnegk : -(-k) = k := neg_neg k
          exact congrArg (fun x ↦ (hF_herm x).eigenvalues) hnegk
        · have hgt : -k < -(-k) := by
            rw [neg_neg]
            exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h0)
          dsimp only [dk]
          rw [hspec_lt h1 hgt, hspec_gt h0 hlt]
    ext i j
    simp only [Dk, hdk, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hUk_unit : ∀ k : Fin p, (Uk k)ᴴ * Uk k = 1 ∧ Uk k * (Uk k)ᴴ = 1 := by
    intro k
    dsimp only [Uk, specPair]
    split_ifs with h0 hlt
    · dsimp only
      let Q : Matrix (Fin m) (Fin m) ℝ := (hFr_herm h0).eigenvectorUnitary.val
      have hQ1 : Q * Qᵀ = 1 := by
        simpa [Q, star_eq_conjTranspose] using
          Unitary.coe_mul_star_self (hFr_herm h0).eigenvectorUnitary
      have hQ2 : Qᵀ * Q = 1 := by
        simpa [Q, star_eq_conjTranspose] using
          Unitary.coe_star_mul_self (hFr_herm h0).eigenvectorUnitary
      have hQT : (Qᵀ.map Complex.ofReal)ᴴ = Q.map Complex.ofReal := by
        ext i j; simp
      have hmap_eq : ∀ M : Matrix (Fin m) (Fin m) ℝ,
          M.map Complex.ofReal = M.map Complex.ofRealHom := fun _ ↦ rfl
      change (Qᵀ.map Complex.ofReal)ᴴ * Qᵀ.map Complex.ofReal = 1 ∧
        Qᵀ.map Complex.ofReal * (Qᵀ.map Complex.ofReal)ᴴ = 1
      constructor
      · rw [hQT, hmap_eq, hmap_eq, ← Matrix.map_mul, hQ1,
          Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
      · rw [hQT, hmap_eq, hmap_eq, ← Matrix.map_mul, hQ2,
          Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    · dsimp only
      rw [Matrix.conjTranspose_conjTranspose]
      exact ⟨Unitary.coe_mul_star_self (hF_herm k).eigenvectorUnitary,
        Unitary.coe_star_mul_self (hF_herm k).eigenvectorUnitary⟩
    · dsimp only
      let Q : Matrix (Fin m) (Fin m) ℂ := (hF_herm (-k)).eigenvectorUnitary.val
      have hQ1 : Q * Qᴴ = 1 := Unitary.coe_mul_star_self (hF_herm (-k)).eigenvectorUnitary
      have hQ2 : Qᴴ * Q = 1 := Unitary.coe_star_mul_self (hF_herm (-k)).eigenvectorUnitary
      have hconj_H : ((Qᴴ).map (starRingEnd ℂ))ᴴ = Q.map (starRingEnd ℂ) := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
      change ((Qᴴ).map (starRingEnd ℂ))ᴴ * (Qᴴ).map (starRingEnd ℂ) = 1 ∧
        (Qᴴ).map (starRingEnd ℂ) * ((Qᴴ).map (starRingEnd ℂ))ᴴ = 1
      constructor
      · rw [hconj_H, ← Matrix.map_mul, hQ1,
          Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
      · rw [hconj_H, ← Matrix.map_mul, hQ2,
          Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  have hFk_fact : ∀ k : Fin p, F k = (Uk k)ᴴ * Dk k * Uk k := by
    intro k
    dsimp only [Uk, Dk, dk, specPair]
    split_ifs with h0 hlt
    · dsimp only
      let Q : Matrix (Fin m) (Fin m) ℝ := (hFr_herm h0).eigenvectorUnitary.val
      have hspec : (F k).map Complex.re =
          Q * Matrix.diagonal (hFr_herm h0).eigenvalues * Qᵀ := by
        have hs := (hFr_herm h0).spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        have hcomp : (RCLike.ofReal ∘ (hFr_herm h0).eigenvalues) = (hFr_herm h0).eigenvalues := rfl
        rw [hcomp] at hs
        simpa [Q, star_eq_conjTranspose] using hs
      have hmap : (Q * Matrix.diagonal (hFr_herm h0).eigenvalues * Qᵀ).map Complex.ofReal =
          F k := by
        rw [← hspec]; exact hF_real_of_eq h0
      change F k = (Qᵀ.map Complex.ofReal)ᴴ *
        Matrix.diagonal (fun i ↦ ((hFr_herm h0).eigenvalues i : ℂ)) * Qᵀ.map Complex.ofReal
      rw [show (Qᵀ.map Complex.ofReal)ᴴ = Q.map Complex.ofReal by ext i j; simp]
      rw [show Matrix.diagonal (fun i ↦ ((hFr_herm h0).eigenvalues i : ℂ)) =
          (Matrix.diagonal (hFr_herm h0).eigenvalues).map Complex.ofReal by
        ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp]
      have hmap_eq : ∀ M : Matrix (Fin m) (Fin m) ℝ,
          M.map Complex.ofReal = M.map Complex.ofRealHom := fun _ ↦ rfl
      rw [hmap_eq Q, hmap_eq (Matrix.diagonal _), hmap_eq Qᵀ,
        ← Matrix.map_mul, ← Matrix.map_mul]
      exact hmap.symm
    · dsimp only
      rw [Matrix.conjTranspose_conjTranspose]
      have hspec := (hF_herm k).spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hcomp : ((RCLike.ofReal : ℝ → ℂ) ∘ (hF_herm k).eigenvalues) =
          fun i ↦ ((hF_herm k).eigenvalues i : ℂ) := rfl
      rw [hcomp] at hspec
      simpa [star_eq_conjTranspose, Matrix.mul_assoc] using hspec
    · dsimp only
      let Q : Matrix (Fin m) (Fin m) ℂ := (hF_herm (-k)).eigenvectorUnitary.val
      have hconj_H : ((Qᴴ).map (starRingEnd ℂ))ᴴ = Q.map (starRingEnd ℂ) := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
      have hdiag_conj : Matrix.diagonal (fun i ↦ ((hF_herm (-k)).eigenvalues i : ℂ)) =
          (Matrix.diagonal (fun i ↦ ((hF_herm (-k)).eigenvalues i : ℂ))).map
            (starRingEnd ℂ) := by
        ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
      change F k = ((Qᴴ).map (starRingEnd ℂ))ᴴ *
        Matrix.diagonal (fun i ↦ ((hF_herm (-k)).eigenvalues i : ℂ)) *
        (Qᴴ).map (starRingEnd ℂ)
      rw [hconj_H, hdiag_conj, ← Matrix.map_mul, ← Matrix.map_mul]
      have hspec : F (-k) =
          Q * Matrix.diagonal (fun i ↦ ((hF_herm (-k)).eigenvalues i : ℂ)) * Qᴴ := by
        have hs := (hF_herm (-k)).spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        have hcomp : ((RCLike.ofReal : ℝ → ℂ) ∘ (hF_herm (-k)).eigenvalues) =
            fun i ↦ ((hF_herm (-k)).eigenvalues i : ℂ) := rfl
        rw [hcomp] at hs
        simpa [Q, star_eq_conjTranspose, Matrix.mul_assoc] using hs
      have hFk_conj : F k = (F (-k)).map (starRingEnd ℂ) := by
        simpa using blockCirculantFreq_toComplex_neg C (-k)
      rw [hFk_conj]
      exact congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.map (starRingEnd ℂ)) hspec
  let U : Tensor3 m m p ℝ := invDFTReal Uk
  let D : Tensor3 m m p ℝ := invDFTReal Dk
  refine ⟨U, D, ?_, ?_, ?_, ?_⟩
  · rw [isTOrthogonal_iff_bcirc_mem_orthogonalGroup, Matrix.mem_orthogonalGroup_iff']
    apply Matrix.map_injective (f := Complex.ofRealHom) Complex.ofReal_injective
    dsimp only
    have hmap_lhs : ((bcirc U)ᵀ * bcirc U).map Complex.ofRealHom =
        (bcirc (tToComplex U))ᴴ * bcirc (tToComplex U) := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hmap_lhs, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    let V := dftKron p m
    have hV : V ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ := dftKron_mem_unitaryGroup p m
    have hVU : V * bcirc (tToComplex U) * Vᴴ = Matrix.blockDiagRect Uk := by
      rw [dftKron_mul_bcirc_mul_conjTranspose]
      exact congrArg Matrix.blockDiagRect
        (funext fun k ↦ blockCirculantFreq_invDFTReal Uk hUk_conj k)
    have hV_mul : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV
    have hV_mul' : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self ⟨V, hV⟩
    have hbd_unit : (Matrix.blockDiagRect Uk)ᴴ * Matrix.blockDiagRect Uk = 1 := by
      rw [Matrix.blockDiagRect_conjTranspose, Matrix.blockDiagRect_mul]
      rw [show (fun k ↦ (Uk k)ᴴ * Uk k) = fun _ ↦ 1 from funext fun k ↦ (hUk_unit k).1,
        Matrix.blockDiagRect_one]
    have hU_back : bcirc (tToComplex U) = Vᴴ * Matrix.blockDiagRect Uk * V := by
      calc bcirc (tToComplex U)
          = (Vᴴ * V) * bcirc (tToComplex U) * (Vᴴ * V) := by
            rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Vᴴ * (V * bcirc (tToComplex U) * Vᴴ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * Matrix.blockDiagRect Uk * V := by rw [hVU]
    calc (bcirc (tToComplex U))ᴴ * bcirc (tToComplex U)
        = (Vᴴ * Matrix.blockDiagRect Uk * V)ᴴ * (Vᴴ * Matrix.blockDiagRect Uk * V) := by
          rw [hU_back]
      _ = Vᴴ * ((Matrix.blockDiagRect Uk)ᴴ * (V * Vᴴ) * Matrix.blockDiagRect Uk) * V := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * ((Matrix.blockDiagRect Uk)ᴴ * Matrix.blockDiagRect Uk) * V := by
          rw [hV_mul', Matrix.mul_one]
      _ = 1 := by rw [hbd_unit, Matrix.mul_one, hV_mul]
  · intro d i j hij
    simp only [D, invDFTReal, Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
    have hzero : (∑ k : Fin p,
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (p : ℂ))) *
          Dk k i j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [Dk, Matrix.diagonal_apply_ne _ hij]
    rw [hzero]; simp
  · apply bcirc_injective
    apply Matrix.map_injective (f := Complex.ofRealHom) Complex.ofReal_injective
    dsimp only
    have hmap_l : (bcirc C).map Complex.ofRealHom = bcirc (tToComplex C) := rfl
    have hmap_r : (bcirc (tTranspose U ⋆ₜ D ⋆ₜ U)).map Complex.ofRealHom =
        (bcirc (tToComplex U))ᴴ * bcirc (tToComplex D) * bcirc (tToComplex U) := by
      rw [bcirc_tMul, bcirc_tMul, bcirc_tTranspose, Matrix.map_mul, Matrix.map_mul]
      have hU_ct : (bcirc U)ᵀ.map Complex.ofRealHom = (bcirc (tToComplex U))ᴴ := by
        ext ⟨a, i⟩ ⟨b, j⟩
        simp [Matrix.conjTranspose_apply]
      rw [hU_ct]
      rfl
    rw [hmap_l, hmap_r]
    let V := dftKron p m
    have hV : V ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ := dftKron_mem_unitaryGroup p m
    have hV_mul : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV
    have hV_mul' : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self ⟨V, hV⟩
    have hconj_C : V * bcirc (tToComplex C) * Vᴴ = Matrix.blockDiagRect F :=
      dftKron_mul_bcirc_mul_conjTranspose (tToComplex C)
    have hconj_U : V * bcirc (tToComplex U) * Vᴴ = Matrix.blockDiagRect Uk := by
      rw [dftKron_mul_bcirc_mul_conjTranspose]
      exact congrArg Matrix.blockDiagRect
        (funext fun k ↦ blockCirculantFreq_invDFTReal Uk hUk_conj k)
    have hconj_D : V * bcirc (tToComplex D) * Vᴴ = Matrix.blockDiagRect Dk := by
      rw [dftKron_mul_bcirc_mul_conjTranspose]
      exact congrArg Matrix.blockDiagRect
        (funext fun k ↦ blockCirculantFreq_invDFTReal Dk hDk_conj k)
    have hF_eq : Matrix.blockDiagRect F =
        (Matrix.blockDiagRect Uk)ᴴ * Matrix.blockDiagRect Dk * Matrix.blockDiagRect Uk := by
      rw [Matrix.blockDiagRect_conjTranspose, Matrix.blockDiagRect_mul, Matrix.blockDiagRect_mul]
      exact congrArg Matrix.blockDiagRect (funext hFk_fact)
    have hC_back : bcirc (tToComplex C) = Vᴴ * Matrix.blockDiagRect F * V := by
      calc bcirc (tToComplex C)
          = (Vᴴ * V) * bcirc (tToComplex C) * (Vᴴ * V) := by
            rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Vᴴ * (V * bcirc (tToComplex C) * Vᴴ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * Matrix.blockDiagRect F * V := by rw [hconj_C]
    have hU_back : bcirc (tToComplex U) = Vᴴ * Matrix.blockDiagRect Uk * V := by
      calc bcirc (tToComplex U)
          = (Vᴴ * V) * bcirc (tToComplex U) * (Vᴴ * V) := by
            rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Vᴴ * (V * bcirc (tToComplex U) * Vᴴ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * Matrix.blockDiagRect Uk * V := by rw [hconj_U]
    have hD_back : bcirc (tToComplex D) = Vᴴ * Matrix.blockDiagRect Dk * V := by
      calc bcirc (tToComplex D)
          = (Vᴴ * V) * bcirc (tToComplex D) * (Vᴴ * V) := by
            rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Vᴴ * (V * bcirc (tToComplex D) * Vᴴ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * Matrix.blockDiagRect Dk * V := by rw [hconj_D]
    calc bcirc (tToComplex C)
        = Vᴴ * ((Matrix.blockDiagRect Uk)ᴴ * Matrix.blockDiagRect Dk *
            Matrix.blockDiagRect Uk) * V := by rw [hC_back, hF_eq]
      _ = Vᴴ * ((Matrix.blockDiagRect Uk)ᴴ * (V * Vᴴ) * Matrix.blockDiagRect Dk *
            (V * Vᴴ) * Matrix.blockDiagRect Uk) * V := by
          rw [hV_mul', Matrix.mul_one, Matrix.mul_one]
      _ = (Vᴴ * Matrix.blockDiagRect Uk * V)ᴴ * (Vᴴ * Matrix.blockDiagRect Dk * V) *
            (Vᴴ * Matrix.blockDiagRect Uk * V) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = (bcirc (tToComplex U))ᴴ * bcirc (tToComplex D) * bcirc (tToComplex U) := by
          rw [← hU_back, ← hD_back]
  · intro k
    refine ⟨dk k, blockCirculantFreq_invDFTReal Dk hDk_conj k, fun i ↦ ⟨?_, ?_⟩,
      fun hTPD i ↦ ?_, fun hTPSD i ↦ ?_⟩
    · rw [dftKron_mul_bcirc_mul_conjTranspose, Matrix.blockDiagRect_apply,
        blockCirculantFreq_invDFTReal Dk hDk_conj k]
      simp [Dk]
    · rw [spectrum.mem_iff]
      intro hu
      have hdet_unit :
          IsUnit (algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (dk k i) - F k).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hu
      let v : Fin m → ℂ := (Uk k)ᴴ *ᵥ Pi.single i 1
      have hUv : Uk k *ᵥ v = Pi.single i 1 := by
        simp only [v, Matrix.mulVec_mulVec, (hUk_unit k).2, Matrix.one_mulVec]
      have hv_ne : v ≠ 0 := fun hv ↦ by
        have h0 := congrFun hUv i
        simp [hv] at h0
      have hFv : F k *ᵥ v = (dk k i : ℂ) • v := by
        calc F k *ᵥ v
            = ((Uk k)ᴴ * Dk k) *ᵥ (Uk k *ᵥ v) := by
                rw [hFk_fact k, ← Matrix.mulVec_mulVec]
          _ = (Uk k)ᴴ *ᵥ (Dk k *ᵥ Pi.single i 1) := by
                rw [hUv, ← Matrix.mulVec_mulVec]
          _ = (Uk k)ᴴ *ᵥ ((dk k i : ℂ) • Pi.single i 1) := by
                congr 1
                ext j
                by_cases hji : j = i
                · subst hji; simp [Dk, Matrix.mulVec]
                · simp [Dk, Matrix.mulVec, hji]
          _ = (dk k i : ℂ) • v := Matrix.mulVec_smul _ _ _
      have hker : (algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (dk k i) - F k) *ᵥ v = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, hFv, ← Complex.coe_smul, sub_self]
      have hdet_zero :
          (algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (dk k i) - F k).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩
      rw [hdet_zero] at hdet_unit
      exact not_isUnit_zero hdet_unit
    · have hFk_pd : (F k).PosDef :=
        (isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq C).2.1.mp hTPD k
      have hFk_neg_pd : (F (-k)).PosDef :=
        (isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq C).2.1.mp hTPD (-k)
      dsimp only [dk, specPair]
      split_ifs with h0 hlt
      · have hFr_pd : ((F k).map Complex.re).PosDef := by
          rw [← posDef_map_ofReal_iff, hF_real_of_eq h0]
          exact hFk_pd
        exact hFr_pd.eigenvalues_pos i
      · exact hFk_pd.eigenvalues_pos i
      · exact hFk_neg_pd.eigenvalues_pos i
    · have hFk_psd : (F k).PosSemidef :=
        (isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq C).2.2.mp hTPSD k
      have hFk_neg_psd : (F (-k)).PosSemidef :=
        (isTSymm_tpd_tpsd_iff_forall_blockCirculantFreq C).2.2.mp hTPSD (-k)
      dsimp only [dk, specPair]
      split_ifs with h0 hlt
      · have hFr_psd : ((F k).map Complex.re).PosSemidef := by
          rw [← posSemidef_map_ofReal_iff, hF_real_of_eq h0]
          exact hFk_psd
        exact hFr_psd.eigenvalues_nonneg i
      · exact hFk_psd.eigenvalues_nonneg i
      · exact hFk_neg_psd.eigenvalues_nonneg i

end TraceDetAndSpectrum

/-- A square tensor `C` is **T-nonsingular** when it has a two-sided T-product inverse. -/
def IsTNonsingular {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜] (C : Tensor3 m m p 𝕜) : Prop :=
  ∃ D : Tensor3 m m p 𝕜, C ⋆ₜ D = tOne m p 𝕜 ∧ D ⋆ₜ C = tOne m p 𝕜

theorem isTNonsingular_iff_isUnit_bcirc {m p : ℕ} [NeZero p] {𝕜 : Type*} [CommRing 𝕜]
    (C : Tensor3 m m p 𝕜) : IsTNonsingular C ↔ IsUnit (bcirc C) := by
  refine ⟨fun ⟨D, hCD, hDC⟩ ↦ ⟨⟨bcirc C, bcirc D,
    by simpa only [bcirc_tMul, bcirc_tOne] using congrArg bcirc hCD,
    by simpa only [bcirc_tMul, bcirc_tOne] using congrArg bcirc hDC⟩, rfl⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  let M : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 := ↑(u⁻¹)
  have hbc : Matrix.IsBlockCirculant (↑u : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) := by
    rw [hu]; exact Matrix.isBlockCirculant_blockCirculant C
  have hM : Matrix.IsBlockCirculant M := Matrix.isBlockCirculant_iff_mulVec_blockCyclicShift.mpr
    fun k x ↦ by simpa only [M, Matrix.mulVec_mulVec, u.mul_inv, Matrix.one_mulVec, u.inv_mul]
      using congrArg (M *ᵥ ·) (hbc.mulVec_blockCyclicShift k (M *ᵥ x)).symm
  refine ⟨bcircInv M, bcirc_injective ?_, bcirc_injective ?_⟩ <;> simp only
    [bcirc_tMul, bcirc_tOne, bcirc_bcircInv_of_isBlockCirculant hM, ← hu, M, u.mul_inv, u.inv_mul]

theorem IsTPD.isTNonsingular {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTPD C) :
    IsTNonsingular C :=
  (isTNonsingular_iff_isUnit_bcirc C).mpr ((isTPD_iff_bcirc_posDef C).mp hC).isUnit

end Papers.arxiv_2109_13831
