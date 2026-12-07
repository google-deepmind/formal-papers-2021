module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elyas Sabeti, Peter X. K. Song, Alfred O.
   Hero, "Data Discovery Using Lossless Compression-Based Sparse Representation",
   arXiv:2103.08765 (v2), https://arxiv.org/abs/2103.08765. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal Wavelet Sparse Representation Model and MDL Codelengths

Formalization of the orthonormal wavelet sparse decomposition model, exact $\ell_0$ sparsity
norm, Gaussian noise likelihood, binary entropy in bits, Rissanen's universal prior iterated
logarithm $\log^*$, Minimum Description Length (MDL) codelengths for model indices, parameters,
and observations, magnitude-ranking and thresholding operators $\triangle^{(k)}$ and
$\nabla^{(k)}$, and the MDL sparse objective.

## Main declarations
* `Papers.«arxiv-2103.08765».IsDyadicLength`, `Papers.«arxiv-2103.08765».isDyadicLength_pow_two`,
  `Papers.«arxiv-2103.08765».IsDyadicLength.even_of_two_le`.
* `Papers.«arxiv-2103.08765».waveletCoeffs`, `Papers.«arxiv-2103.08765».waveletRecon`,
  `Papers.«arxiv-2103.08765».waveletRecon_waveletCoeffs`,
  `Papers.«arxiv-2103.08765».waveletCoeffs_waveletRecon`,
  `Papers.«arxiv-2103.08765».inner_waveletCoeffs`, `Papers.«arxiv-2103.08765».inner_waveletRecon`,
  `Papers.«arxiv-2103.08765».norm_waveletCoeffs`, `Papers.«arxiv-2103.08765».norm_waveletRecon`,
  `Papers.«arxiv-2103.08765».norm_sub_waveletRecon_eq`,
  `Papers.«arxiv-2103.08765».norm_sub_waveletRecon_sq_eq`.
* `Papers.«arxiv-2103.08765».supportFinset`, `Papers.«arxiv-2103.08765».l0Norm`,
  `Papers.«arxiv-2103.08765».IsSparseDecomposition`,
  `Papers.«arxiv-2103.08765».gaussianSparseLikelihood`,
  `Papers.«arxiv-2103.08765».gaussianNegLogLikelihood`,
  `Papers.«arxiv-2103.08765».gaussianNegLogLikelihood_eq`.
* `Papers.«arxiv-2103.08765».log2`, `Papers.«arxiv-2103.08765».binaryEntropyBits`,
  `Papers.«arxiv-2103.08765».logStar`, `Papers.«arxiv-2103.08765».logStar_eq`,
  `Papers.«arxiv-2103.08765».logStar_mono`.
* `Papers.«arxiv-2103.08765».generalMDLCodelength`,
  `Papers.«arxiv-2103.08765».modelIndexCodelength`,
  `Papers.«arxiv-2103.08765».paramCodelengthIndep`,
  `Papers.«arxiv-2103.08765».paramCodelengthDep`, `Papers.«arxiv-2103.08765».paramCodelength`,
  `Papers.«arxiv-2103.08765».dataCodelength`.
* `Papers.«arxiv-2103.08765».magStrictLt`, `Papers.«arxiv-2103.08765».magRank`,
  `Papers.«arxiv-2103.08765».smallestMagIndices`, `Papers.«arxiv-2103.08765».largestMagIndices`,
  `Papers.«arxiv-2103.08765».keepSmallest`, `Papers.«arxiv-2103.08765».keepLargest`,
  `Papers.«arxiv-2103.08765».admissibleSparsitySet`,
  `Papers.«arxiv-2103.08765».sparseMDLObjective`, `Papers.«arxiv-2103.08765».sparseMDLConstant`,
  `Papers.«arxiv-2103.08765».minSparseMDLObjective`,
  `Papers.«arxiv-2103.08765».optimalSparseCodelength`.

## Source correspondence
* `ICASSP2021_Final.tex`, Section 2 (`\label{sec:SparRep}`),
  sparse representation model (`\label{eq:MainModel}`), Section 2.1 (`\label{MDLreal.sec}`),
  two-part/three-part MDL codelength decomposition (`\label{eq:General MDL}`) and component
  codelength expressions (`\label{eq:expr for Gpar}`), and Section 2.2 (`\label{sec:SparRepMDL}`,
  `\label{thm:OptimalK}`).

## Formalization notes
None.
-/

public section

open Finset Matrix Real Set
open scoped InnerProductSpace

namespace Papers.arxiv_2103_08765

/-! ### 1. Dyadic Block Lengths ($l = 2^N$) -/

/-- A signal block length $l \in \mathbb{N}$ is dyadic if $l = 2^N$ for some scale
$N \in \mathbb{N}$. -/
def IsDyadicLength (l : ℕ) : Prop := ∃ N : ℕ, l = 2 ^ N

theorem isDyadicLength_def (l : ℕ) : IsDyadicLength l = (∃ N : ℕ, l = 2 ^ N) := by rfl

@[simp, grind =]
theorem isDyadicLength_iff (l : ℕ) : IsDyadicLength l ↔ ∃ N : ℕ, l = 2 ^ N := by rfl

/-- Every dyadic block length $l = 2^N$ is strictly positive. -/
theorem IsDyadicLength.pos {l : ℕ} (hl : IsDyadicLength l) : 0 < l := by
  rcases hl with ⟨N, rfl⟩
  positivity

/-- Every dyadic block length $l = 2^N$ satisfies $1 \le l$. -/
theorem IsDyadicLength.one_le {l : ℕ} (hl : IsDyadicLength l) : 1 ≤ l := hl.pos

/-- Every dyadic block length $l = 2^N$ with $2 \le l$ is even. -/
theorem IsDyadicLength.even_of_two_le {l : ℕ} (h2 : 2 ≤ l) (hl : IsDyadicLength l) : Even l := by
  rcases hl with ⟨N, rfl⟩
  rcases N with _ | N
  · omega
  · rw [pow_succ']
    exact even_two_mul (2 ^ N)

/-- For any wavelet decomposition depth $N \in \mathbb{N}$, $2^N$ is a dyadic block length. -/
theorem isDyadicLength_pow_two (N : ℕ) : IsDyadicLength (2 ^ N) := ⟨N, rfl⟩

/-- Concrete witness: $l = 1 = 2^0$ is a dyadic block length. -/
theorem isDyadicLength_one : IsDyadicLength 1 := ⟨0, rfl⟩

/-- Concrete witness: $l = 2 = 2^1$ is a dyadic block length. -/
theorem isDyadicLength_two : IsDyadicLength 2 := ⟨1, rfl⟩

/-- Concrete witness: $l = 4 = 2^2$ is a dyadic block length. -/
theorem isDyadicLength_four : IsDyadicLength 4 := ⟨2, rfl⟩

/-- Concrete witness: $l = 8 = 2^3$ is a dyadic block length. -/
theorem isDyadicLength_eight : IsDyadicLength 8 := ⟨3, rfl⟩

/-- Concrete witness: sliding-window length $l = 256 = 2^8$ used in the wearable-sensor experiment
is a dyadic block length. -/
theorem isDyadicLength_256 : IsDyadicLength 256 := ⟨8, rfl⟩

/-- Concrete witness: $l = 1024 = 2^{10}$ is a dyadic block length. -/
theorem isDyadicLength_1024 : IsDyadicLength 1024 := ⟨10, rfl⟩

/-! ### 2. Orthonormal Wavelet Transform, Inverse Reconstruction, and Parseval Isometry -/

/-- Forward Discrete Wavelet Transform (DWT) coefficient map
$\boldsymbol{\alpha} = \mathbf{W}\mathbf{x}$ on $\mathbb{R}^l$ equipped with the Euclidean
$\ell_2$ norm. -/
noncomputable def waveletCoeffs {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  Matrix.toEuclideanLin W x

/-- Inverse wavelet reconstruction map $\mathbf{W}^T\boldsymbol{\alpha}$ on $\mathbb{R}^l$
equipped with the Euclidean $\ell_2$ norm. -/
noncomputable def waveletRecon {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (α : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  Matrix.toEuclideanLin W.transpose α

theorem waveletCoeffs_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) : waveletCoeffs W x = Matrix.toEuclideanLin W x := by rfl

theorem waveletRecon_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (α : EuclideanSpace ℝ (Fin l)) :
    waveletRecon W α = Matrix.toEuclideanLin W.transpose α := by rfl

@[simp]
theorem waveletCoeffs_zero {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) :
    waveletCoeffs W 0 = 0 := map_zero (Matrix.toEuclideanLin W)

@[simp]
theorem waveletRecon_zero {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) :
    waveletRecon W 0 = 0 := map_zero (Matrix.toEuclideanLin W.transpose)

theorem waveletCoeffs_add {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x y : EuclideanSpace ℝ (Fin l)) :
    waveletCoeffs W (x + y) = waveletCoeffs W x + waveletCoeffs W y :=
  map_add (Matrix.toEuclideanLin W) x y

theorem waveletRecon_add {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (α β : EuclideanSpace ℝ (Fin l)) :
    waveletRecon W (α + β) = waveletRecon W α + waveletRecon W β :=
  map_add (Matrix.toEuclideanLin W.transpose) α β

theorem waveletCoeffs_sub {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x y : EuclideanSpace ℝ (Fin l)) :
    waveletCoeffs W (x - y) = waveletCoeffs W x - waveletCoeffs W y :=
  map_sub (Matrix.toEuclideanLin W) x y

theorem waveletRecon_sub {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (α β : EuclideanSpace ℝ (Fin l)) :
    waveletRecon W (α - β) = waveletRecon W α - waveletRecon W β :=
  map_sub (Matrix.toEuclideanLin W.transpose) α β

theorem waveletCoeffs_smul {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    waveletCoeffs W (c • x) = c • waveletCoeffs W x :=
  map_smul (Matrix.toEuclideanLin W) c x

theorem waveletRecon_smul {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (c : ℝ) (α : EuclideanSpace ℝ (Fin l)) :
    waveletRecon W (c • α) = c • waveletRecon W α :=
  map_smul (Matrix.toEuclideanLin W.transpose) c α

/-- Adjointness of `waveletCoeffs` and `waveletRecon` with respect to the Euclidean inner
product. -/
private theorem inner_waveletCoeffs_waveletRecon {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α : EuclideanSpace ℝ (Fin l)) :
    ⟪waveletCoeffs W x, α⟫_ℝ = ⟪x, waveletRecon W α⟫_ℝ := by
  simp only [waveletCoeffs_def, waveletRecon_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [dotProduct_mulVec, mulVec_transpose]

/-- For an orthonormal matrix $\mathbf{W} \in O(l)$, inverse wavelet reconstruction left-inverts
the forward wavelet transform: $\mathbf{W}^T(\mathbf{W}\mathbf{x}) = \mathbf{x}$. -/
@[simp]
theorem waveletRecon_waveletCoeffs {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    waveletRecon W (waveletCoeffs W x) = x := by
  have hWtW : W.transpose * W = 1 := hW.1
  change (Matrix.toEuclideanLin W.transpose ∘ₗ Matrix.toEuclideanLin W) x = x
  rw [← Matrix.toLpLin_mul_same, hWtW, Matrix.toLpLin_one, LinearMap.id_apply]

/-- For an orthonormal matrix $\mathbf{W} \in O(l)$, the forward wavelet transform left-inverts
inverse wavelet reconstruction:
$\mathbf{W}(\mathbf{W}^T\boldsymbol{\alpha}) = \boldsymbol{\alpha}$. -/
@[simp]
theorem waveletCoeffs_waveletRecon {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (α : EuclideanSpace ℝ (Fin l)) :
    waveletCoeffs W (waveletRecon W α) = α := by
  have hWWt : W * W.transpose = 1 := hW.2
  change (Matrix.toEuclideanLin W ∘ₗ Matrix.toEuclideanLin W.transpose) α = α
  rw [← Matrix.toLpLin_mul_same, hWWt, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Parseval inner-product preservation for the forward orthonormal wavelet transform. -/
theorem inner_waveletCoeffs {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (x y : EuclideanSpace ℝ (Fin l)) :
    ⟪waveletCoeffs W x, waveletCoeffs W y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_waveletCoeffs_waveletRecon, waveletRecon_waveletCoeffs hW]

/-- Parseval inner-product preservation for inverse orthonormal wavelet reconstruction. -/
theorem inner_waveletRecon {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (α β : EuclideanSpace ℝ (Fin l)) :
    ⟪waveletRecon W α, waveletRecon W β⟫_ℝ = ⟪α, β⟫_ℝ := by
  rw [← inner_waveletCoeffs_waveletRecon, waveletCoeffs_waveletRecon hW]

/-- Parseval $\ell_2$ norm preservation for the forward orthonormal wavelet transform:
$\|\mathbf{W}\mathbf{x}\| = \|\mathbf{x}\|$. -/
@[simp]
theorem norm_waveletCoeffs {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    ‖waveletCoeffs W x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner (x := x), inner_waveletCoeffs hW]

/-- Parseval $\ell_2$ norm preservation for inverse orthonormal wavelet reconstruction:
$\|\mathbf{W}^T\boldsymbol{\alpha}\| = \|\boldsymbol{\alpha}\|$. -/
@[simp]
theorem norm_waveletRecon {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (α : EuclideanSpace ℝ (Fin l)) :
    ‖waveletRecon W α‖ = ‖α‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner (x := α), inner_waveletRecon hW]

/-- Orthonormal Parseval residual identity:
$\|\mathbf{x} - \mathbf{W}^T\boldsymbol{\alpha}\| =
\|\mathbf{W}\mathbf{x} - \boldsymbol{\alpha}\|$. -/
theorem norm_sub_waveletRecon_eq {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (x α : EuclideanSpace ℝ (Fin l)) :
    ‖x - waveletRecon W α‖ = ‖waveletCoeffs W x - α‖ := by
  rw [← norm_waveletCoeffs hW (x - waveletRecon W α), waveletCoeffs_sub,
    waveletCoeffs_waveletRecon hW]

/-- Orthonormal Parseval squared-residual identity:
$\|\mathbf{x} - \mathbf{W}^T\boldsymbol{\alpha}\|^2 =
\|\mathbf{W}\mathbf{x} - \boldsymbol{\alpha}\|^2$. -/
theorem norm_sub_waveletRecon_sq_eq {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (x α : EuclideanSpace ℝ (Fin l)) :
    ‖x - waveletRecon W α‖ ^ 2 = ‖waveletCoeffs W x - α‖ ^ 2 := by
  rw [norm_sub_waveletRecon_eq hW]

/-! ### 3. Exact $\ell_0$ Sparsity Norm, Sparse Decomposition Model, and Gaussian Likelihood -/

/-- Support finset $\{i \in \{0, \ldots, l - 1\} : \alpha_i \neq 0\}$ of a wavelet coefficient
vector $\boldsymbol{\alpha} \in \mathbb{R}^l$. -/
noncomputable def supportFinset {l : ℕ} (α : EuclideanSpace ℝ (Fin l)) : Finset (Fin l) := by
  classical exact Finset.univ.filter (fun i ↦ α i ≠ 0)

/-- Exact $\ell_0$ sparsity count $\|\boldsymbol{\alpha}\|_0 = |\{i : \alpha_i \neq 0\}|$. -/
noncomputable def l0Norm {l : ℕ} (α : EuclideanSpace ℝ (Fin l)) : ℕ :=
  (supportFinset α).card

theorem supportFinset_def {l : ℕ} (α : EuclideanSpace ℝ (Fin l)) :
    supportFinset α =
      by classical exact Finset.univ.filter (fun i ↦ α i ≠ 0) := by rfl

@[simp, grind =]
theorem mem_supportFinset_iff {l : ℕ} (α : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    i ∈ supportFinset α ↔ α i ≠ 0 := by
  classical simp [supportFinset_def]

theorem l0Norm_def {l : ℕ} (α : EuclideanSpace ℝ (Fin l)) :
    l0Norm α = (supportFinset α).card := by rfl

@[simp]
theorem l0Norm_zero {l : ℕ} : l0Norm (0 : EuclideanSpace ℝ (Fin l)) = 0 := by
  classical simp [l0Norm_def, supportFinset_def]

/-- The $\ell_0$ sparsity norm of a length-$l$ vector is at most $l$. -/
theorem l0Norm_le_length {l : ℕ} (α : EuclideanSpace ℝ (Fin l)) : l0Norm α ≤ l := by
  classical
  simpa [l0Norm_def] using (supportFinset α).card_le_univ

@[simp]
theorem l0Norm_eq_zero_iff {l : ℕ} (α : EuclideanSpace ℝ (Fin l)) :
    l0Norm α = 0 ↔ α = 0 := by
  classical
  rw [l0Norm_def, Finset.card_eq_zero, Finset.ext_iff]
  simp only [mem_supportFinset_iff, Finset.notMem_empty, iff_false, not_not]
  exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ by simp [h]⟩

@[simp]
theorem l0Norm_neg {l : ℕ} (α : EuclideanSpace ℝ (Fin l)) : l0Norm (-α) = l0Norm α := by
  classical
  simp only [l0Norm_def]
  congr 1
  ext i
  simp

/-- Sparse orthonormal representation model
$\mathbf{x} = \mathbf{W}^T\boldsymbol{\alpha}^{(k)} + \mathbf{n}$ with
$\|\boldsymbol{\alpha}^{(k)}\|_0 = k$. -/
def IsSparseDecomposition {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α n : EuclideanSpace ℝ (Fin l)) (k : ℕ) : Prop :=
  x = waveletRecon W α + n ∧ l0Norm α = k

theorem isSparseDecomposition_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α n : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    IsSparseDecomposition W x α n k = (x = waveletRecon W α + n ∧ l0Norm α = k) := by rfl

@[simp, grind =]
theorem isSparseDecomposition_iff {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α n : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    IsSparseDecomposition W x α n k ↔ x = waveletRecon W α + n ∧ l0Norm α = k := by rfl

/-- In any sparse decomposition $\mathbf{x} = \mathbf{W}^T\boldsymbol{\alpha} + \mathbf{n}$, the
noise residual satisfies $\mathbf{n} = \mathbf{x} - \mathbf{W}^T\boldsymbol{\alpha}$. -/
theorem IsSparseDecomposition.noise_eq {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    {x α n : EuclideanSpace ℝ (Fin l)} {k : ℕ}
    (h : IsSparseDecomposition W x α n k) :
    n = x - waveletRecon W α := by
  rw [h.1, add_sub_cancel_left]

/-- Under an orthonormal wavelet matrix $\mathbf{W} \in O(l)$, the squared Euclidean norm of the
noise residual equals the wavelet-domain squared error
$\|\mathbf{W}\mathbf{x} - \boldsymbol{\alpha}\|^2$. -/
theorem IsSparseDecomposition.norm_noise_sq_eq {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    {x α n : EuclideanSpace ℝ (Fin l)} {k : ℕ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ)
    (h : IsSparseDecomposition W x α n k) :
    ‖n‖ ^ 2 = ‖waveletCoeffs W x - α‖ ^ 2 := by
  rw [h.noise_eq, norm_sub_waveletRecon_sq_eq hW]

/-- Unthresholded full wavelet coefficients $\boldsymbol{\alpha} = \mathbf{W}\mathbf{x}$ provide
an exact zero-noise decomposition of $\mathbf{x}$. -/
theorem isSparseDecomposition_lossless {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    IsSparseDecomposition W x (waveletCoeffs W x) 0 (l0Norm (waveletCoeffs W x)) :=
  ⟨by simp [waveletRecon_waveletCoeffs hW], rfl⟩

/-- Base-$2$ logarithm $\log_2 x$ used throughout the paper's bit-level codelength formulas. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.logb 2 x

theorem log2_def (x : ℝ) : log2 x = Real.logb 2 x := by rfl

@[simp]
theorem log2_one : log2 1 = 0 := Real.logb_one

@[simp]
theorem log2_two : log2 2 = 1 := Real.logb_self_eq_one one_lt_two

theorem log2_rpow {y : ℝ} : log2 ((2 : ℝ) ^ y) = y :=
  Real.logb_rpow zero_lt_two one_lt_two.ne'

theorem log2_pow_two (N : ℕ) : log2 ((2 : ℝ) ^ N) = N := by
  rw [← Real.rpow_natCast, log2_rpow]

theorem log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y :=
  Real.logb_mul hx hy

theorem log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y :=
  Real.logb_div hx hy

theorem log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x :=
  Real.logb_inv 2 x

theorem log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  Real.logb_pos one_lt_two hx

theorem log2_strictMonoOn : StrictMonoOn log2 (Set.Ioi 0) :=
  Real.strictMonoOn_logb one_lt_two

/-- Gaussian white-noise likelihood
$f(\mathbf{x} \mid \boldsymbol{\alpha}, \sigma^2) = (2\pi\sigma^2)^{-l/2}
\exp\left(-\|\mathbf{x} - \mathbf{W}^T\boldsymbol{\alpha}\|^2 / (2\sigma^2)\right)$. -/
noncomputable def gaussianSparseLikelihood {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α : EuclideanSpace ℝ (Fin l)) (σSq : ℝ) : ℝ :=
  (2 * Real.pi * σSq) ^ (-(l : ℝ) / 2) *
    Real.exp (-‖x - waveletRecon W α‖ ^ 2 / (2 * σSq))

/-- Base-$2$ negative log-likelihood codelength
$-\log_2 f(\mathbf{x} \mid \boldsymbol{\alpha}, \sigma^2)$ in bits. -/
noncomputable def gaussianNegLogLikelihood {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α : EuclideanSpace ℝ (Fin l)) (σSq : ℝ) : ℝ :=
  -log2 (gaussianSparseLikelihood W x α σSq)

theorem gaussianSparseLikelihood_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α : EuclideanSpace ℝ (Fin l)) (σSq : ℝ) :
    gaussianSparseLikelihood W x α σSq =
      (2 * Real.pi * σSq) ^ (-(l : ℝ) / 2) *
        Real.exp (-‖x - waveletRecon W α‖ ^ 2 / (2 * σSq)) := by rfl

theorem gaussianNegLogLikelihood_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α : EuclideanSpace ℝ (Fin l)) (σSq : ℝ) :
    gaussianNegLogLikelihood W x α σSq =
      -log2 (gaussianSparseLikelihood W x α σSq) := by rfl

/-- For $\sigma^2 > 0$, the Gaussian sparse likelihood is strictly positive. -/
theorem gaussianSparseLikelihood_pos {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α : EuclideanSpace ℝ (Fin l)) {σSq : ℝ} (hσ : 0 < σSq) :
    0 < gaussianSparseLikelihood W x α σSq := by
  rw [gaussianSparseLikelihood_def]
  have h2piσ : 0 < 2 * Real.pi * σSq := by positivity
  exact mul_pos (Real.rpow_pos_of_pos h2piσ _) (Real.exp_pos _)

/-- Explicit bit-level expansion of the Gaussian negative log-likelihood:
$-\log_2 f(\mathbf{x} \mid \boldsymbol{\alpha}, \sigma^2) =
\frac{l}{2}\log_2(2\pi\sigma^2) +
\frac{\|\mathbf{x} - \mathbf{W}^T\boldsymbol{\alpha}\|^2}{2\sigma^2\ln 2}$. -/
theorem gaussianNegLogLikelihood_eq {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α : EuclideanSpace ℝ (Fin l)) {σSq : ℝ} (hσ : 0 < σSq) :
    gaussianNegLogLikelihood W x α σSq =
      ((l : ℝ) / 2) * log2 (2 * Real.pi * σSq) +
        ‖x - waveletRecon W α‖ ^ 2 / (2 * σSq * Real.log 2) := by
  have h2piσ : 0 < 2 * Real.pi * σSq := by positivity
  have hrpow : (2 * Real.pi * σSq) ^ (-(l : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos h2piσ _).ne'
  have hexp : Real.exp (-‖x - waveletRecon W α‖ ^ 2 / (2 * σSq)) ≠ 0 :=
    (Real.exp_pos _).ne'
  rw [gaussianNegLogLikelihood_def, gaussianSparseLikelihood_def, log2_mul hrpow hexp]
  simp only [log2_def, Real.logb, Real.log_rpow h2piσ, Real.log_exp]
  ring

/-! ### 4. Binary Entropy in Bits, Rissanen's Iterated Logarithm $\log^*$, and MDL Codelengths -/

/-- Binary Shannon entropy in bits $H(p) = -p\log_2 p - (1 - p)\log_2(1 - p)$, defined via
`Real.qaryEntropyBase 2 p`. -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ := Real.qaryEntropyBase 2 p

theorem binaryEntropyBits_def (p : ℝ) :
    binaryEntropyBits p = Real.qaryEntropyBase 2 p := by rfl

@[simp]
theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 :=
  Real.qaryEntropyBase_zero 2

@[simp]
theorem binaryEntropyBits_one : binaryEntropyBits 1 = 0 := by
  simp [binaryEntropyBits_def]

/-- At $p = 1/2$, binary entropy in bits equals $1$. -/
theorem binaryEntropyBits_half : binaryEntropyBits (1 / 2) = 1 :=
  Real.qaryEntropyBase_two_half

/-- Base-$2$ expansion $H(p) = -p\log_2 p - (1 - p)\log_2(1 - p)$. -/
theorem binaryEntropyBits_eq_log2 (p : ℝ) :
    binaryEntropyBits p = -p * log2 p - (1 - p) * log2 (1 - p) := by
  rw [binaryEntropyBits_def, Real.qaryEntropyBase_eq_logb]
  norm_num [log2_def]

/-- Symmetry of binary entropy: $H(1 - p) = H(p)$. -/
theorem binaryEntropyBits_symm (p : ℝ) :
    binaryEntropyBits (1 - p) = binaryEntropyBits p := by
  rw [binaryEntropyBits_eq_log2, binaryEntropyBits_eq_log2]
  ring_nf

/-- On $[0, 1]$, binary entropy in bits is nonnegative. -/
theorem binaryEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropyBits p :=
  Real.qaryEntropyBase_nonneg 2 hp0 hp1

/-- On $(0, 1)$, binary entropy in bits is strictly positive. -/
theorem binaryEntropyBits_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binaryEntropyBits p :=
  Real.qaryEntropyBase_pos (by decide) hp0 hp1

/-- On $[0, 1]$, binary entropy in bits is at most $1$. -/
theorem binaryEntropyBits_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropyBits p ≤ 1 :=
  Real.qaryEntropyBase_le_one (by decide) hp0 hp1

/-- Binary entropy in bits is strictly increasing on $[0, 1/2]$. -/
theorem binaryEntropyBits_strictMonoOn :
    StrictMonoOn binaryEntropyBits (Set.Icc 0 (1 / 2)) := by
  have h := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  norm_num at h
  exact h

/-- Binary entropy in bits is strictly decreasing on $[1/2, 1]$. -/
theorem binaryEntropyBits_strictAntiOn :
    StrictAntiOn binaryEntropyBits (Set.Icc (1 / 2) 1) := by
  have h := Real.qaryEntropyBase_strictAntiOn (q := 2) (by decide)
  norm_num at h
  exact h

/-- Bounded-depth auxiliary evaluation of Rissanen's iterated base-$2$ logarithm $\log^*$. -/
private noncomputable def logStarAux : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => if 1 < x then log2 x + logStarAux n (log2 x) else 0

private lemma logStarAux_zero (x : ℝ) : logStarAux 0 x = 0 := rfl

private lemma logStarAux_succ (n : ℕ) (x : ℝ) :
    logStarAux (n + 1) x = if 1 < x then log2 x + logStarAux n (log2 x) else 0 := rfl

private lemma logStarAux_nonneg (n : ℕ) (x : ℝ) : 0 ≤ logStarAux n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [logStarAux_succ]
    split_ifs with hx
    · exact add_nonneg (log2_pos hx).le (ih (log2 x))
    · exact le_rfl

private lemma logStarAux_mono (n : ℕ) : Monotone (logStarAux n) := by
  induction n with
  | zero => intro _ _ _; exact le_rfl
  | succ n ih =>
    intro x y hxy
    rw [logStarAux_succ, logStarAux_succ]
    split_ifs with hx hy hy
    · have hlog : log2 x ≤ log2 y :=
        log2_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr (zero_lt_one.trans hx))
          (Set.mem_Ioi.mpr (zero_lt_one.trans hy)) hxy
      exact add_le_add hlog (ih hlog)
    · exfalso; linarith
    · exact add_nonneg (log2_pos hy).le (logStarAux_nonneg n (log2 y))
    · exact le_rfl

private lemma log2_le_of_le_two_pow {x : ℝ} (hx : 1 < x) (k : ℕ)
    (hle : x ≤ (k : ℝ) + 2) : log2 x ≤ (k : ℝ) + 1 := by
  have hpow_nat : k + 2 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hpow : (k : ℝ) + 2 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hpow_nat
  have hlog := log2_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr (zero_lt_one.trans hx))
    (Set.mem_Ioi.mpr (by positivity)) (hle.trans hpow)
  rwa [log2_pow_two, Nat.cast_add, Nat.cast_one] at hlog

private lemma logStarAux_succ_eq_of_le (n : ℕ) {x : ℝ} (hx : x ≤ (n : ℝ) + 1) :
    logStarAux (n + 1) x = logStarAux n x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hx
    rw [logStarAux_succ, logStarAux_zero]
    split_ifs with h1
    · exfalso; linarith
    · rfl
  | succ k ih =>
    rw [logStarAux_succ (k + 1) x, logStarAux_succ k x]
    split_ifs with h1
    · congr 1
      apply ih
      have hx' : x ≤ (k : ℝ) + 2 := by
        push_cast at hx
        linarith
      exact log2_le_of_le_two_pow h1 k hx'
    · rfl

private lemma logStarAux_eq_of_le {n m : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : x ≤ (n : ℝ) + 1) :
    logStarAux m x = logStarAux n x := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    have hxk : x ≤ (k : ℝ) + 1 := hx.trans (by exact_mod_cast Nat.add_le_add_right hnk 1)
    rw [logStarAux_succ_eq_of_le k hxk, ih]

/-- Rissanen's universal-prior iterated base-$2$ logarithm
$\log^*(x) = \log_2 x + \log_2\log_2 x + \cdots$, summing over all positive iterates
(equivalently, all iterates strictly greater than $1$). -/
noncomputable def logStar (x : ℝ) : ℝ := logStarAux ⌊x⌋₊ x

private lemma logStar_eq_logStarAux {n : ℕ} {x : ℝ} (hx : x ≤ (n : ℝ) + 1) :
    logStar x = logStarAux n x := by
  dsimp [logStar]
  have hfl : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  rw [← logStarAux_eq_of_le (le_max_left n ⌊x⌋₊) hx,
    ← logStarAux_eq_of_le (le_max_right n ⌊x⌋₊) hfl]

/-- Fixed-point unfolding equation for Rissanen's iterated logarithm $\log^*$:
$\log^*(x) = \log_2 x + \log^*(\log_2 x)$ for $x > 1$, and $0$ for $x \le 1$. -/
theorem logStar_eq (x : ℝ) :
    logStar x = if 1 < x then log2 x + logStar (log2 x) else 0 := by
  let n := ⌊x⌋₊
  have hx1 : x ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hx2 : x ≤ ((n + 1 : ℕ) : ℝ) + 1 := hx1.trans (by push_cast; linarith)
  rw [logStar_eq_logStarAux hx2, logStarAux_succ]
  split_ifs with h1
  · congr 1
    symm
    apply logStar_eq_logStarAux
    have hx' : x ≤ (n : ℝ) + 2 := by linarith
    exact log2_le_of_le_two_pow h1 n hx'
  · rfl

/-- For $x \le 1$, $\log^*(x) = 0$. -/
theorem logStar_of_le_one {x : ℝ} (hx : x ≤ 1) : logStar x = 0 := by
  rw [logStar_eq]
  split_ifs with h1
  · exfalso; linarith
  · rfl

/-- For $x > 1$, $\log^*(x) = \log_2 x + \log^*(\log_2 x)$. -/
theorem logStar_of_one_lt {x : ℝ} (hx : 1 < x) :
    logStar x = log2 x + logStar (log2 x) := by
  rw [logStar_eq]
  split_ifs
  rfl

@[simp]
theorem logStar_zero : logStar 0 = 0 := logStar_of_le_one zero_le_one

@[simp]
theorem logStar_one : logStar 1 = 0 := logStar_of_le_one le_rfl

/-- Concrete evaluation: $\log^*(2) = \log_2 2 = 1$. -/
theorem logStar_two : logStar 2 = 1 := by
  rw [logStar_of_one_lt one_lt_two, log2_two, logStar_one, add_zero]

/-- Concrete evaluation: $\log^*(4) = \log_2 4 + \log_2 2 = 2 + 1 = 3$. -/
theorem logStar_four : logStar 4 = 3 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [logStar_of_one_lt (by norm_num), h4, log2_pow_two, Nat.cast_two, logStar_two]
  norm_num

/-- Concrete evaluation: $\log^*(16) = \log_2 16 + \log_2 4 + \log_2 2 = 4 + 2 + 1 = 7$. -/
theorem logStar_sixteen : logStar 16 = 7 := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [logStar_of_one_lt (by norm_num), h16, log2_pow_two, show ((4 : ℕ) : ℝ) = 4 by norm_num,
    logStar_four]
  norm_num

/-- Rissanen's iterated logarithm $\log^*(x)$ is nonnegative for all $x \in \mathbb{R}$. -/
theorem logStar_nonneg (x : ℝ) : 0 ≤ logStar x :=
  logStarAux_nonneg ⌊x⌋₊ x

/-- For $x > 1$, $\log^*(x) > 0$. -/
theorem logStar_pos {x : ℝ} (hx : 1 < x) : 0 < logStar x := by
  rw [logStar_of_one_lt hx]
  exact add_pos_of_pos_of_nonneg (log2_pos hx) (logStar_nonneg (log2 x))

/-- Rissanen's iterated logarithm $\log^*$ is monotone on $\mathbb{R}$. -/
theorem logStar_mono : Monotone logStar := by
  intro x y hxy
  have hy : y ≤ (⌊y⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one y).le
  rw [logStar_eq_logStarAux (hxy.trans hy), logStar_eq_logStarAux hy]
  exact logStarAux_mono ⌊y⌋₊ hxy

/-- General three-part MDL total codelength decomposition
$L(\mathbf{x}, \boldsymbol{\theta}_m, m) = L(m) + L(\boldsymbol{\theta}_m \mid m) +
L(\mathbf{x} \mid \boldsymbol{\theta}_m, m)$. -/
def generalMDLCodelength (modelLen paramLen dataLen : ℝ) : ℝ :=
  modelLen + paramLen + dataLen

/-- MDL model-index codelength $L(m)$: $\log_2 M$ when $|\mathcal{M}| \le M$, and $\log^* m$
otherwise. -/
noncomputable def modelIndexCodelength (cardM M m : ℕ) : ℝ :=
  if cardM ≤ M then log2 M else logStar m

/-- Parameter-value-independent MDL parameter codelength
$L(\hat{\boldsymbol{\theta}}_m \mid m) = \frac{5}{2}k_m + \frac{k_m}{2}\log_2 l$. -/
noncomputable def paramCodelengthIndep (k_m l : ℕ) : ℝ :=
  (5 / 2 : ℝ) * k_m + ((k_m : ℝ) / 2) * log2 l

/-- Parameter-value-dependent MDL parameter codelength
$L(\hat{\boldsymbol{\theta}}_m \mid m) =
\sum_{j=1}^{k_m} \log^*(\lfloor \hat{\theta}_{m,j} \rfloor) + \frac{k_m}{2}\log_2 l$. -/
noncomputable def paramCodelengthDep {k_m : ℕ} (l : ℕ) (θ : Fin k_m → ℝ) : ℝ :=
  (∑ j : Fin k_m, logStar (⌊θ j⌋ : ℝ)) + ((k_m : ℝ) / 2) * log2 l

/-- Combined two-branch MDL parameter codelength $L(\hat{\boldsymbol{\theta}}_m \mid m)$,
selecting either the parameter-independent or parameter-dependent encoding formula. -/
noncomputable def paramCodelength {k_m : ℕ} (indep : Bool) (l : ℕ) (θ : Fin k_m → ℝ) : ℝ :=
  if indep then paramCodelengthIndep k_m l else paramCodelengthDep l θ

/-- MDL data codelength $L(\mathbf{x} \mid \hat{\boldsymbol{\theta}}_m, m) =
-\log_2 f(\mathbf{x} \mid \hat{\boldsymbol{\theta}}_m, m)$. -/
noncomputable def dataCodelength (likelihood : ℝ) : ℝ := -log2 likelihood

theorem generalMDLCodelength_def (modelLen paramLen dataLen : ℝ) :
    generalMDLCodelength modelLen paramLen dataLen = modelLen + paramLen + dataLen := by rfl

theorem modelIndexCodelength_def (cardM M m : ℕ) :
    modelIndexCodelength cardM M m = if cardM ≤ M then log2 M else logStar m := by rfl

theorem modelIndexCodelength_of_le {cardM M m : ℕ} (h : cardM ≤ M) :
    modelIndexCodelength cardM M m = log2 M := by
  rw [modelIndexCodelength_def]
  split_ifs
  rfl

theorem modelIndexCodelength_of_gt {cardM M m : ℕ} (h : M < cardM) :
    modelIndexCodelength cardM M m = logStar m := by
  rw [modelIndexCodelength_def]
  split_ifs with hle
  · exfalso; omega
  · rfl

theorem paramCodelengthIndep_def (k_m l : ℕ) :
    paramCodelengthIndep k_m l = (5 / 2 : ℝ) * k_m + ((k_m : ℝ) / 2) * log2 l := by rfl

theorem paramCodelengthDep_def {k_m : ℕ} (l : ℕ) (θ : Fin k_m → ℝ) :
    paramCodelengthDep l θ =
      (∑ j : Fin k_m, logStar (⌊θ j⌋ : ℝ)) + ((k_m : ℝ) / 2) * log2 l := by rfl

theorem paramCodelength_def {k_m : ℕ} (indep : Bool) (l : ℕ) (θ : Fin k_m → ℝ) :
    paramCodelength indep l θ =
      if indep then paramCodelengthIndep k_m l else paramCodelengthDep l θ := by rfl

@[simp]
theorem paramCodelength_true {k_m : ℕ} (l : ℕ) (θ : Fin k_m → ℝ) :
    paramCodelength true l θ = paramCodelengthIndep k_m l := by rfl

@[simp]
theorem paramCodelength_false {k_m : ℕ} (l : ℕ) (θ : Fin k_m → ℝ) :
    paramCodelength false l θ = paramCodelengthDep l θ := by rfl

theorem dataCodelength_def (likelihood : ℝ) :
    dataCodelength likelihood = -log2 likelihood := by rfl

/-- The MDL data codelength for the Gaussian sparse likelihood coincides with
`gaussianNegLogLikelihood`. -/
theorem dataCodelength_gaussianSparseLikelihood {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x α : EuclideanSpace ℝ (Fin l)) (σSq : ℝ) :
    dataCodelength (gaussianSparseLikelihood W x α σSq) =
      gaussianNegLogLikelihood W x α σSq := by rfl

/-! ### 5. Magnitude-Ranking, Thresholding Operators $\triangle^{(k)}, \nabla^{(k)}$, and
MDL Objective -/

/-- Strict magnitude-ordering relation on coordinates of $\mathbf{y} \in \mathbb{R}^l$ with
lexicographic index tie-breaking: $|y_j| < |y_i|$, or $|y_j| = |y_i|$ and $j < i$. -/
def magStrictLt {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (j i : Fin l) : Prop :=
  |y j| < |y i| ∨ (|y j| = |y i| ∧ j < i)

/-- Magnitude rank of coordinate $i \in \{0, \ldots, l - 1\}$ in $\mathbf{y} \in \mathbb{R}^l$,
counting the number of indices $j$ that strictly precede $i$ under `magStrictLt`. -/
noncomputable def magRank {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (i : Fin l) : ℕ := by
  classical exact (Finset.univ.filter (fun j : Fin l ↦ magStrictLt y j i)).card

/-- Finset of the $k$ coordinate indices of $\mathbf{y} \in \mathbb{R}^l$ with smallest
magnitude (ties broken by coordinate index). -/
noncomputable def smallestMagIndices {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    Finset (Fin l) := by
  classical exact Finset.univ.filter (fun i : Fin l ↦ magRank y i < k)

/-- Finset of the $k$ coordinate indices of $\mathbf{y} \in \mathbb{R}^l$ with largest
magnitude (ties broken by coordinate index). -/
noncomputable def largestMagIndices {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    Finset (Fin l) := by
  classical exact Finset.univ.filter (fun i : Fin l ↦ l - k ≤ magRank y i)

/-- Operator $\nabla^{(k)}\mathbf{y}$ keeping the $k$ components of $\mathbf{y} \in \mathbb{R}^l$
with smallest absolute value and setting the remaining components to zero. -/
noncomputable def keepSmallest {l : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin l)) :
    EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 (fun i : Fin l ↦ if magRank y i < k then y i else 0)

/-- Operator $\triangle^{(k)}\mathbf{y}$ keeping the $k$ components of $\mathbf{y} \in \mathbb{R}^l$
with largest absolute value and setting the remaining components to zero. -/
noncomputable def keepLargest {l : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin l)) :
    EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 (fun i : Fin l ↦ if l - k ≤ magRank y i then y i else 0)

/-- Admissible sparsity-level search set $\{k \in \mathbb{N} : 1 \le k < l / 2\}$. -/
noncomputable def admissibleSparsitySet (l : ℕ) : Finset ℕ :=
  (Finset.range l).filter (fun k : ℕ ↦ 1 ≤ k ∧ (k : ℝ) < (l : ℝ) / 2)

/-- MDL sparsity-selection objective function
$J(k) = \frac{5}{2}k + \frac{k}{2}\log_2 l + l H(k/l) +
\frac{l}{2}\log_2\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2$. -/
noncomputable def sparseMDLObjective {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) : ℝ :=
  (5 / 2 : ℝ) * k + ((k : ℝ) / 2) * log2 l +
    (l : ℝ) * binaryEntropyBits ((k : ℝ) / l) +
    ((l : ℝ) / 2) * log2 (‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2)

/-- $k$-independent additive constant in the optimal sparse MDL codelength:
$\frac{5}{2} + 2\log_2 l + \frac{l}{2}\log_2\frac{2\pi}{l} + \frac{l}{2\ln 2} +
\log_2\frac{\pi}{8}$. -/
noncomputable def sparseMDLConstant (l : ℕ) : ℝ :=
  5 / 2 + 2 * log2 l + ((l : ℝ) / 2) * log2 (2 * Real.pi / l) +
    (l : ℝ) / (2 * Real.log 2) + log2 (Real.pi / 8)

/-- Minimum value $\min_{1 \le k < l/2} J(k)$ of the sparse MDL objective over the admissible
sparsity range. -/
noncomputable def minSparseMDLObjective {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) : ℝ :=
  (admissibleSparsitySet l).inf' h (sparseMDLObjective W x)

/-- Total optimal sparse MDL codelength
$L = \min_{1 \le k < l/2} J(k) + \frac{5}{2} + 2\log_2 l + \frac{l}{2}\log_2\frac{2\pi}{l} +
\frac{l}{2\ln 2} + \log_2\frac{\pi}{8}$. -/
noncomputable def optimalSparseCodelength {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) : ℝ :=
  minSparseMDLObjective W x h + sparseMDLConstant l

theorem magStrictLt_def {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (j i : Fin l) :
    magStrictLt y j i = (|y j| < |y i| ∨ (|y j| = |y i| ∧ j < i)) := by rfl

theorem magRank_def {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    magRank y i =
      by classical exact (Finset.univ.filter (fun j : Fin l ↦ magStrictLt y j i)).card := by rfl

theorem smallestMagIndices_def {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    smallestMagIndices y k =
      by classical exact Finset.univ.filter (fun i : Fin l ↦ magRank y i < k) := by rfl

@[simp, grind =]
theorem mem_smallestMagIndices_iff {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) (i : Fin l) :
    i ∈ smallestMagIndices y k ↔ magRank y i < k := by
  classical simp [smallestMagIndices_def]

theorem largestMagIndices_def {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    largestMagIndices y k =
      by classical exact Finset.univ.filter (fun i : Fin l ↦ l - k ≤ magRank y i) := by rfl

@[simp, grind =]
theorem mem_largestMagIndices_iff {l : ℕ} (y : EuclideanSpace ℝ (Fin l)) (k : ℕ) (i : Fin l) :
    i ∈ largestMagIndices y k ↔ l - k ≤ magRank y i := by
  classical simp [largestMagIndices_def]

theorem keepSmallest_def {l : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin l)) :
    keepSmallest k y =
      WithLp.toLp 2 (fun i : Fin l ↦ if magRank y i < k then y i else 0) := by rfl

@[simp, grind =]
theorem keepSmallest_apply {l : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    keepSmallest k y i = if magRank y i < k then y i else 0 := by rfl

theorem keepLargest_def {l : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin l)) :
    keepLargest k y =
      WithLp.toLp 2 (fun i : Fin l ↦ if l - k ≤ magRank y i then y i else 0) := by rfl

@[simp, grind =]
theorem keepLargest_apply {l : ℕ} (k : ℕ) (y : EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    keepLargest k y i = if l - k ≤ magRank y i then y i else 0 := by rfl

theorem admissibleSparsitySet_def (l : ℕ) :
    admissibleSparsitySet l =
      (Finset.range l).filter (fun k : ℕ ↦ 1 ≤ k ∧ (k : ℝ) < (l : ℝ) / 2) := by rfl

@[simp, grind =]
theorem mem_admissibleSparsitySet_iff {l k : ℕ} :
    k ∈ admissibleSparsitySet l ↔ 1 ≤ k ∧ (k : ℝ) < (l : ℝ) / 2 := by
  simp only [admissibleSparsitySet_def, Finset.mem_filter, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨_, hkl⟩
  have h1 : (k : ℝ) < (l : ℝ) := by linarith
  exact_mod_cast h1

/-- When $l$ is even, the admissible sparsity set $\{k \in \mathbb{N} : 1 \le k < l / 2\}$
equals `Finset.Ico 1 (l / 2)`. -/
theorem admissibleSparsitySet_eq_Ico_of_even {l : ℕ} (hl : Even l) :
    admissibleSparsitySet l = Finset.Ico 1 (l / 2) := by
  rcases hl with ⟨m, rfl⟩
  ext k
  rw [mem_admissibleSparsitySet_iff, Finset.mem_Ico]
  have hm : (m + m) / 2 = m := by omega
  have hmr : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hm, hmr]
  exact and_congr_right fun _ ↦ Nat.cast_lt

/-- For every block length $l \ge 3$, the admissible sparsity set is nonempty (containing
$k = 1$). -/
theorem admissibleSparsitySet_nonempty_of_three_le {l : ℕ} (hl : 3 ≤ l) :
    (admissibleSparsitySet l).Nonempty := by
  refine ⟨1, mem_admissibleSparsitySet_iff.mpr ⟨le_rfl, ?_⟩⟩
  have hlr : (3 : ℝ) ≤ l := by exact_mod_cast hl
  linarith

theorem sparseMDLObjective_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (k : ℕ) :
    sparseMDLObjective W x k =
      (5 / 2 : ℝ) * k + ((k : ℝ) / 2) * log2 l +
        (l : ℝ) * binaryEntropyBits ((k : ℝ) / l) +
        ((l : ℝ) / 2) * log2 (‖keepSmallest (l - k) (waveletCoeffs W x)‖ ^ 2) := by rfl

theorem sparseMDLConstant_def (l : ℕ) :
    sparseMDLConstant l =
      5 / 2 + 2 * log2 l + ((l : ℝ) / 2) * log2 (2 * Real.pi / l) +
        (l : ℝ) / (2 * Real.log 2) + log2 (Real.pi / 8) := by rfl

theorem minSparseMDLObjective_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) :
    minSparseMDLObjective W x h =
      (admissibleSparsitySet l).inf' h (sparseMDLObjective W x) := by rfl

theorem optimalSparseCodelength_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ)
    (x : EuclideanSpace ℝ (Fin l)) (h : (admissibleSparsitySet l).Nonempty) :
    optimalSparseCodelength W x h =
      minSparseMDLObjective W x h + sparseMDLConstant l := by rfl

end Papers.arxiv_2103_08765
