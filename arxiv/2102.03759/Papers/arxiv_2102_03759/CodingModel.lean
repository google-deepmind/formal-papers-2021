module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Royee Yosibash and Ram Zamir,
"Frame Codes For Distributed Coded Computation", arXiv:2102.03759 (v2),
https://arxiv.org/abs/2102.03759. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Defs
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Distributed Coded Computation, Straggler Erasures, and Noisy Least-Squares Decoding

This file formalizes the distributed linear matrix-vector multiplication model, linear frame-code
encoding, straggler erasure / column-retain operators, and the noisy least-squares decoding and
noise-amplification framework from Sections II, III, and IV of Royee Yosibash and Ram Zamir,
*Frame Codes For Distributed Coded Computation* (`arXiv:2102.03759v2`).

## Main declarations

* `Papers.arxiv_2102_03759.workerTask`, `Papers.arxiv_2102_03759.stackedTranspose`,
  `Papers.arxiv_2102_03759.stackedTranspose_mulVec_apply`: uncoded distributed computation model
  and master reconstruction.
* `Papers.arxiv_2102_03759.encodeBlocks`, `Papers.arxiv_2102_03759.encodeOutputs`,
  `Papers.arxiv_2102_03759.encodeScalarOutputs`,
  `Papers.arxiv_2102_03759.encodeBlocks_transpose_mulVec`,
  `Papers.arxiv_2102_03759.encodeBlocks_mulVec`: linear frame-code encoding and commutativity
  with distributed matrix-vector multiplication.
* `Papers.arxiv_2102_03759.columnRetainMatrix`, `Papers.arxiv_2102_03759.retainedSubframe`,
  `Papers.arxiv_2102_03759.mul_columnRetainMatrix`: straggler erasure / column-retain operator.
* `Papers.arxiv_2102_03759.noisyRetainedOutput`, `Papers.arxiv_2102_03759.subframeGramMatrix`,
  `Papers.arxiv_2102_03759.lsDecoderMatrix`, `Papers.arxiv_2102_03759.decoderErrorCovMatrix`,
  `Papers.arxiv_2102_03759.noiseAmplification`: noisy least-squares decoding, error covariance
  $\mathbf{E}_{\mathrm{dec}}\mathbf{E}_{\mathrm{dec}}^\ast$, and per-coordinate noise
  amplification $\frac{1}{m}\mathrm{Re}\,\mathrm{trace}(((\mathbf{F}_{\mathbf{k}}^T)^\ast
  \mathbf{F}_{\mathbf{k}}^T)^{-1})$.
* `Papers.arxiv_2102_03759.re_trace_decoderErrorCovMatrix_eq_sum_norm_sq`,
  `Papers.arxiv_2102_03759.noiseAmplification_eq_avg_frobenius_sq`,
  `Papers.arxiv_2102_03759.noiseAmplification_nonneg`: MSE / Frobenius-norm derivation.
* `Papers.arxiv_2102_03759.eigenvalues_subframeGramMatrix_ne_zero`,
  `Papers.arxiv_2102_03759.noiseAmplification_eq_avg_inv_eigenvalues`: spectral eigenvalue
  characterization $\frac{1}{m}\sum_{i=1}^m \lambda_i^{-1}$ of noise amplification in terms of
  the eigenvalues of the sub-frame Gram matrix.
* `Papers.arxiv_2102_03759.noiseAmplification_of_mul_conjTranspose_eq_smul_one`: closed-form
  noise amplification $c^{-1}$ for isotropic / tight sub-frames
  $\mathbf{F}_{\mathbf{k}}\mathbf{F}_{\mathbf{k}}^\ast = c I_m$.
* `Papers.arxiv_2102_03759.subframeGramMatrix_mul_diagonal_unitary`,
  `Papers.arxiv_2102_03759.noiseAmplification_mul_diagonal_unitary`: invariance under right
  multiplication by a unitary diagonal phase matrix.
* `Papers.arxiv_2102_03759.literalEq50NoiseAmp`,
  `Papers.arxiv_2102_03759.det_conjTranspose_mul_lsDecoderMatrix_eq_zero_of_lt`,
  `Papers.arxiv_2102_03759.exists_unitNorm_overdetermined_singular_literalEq50`,
  `Papers.arxiv_2102_03759.exists_unitNorm_square_literalEq50_ne_noiseAmplification`:
  analysis and concrete counterexamples for the literal formula in eq. (3) (``).

## Source correspondence

* Section II (``, lines 138–153): `workerTask`, `stackedTranspose`,
  `stackedTranspose_mulVec_apply`.
* Section III (``, eq. (1) ``,
  lines 157–204): `encodeBlocks`, `encodeOutputs`, `encodeScalarOutputs`,
  `encodeBlocks_transpose_mulVec`, `encodeBlocks_mulVec`, `columnRetainMatrix`,
  `retainedSubframe`, `mul_columnRetainMatrix`, `columnRetainMatrix_transpose_mul_transpose`,
  `columnRetainMatrix_transpose_mulVec_encodeScalarOutputs`,
  `columnRetainMatrix_transpose_mul_self`.
* Section IV (``, eqs. (2)–(3) ``, ``,
  lines 213–234): `noisyRetainedOutput`, `subframeGramMatrix`, `lsDecoderMatrix`,
  `decoderErrorCovMatrix`, `noiseAmplification`, `lsDecoderMatrix_mul_transpose`,
  `lsDecoderMatrix_mulVec_transpose_mulVec`, `lsDecoderMatrix_mulVec_noisyRetainedOutput`,
  `decoderErrorCovMatrix_eq_inv_subframeGramMatrix`,
  `inv_decoderErrorCovMatrix_eq_subframeGramMatrix`,
  `noiseAmplification_eq_re_trace_decoderErrorCovMatrix`,
  `re_trace_decoderErrorCovMatrix_eq_sum_norm_sq`, `noiseAmplification_eq_avg_frobenius_sq`,
  `noiseAmplification_nonneg`, `eigenvalues_subframeGramMatrix_ne_zero`,
  `noiseAmplification_eq_avg_inv_eigenvalues` (`main.tex:233`),
  `noiseAmplification_of_mul_conjTranspose_eq_smul_one`,
  `subframeGramMatrix_mul_diagonal_unitary`, `noiseAmplification_mul_diagonal_unitary`.

## Formalization notes

* Equation (3) (``, `main.tex:229`, `arXiv:2102.03759v2`) writes the noise
  amplification as $\frac{1}{k}\mathrm{trace}((\mathbf{E}_{\mathrm{dec}}^\ast
  \mathbf{E}_{\mathrm{dec}})^{-1})$. For an $m \times k$ sub-frame $\mathbf{F}_{\mathbf{k}}$
  with least-squares decoder $\mathbf{E}_{\mathrm{dec}} \in \mathbb{C}^{m \times k}$, the
  per-coordinate normalized MSE under i.i.d. noise of variance $\sigma_z^2$ is instead
  $\frac{1}{m}\mathrm{trace}(\mathbf{E}_{\mathrm{dec}}\mathbf{E}_{\mathrm{dec}}^\ast)
  = \frac{1}{m}\mathrm{trace}(((\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T)^{-1})$
  (proved in `noiseAmplification_eq_avg_frobenius_sq`). The literal matrix
  $\mathbf{E}_{\mathrm{dec}}^\ast \mathbf{E}_{\mathrm{dec}} \in \mathbb{C}^{k \times k}$ is
  always singular in the overdetermined regime $m < k$
  (`det_conjTranspose_mul_lsDecoderMatrix_eq_zero_of_lt`, witnessed by a $2 \times 3$ unit-norm
  tight frame in `exists_unitNorm_overdetermined_singular_literalEq50`), and even when $m = k$ and
  $\mathbf{E}_{\mathrm{dec}}^\ast \mathbf{E}_{\mathrm{dec}}$ is invertible, the literal expression
  disagrees with the true noise amplification
  (`exists_unitNorm_square_literalEq50_ne_noiseAmplification`).
-/

public section

namespace Papers.arxiv_2102_03759

open Matrix PaperLib

/-! ### Distributed Linear Matrix-Vector Multiplication -/

section DistributedComputation

variable {m : ℕ} {Row Col F : Type*}

/-- The local matrix-vector computation $\mathbf{r}_i = \mathbf{A}_i^T \mathbf{x}$ assigned to
worker node $i \in \{0, \dots, m-1\}$. -/
def workerTask [Fintype Row] [Semiring F] (A : Fin m → Matrix Row Col F) (x : Row → F)
    (i : Fin m) : Col → F :=
  (A i).transpose.mulVec x

theorem workerTask_def [Fintype Row] [Semiring F] (A : Fin m → Matrix Row Col F) (x : Row → F)
    (i : Fin m) : workerTask A x i = (A i).transpose.mulVec x := by rfl

@[simp]
theorem workerTask_apply [Fintype Row] [Semiring F] (A : Fin m → Matrix Row Col F) (x : Row → F)
    (i : Fin m) (c : Col) : workerTask A x i c = ∑ r : Row, A i r c * x r := by
  simp [workerTask, mulVec, dotProduct]

/-- The stacked transposed data matrix $\mathbf{A}^T = [\mathbf{A}_1^T, \dots, \mathbf{A}_m^T]^T$
indexed by block-column pairs `(i, c) : Fin m × Col` and row index `r : Row`. -/
def stackedTranspose (A : Fin m → Matrix Row Col F) : Matrix (Fin m × Col) Row F :=
  Matrix.of fun p r ↦ A p.1 r p.2

theorem stackedTranspose_def (A : Fin m → Matrix Row Col F) :
    stackedTranspose A = Matrix.of fun p r ↦ A p.1 r p.2 := by rfl

@[simp]
theorem stackedTranspose_apply (A : Fin m → Matrix Row Col F) (p : Fin m × Col) (r : Row) :
    stackedTranspose A p r = A p.1 r p.2 := by rfl

/-- Uncoded master reconstruction: evaluating the full stacked matrix-vector product
$\mathbf{A}^T \mathbf{x}$ at block $i$ and column $c$ recovers the $i$-th worker's local task
output $\mathbf{r}_i = \mathbf{A}_i^T \mathbf{x}$ at coordinate $c$. -/
@[simp]
theorem stackedTranspose_mulVec_apply [Fintype Row] [Semiring F] (A : Fin m → Matrix Row Col F)
    (x : Row → F) (i : Fin m) (c : Col) :
    (stackedTranspose A).mulVec x (i, c) = workerTask A x i c := by
  simp [stackedTranspose, workerTask, mulVec, dotProduct]

end DistributedComputation

/-! ### Linear Coded Computation and Straggler Erasure Operator -/

section CodedComputation

variable {m n k : ℕ} {Row Col F_ty : Type*}

/-- Linear block encoding $\mathbf{A}'_i = \sum_{j=1}^m (\mathbf{F}^T)_{i,j} \mathbf{A}_j$ of $m$
source matrix blocks into $n$ coded worker matrix blocks using an $m \times n$ code frame matrix
$\mathbf{F}$. -/
def encodeBlocks [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (A : Fin m → Matrix Row Col F_ty) (i : Fin n) : Matrix Row Col F_ty :=
  ∑ j : Fin m, F.transpose i j • A j

theorem encodeBlocks_def [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (A : Fin m → Matrix Row Col F_ty) (i : Fin n) :
    encodeBlocks F A i = ∑ j : Fin m, F.transpose i j • A j := by rfl

@[simp]
theorem encodeBlocks_apply [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (A : Fin m → Matrix Row Col F_ty) (i : Fin n) (r : Row) (c : Col) :
    encodeBlocks F A i r c = ∑ j : Fin m, F j i * A j r c := by
  simp [encodeBlocks, Matrix.sum_apply]

/-- Linear encoding $\mathbf{u}'_i = \sum_{j=1}^m (\mathbf{F}^T)_{i,j} \mathbf{u}_j$ of $m$
vector-valued worker outputs into $n$ coded worker outputs using an $m \times n$ code frame
matrix $\mathbf{F}$. -/
def encodeOutputs [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (u : Fin m → Col → F_ty) (i : Fin n) : Col → F_ty :=
  ∑ j : Fin m, F.transpose i j • u j

theorem encodeOutputs_def [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (u : Fin m → Col → F_ty) (i : Fin n) :
    encodeOutputs F u i = ∑ j : Fin m, F.transpose i j • u j := by rfl

@[simp]
theorem encodeOutputs_apply [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (u : Fin m → Col → F_ty) (i : Fin n) (c : Col) :
    encodeOutputs F u i c = ∑ j : Fin m, F j i * u j c := by
  simp [encodeOutputs, Finset.sum_apply]

/-- Linear encoding $\mathbf{F}^T \mathbf{u}$ of $m$ scalar worker outputs into $n$ coded scalar
outputs using an $m \times n$ code frame matrix $\mathbf{F}$. -/
def encodeScalarOutputs [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (u : Fin m → F_ty) : Fin n → F_ty :=
  F.transpose.mulVec u

theorem encodeScalarOutputs_def [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (u : Fin m → F_ty) : encodeScalarOutputs F u = F.transpose.mulVec u := by rfl

@[simp]
theorem encodeScalarOutputs_apply [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (u : Fin m → F_ty) (i : Fin n) :
    encodeScalarOutputs F u i = ∑ j : Fin m, F j i * u j := by
  simp [encodeScalarOutputs, mulVec, dotProduct]

/-- Commutativity of linear block coding with transposed matrix-vector multiplication: executing the
local task $(\mathbf{A}'_i)^T \mathbf{x}$ on the $i$-th coded block equals encoding the uncoded
worker task outputs $\{\mathbf{A}_j^T \mathbf{x}\}_{j=1}^m$. -/
theorem encodeBlocks_transpose_mulVec [Fintype Row] [CommSemiring F_ty]
    (F : Matrix (Fin m) (Fin n) F_ty) (A : Fin m → Matrix Row Col F_ty) (x : Row → F_ty)
    (i : Fin n) :
    (encodeBlocks F A i).transpose.mulVec x = encodeOutputs F (workerTask A x) i := by
  ext c
  simp only [mulVec, dotProduct, transpose_apply, encodeBlocks_apply, encodeOutputs_apply,
    workerTask_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Commutativity of linear block coding with direct matrix-vector multiplication
$\mathbf{A}'_i \mathbf{x}$. -/
theorem encodeBlocks_mulVec [Fintype Col] [CommSemiring F_ty]
    (F : Matrix (Fin m) (Fin n) F_ty) (A : Fin m → Matrix Row Col F_ty) (x : Col → F_ty)
    (i : Fin n) :
    (encodeBlocks F A i).mulVec x = encodeOutputs F (fun j ↦ (A j).mulVec x) i := by
  ext r
  simp only [mulVec, dotProduct, encodeBlocks_apply, encodeOutputs_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- The $n \times k$ straggler erasure / column-retain matrix $\mathbf{P}$ associated with a map
$\kappa : \mathrm{Fin}\,k \to \mathrm{Fin}\,n$ indexing the $k$ surviving worker nodes. -/
def columnRetainMatrix (F_ty : Type*) [Zero F_ty] [One F_ty] (κ : Fin k → Fin n) :
    Matrix (Fin n) (Fin k) F_ty :=
  Matrix.of fun i r ↦ if i = κ r then 1 else 0

theorem columnRetainMatrix_def (F_ty : Type*) [Zero F_ty] [One F_ty] (κ : Fin k → Fin n) :
    columnRetainMatrix F_ty κ = Matrix.of fun i r ↦ if i = κ r then 1 else 0 := by rfl

@[simp]
theorem columnRetainMatrix_apply [Zero F_ty] [One F_ty] (κ : Fin k → Fin n)
    (i : Fin n) (r : Fin k) :
    columnRetainMatrix F_ty κ i r = if i = κ r then 1 else 0 := by rfl

/-- The $m \times k$ retained sub-frame $\mathbf{F}_{\mathbf{k}}$ formed by the columns of
$\mathbf{F}$ indexed by the surviving worker selection
$\kappa : \mathrm{Fin}\,k \to \mathrm{Fin}\,n$. -/
def retainedSubframe (F : Matrix (Fin m) (Fin n) F_ty) (κ : Fin k → Fin n) :
    Matrix (Fin m) (Fin k) F_ty :=
  Matrix.of fun j r ↦ F j (κ r)

theorem retainedSubframe_def (F : Matrix (Fin m) (Fin n) F_ty) (κ : Fin k → Fin n) :
    retainedSubframe F κ = Matrix.of fun j r ↦ F j (κ r) := by rfl

@[simp]
theorem retainedSubframe_apply (F : Matrix (Fin m) (Fin n) F_ty) (κ : Fin k → Fin n)
    (j : Fin m) (r : Fin k) :
    retainedSubframe F κ j r = F j (κ r) := by rfl

/-- Right-multiplying the code frame $\mathbf{F}$ by the column-retain matrix $\mathbf{P}$ yields
the retained sub-frame $\mathbf{F}_{\mathbf{k}} = \mathbf{F} \cdot \mathbf{P}$. -/
@[simp]
theorem mul_columnRetainMatrix [Semiring F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (κ : Fin k → Fin n) :
    F * columnRetainMatrix F_ty κ = retainedSubframe F κ := by
  ext j r; simp [Matrix.mul_apply]

/-- Left-multiplying the generator matrix $\mathbf{F}^T$ by $\mathbf{P}^T$ extracts the rows
corresponding to the surviving nodes, yielding $\mathbf{F}_{\mathbf{k}}^T$. -/
@[simp]
theorem columnRetainMatrix_transpose_mul_transpose [Semiring F_ty]
    (F : Matrix (Fin m) (Fin n) F_ty) (κ : Fin k → Fin n) :
    (columnRetainMatrix F_ty κ).transpose * F.transpose = (retainedSubframe F κ).transpose := by
  ext r j; simp [Matrix.mul_apply]

/-- Left-multiplying the coded scalar output vector $\mathbf{F}^T \mathbf{u}$ by $\mathbf{P}^T$
extracts the surviving worker outputs $\mathbf{F}_{\mathbf{k}}^T \mathbf{u}$. -/
@[simp]
theorem columnRetainMatrix_transpose_mulVec_encodeScalarOutputs [Semiring F_ty]
    (F : Matrix (Fin m) (Fin n) F_ty) (κ : Fin k → Fin n) (u : Fin m → F_ty) :
    (columnRetainMatrix F_ty κ).transpose.mulVec (encodeScalarOutputs F u) =
      (retainedSubframe F κ).transpose.mulVec u := by
  rw [encodeScalarOutputs_def, Matrix.mulVec_mulVec, columnRetainMatrix_transpose_mul_transpose]

/-- When the surviving node indices $\kappa$ are distinct, the columns of the column-retain matrix
$\mathbf{P}$ are orthonormal: $\mathbf{P}^T \mathbf{P} = I_k$. -/
theorem columnRetainMatrix_transpose_mul_self (F_ty : Type*) [Semiring F_ty]
    {κ : Fin k → Fin n} (hκ : Function.Injective κ) :
    (columnRetainMatrix F_ty κ).transpose * columnRetainMatrix F_ty κ = 1 := by
  ext r s
  by_cases hrs : r = s <;> simp [Matrix.mul_apply, Matrix.one_apply, hκ.eq_iff, hrs, eq_comm]

end CodedComputation

/-! ### The Noisy Setup, Least-Squares Decoder, and Noise Amplification -/

section NoisySetup

variable {m n k : ℕ}

/-- The noisy received vector $\mathbf{r} = \mathbf{F}_{\mathbf{k}}^T \mathbf{u} + \mathbf{z}$ from
the $k$ surviving worker nodes under additive computation noise $\mathbf{z}$. -/
def noisyRetainedOutput {F_ty : Type*} [CommRing F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (κ : Fin k → Fin n) (u : Fin m → F_ty) (z : Fin k → F_ty) : Fin k → F_ty :=
  (retainedSubframe F κ).transpose.mulVec u + z

theorem noisyRetainedOutput_def {F_ty : Type*} [CommRing F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (κ : Fin k → Fin n) (u : Fin m → F_ty) (z : Fin k → F_ty) :
    noisyRetainedOutput F κ u z = (retainedSubframe F κ).transpose.mulVec u + z := by rfl

@[simp]
theorem noisyRetainedOutput_apply {F_ty : Type*} [CommRing F_ty] (F : Matrix (Fin m) (Fin n) F_ty)
    (κ : Fin k → Fin n) (u : Fin m → F_ty) (z : Fin k → F_ty) (r : Fin k) :
    noisyRetainedOutput F κ u z r = (retainedSubframe F κ).transpose.mulVec u r + z r := by rfl

/-- The $m \times m$ decoding Gram matrix
$(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$ of an $m \times k$ complex sub-frame
$\mathbf{F}_{\mathbf{k}}$. -/
def subframeGramMatrix (Fκ : Matrix (Fin m) (Fin k) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Fκ.transpose.conjTranspose * Fκ.transpose

theorem subframeGramMatrix_def (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    subframeGramMatrix Fκ = Fκ.transpose.conjTranspose * Fκ.transpose := by rfl

@[simp]
theorem subframeGramMatrix_apply (Fκ : Matrix (Fin m) (Fin k) ℂ) (i j : Fin m) :
    subframeGramMatrix Fκ i j = ∑ r : Fin k, star (Fκ i r) * Fκ j r := by
  simp [subframeGramMatrix, Matrix.mul_apply]

/-- The least-squares decoder (Moore-Penrose left pseudo-inverse)
$\mathbf{E}_{\mathrm{dec}} = ((\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T)^{-1}
(\mathbf{F}_{\mathbf{k}}^T)^\ast$. -/
noncomputable def lsDecoderMatrix (Fκ : Matrix (Fin m) (Fin k) ℂ) : Matrix (Fin m) (Fin k) ℂ :=
  (subframeGramMatrix Fκ)⁻¹ * Fκ.transpose.conjTranspose

theorem lsDecoderMatrix_def (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    lsDecoderMatrix Fκ = (subframeGramMatrix Fκ)⁻¹ * Fκ.transpose.conjTranspose := by rfl

@[simp]
theorem lsDecoderMatrix_apply (Fκ : Matrix (Fin m) (Fin k) ℂ) (i : Fin m) (r : Fin k) :
    lsDecoderMatrix Fκ i r = ∑ j : Fin m, (subframeGramMatrix Fκ)⁻¹ i j * star (Fκ j r) := by
  simp [lsDecoderMatrix, Matrix.mul_apply]

/-- The normalized decoding error covariance matrix
$\mathbf{E}_{\mathrm{dec}} \mathbf{E}_{\mathrm{dec}}^\ast$ under unit-variance i.i.d. computation
noise. -/
noncomputable def decoderErrorCovMatrix (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  lsDecoderMatrix Fκ * (lsDecoderMatrix Fκ).conjTranspose

theorem decoderErrorCovMatrix_def (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    decoderErrorCovMatrix Fκ = lsDecoderMatrix Fκ * (lsDecoderMatrix Fκ).conjTranspose := by rfl

@[simp]
theorem decoderErrorCovMatrix_apply (Fκ : Matrix (Fin m) (Fin k) ℂ) (i j : Fin m) :
    decoderErrorCovMatrix Fκ i j =
      ∑ r : Fin k, lsDecoderMatrix Fκ i r * star (lsDecoderMatrix Fκ j r) := by
  simp [decoderErrorCovMatrix, Matrix.mul_apply]

/-- The per-coordinate noise amplification factor
$\mathrm{Noise\ Amp} = \frac{1}{m} \mathrm{Re}\,\mathrm{trace}
(((\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T)^{-1})$ for least-squares decoding
of an $m$-dimensional source vector from $k$ noisy surviving worker outputs. -/
noncomputable def noiseAmplification (Fκ : Matrix (Fin m) (Fin k) ℂ) : ℝ :=
  (1 / (m : ℝ)) * Complex.re ((subframeGramMatrix Fκ)⁻¹).trace

theorem noiseAmplification_def (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    noiseAmplification Fκ = (1 / (m : ℝ)) * Complex.re ((subframeGramMatrix Fκ)⁻¹).trace := by
  rfl

/-- The decoding Gram matrix $(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$ is
Hermitian. -/
theorem isHermitian_subframeGramMatrix (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    (subframeGramMatrix Fκ).IsHermitian := by
  ext i j; simp [subframeGramMatrix, Matrix.mul_apply, mul_comm]

/-- The decoding Gram matrix $(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$ equals the
entrywise complex conjugate of the frame operator matrix
$\mathbf{F}_{\mathbf{k}} \mathbf{F}_{\mathbf{k}}^\ast$. -/
theorem subframeGramMatrix_eq_map_star_mul_conjTranspose (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    subframeGramMatrix Fκ = (Fκ * Fκ.conjTranspose).map star := by
  ext i j; simp [subframeGramMatrix, Matrix.mul_apply, mul_comm]

/-- Exact left-inverse property of the least-squares decoder: when the sub-frame Gram matrix is
invertible, $\mathbf{E}_{\mathrm{dec}} \mathbf{F}_{\mathbf{k}}^T = I_m$. -/
theorem lsDecoderMatrix_mul_transpose (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) :
    lsDecoderMatrix Fκ * Fκ.transpose = 1 := by
  rw [lsDecoderMatrix, Matrix.mul_assoc, ← subframeGramMatrix_def, Matrix.nonsing_inv_mul _ hG]

/-- Exact noiseless recovery: when the sub-frame Gram matrix is invertible, applying the
least-squares decoder $\mathbf{E}_{\mathrm{dec}}$ to the noiseless coded vector
$\mathbf{F}_{\mathbf{k}}^T \mathbf{u}$ recovers $\mathbf{u}$ exactly. -/
theorem lsDecoderMatrix_mulVec_transpose_mulVec (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) (u : Fin m → ℂ) :
    (lsDecoderMatrix Fκ).mulVec (Fκ.transpose.mulVec u) = u := by
  rw [Matrix.mulVec_mulVec, lsDecoderMatrix_mul_transpose Fκ hG, Matrix.one_mulVec]

/-- Noisy least-squares decoding decomposition: applying the least-squares decoder
$\mathbf{E}_{\mathrm{dec}}$ to the noisy surviving worker vector
$\mathbf{r} = \mathbf{F}_{\mathbf{k}}^T \mathbf{u} + \mathbf{z}$ yields the true output $\mathbf{u}$
plus the amplified noise term $\mathbf{E}_{\mathrm{dec}} \mathbf{z}$. -/
theorem lsDecoderMatrix_mulVec_noisyRetainedOutput (F : Matrix (Fin m) (Fin n) ℂ)
    (κ : Fin k → Fin n) (hG : IsUnit (subframeGramMatrix (retainedSubframe F κ)).det)
    (u : Fin m → ℂ) (z : Fin k → ℂ) :
    (lsDecoderMatrix (retainedSubframe F κ)).mulVec (noisyRetainedOutput F κ u z) =
      u + (lsDecoderMatrix (retainedSubframe F κ)).mulVec z := by
  rw [noisyRetainedOutput, Matrix.mulVec_add,
    lsDecoderMatrix_mulVec_transpose_mulVec (retainedSubframe F κ) hG u]

/-- When the sub-frame Gram matrix is invertible, the normalized decoder error covariance matrix
$\mathbf{E}_{\mathrm{dec}} \mathbf{E}_{\mathrm{dec}}^\ast$ equals the inverse sub-frame Gram matrix
$((\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T)^{-1}$. -/
theorem decoderErrorCovMatrix_eq_inv_subframeGramMatrix (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) :
    decoderErrorCovMatrix Fκ = (subframeGramMatrix Fκ)⁻¹ := by
  have hInvHerm : ((subframeGramMatrix Fκ)⁻¹).conjTranspose = (subframeGramMatrix Fκ)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, isHermitian_subframeGramMatrix Fκ]
  calc
    decoderErrorCovMatrix Fκ
      = (subframeGramMatrix Fκ)⁻¹ * Fκ.transpose.conjTranspose *
          (Fκ.transpose * ((subframeGramMatrix Fκ)⁻¹).conjTranspose) := by
        simp [decoderErrorCovMatrix, lsDecoderMatrix, Matrix.conjTranspose_mul]
    _ = ((subframeGramMatrix Fκ)⁻¹ * subframeGramMatrix Fκ) * (subframeGramMatrix Fκ)⁻¹ := by
        rw [hInvHerm, subframeGramMatrix_def]
        simp only [Matrix.mul_assoc]
    _ = (subframeGramMatrix Fκ)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hG, Matrix.one_mul]

/-- When the sub-frame Gram matrix is invertible, the inverse of the normalized decoder error
covariance matrix $(\mathbf{E}_{\mathrm{dec}} \mathbf{E}_{\mathrm{dec}}^\ast)^{-1}$ equals the
sub-frame Gram matrix $(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$. -/
theorem inv_decoderErrorCovMatrix_eq_subframeGramMatrix (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) :
    (decoderErrorCovMatrix Fκ)⁻¹ = subframeGramMatrix Fκ := by
  rw [decoderErrorCovMatrix_eq_inv_subframeGramMatrix Fκ hG]
  exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hG)

/-- The noise amplification factor equals $\frac{1}{m}$ times the real part of the trace of the
normalized decoder error covariance matrix
$\mathbf{E}_{\mathrm{dec}} \mathbf{E}_{\mathrm{dec}}^\ast$. -/
theorem noiseAmplification_eq_re_trace_decoderErrorCovMatrix (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) :
    noiseAmplification Fκ = (1 / (m : ℝ)) * Complex.re (decoderErrorCovMatrix Fκ).trace := by
  rw [noiseAmplification, decoderErrorCovMatrix_eq_inv_subframeGramMatrix Fκ hG]

/-- The real part of the trace of the normalized decoder error covariance matrix equals the squared
Frobenius norm $\sum_{i,r} |(\mathbf{E}_{\mathrm{dec}})_{i,r}|^2$ of the least-squares decoder. -/
theorem re_trace_decoderErrorCovMatrix_eq_sum_norm_sq (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    Complex.re (decoderErrorCovMatrix Fκ).trace =
      ∑ i : Fin m, ∑ r : Fin k, ‖lsDecoderMatrix Fκ i r‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, decoderErrorCovMatrix_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hmul : lsDecoderMatrix Fκ i r * star (lsDecoderMatrix Fκ i r) =
      (Complex.normSq (lsDecoderMatrix Fκ i r) : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj (lsDecoderMatrix Fκ i r)
  rw [hmul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- MSE / Frobenius-norm derivation: when the sub-frame Gram matrix is invertible, the noise
amplification equals the per-coordinate average squared Frobenius norm of the least-squares
decoder $\mathbf{E}_{\mathrm{dec}}$. -/
theorem noiseAmplification_eq_avg_frobenius_sq (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) :
    noiseAmplification Fκ =
      (1 / (m : ℝ)) * ∑ i : Fin m, ∑ r : Fin k, ‖lsDecoderMatrix Fκ i r‖ ^ 2 := by
  rw [noiseAmplification_eq_re_trace_decoderErrorCovMatrix Fκ hG,
    re_trace_decoderErrorCovMatrix_eq_sum_norm_sq]

/-- When the sub-frame Gram matrix is invertible, the noise amplification is nonnegative. -/
theorem noiseAmplification_nonneg (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) :
    0 ≤ noiseAmplification Fκ := by
  rw [noiseAmplification_eq_avg_frobenius_sq Fκ hG]
  positivity

/-- When the sub-frame Gram matrix $(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$ is
invertible, every eigenvalue in its Hermitian spectrum is nonzero. -/
theorem eigenvalues_subframeGramMatrix_ne_zero (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) (i : Fin m) :
    (isHermitian_subframeGramMatrix Fκ).eigenvalues i ≠ 0 := by
  intro h0
  have hdet : (subframeGramMatrix Fκ).det = 0 := by
    rw [(isHermitian_subframeGramMatrix Fκ).det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
  exact hG.ne_zero hdet

/-- Spectral eigenvalue characterization of noise amplification: when the sub-frame Gram matrix
$(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$ is invertible with real eigenvalues
$\lambda_1, \dots, \lambda_m$, the per-coordinate noise amplification equals
$\frac{1}{m}\sum_{i=1}^m \lambda_i^{-1}$. -/
theorem noiseAmplification_eq_avg_inv_eigenvalues (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (hG : IsUnit (subframeGramMatrix Fκ).det) :
    noiseAmplification Fκ =
      (1 / (m : ℝ)) * ∑ i : Fin m, ((isHermitian_subframeGramMatrix Fκ).eigenvalues i)⁻¹ := by
  set hH := isHermitian_subframeGramMatrix Fκ
  set U : Matrix (Fin m) (Fin m) ℂ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  set D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  set Dinv : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ))⁻¹)
  have hspec : subframeGramMatrix Fκ = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hD_mul : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin m ↦ (RCLike.ofReal ∘ hH.eigenvalues) i *
        ((hH.eigenvalues i : ℂ))⁻¹) = fun _ ↦ (1 : ℂ) := by
      funext i
      have hne : (hH.eigenvalues i : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (eigenvalues_subframeGramMatrix_ne_zero Fκ hG i)
      simpa [Function.comp] using mul_inv_cancel₀ hne
    rw [hdiag, Matrix.diagonal_one]
  have hright : subframeGramMatrix Fκ * (U * Dinv * star U) = 1 := by
    calc
      subframeGramMatrix Fκ * (U * Dinv * star U)
        = U * D * (star U * U) * Dinv * star U := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * star U := by
          rw [hU_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * star U := by rw [hD_mul, Matrix.mul_one]
      _ = 1 := hU_mul_star
  have hinv : (subframeGramMatrix Fκ)⁻¹ = U * Dinv * star U :=
    Matrix.inv_eq_right_inv hright
  have htrace : ((subframeGramMatrix Fκ)⁻¹).trace = ∑ i : Fin m, ((hH.eigenvalues i : ℂ))⁻¹ := by
    rw [hinv, Matrix.trace_mul_cycle, hU_star_mul, Matrix.one_mul, Matrix.trace_diagonal]
  rw [noiseAmplification_def, htrace, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

/-- For an isotropic (tight) sub-frame satisfying
$\mathbf{F}_{\mathbf{k}} \mathbf{F}_{\mathbf{k}}^\ast = c I_m$ with $c \in \mathbb{R}$, the
decoding Gram matrix is $c I_m$. -/
theorem subframeGramMatrix_of_mul_conjTranspose_eq_smul_one (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (c : ℝ) (hF : Fκ * Fκ.conjTranspose = (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    subframeGramMatrix Fκ = (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rw [subframeGramMatrix_eq_map_star_mul_conjTranspose, hF]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- For an isotropic (tight) sub-frame satisfying
$\mathbf{F}_{\mathbf{k}} \mathbf{F}_{\mathbf{k}}^\ast = c I_m$ with $c \neq 0$, the decoding Gram
matrix is invertible. -/
theorem isUnit_det_subframeGramMatrix_of_mul_conjTranspose_eq_smul_one
    (Fκ : Matrix (Fin m) (Fin k) ℂ) {c : ℝ} (hc : c ≠ 0)
    (hF : Fκ * Fκ.conjTranspose = (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    IsUnit (subframeGramMatrix Fκ).det := by
  rw [subframeGramMatrix_of_mul_conjTranspose_eq_smul_one Fκ c hF, Matrix.det_smul,
    Matrix.det_one, Fintype.card_fin, mul_one]
  exact IsUnit.pow m (Ne.isUnit (Complex.ofReal_ne_zero.mpr hc))

/-- Closed-form noise amplification for an isotropic (tight) sub-frame: if $m > 0$ and
$\mathbf{F}_{\mathbf{k}} \mathbf{F}_{\mathbf{k}}^\ast = c I_m$ with
$c \in \mathbb{R} \setminus \{0\}$, then
$\mathrm{Noise\ Amp}(\mathbf{F}_{\mathbf{k}}) = c^{-1}$ (in particular, equal to $m / n = \gamma$
for a full $m \times n$ unit-norm tight frame with $c = n / m$). -/
theorem noiseAmplification_of_mul_conjTranspose_eq_smul_one
    (Fκ : Matrix (Fin m) (Fin k) ℂ) (hm : 0 < m) {c : ℝ} (hc : c ≠ 0)
    (hF : Fκ * Fκ.conjTranspose = (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    noiseAmplification Fκ = c⁻¹ := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hInv : ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ =
      (c : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hcC, one_mul, one_smul]
  rw [noiseAmplification, subframeGramMatrix_of_mul_conjTranspose_eq_smul_one Fκ c hF, hInv,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have hre : Complex.re ((c : ℂ)⁻¹ • (m : ℂ)) = (m : ℝ) / c := by
    rw [smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re, inv_mul_eq_div]
  rw [hre]
  field_simp [hmR, hc]

/-- Right-multiplying a sub-frame $\mathbf{F}_{\mathbf{k}}$ by a unitary diagonal phase matrix
preserves the decoding Gram matrix $(\mathbf{F}_{\mathbf{k}}^T)^\ast \mathbf{F}_{\mathbf{k}}^T$. -/
theorem subframeGramMatrix_mul_diagonal_unitary (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (D : Fin k → ℂ) (hD : ∀ r, ‖D r‖ = 1) :
    subframeGramMatrix (Fκ * Matrix.diagonal D) = subframeGramMatrix Fκ := by
  ext i j
  simp only [subframeGramMatrix_apply, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hDr : star (D r) * D r = 1 := by
    have hmul : D r * star (D r) = (Complex.normSq (D r) : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj (D r)
    rw [mul_comm, hmul, Complex.normSq_eq_norm_sq, hD r]
    norm_num
  calc
    star (Fκ i r * D r) * (Fκ j r * D r)
      = star (Fκ i r) * Fκ j r * (star (D r) * D r) := by rw [star_mul]; ring
    _ = star (Fκ i r) * Fκ j r := by rw [hDr, mul_one]

/-- Right-multiplying a sub-frame $\mathbf{F}_{\mathbf{k}}$ by a unitary diagonal phase matrix
preserves the noise amplification factor. -/
theorem noiseAmplification_mul_diagonal_unitary (Fκ : Matrix (Fin m) (Fin k) ℂ)
    (D : Fin k → ℂ) (hD : ∀ r, ‖D r‖ = 1) :
    noiseAmplification (Fκ * Matrix.diagonal D) = noiseAmplification Fκ := by
  rw [noiseAmplification_def, subframeGramMatrix_mul_diagonal_unitary Fκ D hD,
    ← noiseAmplification_def]

/-! ### Analysis of the Literal Noise-Amplification Formula -/

/-- The literal expression
$\frac{1}{k} \mathrm{Re}\,\mathrm{trace}((\mathbf{E}_{\mathrm{dec}}^\ast
\mathbf{E}_{\mathrm{dec}})^{-1})$ with reversed conjugate-transpose order, matrix inversion, and
scaling factor $1/k$. -/
noncomputable def literalEq50NoiseAmp (Fκ : Matrix (Fin m) (Fin k) ℂ) : ℝ :=
  (1 / (k : ℝ)) *
    Complex.re (((lsDecoderMatrix Fκ).conjTranspose * lsDecoderMatrix Fκ)⁻¹).trace

theorem literalEq50NoiseAmp_def (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    literalEq50NoiseAmp Fκ =
      (1 / (k : ℝ)) *
        Complex.re (((lsDecoderMatrix Fκ).conjTranspose * lsDecoderMatrix Fκ)⁻¹).trace := by
  rfl

/-- In the overdetermined regime $m < k$, the $k \times k$ matrix
$\mathbf{E}_{\mathrm{dec}}^\ast \mathbf{E}_{\mathrm{dec}}$ has rank at most $m < k$ and is
therefore always singular. -/
theorem det_conjTranspose_mul_lsDecoderMatrix_eq_zero_of_lt {m k : ℕ} (hmk : m < k)
    (Fκ : Matrix (Fin m) (Fin k) ℂ) :
    ((lsDecoderMatrix Fκ).conjTranspose * lsDecoderMatrix Fκ).det = 0 := by
  by_contra hdet
  set E := lsDecoderMatrix Fκ
  set M := E.conjTranspose * E
  have hunit : IsUnit M.det := Ne.isUnit hdet
  have hinjProd : Function.Injective (Matrix.mulVecLin M) := by
    intro x y hxy
    have hmul : (M⁻¹ * M).mulVec x = (M⁻¹ * M).mulVec y := by
      rw [← Matrix.mulVec_mulVec x, ← Matrix.mulVec_mulVec y]
      exact congrArg M⁻¹.mulVec hxy
    simpa [Matrix.nonsing_inv_mul _ hunit] using hmul
  have hinj : Function.Injective (Matrix.mulVecLin E) := by
    intro x y hxy
    apply hinjProd
    change (E.conjTranspose * E).mulVec x = (E.conjTranspose * E).mulVec y
    rw [← Matrix.mulVec_mulVec x, ← Matrix.mulVec_mulVec y]
    exact congrArg E.conjTranspose.mulVec hxy
  have hle : Module.finrank ℂ (Fin k → ℂ) ≤ Module.finrank ℂ (Fin m → ℂ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle
  omega

/-- Concrete $2 \times 3$ unit-norm tight frame (Mercedes-Benz frame) demonstrating that in the
overdetermined regime the sub-frame Gram matrix is invertible with true noise amplification $2/3$,
while $\mathbf{E}_{\mathrm{dec}}^\ast \mathbf{E}_{\mathrm{dec}}$ is singular. -/
theorem exists_unitNorm_overdetermined_singular_literalEq50 :
    ∃ F : Matrix (Fin 2) (Fin 3) ℂ,
      FiniteFrame.IsUnitNorm (Matrix.frameCol F) ∧
      Matrix.IsTightFrameMatrix F (3 / 2) ∧
      IsUnit (subframeGramMatrix F).det ∧
      noiseAmplification F = 2 / 3 ∧
      ((lsDecoderMatrix F).conjTranspose * lsDecoderMatrix F).det = 0 := by
  let s : ℝ := Real.sqrt 3 / 2
  let F : Matrix (Fin 2) (Fin 3) ℂ :=
    Matrix.of ![![(1 : ℂ), (-1 / 2 : ℂ), (-1 / 2 : ℂ)], ![(0 : ℂ), (s : ℂ), -(s : ℂ)]]
  have hs2 : s ^ 2 = 3 / 4 := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hunitNorm : FiniteFrame.IsUnitNorm (Matrix.frameCol F) := by
    rw [FiniteFrame.isUnitNorm_iff]
    intro j
    have hsq : ‖Matrix.frameCol F j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖F 0 j‖ ^ 2 + ‖F 1 j‖ ^ 2 = 1
      fin_cases j <;> simp [F, Complex.norm_real, hs2] <;> norm_num
    nlinarith [norm_nonneg (Matrix.frameCol F j)]
  have hFF : F * F.conjTranspose = ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsC : (s : ℂ) * (s : ℂ) = (3 / 4 : ℂ) := by
      have h : ((s ^ 2 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) := by rw [hs2]
      push_cast at h; simpa [sq] using h
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [F, hsC] <;> norm_num
  refine ⟨F, hunitNorm, (Matrix.isTightFrameMatrix_iff).mpr ⟨by norm_num, hFF⟩,
    isUnit_det_subframeGramMatrix_of_mul_conjTranspose_eq_smul_one F (by norm_num) hFF, ?_,
    det_conjTranspose_mul_lsDecoderMatrix_eq_zero_of_lt (by decide) F⟩
  rw [noiseAmplification_of_mul_conjTranspose_eq_smul_one F (by decide) (by norm_num) hFF]
  norm_num

/-- Concrete $2 \times 2$ unit-norm frame showing that even in the square invertible case where
$\mathbf{E}_{\mathrm{dec}}^\ast \mathbf{E}_{\mathrm{dec}}$ is nonsingular, the literal formula
evaluates to $1$ while the true noise amplification is $2$. -/
theorem exists_unitNorm_square_literalEq50_ne_noiseAmplification :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ,
      FiniteFrame.IsUnitNorm (Matrix.frameCol F) ∧
      IsUnit (subframeGramMatrix F).det ∧
      IsUnit ((lsDecoderMatrix F).conjTranspose * lsDecoderMatrix F).det ∧
      noiseAmplification F = 2 ∧
      literalEq50NoiseAmp F = 1 ∧
      literalEq50NoiseAmp F ≠ noiseAmplification F := by
  let a : ℝ := (Real.sqrt 2)⁻¹
  let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (a : ℂ)], ![0, (a : ℂ)]]
  let Gmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3 / 2, 1 / 2], ![1 / 2, 1 / 2]]
  let GinvMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![-1, 3]]
  have ha2 : a ^ 2 = 1 / 2 := by
    dsimp [a]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have haC : (a : ℂ) * (a : ℂ) = 1 / 2 := by
    have h : ((a ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by rw [ha2]
    push_cast at h; simpa [sq] using h
  have hunitNorm : FiniteFrame.IsUnitNorm (Matrix.frameCol F) := by
    rw [FiniteFrame.isUnitNorm_iff]; intro j
    have hsq : ‖Matrix.frameCol F j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖F 0 j‖ ^ 2 + ‖F 1 j‖ ^ 2 = 1
      fin_cases j <;> simp [F, Complex.norm_real, ha2]; norm_num
    nlinarith [norm_nonneg (Matrix.frameCol F j)]
  have hG : subframeGramMatrix F = Gmat := by
    ext i j; rw [subframeGramMatrix_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [F, Gmat, haC]; norm_num
  have hGinv_mul : subframeGramMatrix F * GinvMat = 1 := by
    rw [hG]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Gmat, GinvMat]; all_goals norm_num
  have hdetG : IsUnit (subframeGramMatrix F).det := by
    rw [hG, Matrix.det_fin_two]; exact Ne.isUnit (by simp [Gmat]; norm_num)
  have hamp : noiseAmplification F = 2 := by
    rw [noiseAmplification_def, Matrix.inv_eq_right_inv hGinv_mul, Matrix.trace_fin_two]
    simp [GinvMat]; norm_num
  have hleft : lsDecoderMatrix F * F.transpose = 1 := lsDecoderMatrix_mul_transpose F hdetG
  have hdetFt : IsUnit F.transpose.det :=
    IsUnit.of_mul_eq_one (lsDecoderMatrix F).det (by rw [mul_comm, ← Matrix.det_mul, hleft]; simp)
  have hright : F.transpose * lsDecoderMatrix F = 1 := by
    rw [← Matrix.inv_eq_left_inv hleft, Matrix.mul_nonsing_inv _ hdetFt]
  have hprod : ((lsDecoderMatrix F).conjTranspose * lsDecoderMatrix F) *
      (F.transpose * F.transpose.conjTranspose) = 1 := by
    calc
      ((lsDecoderMatrix F).conjTranspose * lsDecoderMatrix F) *
          (F.transpose * F.transpose.conjTranspose)
        = (lsDecoderMatrix F).conjTranspose * (lsDecoderMatrix F * F.transpose) *
            F.transpose.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = (F.transpose * lsDecoderMatrix F).conjTranspose := by
          rw [hleft, Matrix.mul_one, Matrix.conjTranspose_mul]
      _ = 1 := by rw [hright, Matrix.conjTranspose_one]
  have hdetE : IsUnit ((lsDecoderMatrix F).conjTranspose * lsDecoderMatrix F).det :=
    IsUnit.of_mul_eq_one (F.transpose * F.transpose.conjTranspose).det
      (by rw [← Matrix.det_mul, hprod, Matrix.det_one])
  have hlit : literalEq50NoiseAmp F = 1 := by
    rw [literalEq50NoiseAmp_def, Matrix.inv_eq_right_inv hprod, Matrix.trace_fin_two]
    have h0 : (F.transpose * F.transpose.conjTranspose) 0 0 = 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [F]
    have h1 : (F.transpose * F.transpose.conjTranspose) 1 1 = 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [F, haC]; norm_num
    rw [h0, h1]; norm_num
  exact ⟨F, hunitNorm, hdetG, hdetE, hamp, hlit, by linarith⟩

end NoisySetup

end Papers.arxiv_2102_03759
