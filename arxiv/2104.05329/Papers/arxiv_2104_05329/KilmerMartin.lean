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

public import Papers.arxiv_2104_05329.DFTMatrix
public import Papers.arxiv_2104_05329.Preliminaries

/-!
# The Kilmer–Martin Mapping, T-Singular Values, and s-Diagonal Tensors

This module formalizes the Kilmer–Martin mapping `G(A)` and the foundational theory of s-diagonal
tensors and standard tensor singular value decompositions (ST-SVD) under standard Lean axioms.
Given a third-order real tensor `A ∈ T(m, n, p)`, Kronecker Discrete Fourier Transform (DFT)
conjugation block-diagonalizes `bcirc(A)` into mode-3 Fourier slices `Δ^{(k)}(A)` (`dftSlice`,
`dftBlockDiag`). Taking the standard nonincreasing singular-value matrices `D^{(k)}` of each
Fourier slice (`svdDiagEntry`, `svdDiagSlice`, `svdBlockDiag`) and applying the inverse Kronecker
DFT yields the f-diagonal tensor `S = G(A)` (`kilmerMartin`), together with real orthogonal factor
tensors `U ∈ O(m, m, p)` and `V ∈ O(n, n, p)` satisfying `A = U * G(A) * Vᵀ`. We then establish
the Parseval identity and nonincreasing tubal 2-norm order for T-singular values (`tSingularValue`),
tensor tubal rank (`tubalRank`), orthogonal equivalence invariance `G(A) = G(B)`, the fixed-point
characterization `S ∈ S(m, n, p) ↔ G(S) = S`, the partial squared-tube extremal bound, and
uniqueness of the s-diagonal core in any ST-SVD factorization.

## Main declarations

* `Papers.arxiv_2104_05329.dftSlice`, `Papers.arxiv_2104_05329.fft3_eq_dftSlice_neg`,
  `Papers.arxiv_2104_05329.dftSlice_eq_fft3_neg`, `Papers.arxiv_2104_05329.dftBlockDiag`,
  `Papers.arxiv_2104_05329.dftBlockDiag_eq_blockDiagMatrix`,
  `Papers.arxiv_2104_05329.dftSlice_tProd`, `Papers.arxiv_2104_05329.dftSlice_tTranspose`,
  `Papers.arxiv_2104_05329.dftSlice_mem_unitaryGroup_of_isOrthogonalTensor`,
  `Papers.arxiv_2104_05329.dftSlice_ext_iff`:
  mode-3 Fourier slices `Δ^{(k)}(A)`, bridges to `Matrix.TProduct.fft3`, Kronecker DFT
  block-diagonalization `Δ(A)`, T-product homomorphism properties, unitary slice characterization
  of orthogonal tensors, and Fourier injectivity.
* `Papers.arxiv_2104_05329.svdDiagEntry`, `Papers.arxiv_2104_05329.svdDiagSlice`,
  `Papers.arxiv_2104_05329.svdBlockDiag`:
  singular-value entries `𝒟(i, i, k)`, rectangular diagonal slices `D^{(k)}`, block-diagonal matrix
  `D(A)`, nonnegativity, nonincreasing order, and modular negation symmetry.
* `Papers.arxiv_2104_05329.kilmerMartin`,
  `Papers.arxiv_2104_05329.bcirc_kilmerMartin_map_ofReal`,
  `Papers.arxiv_2104_05329.dftSlice_kilmerMartin`,
  `Papers.arxiv_2104_05329.isFDiagonal_kilmerMartin`,
  `Papers.arxiv_2104_05329.diagTube_kilmerMartin_ofReal`,
  `Papers.arxiv_2104_05329.diagTube_kilmerMartin`,
  `Papers.arxiv_2104_05329.exists_isOrthogonalTensor_tProd_kilmerMartin`:
  the Kilmer–Martin mapping `G(A)`, exact complex `bcirc` inversion, f-diagonality, inverse-DFT
  diagonal-tube formulas, and orthogonal T-SVD factorization `A = U * G(A) * Vᵀ`.
* `Papers.arxiv_2104_05329.tSingularValue`,
  `Papers.arxiv_2104_05329.sum_diagTube_kilmerMartin_sq`,
  `Papers.arxiv_2104_05329.exists_diagTube_kilmerMartin_ne_zero_iff_exists_svdDiagEntry_ne_zero`,
  `Papers.arxiv_2104_05329.antitone_tSingularValue`,
  `Papers.arxiv_2104_05329.tubalRank`:
  T-singular values `σ_i`, Parseval formula, tubal 2-norm decay, and tensor tubal rank.
* `Papers.arxiv_2104_05329.IsSDiagonal`, `Papers.arxiv_2104_05329.sDiagonalSet`,
  `Papers.arxiv_2104_05329.IsOrthEquiv`, `Papers.arxiv_2104_05329.IsSTSVD`,
  `Papers.arxiv_2104_05329.HasSTSVD`, `Papers.arxiv_2104_05329.exists_isSTSVD`:
  s-diagonal tensors `S(m, n, p)`, orthogonal equivalence, and ST-SVD factorizations.
* `Papers.arxiv_2104_05329.kilmerMartin_eq_of_isOrthEquiv`,
  `Papers.arxiv_2104_05329.isSDiagonal_iff_kilmerMartin_eq_self`,
  `Papers.arxiv_2104_05329.sum_pair_sq_le_sum_tSingularValue_sq`,
  `Papers.arxiv_2104_05329.kilmerMartin_eq_and_isSTSVD_of_tProd`:
  orthogonal invariance of `G`, fixed-point criterion `G(S) = S`, extremal squared-tube bound, and
  uniqueness of the s-diagonal factor in an ST-SVD.

## Source correspondence

Corresponds to `LLOQnew.tex` (`arXiv:2104.05329v3`), Section 3
("The Kilmer-Martin Mapping", lines 185–269) and Section 4 ("s-Diagonal Tensors", lines 270–338,
excluding Theorem 4.3 `\label{t4.4}` which is formalized in `OrthogonalPartition.lean`):
* Lines 200–215 (`Δ(A)`): `dftSlice`, `fft3_eq_dftSlice_neg`,
  `dftSlice_eq_fft3_neg`, `dftBlockDiag`, `dftBlockDiag_eq_blockDiagMatrix`, `dftSlice_tProd`,
  `dftSlice_tTranspose`, `dftSlice_mem_unitaryGroup_of_isOrthogonalTensor`, `dftSlice_ext_iff`.
* Lines 216–227 (`D^{(k)}`, `D(A)`, `𝒟(i, i, k)`): `svdDiagEntry`, `svdDiagSlice`, `svdBlockDiag`,
  `svdDiagEntry_nonneg`, `svdDiagEntry_antitone`, `svdDiagEntry_neg_index`,
  `svdDiagSlice_neg_index`.
* Lines 229–239 (`S = G(A)`): `kilmerMartin`,
  `bcirc_kilmerMartin_map_ofReal`, `dftSlice_kilmerMartin`, `isFDiagonal_kilmerMartin`,
  `diagTube_kilmerMartin_ofReal`, `diagTube_kilmerMartin`, `diagTube_kilmerMartin_zero`.
* Lines 241–259: `exists_isOrthogonalTensor_tProd_kilmerMartin`.
* Lines 261–269 (`\label{e4.1}`, T-singular values `σ_i`, tubal rank):
  `tSingularValue`, `sum_diagTube_kilmerMartin_sq`,
  `exists_diagTube_kilmerMartin_ne_zero_iff_exists_svdDiagEntry_ne_zero`, `tSingularValue_sq`,
  `antitone_sum_diagTube_kilmerMartin_sq`, `antitone_tSingularValue`, `tubalRank`.
* Definition 4.1 (lines 272–277): `IsSDiagonal`, `sDiagonalSet`,
  `IsOrthEquiv`, `IsSTSVD`, `HasSTSVD`, `exists_isSTSVD`.
* Theorem 4.1 (`\label{t4.2}`, lines 289–291): `kilmerMartin_eq_of_isOrthEquiv`.
* Theorem 4.2 (`\label{t4.3}`, lines 295–299): `isSDiagonal_iff_kilmerMartin_eq_self`,
  `isSDiagonal_iff_kilmerMartin_eq`, `IsSDiagonal.kilmerMartin_eq`.
* Proposition 4.1 (`\label{p4.5}`, lines 316–322): `sum_pair_sq_le_sum_tSingularValue_sq`.
* Proposition 4.2 (unlabelled Proposition, lines 327–335):
  `kilmerMartin_eq_and_isSTSVD_of_tProd`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_05329

open scoped BigOperators Kronecker Matrix

/-! ### 1. Mode-3 Fourier slices `dftSlice` and DFT block diagonalization `dftBlockDiag` -/

/-- The `k`-th mode-3 Discrete Fourier Transform slice `\Delta^{(k)}(A)` of a third-order real
tensor `A : Tensor3 m n p`, defined by `\sum_{l=0}^{p-1} \omega_p^{l k} A^{(l)}` over `ℂ`. -/
noncomputable def dftSlice {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) : Matrix (Fin m) (Fin n) ℂ :=
  ∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) • (frontalSlice A l).map Complex.ofReal

/-- Definitional expansion of `dftSlice`. -/
theorem dftSlice_def {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    dftSlice A k =
      ∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) • (frontalSlice A l).map Complex.ofReal := rfl

@[simp, grind =]
theorem dftSlice_apply {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) (i : Fin m) (j : Fin n) :
    dftSlice A k i j = ∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * (A i j l : ℂ) := by
  simp [dftSlice_def, Matrix.sum_apply]

@[simp]
theorem dftSlice_zero {m n p : ℕ} (k : Fin p) :
    dftSlice (0 : Tensor3 m n p) k = 0 := by
  ext i j; simp

theorem dftSlice_add {m n p : ℕ} (A B : Tensor3 m n p) (k : Fin p) :
    dftSlice (A + B) k = dftSlice A k + dftSlice B k := by
  ext i j
  simp [Finset.sum_add_distrib, mul_add]

theorem dftSlice_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (c • A) k = c • dftSlice A k := by
  ext i j
  simp [Complex.real_smul, Finset.mul_sum, mul_left_comm]

/-- Conjugate-even symmetry `\Delta^{(-k)}(A) = \overline{\Delta^{(k)}(A)}` of the mode-3 DFT
slices of a real third-order tensor. -/
theorem dftSlice_neg_index {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (k : Fin p) :
    dftSlice A (-k) = (dftSlice A k).map star :=
  dft_map_ofReal_neg (frontalSlice A) k

/-- Bridge identifying `Matrix.TProduct.fft3 A k` with the negated-index mode-3 Fourier slice
`dftSlice A (-k)`. -/
theorem fft3_eq_dftSlice_neg {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (k : Fin p) :
    Matrix.TProduct.fft3 A k = dftSlice A (-k) := by
  ext i j
  rw [Matrix.TProduct.fft3_apply, dftSlice_apply]
  refine (Fintype.sum_equiv (ZMod.finEquiv p) _ _ fun l ↦ ?_).symm
  simp only [RingEquiv.coe_toEquiv, RingEquiv.symm_apply_apply]
  congr 1
  rcases p with _ | p
  · exact absurd rfl (NeZero.ne 0)
  have hfin (x : Fin (p + 1)) : ZMod.finEquiv (p + 1) x = ((x : ℕ) : ZMod (p + 1)) :=
    (Fin.ext (Nat.mod_eq_of_lt x.isLt)).symm
  have harg : -(ZMod.finEquiv (p + 1) l * ZMod.finEquiv (p + 1) k) =
      (((-((l : ℕ) * (k : ℕ) : ℤ) : ℤ)) : ZMod (p + 1)) := by
    rw [hfin l, hfin k]
    push_cast
    rfl
  rw [harg, ZMod.stdAddChar_coe, ← star_omegaRoot_pow_fin, star_pow, omegaRoot_def,
    RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  push_cast
  ring

/-- Bridge expressing `dftSlice A k` as `Matrix.TProduct.fft3 A (-k)`. -/
theorem dftSlice_eq_fft3_neg {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (k : Fin p) :
    dftSlice A k = Matrix.TProduct.fft3 A (-k) := by
  rw [fft3_eq_dftSlice_neg, neg_neg]

/-- The Kronecker DFT conjugate `\Delta(A) = (F_p \otimes I_m) \mathrm{bcirc}(A)
(F_p^{-1} \otimes I_n)` of the block-circulant unfolding of `A`. -/
noncomputable def dftBlockDiag {m n p : ℕ} (A : Tensor3 m n p) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ :=
  (dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * (bcirc A).map Complex.ofReal *
    (invDftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))

/-- Definitional expansion of `dftBlockDiag`. -/
theorem dftBlockDiag_def {m n p : ℕ} (A : Tensor3 m n p) :
    dftBlockDiag A =
      (dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * (bcirc A).map Complex.ofReal *
        (invDftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := rfl

private lemma map_ofReal_bcirc {m n p : ℕ} (A : Tensor3 m n p) :
    (bcirc A).map Complex.ofReal =
      Matrix.blockCirculant (fun l ↦ (frontalSlice A l).map Complex.ofReal) := by
  ext ⟨r, i⟩ ⟨c, j⟩
  simp

private lemma kronecker_dft_mul_invDft {p m : ℕ} [NeZero p] :
    (dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, dftMatrix_mul_invDftMatrix, Matrix.mul_one,
    Matrix.one_kronecker_one]

/-- Kronecker DFT conjugation block-diagonalizes `bcirc(A)` into `blockDiagMatrix (dftSlice A)`. -/
theorem dftBlockDiag_eq_blockDiagMatrix {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    dftBlockDiag A = blockDiagMatrix (dftSlice A) := by
  rw [dftBlockDiag_def, map_ofReal_bcirc, kronecker_dftMatrix_mul_blockCirculant_mul]
  rfl

/-- Mode-3 Fourier slices convert the T-product into slicewise matrix multiplication. -/
theorem dftSlice_tProd {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p)
    (k : Fin p) :
    dftSlice (tProd A B) k = dftSlice A k * dftSlice B k := by
  simp only [dftSlice_eq_fft3_neg]
  exact Matrix.TProduct.fft3_tMul A B (-k)

/-- Mode-3 Fourier slices convert tensor transpose into conjugate transpose on each slice. -/
theorem dftSlice_tTranspose {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (tTranspose A) k = (dftSlice A k)ᴴ := by
  simp only [dftSlice_eq_fft3_neg]
  exact Matrix.TProduct.fft3_tTranspose A (-k)

/-- Every mode-3 Fourier slice of the identity tensor is the identity matrix. -/
@[simp]
theorem dftSlice_identityTensor {n p : ℕ} [NeZero p] (k : Fin p) :
    dftSlice (identityTensor n p) k = 1 := by
  rw [dftSlice_eq_fft3_neg]
  exact Matrix.TProduct.fft3_tId (-k)

/-- Every mode-3 Fourier slice of an orthogonal tensor belongs to the complex unitary group. -/
theorem dftSlice_mem_unitaryGroup_of_isOrthogonalTensor {m p : ℕ} [NeZero p]
    {U : Tensor3 m m p} (hU : IsOrthogonalTensor U) (k : Fin p) :
    dftSlice U k ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [dftSlice_eq_fft3_neg]
  exact (Matrix.TProduct.isOrthogonalTensor_iff_unitary U).mp hU (-k)

/-- Two third-order real tensors are equal if and only if all of their mode-3 Fourier slices
coincide. -/
theorem dftSlice_ext_iff {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p} :
    A = B ↔ ∀ k : Fin p, dftSlice A k = dftSlice B k := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Matrix.TProduct.fft3_injective ?_⟩
  funext k
  rw [fft3_eq_dftSlice_neg, fft3_eq_dftSlice_neg]
  exact h (-k)

/-! ### 2. Singular-value Fourier slices `svdDiagEntry`, `svdDiagSlice`, and `svdBlockDiag` -/

/-- The `i`-th singular value `\mathcal{D}(i, i, k)` of the `k`-th mode-3 Fourier slice
`\Delta^{(k)}(A)`. -/
noncomputable def svdDiagEntry {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    ℝ :=
  (Matrix.toEuclideanLin (dftSlice A k)).singularValues i

/-- Definitional expansion of `svdDiagEntry`. -/
theorem svdDiagEntry_def {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    svdDiagEntry A i k = (Matrix.toEuclideanLin (dftSlice A k)).singularValues i := rfl

/-- The `m \times n` rectangular diagonal singular-value matrix `D^{(k)}` of `\Delta^{(k)}(A)`. -/
noncomputable def svdDiagSlice {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.rectDiagMatrix (fun i ↦ (svdDiagEntry A i k : ℂ))

/-- Definitional expansion of `svdDiagSlice`. -/
theorem svdDiagSlice_def {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    svdDiagSlice A k = Matrix.rectDiagMatrix (fun i ↦ (svdDiagEntry A i k : ℂ)) := rfl

@[simp, grind =]
theorem svdDiagSlice_apply {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) (i : Fin m) (j : Fin n) :
    svdDiagSlice A k i j =
      if h : (i : ℕ) = (j : ℕ) then (svdDiagEntry A ⟨i, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ k : ℂ)
      else 0 := rfl

/-- The block-diagonal singular-value matrix `D(A)` stacking the diagonal slices `D^{(k)}`. -/
noncomputable def svdBlockDiag {m n p : ℕ} (A : Tensor3 m n p) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ :=
  blockDiagMatrix (svdDiagSlice A)

/-- Definitional expansion of `svdBlockDiag`. -/
theorem svdBlockDiag_def {m n p : ℕ} (A : Tensor3 m n p) :
    svdBlockDiag A = blockDiagMatrix (svdDiagSlice A) := rfl

@[simp, grind =]
theorem svdBlockDiag_apply {m n p : ℕ} (A : Tensor3 m n p)
    (x : Fin p × Fin m) (y : Fin p × Fin n) :
    svdBlockDiag A x y = if x.1 = y.1 then svdDiagSlice A x.1 x.2 y.2 else 0 := rfl

/-- Singular-value entries `\mathcal{D}(i, i, k)` are nonnegative. -/
theorem svdDiagEntry_nonneg {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    0 ≤ svdDiagEntry A i k :=
  (Matrix.toEuclideanLin (dftSlice A k)).singularValues_nonneg i

/-- Singular-value entries `\mathcal{D}(i, i, k)` are nonincreasing in the diagonal index `i`. -/
theorem svdDiagEntry_antitone {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    Antitone (fun i ↦ svdDiagEntry A i k) :=
  fun _ _ hij ↦ (Matrix.toEuclideanLin (dftSlice A k)).singularValues_antitone hij

/-- Modular negation symmetry `\mathcal{D}(i, i, -k) = \mathcal{D}(i, i, k)` of Fourier singular
values for real third-order tensors. -/
theorem svdDiagEntry_neg_index {m n p : ℕ} [NeZero p] (A : Tensor3 m n p)
    (i : Fin (min m n)) (k : Fin p) :
    svdDiagEntry A i (-k) = svdDiagEntry A i k := by
  rw [svdDiagEntry_def, dftSlice_neg_index, singularValues_map_star, ← svdDiagEntry_def]

/-- Conjugate-even symmetry `D^{(-k)} = \overline{D^{(k)}}` of the singular-value Fourier slices. -/
theorem svdDiagSlice_neg_index {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (k : Fin p) :
    svdDiagSlice A (-k) = (svdDiagSlice A k).map star := by
  ext i j
  simp only [svdDiagSlice_apply, Matrix.map_apply, svdDiagEntry_neg_index]
  split_ifs <;> simp

/-! ### 3. The Kilmer–Martin mapping `kilmerMartin` and orthogonal T-SVD factorization -/

private noncomputable def idftSynthTensor {m n p : ℕ} [NeZero p]
    (M : Fin p → Matrix (Fin m) (Fin n) ℂ) : Tensor3 m n p :=
  invBcirc (((invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * blockDiagMatrix M *
    (dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))).map Complex.re)

private lemma bcirc_idftSynthTensor_map_ofReal {m n p : ℕ} [NeZero p]
    {M : Fin p → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ l : Fin p, M (-l) = (M l).map star) :
    (bcirc (idftSynthTensor M)).map Complex.ofReal =
      (invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * blockDiagMatrix M *
        (dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  let B : Fin p → Matrix (Fin m) (Fin n) ℂ :=
    fun k ↦ (p : ℂ)⁻¹ • ∑ l : Fin p, star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) • M l
  have hW : (invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * blockDiagMatrix M *
      (dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = Matrix.blockCirculant B :=
    kronecker_invDftMatrix_mul_blockDiagMatrix_mul M
  have hre_circ : (Matrix.blockCirculant B).map Complex.re =
      Matrix.blockCirculant (fun k ↦ (B k).map Complex.re) := by
    ext ⟨r, i⟩ ⟨c, j⟩; rfl
  have h_isCirc : Matrix.IsBlockCirculant ((Matrix.blockCirculant B).map Complex.re) := by
    rw [hre_circ]
    exact Matrix.isBlockCirculant_blockCirculant _
  have hbcirc : bcirc (idftSynthTensor M) = (Matrix.blockCirculant B).map Complex.re := by
    dsimp [idftSynthTensor]
    rw [hW]
    exact bcirc_invBcirc_of_isBlockCirculant h_isCirc
  rw [hbcirc, hW, hre_circ]
  ext ⟨r, i⟩ ⟨c, j⟩
  have hreal := congrFun (congrFun (map_ofReal_map_re_idft_of_conjSymm hM (r - c)) i) j
  simpa [B] using hreal

private lemma dftSlice_idftSynthTensor {m n p : ℕ} [NeZero p]
    {M : Fin p → Matrix (Fin m) (Fin n) ℂ} (hM : ∀ l : Fin p, M (-l) = (M l).map star)
    (k : Fin p) :
    dftSlice (idftSynthTensor M) k = M k := by
  have hblk : blockDiagMatrix (dftSlice (idftSynthTensor M)) = blockDiagMatrix M := by
    calc
      blockDiagMatrix (dftSlice (idftSynthTensor M))
          = dftBlockDiag (idftSynthTensor M) := (dftBlockDiag_eq_blockDiagMatrix _).symm
      _ = (dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
            ((invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * blockDiagMatrix M *
              (dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
            (invDftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [dftBlockDiag_def, bcirc_idftSynthTensor_map_ofReal hM]
      _ = ((dftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
            (invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) * blockDiagMatrix M *
            ((dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
              (invDftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = blockDiagMatrix M := by
          rw [kronecker_dft_mul_invDft, kronecker_dft_mul_invDft, Matrix.one_mul, Matrix.mul_one]
  exact congrFun (blockDiagMatrix_inj.mp hblk) k

/-- The **Kilmer–Martin mapping** `G(A)` sending a third-order real tensor `A : Tensor3 m n p` to
its inverse-DFT singular-value tensor `\mathrm{bcirc}^{-1}((F_p^{-1} \otimes I_m) D(A)
(F_p \otimes I_n))`. -/
noncomputable def kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) : Tensor3 m n p :=
  invBcirc (((invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * svdBlockDiag A *
    (dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))).map Complex.re)

/-- Definitional expansion of `kilmerMartin`. -/
theorem kilmerMartin_def {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    kilmerMartin A =
      invBcirc (((invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * svdBlockDiag A *
        (dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))).map Complex.re) := rfl

/-- Exact complex block-circulant identity `(bcirc (kilmerMartin A)).map Complex.ofReal =
(F_p^{-1} \otimes I_m) D(A) (F_p \otimes I_n)`, confirming that taking real parts and `invBcirc`
loses zero information because the inverse-DFT synthesis matrix is already real and block
circulant. -/
theorem bcirc_kilmerMartin_map_ofReal {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    (bcirc (kilmerMartin A)).map Complex.ofReal =
      (invDftMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * svdBlockDiag A *
        (dftMatrix p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  bcirc_idftSynthTensor_map_ofReal (svdDiagSlice_neg_index A)

/-- The `k`-th mode-3 Fourier slice of `kilmerMartin A` is precisely `svdDiagSlice A k`. -/
theorem dftSlice_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (k : Fin p) :
    dftSlice (kilmerMartin A) k = svdDiagSlice A k :=
  dftSlice_idftSynthTensor (svdDiagSlice_neg_index A) k

private lemma kilmerMartin_apply_ofReal {m n p : ℕ} [NeZero p] (A : Tensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    (kilmerMartin A i j k : ℂ) =
      (p : ℂ)⁻¹ * ∑ l : Fin p,
        star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * svdDiagSlice A l i j := by
  have h := congrFun (congrFun (bcirc_kilmerMartin_map_ofReal A) (k, i)) (0, j)
  rw [svdBlockDiag_def, kronecker_invDftMatrix_mul_blockDiagMatrix_mul] at h
  simpa [Matrix.sum_apply] using h

/-- For every third-order real tensor `A`, `kilmerMartin A` is f-diagonal. -/
theorem isFDiagonal_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    IsFDiagonal (kilmerMartin A) := by
  rw [isFDiagonal_iff]
  intro k i j hij
  apply Complex.ofReal_injective
  rw [kilmerMartin_apply_ofReal, Complex.ofReal_zero]
  simp [svdDiagSlice_apply, hij]

/-- Complex-valued inverse-DFT formula for the diagonal tubes of `kilmerMartin A`. -/
theorem diagTube_kilmerMartin_ofReal {m n p : ℕ} [NeZero p] (A : Tensor3 m n p)
    (i : Fin (min m n)) (k : Fin p) :
    (diagTube (kilmerMartin A) i k : ℂ) =
      (p : ℂ)⁻¹ * ∑ l : Fin p,
        star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ) := by
  rw [diagTube_def, kilmerMartin_apply_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  simp only [svdDiagSlice_apply, Fin.val_castLE, ↓reduceDIte]

/-- Real-valued inverse-DFT formula for the diagonal tubes of `kilmerMartin A`. -/
theorem diagTube_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p)
    (i : Fin (min m n)) (k : Fin p) :
    diagTube (kilmerMartin A) i k =
      (p : ℝ)⁻¹ * ∑ l : Fin p,
        (star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ)).re := by
  have h := congrArg Complex.re (diagTube_kilmerMartin_ofReal A i k)
  have hpC : (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hp : ((p : ℂ)⁻¹ * ∑ l : Fin p,
        star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ)).re =
      (p : ℝ)⁻¹ * ∑ l : Fin p,
        (star (omegaRoot p) ^ ((k : ℕ) * (l : ℕ)) * (svdDiagEntry A i l : ℂ)).re := by
    rw [hpC, Complex.re_ofReal_mul, Complex.re_sum]
  simpa [hp] using h

/-- Zero-slice (`k = 0`) diagonal formula expressing the initial frontal-slice diagonal of
`kilmerMartin A` as the arithmetic mean of the Fourier singular values across `Fin p`. -/
theorem diagTube_kilmerMartin_zero {m n p : ℕ} [NeZero p] (A : Tensor3 m n p)
    (i : Fin (min m n)) :
    diagTube (kilmerMartin A) i 0 = (p : ℝ)⁻¹ * ∑ l : Fin p, svdDiagEntry A i l := by
  rw [diagTube_kilmerMartin]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

@[simp]
theorem kilmerMartin_zero {m n p : ℕ} [NeZero p] :
    kilmerMartin (0 : Tensor3 m n p) = 0 := by
  rw [dftSlice_ext_iff]
  intro k
  rw [dftSlice_kilmerMartin, dftSlice_zero]
  ext i j
  simp [svdDiagEntry_def]

@[simp]
theorem kilmerMartin_identityTensor {n p : ℕ} [NeZero p] :
    kilmerMartin (identityTensor n p) = identityTensor n p := by
  have hSVD : Matrix.IsUnitaryFullSVD (1 : Matrix (Fin n) (Fin n) ℂ) 1 (fun _ ↦ 1) 1 := by
    refine (Matrix.isUnitaryFullSVD_def _ _ _ _).mpr ⟨fun _ ↦ zero_le_one, antitone_const, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      simp [hij, hne]
  have hσ := Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD
  rw [dftSlice_ext_iff]
  intro k
  have h1 (r : Fin (min n n)) : svdDiagEntry (identityTensor n p) r k = 1 := by
    rw [svdDiagEntry_def, dftSlice_identityTensor, ← hσ r]
  rw [dftSlice_kilmerMartin, dftSlice_identityTensor]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [svdDiagSlice_apply, h1]
  · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp [svdDiagSlice_apply, hij, hne]

/-- Every third-order real tensor `A : Tensor3 m n p` admits orthogonal factor tensors
`U : Tensor3 m m p` and `V : Tensor3 n n p` such that `A = U * kilmerMartin A * Vᵀ`. -/
theorem exists_isOrthogonalTensor_tProd_kilmerMartin {m n p : ℕ} [NeZero p]
    (A : Tensor3 m n p) :
    ∃ (U : Tensor3 m m p) (V : Tensor3 n n p),
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧
        A = tProd (tProd U (kilmerMartin A)) (tTranspose V) := by
  obtain ⟨U, S, V, hU, hV, _, hA, hS⟩ := Matrix.TProduct.exists_tsvd A
  have hS_eq : S = kilmerMartin A := by
    rw [dftSlice_ext_iff]
    intro k
    rw [dftSlice_kilmerMartin]
    ext i j
    rw [dftSlice_eq_fft3_neg, hS (-k), ← dftSlice_eq_fft3_neg]
    simp only [svdDiagSlice_apply, svdDiagEntry_def]
    split_ifs with hij
    · congr 2
      exact hij.symm
    · rfl
  exact ⟨U, V, hU, hV, hS_eq ▸ hA⟩

/-! ### 4. T-singular values `tSingularValue`, Parseval identity, and `tubalRank` -/

/-- The `i`-th **T-singular value** `\sigma_i(A)` of a third-order real tensor `A`, defined as the
Euclidean 2-norm `\sqrt{\sum_{k=0}^{p-1} S(i, i, k)^2}` of the `i`-th diagonal tube of
`S = kilmerMartin A`. -/
noncomputable def tSingularValue {m n p : ℕ} [NeZero p] (A : Tensor3 m n p)
    (i : Fin (min m n)) : ℝ :=
  Real.sqrt (∑ k : Fin p, (diagTube (kilmerMartin A) i k) ^ 2)

/-- Definitional expansion of `tSingularValue`. -/
theorem tSingularValue_def {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (i : Fin (min m n)) :
    tSingularValue A i = Real.sqrt (∑ k : Fin p, (diagTube (kilmerMartin A) i k) ^ 2) := rfl

/-- Every T-singular value is nonnegative. -/
theorem tSingularValue_nonneg {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (i : Fin (min m n)) :
    0 ≤ tSingularValue A i :=
  Real.sqrt_nonneg _

/-- Parseval identity expressing the squared 2-norm of the `i`-th diagonal tube of
`kilmerMartin A` as `p^{-1}` times the sum of squared Fourier singular values across `Fin p`. -/
theorem sum_diagTube_kilmerMartin_sq {m n p : ℕ} [NeZero p] (A : Tensor3 m n p)
    (i : Fin (min m n)) :
    ∑ k : Fin p, (diagTube (kilmerMartin A) i k) ^ 2 =
      (p : ℝ)⁻¹ * ∑ l : Fin p, (svdDiagEntry A i l) ^ 2 := by
  rw [← sum_norm_sq_idft_real (fun l ↦ svdDiagEntry A i l)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← diagTube_kilmerMartin_ofReal A i k, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The `i`-th diagonal tube of `kilmerMartin A` is nonzero at some mode `k` if and only if the
`i`-th Fourier singular value `svdDiagEntry A i l` is nonzero at some mode `l`. -/
theorem exists_diagTube_kilmerMartin_ne_zero_iff_exists_svdDiagEntry_ne_zero
    {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (i : Fin (min m n)) :
    (∃ k : Fin p, diagTube (kilmerMartin A) i k ≠ 0) ↔ ∃ l : Fin p, svdDiagEntry A i l ≠ 0 := by
  have hp : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p))
  have hzero : (∀ k : Fin p, diagTube (kilmerMartin A) i k = 0) ↔
      ∀ l : Fin p, svdDiagEntry A i l = 0 := by
    have hL : (∑ k : Fin p, (diagTube (kilmerMartin A) i k) ^ 2 = 0) ↔
        ∀ k : Fin p, diagTube (kilmerMartin A) i k = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      simp
    have hR : (∑ l : Fin p, (svdDiagEntry A i l) ^ 2 = 0) ↔
        ∀ l : Fin p, svdDiagEntry A i l = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      simp
    rw [← hL, ← hR, sum_diagTube_kilmerMartin_sq, mul_eq_zero, or_iff_right hp]
  simpa [not_forall] using hzero.not

/-- Squared T-singular value identity `\sigma_i(A)^2 = p^{-1} \sum_{l=0}^{p-1}
\mathcal{D}(i, i, l)^2`. -/
theorem tSingularValue_sq {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (i : Fin (min m n)) :
    (tSingularValue A i) ^ 2 = (p : ℝ)⁻¹ * ∑ l : Fin p, (svdDiagEntry A i l) ^ 2 := by
  rw [tSingularValue_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    sum_diagTube_kilmerMartin_sq]

/-- Tubal 2-norm decay: the squared 2-norms `\sum_k S(i, i, k)^2` of the diagonal tubes of
`S = kilmerMartin A` are nonincreasing in `i`. -/
theorem antitone_sum_diagTube_kilmerMartin_sq {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    Antitone (fun i : Fin (min m n) ↦ ∑ k : Fin p, (diagTube (kilmerMartin A) i k) ^ 2) := by
  intro i j hij
  dsimp only
  rw [sum_diagTube_kilmerMartin_sq, sum_diagTube_kilmerMartin_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg p))
  exact pow_le_pow_left₀ (svdDiagEntry_nonneg A j l) (svdDiagEntry_antitone A l hij) 2

/-- The T-singular values `tSingularValue A` are nonincreasing in `i`. -/
theorem antitone_tSingularValue {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    Antitone (tSingularValue A) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt (antitone_sum_diagTube_kilmerMartin_sq A hij)

@[simp]
theorem tSingularValue_zero {m n p : ℕ} [NeZero p] (i : Fin (min m n)) :
    tSingularValue (0 : Tensor3 m n p) i = 0 := by
  simp [tSingularValue_def]

/-- The **tensor tubal rank** of `A : Tensor3 m n p`, defined as the number of nonzero diagonal
tubes in `kilmerMartin A`. -/
noncomputable def tubalRank {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) : ℕ :=
  (Finset.univ.filter fun i : Fin (min m n) ↦ ∃ k : Fin p, diagTube (kilmerMartin A) i k ≠ 0).card

/-- Definitional expansion of `tubalRank`. -/
theorem tubalRank_def {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tubalRank A =
      (Finset.univ.filter fun i : Fin (min m n) ↦
        ∃ k : Fin p, diagTube (kilmerMartin A) i k ≠ 0).card := rfl

/-- Tensor tubal rank is bounded above by `min m n`. -/
theorem tubalRank_le_min {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tubalRank A ≤ min m n :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Tensor tubal rank equals the number of nonzero T-singular values of `A`. -/
theorem tubalRank_eq_card_tSingularValue_ne_zero {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tubalRank A = (Finset.univ.filter fun i : Fin (min m n) ↦ tSingularValue A i ≠ 0).card := by
  rw [tubalRank_def]
  congr 1
  refine Finset.filter_congr fun i _ ↦ ?_
  have hzero : tSingularValue A i = 0 ↔ ∀ k : Fin p, diagTube (kilmerMartin A) i k = 0 := by
    rw [tSingularValue_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp
  simpa [not_forall] using hzero.not.symm

/-- Tensor tubal rank equals the number of strictly positive T-singular values of `A`. -/
theorem tubalRank_eq_card_tSingularValue_pos {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tubalRank A = (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < tSingularValue A i).card := by
  rw [tubalRank_eq_card_tSingularValue_ne_zero]
  congr 1
  refine Finset.filter_congr fun i _ ↦ ?_
  exact (tSingularValue_nonneg A i).lt_iff_ne'.symm

@[simp]
theorem tubalRank_zero {m n p : ℕ} [NeZero p] :
    tubalRank (0 : Tensor3 m n p) = 0 := by
  simp [tubalRank_def]

/-! ### 5. s-Diagonal tensors, orthogonal equivalence, ST-SVD, and extremal bounds -/

/-- A third-order real tensor `S : Tensor3 m n p` is **s-diagonal** (`S ∈ S(m, n, p)`) if `S` is
f-diagonal and lies in the image of `kilmerMartin`. -/
def IsSDiagonal {m n p : ℕ} [NeZero p] (S : Tensor3 m n p) : Prop :=
  IsFDiagonal S ∧ ∃ A : Tensor3 m n p, kilmerMartin A = S

/-- Definitional characterization of `IsSDiagonal`. -/
theorem isSDiagonal_def {m n p : ℕ} [NeZero p] (S : Tensor3 m n p) :
    IsSDiagonal S ↔ IsFDiagonal S ∧ ∃ A : Tensor3 m n p, kilmerMartin A = S :=
  Iff.rfl

@[simp, grind =]
theorem isSDiagonal_iff {m n p : ℕ} [NeZero p] {S : Tensor3 m n p} :
    IsSDiagonal S ↔ IsFDiagonal S ∧ ∃ A : Tensor3 m n p, kilmerMartin A = S :=
  Iff.rfl

/-- Every s-diagonal tensor is f-diagonal. -/
theorem IsSDiagonal.isFDiagonal {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsSDiagonal S) :
    IsFDiagonal S :=
  hS.1

/-- For every third-order real tensor `A`, `kilmerMartin A` is s-diagonal. -/
theorem isSDiagonal_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    IsSDiagonal (kilmerMartin A) :=
  ⟨isFDiagonal_kilmerMartin A, A, rfl⟩

/-- The zero tensor is s-diagonal. -/
theorem isSDiagonal_zero {m n p : ℕ} [NeZero p] :
    IsSDiagonal (0 : Tensor3 m n p) :=
  ⟨isFDiagonal_zero, 0, kilmerMartin_zero⟩

/-- The identity tensor is s-diagonal. -/
theorem isSDiagonal_identityTensor {n p : ℕ} [NeZero p] :
    IsSDiagonal (identityTensor n p) :=
  ⟨isFDiagonal_identityTensor n p, identityTensor n p, kilmerMartin_identityTensor⟩

/-- The subset `S(m, n, p) ⊆ T(m, n, p)` of all `m × n × p` s-diagonal tensors. -/
def sDiagonalSet (m n p : ℕ) [NeZero p] : Set (Tensor3 m n p) :=
  { S | IsSDiagonal S }

/-- Definitional expansion of `sDiagonalSet`. -/
theorem sDiagonalSet_def (m n p : ℕ) [NeZero p] :
    sDiagonalSet m n p = { S | IsSDiagonal S } := rfl

@[simp, grind =]
theorem mem_sDiagonalSet_iff {m n p : ℕ} [NeZero p] {S : Tensor3 m n p} :
    S ∈ sDiagonalSet m n p ↔ IsSDiagonal S :=
  Iff.rfl

/-- Two third-order real tensors `A, B : Tensor3 m n p` are **orthogonally equivalent** if there
exist orthogonal tensors `U ∈ O(m, m, p)` and `V ∈ O(n, n, p)` such that `A = U * B * Vᵀ`. -/
def IsOrthEquiv {m n p : ℕ} [NeZero p] (A B : Tensor3 m n p) : Prop :=
  ∃ (U : Tensor3 m m p) (V : Tensor3 n n p),
    IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ A = tProd (tProd U B) (tTranspose V)

/-- Definitional characterization of `IsOrthEquiv`. -/
theorem isOrthEquiv_def {m n p : ℕ} [NeZero p] (A B : Tensor3 m n p) :
    IsOrthEquiv A B ↔
      ∃ (U : Tensor3 m m p) (V : Tensor3 n n p),
        IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ A = tProd (tProd U B) (tTranspose V) :=
  Iff.rfl

theorem IsOrthEquiv.refl {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    IsOrthEquiv A A :=
  ⟨identityTensor m p, identityTensor n p, isOrthogonalTensor_identityTensor m p,
    isOrthogonalTensor_identityTensor n p, by simp⟩

theorem IsOrthEquiv.symm {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p} (h : IsOrthEquiv A B) :
    IsOrthEquiv B A := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h
  refine ⟨tTranspose U, tTranspose V, hU.tTranspose, hV.tTranspose, ?_⟩
  rw [tTranspose_tTranspose, ← tProd_assoc (tTranspose U), hU.tTranspose_tProd_cancel_left,
    hV.tTranspose_tProd_cancel_right]

theorem IsOrthEquiv.trans {m n p : ℕ} [NeZero p] {A B C : Tensor3 m n p}
    (hAB : IsOrthEquiv A B) (hBC : IsOrthEquiv B C) :
    IsOrthEquiv A C := by
  obtain ⟨U₁, V₁, hU₁, hV₁, rfl⟩ := hAB
  obtain ⟨U₂, V₂, hU₂, hV₂, rfl⟩ := hBC
  refine ⟨tProd U₁ U₂, tProd V₁ V₂, hU₁.tProd hU₂, hV₁.tProd hV₂, ?_⟩
  simp only [tTranspose_tProd, tProd_assoc]

/-- Every third-order real tensor `A` is orthogonally equivalent to `kilmerMartin A`. -/
theorem isOrthEquiv_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    IsOrthEquiv A (kilmerMartin A) :=
  exists_isOrthogonalTensor_tProd_kilmerMartin A

/-- `(U, S, V)` is a **standard T-SVD (ST-SVD)** factorization of `A` if `U` and `V` are orthogonal
tensors, `S` is s-diagonal, and `A = U * S * Vᵀ`. -/
def IsSTSVD {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (U : Tensor3 m m p)
    (S : Tensor3 m n p) (V : Tensor3 n n p) : Prop :=
  IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsSDiagonal S ∧
    A = tProd (tProd U S) (tTranspose V)

/-- Definitional characterization of `IsSTSVD`. -/
theorem isSTSVD_def {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (U : Tensor3 m m p)
    (S : Tensor3 m n p) (V : Tensor3 n n p) :
    IsSTSVD A U S V ↔
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsSDiagonal S ∧
        A = tProd (tProd U S) (tTranspose V) :=
  Iff.rfl

@[simp, grind =]
theorem isSTSVD_iff {m n p : ℕ} [NeZero p] {A : Tensor3 m n p} {U : Tensor3 m m p}
    {S : Tensor3 m n p} {V : Tensor3 n n p} :
    IsSTSVD A U S V ↔
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsSDiagonal S ∧
        A = tProd (tProd U S) (tTranspose V) :=
  Iff.rfl

/-- Predicate asserting that `A : Tensor3 m n p` admits an ST-SVD factorization. -/
def HasSTSVD {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) : Prop :=
  ∃ U S V, IsSTSVD A U S V

/-- Definitional characterization of `HasSTSVD`. -/
theorem hasSTSVD_def {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    HasSTSVD A ↔ ∃ U S V, IsSTSVD A U S V :=
  Iff.rfl

@[simp, grind =]
theorem hasSTSVD_iff {m n p : ℕ} [NeZero p] {A : Tensor3 m n p} :
    HasSTSVD A ↔ ∃ U S V, IsSTSVD A U S V :=
  Iff.rfl

/-- Every third-order real tensor admits an ST-SVD factorization with core `kilmerMartin A`. -/
theorem exists_isSTSVD {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    HasSTSVD A := by
  obtain ⟨U, V, hU, hV, hA⟩ := exists_isOrthogonalTensor_tProd_kilmerMartin A
  exact ⟨U, kilmerMartin A, V, hU, hV, isSDiagonal_kilmerMartin A, hA⟩

/-- Orthogonally equivalent third-order tensors have identical Kilmer–Martin images
`G(A) = G(B)`. -/
theorem kilmerMartin_eq_of_isOrthEquiv {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p}
    (h : IsOrthEquiv A B) :
    kilmerMartin A = kilmerMartin B := by
  obtain ⟨U, V, hU, hV, hA⟩ := h
  have hsv (k : Fin p) :
      (Matrix.toEuclideanLin (dftSlice A k)).singularValues =
        (Matrix.toEuclideanLin (dftSlice B k)).singularValues := by
    let Uk : Matrix.unitaryGroup (Fin m) ℂ :=
      ⟨dftSlice U k, dftSlice_mem_unitaryGroup_of_isOrthogonalTensor hU k⟩
    let Vk : Matrix.unitaryGroup (Fin n) ℂ :=
      star ⟨dftSlice V k, dftSlice_mem_unitaryGroup_of_isOrthogonalTensor hV k⟩
    have hVk : (Vk : Matrix (Fin n) (Fin n) ℂ) = (dftSlice V k)ᴴ := by
      rw [Unitary.coe_star, Matrix.star_eq_conjTranspose]
    have hslice : dftSlice A k =
        (Uk : Matrix (Fin m) (Fin m) ℂ) * dftSlice B k * (Vk : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hA, dftSlice_tProd, dftSlice_tProd, dftSlice_tTranspose, ← hVk]
    rw [hslice, Matrix.singularValues_toEuclideanLin_mul_unitary,
      Matrix.singularValues_toEuclideanLin_unitary_mul]
  have hdiag : svdBlockDiag A = svdBlockDiag B := by
    rw [svdBlockDiag_def, svdBlockDiag_def]
    congr 1; ext k i j
    simp only [svdDiagSlice_apply, svdDiagEntry_def, hsv k]
  rw [kilmerMartin_def, kilmerMartin_def, hdiag]

/-- An f-diagonal tensor `S` is s-diagonal if and only if it is a fixed point `kilmerMartin S = S`
of the Kilmer–Martin mapping. -/
theorem isSDiagonal_iff_kilmerMartin_eq_self {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsFDiagonal S) :
    IsSDiagonal S ↔ kilmerMartin S = S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hS, S, h⟩⟩
  obtain ⟨_, A, rfl⟩ := h
  exact kilmerMartin_eq_of_isOrthEquiv (isOrthEquiv_kilmerMartin A).symm

/-- Unconditional fixed-point characterization: a third-order tensor `S` is s-diagonal if and only
if `kilmerMartin S = S`. -/
theorem isSDiagonal_iff_kilmerMartin_eq {m n p : ℕ} [NeZero p] {S : Tensor3 m n p} :
    IsSDiagonal S ↔ kilmerMartin S = S :=
  ⟨fun h ↦ (isSDiagonal_iff_kilmerMartin_eq_self h.isFDiagonal).mp h,
   fun h ↦ (isSDiagonal_iff_kilmerMartin_eq_self (h ▸ isFDiagonal_kilmerMartin S)).mpr h⟩

/-- Every s-diagonal tensor is fixed by `kilmerMartin`. -/
theorem IsSDiagonal.kilmerMartin_eq {m n p : ℕ} [NeZero p] {S : Tensor3 m n p}
    (hS : IsSDiagonal S) :
    kilmerMartin S = S :=
  isSDiagonal_iff_kilmerMartin_eq.mp hS

/-- The Kilmer–Martin mapping is idempotent (`G(G(A)) = G(A)`). -/
@[simp]
theorem kilmerMartin_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    kilmerMartin (kilmerMartin A) = kilmerMartin A :=
  (isSDiagonal_kilmerMartin A).kilmerMartin_eq

/-- For any `s ≤ min m n` distinct horizontal-vertical index pairs `(i_l, j_l)`, the sum of squared
tube norms `\sum_{l=1}^s \sum_{k=1}^p A(i_l, j_l, k)^2` is bounded above by the sum of the top `s`
squared T-singular values `\sum_{l=1}^s \sigma_l(A)^2`. -/
theorem sum_pair_sq_le_sum_tSingularValue_sq {m n p s : ℕ} [NeZero p]
    (A : Tensor3 m n p) (hs : s ≤ min m n) {idx : Fin s → Fin m × Fin n}
    (hidx : Function.Injective idx) :
    ∑ l : Fin s, ∑ k : Fin p, (A (idx l).1 (idx l).2 k) ^ 2 ≤
      ∑ l : Fin s, (tSingularValue A (Fin.castLE hs l)) ^ 2 := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hparseval (l : Fin s) :
      ∑ k : Fin p, (A (idx l).1 (idx l).2 k) ^ 2 =
        (p : ℝ)⁻¹ * ∑ k : Fin p, ‖dftSlice A k (idx l).1 (idx l).2‖ ^ 2 := by
    have h := sum_norm_sq_dft_real (fun r : Fin p ↦ A (idx l).1 (idx l).2 r)
    simp_rw [← dftSlice_apply] at h
    calc
      ∑ k : Fin p, (A (idx l).1 (idx l).2 k) ^ 2
          = (p : ℝ)⁻¹ * ((p : ℝ) * ∑ k : Fin p, (A (idx l).1 (idx l).2 k) ^ 2) := by
            field_simp [hpR]
      _ = (p : ℝ)⁻¹ * ∑ k : Fin p, ‖dftSlice A k (idx l).1 (idx l).2‖ ^ 2 := by rw [← h]
  calc
    ∑ l : Fin s, ∑ k : Fin p, (A (idx l).1 (idx l).2 k) ^ 2
        = (p : ℝ)⁻¹ * ∑ k : Fin p, ∑ l : Fin s, ‖dftSlice A k (idx l).1 (idx l).2‖ ^ 2 := by
          simp_rw [hparseval, ← Finset.mul_sum]
          rw [Finset.sum_comm]
    _ ≤ (p : ℝ)⁻¹ * ∑ k : Fin p,
          ∑ l : Fin s, ((Matrix.toEuclideanLin (dftSlice A k)).singularValues l) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg p))
          exact sum_norm_sq_apply_le_sum_singularValues_sq hs (dftSlice A k) hidx
    _ = ∑ l : Fin s,
          ((p : ℝ)⁻¹ * ∑ k : Fin p, (svdDiagEntry A (Fin.castLE hs l) k) ^ 2) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          rfl
    _ = ∑ l : Fin s, (tSingularValue A (Fin.castLE hs l)) ^ 2 := by
          simp_rw [← tSingularValue_sq]

/-- If `A = U * S * Vᵀ` with orthogonal tensors `U, V` and an s-diagonal tensor `S`, then
`S = kilmerMartin A` and `(U, S, V)` is an ST-SVD of `A`. -/
theorem kilmerMartin_eq_and_isSTSVD_of_tProd {m n p : ℕ} [NeZero p]
    {A : Tensor3 m n p} {U : Tensor3 m m p} {V : Tensor3 n n p} {S : Tensor3 m n p}
    (hU : IsOrthogonalTensor U) (hV : IsOrthogonalTensor V) (hS : IsSDiagonal S)
    (hA : A = tProd (tProd U S) (tTranspose V)) :
    S = kilmerMartin A ∧ IsSTSVD A U S V := by
  have heq : kilmerMartin A = kilmerMartin S :=
    kilmerMartin_eq_of_isOrthEquiv ⟨U, V, hU, hV, hA⟩
  exact ⟨(heq.trans hS.kilmerMartin_eq).symm, hU, hV, hS, hA⟩

end Papers.arxiv_2104_05329
