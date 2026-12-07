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

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.TensorProduct.TProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

/-!
# Preliminaries: Third-Order Real Tensors, Block Circulants, T-Product, and Orthogonal Tensors

This module formalizes the third-order real tensor algebra preliminaries in Lean with standard
axioms: the space `T(m, n, p)` of `m × n × p` real tensors (`Tensor3`), frontal slices and
diagonal tubes, the linear subspace `F(m, n, p)` of f-diagonal tensors (`IsFDiagonal`,
`fDiagonalSubmodule`) and its identification with rectangular diagonal frontal slices
(`Matrix.rectDiagMatrix`), the block-circulant unfolding operator `bcirc` (`Matrix.blockCirculant`)
and its left inverse `invBcirc`, block symmetry (`IsBlockSymmetric`), tensor transpose
(`tTranspose`), the identity tensor (`identityTensor`), matricization operators `unfold` and `fold`,
the Kilmer–Martin tensor-tensor product (`tProd`), and the orthogonal tensor group `O(m, m, p)`
(`IsOrthogonalTensor`, `OrthogonalTensorGroup`).

## Main declarations

* `Papers.arxiv_2104_05329.Tensor3`, `Papers.arxiv_2104_05329.frontalSlice`,
  `Papers.arxiv_2104_05329.frontalSliceLinearEquiv`, `Papers.arxiv_2104_05329.diagTube`:
  third-order real tensor space `T(m, n, p)`, frontal slices, linear isomorphism with slice tuples,
  and diagonal tubes.
* `Papers.arxiv_2104_05329.IsFDiagonal`, `Papers.arxiv_2104_05329.fDiagonalSubmodule`,
  `Papers.arxiv_2104_05329.ofDiagTube`,
  `Papers.arxiv_2104_05329.isFDiagonal_iff_forall_exists_rectDiagMatrix`:
  f-diagonal tensors `F(m, n, p)`, linear subspace structure, and rectangular diagonal slice
  characterization.
* `Papers.arxiv_2104_05329.bcirc`, `Papers.arxiv_2104_05329.invBcirc`,
  `Papers.arxiv_2104_05329.IsBlockSymmetric`,
  `Papers.arxiv_2104_05329.isBlockSymmetric_iff_frontalSlice_neg`,
  `Papers.arxiv_2104_05329.isBlockSymmetric_iff_bcirc_comm`:
  block-circulant matricization, inverse extraction, and third-mode block symmetry.
* `Papers.arxiv_2104_05329.tTranspose`, `Papers.arxiv_2104_05329.identityTensor`,
  `Papers.arxiv_2104_05329.unfold`, `Papers.arxiv_2104_05329.fold`,
  `Papers.arxiv_2104_05329.unfoldLinearEquiv`, `Papers.arxiv_2104_05329.tProd`:
  tensor transpose, identity tensor, mode-unfolding/folding, and associative T-product algebra.
* `Papers.arxiv_2104_05329.IsOrthogonalTensor`,
  `Papers.arxiv_2104_05329.isOrthogonalTensor_iff_bcirc_mem_orthogonalGroup`,
  `Papers.arxiv_2104_05329.OrthogonalTensorGroup`,
  `Papers.arxiv_2104_05329.cyclicShiftOrthogonal22`:
  orthogonal tensors `O(m, m, p)`, isomorphism criteria via `Matrix.orthogonalGroup`, explicit
  `Group` structure, and concrete non-identity orthogonal tensor witnesses.

## Source correspondence

Corresponds to `LLOQnew.tex` (`arXiv:2104.05329v3`), Section 2
("Preliminaries", lines 153–184):
* Lines 156–157 (`T(m, n, p)`, frontal slices `A^{(k)}`, entries `A(i, j, k)`): `Tensor3`,
  `frontalSlice`, `frontalSliceLinearEquiv`, `diagTube`.
* Line 159 (`F(m, n, p)` f-diagonal tensors as a linear space): `IsFDiagonal`,
  `fDiagonalSubmodule`, `isFDiagonal_iff_forall_exists_rectDiagMatrix`.
* Lines 161–170 (`bcirc`, `bcirc⁻¹`, block-symmetric condition `A^{(k)} = A^{(p-k+2)}`):
  `bcirc`, `invBcirc`, `invBcirc_bcirc`, `bcirc_invBcirc_of_isBlockCirculant`,
  `IsBlockSymmetric`, `isBlockSymmetric_iff_frontalSlice_neg`, `isBlockSymmetric_iff_bcirc_comm`.
* Lines 171–181 (`Aᵀ`, `I_{nnp}`, `unfold`, `fold`, T-product `A * B`): `tTranspose`,
  `identityTensor`, `unfold`, `fold`, `tProd`, `bcirc_tProd`, `tProd_assoc`.
* Line 183 (`O(m, m, p)` orthogonal tensors and group structure under T-product):
  `IsOrthogonalTensor`, `OrthogonalTensorGroup`, `cyclicShiftOrthogonal22`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_05329

open scoped BigOperators Matrix

/-! ### 1. Third-order real tensor space `T(m, n, p)` -/

/-- The real linear space `T(m, n, p)` of third-order `m × n × p` real tensors, represented by
0-indexed entry lookup `Fin m → Fin n → Fin p → ℝ`. -/
abbrev Tensor3 (m n p : ℕ) : Type := Matrix.TProduct.Tensor3 m n p ℝ

/-- The `k`-th frontal slice `A(:, :, k)` of a third-order tensor `A : Tensor3 m n p` as an
`m × n` real matrix. -/
abbrev frontalSlice {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.TProduct.frontalSlice A k

theorem frontalSlice_def {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    frontalSlice A k = Matrix.of fun i j ↦ A i j k := rfl

theorem frontalSlice_apply {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) (i : Fin m) (j : Fin n) :
    frontalSlice A k i j = A i j k :=
  Matrix.TProduct.frontalSlice_apply A k i j

theorem frontalSlice_zero {m n p : ℕ} (k : Fin p) :
    frontalSlice (0 : Tensor3 m n p) k = 0 :=
  Matrix.TProduct.frontalSlice_zero k

theorem frontalSlice_add {m n p : ℕ} (A B : Tensor3 m n p) (k : Fin p) :
    frontalSlice (A + B) k = frontalSlice A k + frontalSlice B k :=
  Matrix.TProduct.frontalSlice_add A B k

theorem frontalSlice_neg {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    frontalSlice (-A) k = -frontalSlice A k :=
  Matrix.TProduct.frontalSlice_neg A k

theorem frontalSlice_sub {m n p : ℕ} (A B : Tensor3 m n p) (k : Fin p) :
    frontalSlice (A - B) k = frontalSlice A k - frontalSlice B k :=
  Matrix.TProduct.frontalSlice_sub A B k

theorem frontalSlice_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) (k : Fin p) :
    frontalSlice (c • A) k = c • frontalSlice A k :=
  Matrix.TProduct.frontalSlice_smul c A k

/-- Two third-order tensors are equal if and only if all of their frontal slices coincide. -/
theorem frontalSlice_ext_iff {m n p : ℕ} {A B : Tensor3 m n p} :
    A = B ↔ ∀ k : Fin p, frontalSlice A k = frontalSlice B k :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ funext fun i ↦ funext fun j ↦ funext fun k ↦ by
    simpa using congrFun (congrFun (h k) i) j⟩

/-- Linear isomorphism identifying `Tensor3 m n p` with `Fin p`-indexed tuples of `m × n` real
frontal-slice matrices. -/
def frontalSliceLinearEquiv (m n p : ℕ) :
    Tensor3 m n p ≃ₗ[ℝ] (Fin p → Matrix (Fin m) (Fin n) ℝ) where
  toFun := frontalSlice
  invFun F i j k := F k i j
  map_add' := by intro _ _; rfl
  map_smul' := by intro _ _; rfl
  left_inv := by intro _; rfl
  right_inv := by intro F; ext k i j; rfl

@[simp]
theorem frontalSliceLinearEquiv_apply {m n p : ℕ} (A : Tensor3 m n p) :
    frontalSliceLinearEquiv m n p A = frontalSlice A := rfl

@[simp]
theorem frontalSliceLinearEquiv_symm_apply {m n p : ℕ}
    (F : Fin p → Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) (k : Fin p) :
    (frontalSliceLinearEquiv m n p).symm F i j k = F k i j := rfl

/-- The `i`-th diagonal tube `k ↦ A(i, i, k)` (`i : Fin (min m n)`) of a third-order tensor `A`. -/
def diagTube {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) : ℝ :=
  A (Fin.castLE (Nat.min_le_left m n) i) (Fin.castLE (Nat.min_le_right m n) i) k

theorem diagTube_def {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    diagTube A i k =
      A (Fin.castLE (Nat.min_le_left m n) i) (Fin.castLE (Nat.min_le_right m n) i) k := rfl

@[simp, grind =]
theorem diagTube_apply {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    diagTube A i k =
      A (Fin.castLE (Nat.min_le_left m n) i) (Fin.castLE (Nat.min_le_right m n) i) k := rfl

theorem diagTube_zero {m n p : ℕ} (i : Fin (min m n)) (k : Fin p) :
    diagTube (0 : Tensor3 m n p) i k = 0 := rfl

theorem diagTube_add {m n p : ℕ} (A B : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    diagTube (A + B) i k = diagTube A i k + diagTube B i k := rfl

theorem diagTube_neg {m n p : ℕ} (A : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    diagTube (-A) i k = -diagTube A i k := rfl

theorem diagTube_sub {m n p : ℕ} (A B : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    diagTube (A - B) i k = diagTube A i k - diagTube B i k := rfl

theorem diagTube_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    diagTube (c • A) i k = c * diagTube A i k := rfl

/-! ### 2. f-Diagonal tensors `F(m, n, p)` -/

/-- A third-order tensor `A : Tensor3 m n p` is **f-diagonal** (`A ∈ F(m, n, p)`) if every frontal
slice `frontalSlice A k` vanishes off the main rectangular diagonal `(i : ℕ) = (j : ℕ)`. -/
abbrev IsFDiagonal {m n p : ℕ} (A : Tensor3 m n p) : Prop :=
  Matrix.TProduct.IsFDiagonal A

theorem isFDiagonal_def {m n p : ℕ} (A : Tensor3 m n p) :
    IsFDiagonal A ↔
      ∀ (k : Fin p) (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → frontalSlice A k i j = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isFDiagonal_iff {m n p : ℕ} {A : Tensor3 m n p} :
    IsFDiagonal A ↔
      ∀ (k : Fin p) (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → A i j k = 0 :=
  Iff.rfl

/-- Off-diagonal entries of an f-diagonal tensor vanish in every frontal slice. -/
theorem IsFDiagonal.apply_eq_zero_of_ne {m n p : ℕ} {A : Tensor3 m n p} (hA : IsFDiagonal A)
    {i : Fin m} {j : Fin n} (k : Fin p) (hij : (i : ℕ) ≠ (j : ℕ)) :
    A i j k = 0 :=
  hA k i j hij

theorem isFDiagonal_zero {m n p : ℕ} : IsFDiagonal (0 : Tensor3 m n p) :=
  fun _ _ _ _ ↦ rfl

theorem IsFDiagonal.add {m n p : ℕ} {A B : Tensor3 m n p}
    (hA : IsFDiagonal A) (hB : IsFDiagonal B) :
    IsFDiagonal (A + B) := fun k i j hij ↦ by
  simp [hA.apply_eq_zero_of_ne k hij, hB.apply_eq_zero_of_ne k hij]

theorem IsFDiagonal.neg {m n p : ℕ} {A : Tensor3 m n p} (hA : IsFDiagonal A) :
    IsFDiagonal (-A) := fun k i j hij ↦ by simp [hA.apply_eq_zero_of_ne k hij]

theorem IsFDiagonal.sub {m n p : ℕ} {A B : Tensor3 m n p}
    (hA : IsFDiagonal A) (hB : IsFDiagonal B) :
    IsFDiagonal (A - B) := fun k i j hij ↦ by
  simp [hA.apply_eq_zero_of_ne k hij, hB.apply_eq_zero_of_ne k hij]

theorem IsFDiagonal.smul {m n p : ℕ} (c : ℝ) {A : Tensor3 m n p} (hA : IsFDiagonal A) :
    IsFDiagonal (c • A) := fun k i j hij ↦ by simp [hA.apply_eq_zero_of_ne k hij]

/-- Every frontal slice of an f-diagonal tensor equals the rectangular diagonal matrix generated by
its diagonal tube. -/
theorem IsFDiagonal.frontalSlice_eq_rectDiagMatrix {m n p : ℕ} {A : Tensor3 m n p}
    (hA : IsFDiagonal A) (k : Fin p) :
    frontalSlice A k = Matrix.rectDiagMatrix (fun i ↦ diagTube A i k) := by
  ext i j
  rw [frontalSlice_apply, Matrix.rectDiagMatrix_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [dite_eq_left hij, diagTube_apply]
    have hi : Fin.castLE (Nat.min_le_left m n) ⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ = i :=
      Fin.ext rfl
    have hj : Fin.castLE (Nat.min_le_right m n) ⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ = j :=
      Fin.ext hij
    rw [hi, hj]
  · rw [dite_eq_right hij]
    exact hA.apply_eq_zero_of_ne k hij

/-- A tensor is f-diagonal if and only if each frontal slice is of the form
`Matrix.rectDiagMatrix d` for some diagonal vector `d : Fin (min m n) → ℝ`. -/
theorem isFDiagonal_iff_forall_exists_rectDiagMatrix {m n p : ℕ} {A : Tensor3 m n p} :
    IsFDiagonal A ↔
      ∀ k : Fin p, ∃ d : Fin (min m n) → ℝ, frontalSlice A k = Matrix.rectDiagMatrix d :=
  ⟨fun hA k ↦ ⟨fun i ↦ diagTube A i k, hA.frontalSlice_eq_rectDiagMatrix k⟩,
   fun h k i j hij ↦ by
     obtain ⟨d, hd⟩ := h k
     have hijk := congrFun (congrFun hd i) j
     simpa [Matrix.rectDiagMatrix_apply, dite_eq_right hij] using hijk⟩

/-- Construct an f-diagonal tensor `Tensor3 m n p` from its diagonal tubes
`d : Fin (min m n) → Fin p → ℝ`. -/
def ofDiagTube {m n p : ℕ} (d : Fin (min m n) → Fin p → ℝ) : Tensor3 m n p :=
  fun i j k ↦ Matrix.rectDiagMatrix (fun r ↦ d r k) i j

theorem ofDiagTube_def {m n p : ℕ} (d : Fin (min m n) → Fin p → ℝ) :
    ofDiagTube d = fun i j k ↦ Matrix.rectDiagMatrix (fun r ↦ d r k) i j := rfl

@[simp, grind =]
theorem ofDiagTube_apply {m n p : ℕ} (d : Fin (min m n) → Fin p → ℝ)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    ofDiagTube d i j k = Matrix.rectDiagMatrix (fun r ↦ d r k) i j := rfl

@[simp]
theorem frontalSlice_ofDiagTube {m n p : ℕ} (d : Fin (min m n) → Fin p → ℝ) (k : Fin p) :
    frontalSlice (ofDiagTube d) k = Matrix.rectDiagMatrix (fun r ↦ d r k) := by
  ext i j; rfl

theorem diagTube_ofDiagTube {m n p : ℕ} (d : Fin (min m n) → Fin p → ℝ)
    (i : Fin (min m n)) (k : Fin p) :
    diagTube (ofDiagTube d) i k = d i k := by
  simp

theorem isFDiagonal_ofDiagTube {m n p : ℕ} (d : Fin (min m n) → Fin p → ℝ) :
    IsFDiagonal (ofDiagTube d) :=
  isFDiagonal_iff_forall_exists_rectDiagMatrix.mpr fun k ↦
    ⟨fun r ↦ d r k, frontalSlice_ofDiagTube d k⟩

theorem IsFDiagonal.ofDiagTube_diagTube {m n p : ℕ} {A : Tensor3 m n p} (hA : IsFDiagonal A) :
    ofDiagTube (diagTube A) = A := by
  rw [frontalSlice_ext_iff]
  intro k
  rw [frontalSlice_ofDiagTube, hA.frontalSlice_eq_rectDiagMatrix k]

/-- The real linear subspace `F(m, n, p) ≤ T(m, n, p)` of f-diagonal third-order tensors. -/
def fDiagonalSubmodule (m n p : ℕ) : Submodule ℝ (Tensor3 m n p) where
  carrier := { A | IsFDiagonal A }
  zero_mem' := by exact isFDiagonal_zero
  add_mem' := by intro _ _ hA hB; exact hA.add hB
  smul_mem' := by intro c _ hA; exact hA.smul c

@[simp, grind =]
theorem mem_fDiagonalSubmodule_iff {m n p : ℕ} {A : Tensor3 m n p} :
    A ∈ fDiagonalSubmodule m n p ↔ IsFDiagonal A :=
  Iff.rfl

/-! ### 3. Block circulant operator `bcirc`, inverse `invBcirc`, and block symmetry -/

/-- The `mp × np` block-circulant matrix `bcirc(A)` generated by the frontal slices of
`A : Tensor3 m n p` as its zero-th block column. -/
def bcirc {m n p : ℕ} (A : Tensor3 m n p) : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ :=
  Matrix.blockCirculant (frontalSlice A)

/-- Left inverse `bcirc⁻¹` extracting a third-order tensor `Tensor3 m n p` from the zero-th block
column of a `p × p` block matrix (`[NeZero p]`). -/
def invBcirc {m n p : ℕ} [NeZero p] (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    Tensor3 m n p :=
  fun i j k ↦ M (k, i) (0, j)

theorem bcirc_def {m n p : ℕ} (A : Tensor3 m n p) :
    bcirc A = Matrix.blockCirculant (frontalSlice A) := rfl

@[simp, grind =]
theorem bcirc_apply {m n p : ℕ} (A : Tensor3 m n p) (r c : Fin p) (i : Fin m) (j : Fin n) :
    bcirc A (r, i) (c, j) = A i j (r - c) := rfl

theorem invBcirc_def {m n p : ℕ} [NeZero p] (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    invBcirc M = fun i j k ↦ M (k, i) (0, j) := rfl

@[simp, grind =]
theorem invBcirc_apply {m n p : ℕ} [NeZero p] (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    invBcirc M i j k = M (k, i) (0, j) := rfl

@[simp, grind =]
theorem invBcirc_bcirc {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    invBcirc (bcirc A) = A := by
  ext i j k; simp

theorem isBlockCirculant_bcirc {m n p : ℕ} (A : Tensor3 m n p) :
    Matrix.IsBlockCirculant (bcirc A) :=
  Matrix.isBlockCirculant_blockCirculant (frontalSlice A)

/-- On block-circulant matrices (`[NeZero p]`), `bcirc ∘ invBcirc` is the identity. -/
theorem bcirc_invBcirc_of_isBlockCirculant {m n p : ℕ} [NeZero p]
    {M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ} (hM : Matrix.IsBlockCirculant M) :
    bcirc (invBcirc M) = M :=
  (Matrix.eq_blockCirculant_of_isBlockCirculant hM).symm

/-- `bcirc` is injective whenever `p ≠ 0`. -/
theorem bcirc_injective {m n p : ℕ} [NeZero p] :
    Function.Injective (bcirc : Tensor3 m n p → Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :=
  fun A B h ↦ by rw [← invBcirc_bcirc A, ← invBcirc_bcirc B, h]

@[simp]
theorem bcirc_inj {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p} :
    bcirc A = bcirc B ↔ A = B :=
  bcirc_injective.eq_iff

@[simp]
theorem bcirc_zero {m n p : ℕ} : bcirc (0 : Tensor3 m n p) = 0 := rfl

theorem bcirc_add {m n p : ℕ} (A B : Tensor3 m n p) : bcirc (A + B) = bcirc A + bcirc B := rfl

theorem bcirc_neg {m n p : ℕ} (A : Tensor3 m n p) : bcirc (-A) = -bcirc A := rfl

theorem bcirc_sub {m n p : ℕ} (A B : Tensor3 m n p) : bcirc (A - B) = bcirc A - bcirc B := rfl

theorem bcirc_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) : bcirc (c • A) = c • bcirc A := rfl

@[simp]
theorem invBcirc_zero {m n p : ℕ} [NeZero p] :
    invBcirc (0 : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) = 0 := rfl

theorem invBcirc_add {m n p : ℕ} [NeZero p] (M N : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    invBcirc (M + N) = invBcirc M + invBcirc N := rfl

theorem invBcirc_neg {m n p : ℕ} [NeZero p] (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    invBcirc (-M) = -invBcirc M := rfl

theorem invBcirc_sub {m n p : ℕ} [NeZero p] (M N : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    invBcirc (M - N) = invBcirc M - invBcirc N := rfl

theorem invBcirc_smul {m n p : ℕ} [NeZero p] (c : ℝ)
    (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    invBcirc (c • M) = c • invBcirc M := rfl

private lemma fin_neg_sub_eq {p : ℕ} (r c : Fin p) : -(r - c) = c - r := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact r.elim0
  · have : NeZero p := ⟨hp.ne'⟩; exact neg_sub r c

private lemma fin_neg_eq_sub {p : ℕ} {k : Fin p} (hk : 1 ≤ (k : ℕ)) :
    -k = ⟨p - k, by have := k.isLt; omega⟩ := by
  apply Fin.ext
  rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by have := k.isLt; omega)]

/-- A third-order tensor `A : Tensor3 m n p` is **block symmetric** (symmetric in the sense of
blocks for `bcirc A`, or third-mode symmetric) if `frontalSlice A k = frontalSlice A (p - k)` for
all `1 ≤ k ≤ (p - 1) / 2` (matching 1-indexed `A^{(k')} = A^{(p - k' + 2)}` for
`k' = 2, …, 1 + ⌊(p - 1)/2⌋`). -/
def IsBlockSymmetric {m n p : ℕ} (A : Tensor3 m n p) : Prop :=
  ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ (p - 1) / 2),
    frontalSlice A ⟨k, by omega⟩ = frontalSlice A ⟨p - k, by omega⟩

theorem isBlockSymmetric_def {m n p : ℕ} (A : Tensor3 m n p) :
    IsBlockSymmetric A ↔
      ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ (p - 1) / 2),
        frontalSlice A ⟨k, by omega⟩ = frontalSlice A ⟨p - k, by omega⟩ :=
  Iff.rfl

@[simp, grind =]
theorem isBlockSymmetric_iff {m n p : ℕ} {A : Tensor3 m n p} :
    IsBlockSymmetric A ↔
      ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ (p - 1) / 2),
        frontalSlice A ⟨k, by omega⟩ = frontalSlice A ⟨p - k, by omega⟩ :=
  Iff.rfl

/-- Block symmetry is equivalent to invariance of frontal slices under modular negation `k ↦ -k` on
`Fin p`. -/
theorem isBlockSymmetric_iff_frontalSlice_neg {m n p : ℕ} {A : Tensor3 m n p} :
    IsBlockSymmetric A ↔ ∀ k : Fin p, frontalSlice A k = frontalSlice A (-k) := by
  constructor
  · intro hA k
    have hklt := k.isLt
    by_cases hk0 : (k : ℕ) = 0
    · have hneg0 : -k = k := by
        apply Fin.ext; rw [Fin.val_neg' k, hk0, Nat.sub_zero, Nat.mod_self]
      rw [hneg0]
    · have hk1 : 1 ≤ (k : ℕ) := by omega
      rw [fin_neg_eq_sub hk1]
      rcases lt_trichotomy (2 * (k : ℕ)) p with hlt | heq | hgt
      · exact hA k hk1 (by omega)
      · congr 1; apply Fin.ext; dsimp; omega
      · have hsym := hA (p - k) (by omega) (by omega)
        have hsub : (⟨p - (p - (k : ℕ)), by omega⟩ : Fin p) = k := by
          apply Fin.ext; dsimp; omega
        rw [hsub] at hsym
        exact hsym.symm
  · intro h k hk₁ hk₂
    have hklt : k < p := by omega
    have hfin := h ⟨k, hklt⟩
    rwa [fin_neg_eq_sub (k := ⟨k, hklt⟩) hk₁] at hfin

/-- Block symmetry is equivalent to block-level symmetry
`bcirc A (r, i) (c, j) = bcirc A (c, i) (r, j)` across all block indices `r, c : Fin p`. -/
theorem isBlockSymmetric_iff_bcirc_comm {m n p : ℕ} {A : Tensor3 m n p} :
    IsBlockSymmetric A ↔
      ∀ (r c : Fin p) (i : Fin m) (j : Fin n),
        bcirc A (r, i) (c, j) = bcirc A (c, i) (r, j) := by
  rw [isBlockSymmetric_iff_frontalSlice_neg]
  constructor
  · intro h r c i j
    have hrc := congrFun (congrFun (h (r - c)) i) j
    simpa only [frontalSlice_apply, bcirc_apply, fin_neg_sub_eq] using hrc
  · intro h k
    have hp : NeZero p := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
    ext i j
    simpa [frontalSlice_apply, bcirc_apply] using h k 0 i j

/-- For an f-diagonal tensor, block symmetry is equivalent to third-mode symmetry of every diagonal
tube `diagTube S i`. -/
theorem IsFDiagonal.isBlockSymmetric_iff_diagTube {m n p : ℕ} {S : Tensor3 m n p}
    (hS : IsFDiagonal S) :
    IsBlockSymmetric S ↔
      ∀ (i : Fin (min m n)) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ (p - 1) / 2),
        diagTube S i ⟨k, by omega⟩ = diagTube S i ⟨p - k, by omega⟩ := by
  rw [isBlockSymmetric_iff]
  constructor
  · intro h i k hk₁ hk₂
    simpa [diagTube_def] using
      congrFun (congrFun (h k hk₁ hk₂) (Fin.castLE (Nat.min_le_left m n) i))
        (Fin.castLE (Nat.min_le_right m n) i)
  · intro h k hk₁ hk₂
    rw [hS.frontalSlice_eq_rectDiagMatrix ⟨k, by omega⟩,
      hS.frontalSlice_eq_rectDiagMatrix ⟨p - k, by omega⟩]
    congr 1; funext i; exact h i k hk₁ hk₂

/-- For an f-diagonal tensor, block symmetry is equivalent to negation invariance
`diagTube S i k = diagTube S i (-k)` of every diagonal tube. -/
theorem IsFDiagonal.isBlockSymmetric_iff_diagTube_neg {m n p : ℕ} {S : Tensor3 m n p}
    (hS : IsFDiagonal S) :
    IsBlockSymmetric S ↔
      ∀ (i : Fin (min m n)) (k : Fin p), diagTube S i k = diagTube S i (-k) := by
  rw [isBlockSymmetric_iff_frontalSlice_neg]
  constructor
  · intro h i k
    simpa [diagTube_def] using
      congrFun (congrFun (h k) (Fin.castLE (Nat.min_le_left m n) i))
        (Fin.castLE (Nat.min_le_right m n) i)
  · intro h k
    rw [hS.frontalSlice_eq_rectDiagMatrix k, hS.frontalSlice_eq_rectDiagMatrix (-k)]
    congr 1; funext i; exact h i k

/-! ### 4. Tensor transpose, identity tensor, `unfold`/`fold`, and T-product -/

/-- The Kilmer–Martin transpose `Aᵀ : Tensor3 n m p` of `A : Tensor3 m n p` (`[NeZero p]`),
satisfying `tTranspose A = invBcirc (bcirc A)ᵀ`. -/
abbrev tTranspose {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) : Tensor3 n m p :=
  Matrix.TProduct.tTranspose A

theorem tTranspose_def {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tTranspose A = invBcirc (bcirc A)ᵀ := by
  ext i j k
  simp

@[simp]
theorem bcirc_tTranspose {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    bcirc (tTranspose A) = (bcirc A)ᵀ := by
  rw [tTranspose_def]
  exact bcirc_invBcirc_of_isBlockCirculant (isBlockCirculant_bcirc A).transpose

theorem tTranspose_apply {m n p : ℕ} [NeZero p] (A : Tensor3 m n p)
    (i : Fin n) (j : Fin m) (k : Fin p) :
    tTranspose A i j k = A j i (-k) :=
  Matrix.TProduct.tTranspose_apply A i j k

theorem tTranspose_tTranspose {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tTranspose (tTranspose A) = A :=
  Matrix.TProduct.tTranspose_tTranspose A

/-- Frontal slice `k` of `tTranspose A` is the matrix transpose of frontal slice `-k` of `A`. -/
theorem frontalSlice_tTranspose {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) (k : Fin p) :
    frontalSlice (tTranspose A) k = (frontalSlice A (-k))ᵀ := by
  ext i j; simp

/-- Transpose of an f-diagonal tensor is f-diagonal. -/
theorem IsFDiagonal.tTranspose {m n p : ℕ} [NeZero p] {A : Tensor3 m n p} (hA : IsFDiagonal A) :
    IsFDiagonal (tTranspose A) := by
  rw [isFDiagonal_iff]
  intro k i j hij
  simp [hA.apply_eq_zero_of_ne (-k) hij.symm]

@[simp]
theorem tTranspose_zero {m n p : ℕ} [NeZero p] : tTranspose (0 : Tensor3 m n p) = 0 :=
  bcirc_injective (by simp)

theorem tTranspose_add {m n p : ℕ} [NeZero p] (A B : Tensor3 m n p) :
    tTranspose (A + B) = tTranspose A + tTranspose B :=
  bcirc_injective (by simp [bcirc_add])

theorem tTranspose_neg {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tTranspose (-A) = -tTranspose A :=
  bcirc_injective (by simp [bcirc_neg])

theorem tTranspose_sub {m n p : ℕ} [NeZero p] (A B : Tensor3 m n p) :
    tTranspose (A - B) = tTranspose A - tTranspose B :=
  bcirc_injective (by simp [bcirc_sub])

theorem tTranspose_smul {m n p : ℕ} [NeZero p] (c : ℝ) (A : Tensor3 m n p) :
    tTranspose (c • A) = c • tTranspose A :=
  bcirc_injective (by simp [bcirc_smul])

/-- The `n × n × p` identity tensor `I_{nnp}` (`[NeZero p]`), equal to `invBcirc 1` so that its
zero-th frontal slice is the `n × n` identity matrix and all remaining frontal slices vanish. -/
abbrev identityTensor (n p : ℕ) [NeZero p] : Tensor3 n n p :=
  Matrix.TProduct.tId n p

theorem identityTensor_def (n p : ℕ) [NeZero p] :
    identityTensor n p = invBcirc (1 : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ) := by
  ext i j k
  simp only [Matrix.TProduct.tId_apply, invBcirc_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

@[simp]
theorem bcirc_identityTensor (n p : ℕ) [NeZero p] :
    bcirc (identityTensor n p) = 1 := by
  rw [identityTensor_def]
  exact bcirc_invBcirc_of_isBlockCirculant Matrix.isBlockCirculant_one

theorem identityTensor_apply (n p : ℕ) [NeZero p] (i j : Fin n) (k : Fin p) :
    identityTensor n p i j k = if k = 0 ∧ i = j then 1 else 0 := by
  rw [identityTensor_def]
  simp [Matrix.one_apply, Prod.mk.injEq]

theorem frontalSlice_identityTensor_zero (n p : ℕ) [NeZero p] :
    frontalSlice (identityTensor n p) 0 = 1 := by
  simp

theorem frontalSlice_identityTensor_ne_zero (n p : ℕ) [NeZero p] {k : Fin p} (hk : k ≠ 0) :
    frontalSlice (identityTensor n p) k = 0 := by
  simp [hk]

theorem isFDiagonal_identityTensor (n p : ℕ) [NeZero p] :
    IsFDiagonal (identityTensor n p) := by
  rw [isFDiagonal_iff]
  intro k i j hij
  rw [identityTensor_apply, ite_eq_right_iff]
  rintro ⟨_, rfl⟩
  exact absurd rfl hij

theorem tTranspose_identityTensor (n p : ℕ) [NeZero p] :
    tTranspose (identityTensor n p) = identityTensor n p :=
  Matrix.TProduct.tTranspose_tId

/-- Block-column matricization `unfold(A) ∈ ℝ^{(p × m) × n}` stacking the frontal slices of
`A : Tensor3 m n p`. -/
def unfold {m n p : ℕ} (A : Tensor3 m n p) : Matrix (Fin p × Fin m) (Fin n) ℝ :=
  Matrix.of fun x j ↦ A x.2 j x.1

/-- Inverse folding operator `fold : ℝ^{(p × m) × n} → Tensor3 m n p` recovering a third-order
tensor from its stacked frontal-slice matrix. -/
def fold {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ) : Tensor3 m n p :=
  fun i j k ↦ M (k, i) j

theorem unfold_def {m n p : ℕ} (A : Tensor3 m n p) :
    unfold A = Matrix.of fun x j ↦ A x.2 j x.1 := rfl

theorem fold_def {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    fold M = fun i j k ↦ M (k, i) j := rfl

@[simp, grind =]
theorem unfold_apply {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) (i : Fin m) (j : Fin n) :
    unfold A (k, i) j = A i j k := rfl

@[simp, grind =]
theorem fold_apply {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    fold M i j k = M (k, i) j := rfl

@[simp, grind =]
theorem fold_unfold {m n p : ℕ} (A : Tensor3 m n p) : fold (unfold A) = A := rfl

@[simp, grind =]
theorem unfold_fold {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    unfold (fold M) = M := by
  ext ⟨k, i⟩ j; rfl

@[simp]
theorem unfold_zero {m n p : ℕ} : unfold (0 : Tensor3 m n p) = 0 := rfl

theorem unfold_add {m n p : ℕ} (A B : Tensor3 m n p) : unfold (A + B) = unfold A + unfold B := rfl

theorem unfold_neg {m n p : ℕ} (A : Tensor3 m n p) : unfold (-A) = -unfold A := rfl

theorem unfold_sub {m n p : ℕ} (A B : Tensor3 m n p) : unfold (A - B) = unfold A - unfold B := rfl

theorem unfold_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) : unfold (c • A) = c • unfold A := rfl

@[simp]
theorem fold_zero {m n p : ℕ} : fold (0 : Matrix (Fin p × Fin m) (Fin n) ℝ) = 0 := rfl

theorem fold_add {m n p : ℕ} (M N : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    fold (M + N) = fold M + fold N := rfl

theorem fold_neg {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    fold (-M) = -fold M := rfl

theorem fold_sub {m n p : ℕ} (M N : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    fold (M - N) = fold M - fold N := rfl

theorem fold_smul {m n p : ℕ} (c : ℝ) (M : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    fold (c • M) = c • fold M := rfl

/-- Linear isomorphism between `Tensor3 m n p` and `Matrix (Fin p × Fin m) (Fin n) ℝ` given by
`unfold` and `fold`. -/
def unfoldLinearEquiv (m n p : ℕ) :
    Tensor3 m n p ≃ₗ[ℝ] Matrix (Fin p × Fin m) (Fin n) ℝ where
  toFun := unfold
  invFun := fold
  map_add' := by intro _ _; rfl
  map_smul' := by intro _ _; rfl
  left_inv := fold_unfold
  right_inv := unfold_fold

@[simp]
theorem unfoldLinearEquiv_apply {m n p : ℕ} (A : Tensor3 m n p) :
    unfoldLinearEquiv m n p A = unfold A := rfl

@[simp]
theorem unfoldLinearEquiv_symm_apply {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    (unfoldLinearEquiv m n p).symm M = fold M := rfl

/-- The Kilmer–Martin tensor-tensor product (T-product) `A * B : Tensor3 m n p` of
`A : Tensor3 m s p` and `B : Tensor3 s n p`, satisfying `tProd A B = fold (bcirc A * unfold B)`. -/
abbrev tProd {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p) : Tensor3 m n p :=
  Matrix.TProduct.tMul A B

theorem tProd_def {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd A B = fold (bcirc A * unfold B) := by
  ext i j k
  change Matrix.TProduct.tMul A B i j k = fold (bcirc A * unfold B) i j k
  rw [Matrix.TProduct.tMul_apply, fold_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun m ↦ ?_
  simp

@[simp]
theorem unfold_tProd {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p) :
    unfold (tProd A B) = bcirc A * unfold B := by
  rw [tProd_def, unfold_fold]

/-- Circular matrix-convolution formula for the frontal slices of `tProd A B`. -/
theorem frontalSlice_tProd {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p)
    (k : Fin p) :
    frontalSlice (tProd A B) k = ∑ l : Fin p, frontalSlice A (k - l) * frontalSlice B l := by
  ext i j
  simp [tProd_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

@[simp]
theorem bcirc_tProd {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p) :
    bcirc (tProd A B) = bcirc A * bcirc B := by
  rw [bcirc_def, bcirc_def, bcirc_def, Matrix.blockCirculant_mul]
  congr 1; funext k; exact frontalSlice_tProd A B k

/-- Associativity of the T-product across compatible tensor dimensions. -/
theorem tProd_assoc {m r s n p : ℕ} [NeZero p]
    (A : Tensor3 m r p) (B : Tensor3 r s p) (C : Tensor3 s n p) :
    tProd (tProd A B) C = tProd A (tProd B C) :=
  Matrix.TProduct.tMul_assoc A B C

theorem identityTensor_tProd {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tProd (identityTensor m p) A = A :=
  Matrix.TProduct.tId_tMul A

theorem tProd_identityTensor {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    tProd A (identityTensor n p) = A :=
  Matrix.TProduct.tMul_tId A

@[simp]
theorem tProd_zero {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) :
    tProd A (0 : Tensor3 s n p) = 0 := by
  rw [tProd_def, unfold_zero, Matrix.mul_zero, fold_zero]

@[simp]
theorem zero_tProd {m s n p : ℕ} [NeZero p] (B : Tensor3 s n p) :
    tProd (0 : Tensor3 m s p) B = 0 := by
  rw [tProd_def, bcirc_zero, Matrix.zero_mul, fold_zero]

theorem tProd_add {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B C : Tensor3 s n p) :
    tProd A (B + C) = tProd A B + tProd A C := by
  rw [tProd_def, unfold_add, Matrix.mul_add, fold_add, ← tProd_def, ← tProd_def]

theorem add_tProd {m s n p : ℕ} [NeZero p] (A B : Tensor3 m s p) (C : Tensor3 s n p) :
    tProd (A + B) C = tProd A C + tProd B C := by
  rw [tProd_def, bcirc_add, Matrix.add_mul, fold_add, ← tProd_def, ← tProd_def]

theorem tProd_neg {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd A (-B) = -tProd A B := by
  rw [tProd_def, unfold_neg, Matrix.mul_neg, fold_neg, ← tProd_def]

theorem neg_tProd {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd (-A) B = -tProd A B := by
  rw [tProd_def, bcirc_neg, Matrix.neg_mul, fold_neg, ← tProd_def]

theorem tProd_sub {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B C : Tensor3 s n p) :
    tProd A (B - C) = tProd A B - tProd A C :=
  Matrix.TProduct.tMul_sub A B C

theorem sub_tProd {m s n p : ℕ} [NeZero p] (A B : Tensor3 m s p) (C : Tensor3 s n p) :
    tProd (A - B) C = tProd A C - tProd B C :=
  Matrix.TProduct.sub_tMul A B C

theorem tProd_smul {m s n p : ℕ} [NeZero p] (c : ℝ) (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd A (c • B) = c • tProd A B := by
  rw [tProd_def, unfold_smul, Matrix.mul_smul, fold_smul, ← tProd_def]

theorem smul_tProd {m s n p : ℕ} [NeZero p] (c : ℝ) (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd (c • A) B = c • tProd A B := by
  rw [tProd_def, bcirc_smul, Matrix.smul_mul, fold_smul, ← tProd_def]

/-- Tensor transpose reverses the order of a T-product (`(A * B)ᵀ = Bᵀ * Aᵀ`). -/
theorem tTranspose_tProd {m s n p : ℕ} [NeZero p] (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tTranspose (tProd A B) = tProd (tTranspose B) (tTranspose A) :=
  Matrix.TProduct.tTranspose_tMul A B

/-! ### 5. Orthogonal tensors `O(m, m, p)` and group structure -/

/-- A square-slice tensor `U : Tensor3 m m p` (`[NeZero p]`) is **orthogonal** (`U ∈ O(m, m, p)`)
if `Uᵀ * U = I_{mmp}` and `U * Uᵀ = I_{mmp}` with respect to the T-product. -/
abbrev IsOrthogonalTensor {m p : ℕ} [NeZero p] (U : Tensor3 m m p) : Prop :=
  Matrix.TProduct.IsOrthogonalTensor U

theorem isOrthogonalTensor_def {m p : ℕ} [NeZero p] (U : Tensor3 m m p) :
    IsOrthogonalTensor U ↔
      tProd U (tTranspose U) = identityTensor m p ∧
        tProd (tTranspose U) U = identityTensor m p :=
  and_comm

@[simp, grind =]
theorem isOrthogonalTensor_iff {m p : ℕ} [NeZero p] {U : Tensor3 m m p} :
    IsOrthogonalTensor U ↔
      tProd U (tTranspose U) = identityTensor m p ∧
        tProd (tTranspose U) U = identityTensor m p :=
  and_comm

theorem IsOrthogonalTensor.tProd_tTranspose_self {m p : ℕ} [NeZero p] {U : Tensor3 m m p}
    (hU : IsOrthogonalTensor U) :
    tProd U (tTranspose U) = identityTensor m p :=
  hU.2

theorem IsOrthogonalTensor.tTranspose_tProd_self {m p : ℕ} [NeZero p] {U : Tensor3 m m p}
    (hU : IsOrthogonalTensor U) :
    tProd (tTranspose U) U = identityTensor m p :=
  hU.1

theorem IsOrthogonalTensor.tTranspose_tProd_cancel_left {m n p : ℕ} [NeZero p]
    {U : Tensor3 m m p} (hU : IsOrthogonalTensor U) (A : Tensor3 m n p) :
    tProd (tTranspose U) (tProd U A) = A := by
  rw [← tProd_assoc, hU.tTranspose_tProd_self, identityTensor_tProd]

theorem IsOrthogonalTensor.tProd_tTranspose_cancel_left {m n p : ℕ} [NeZero p]
    {U : Tensor3 m m p} (hU : IsOrthogonalTensor U) (A : Tensor3 m n p) :
    tProd U (tProd (tTranspose U) A) = A := by
  rw [← tProd_assoc, hU.tProd_tTranspose_self, identityTensor_tProd]

theorem IsOrthogonalTensor.tProd_tTranspose_cancel_right {m n p : ℕ} [NeZero p]
    {V : Tensor3 n n p} (hV : IsOrthogonalTensor V) (A : Tensor3 m n p) :
    tProd (tProd A V) (tTranspose V) = A := by
  rw [tProd_assoc, hV.tProd_tTranspose_self, tProd_identityTensor]

theorem IsOrthogonalTensor.tTranspose_tProd_cancel_right {m n p : ℕ} [NeZero p]
    {V : Tensor3 n n p} (hV : IsOrthogonalTensor V) (A : Tensor3 m n p) :
    tProd (tProd A (tTranspose V)) V = A := by
  rw [tProd_assoc, hV.tTranspose_tProd_self, tProd_identityTensor]

/-- A tensor `U : Tensor3 m m p` is orthogonal if and only if its block-circulant matrix `bcirc U`
belongs to the real matrix orthogonal group `Matrix.orthogonalGroup (Fin p × Fin m) ℝ`. -/
theorem isOrthogonalTensor_iff_bcirc_mem_orthogonalGroup {m p : ℕ} [NeZero p]
    {U : Tensor3 m m p} :
    IsOrthogonalTensor U ↔ bcirc U ∈ Matrix.orthogonalGroup (Fin p × Fin m) ℝ := by
  rw [isOrthogonalTensor_iff]
  constructor
  · rintro ⟨h1, _⟩
    rw [Matrix.mem_orthogonalGroup_iff, ← bcirc_tTranspose, ← bcirc_tProd, h1,
      bcirc_identityTensor]
  · intro h
    have h1 : bcirc U * (bcirc U)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp h
    have h2 : (bcirc U)ᵀ * bcirc U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp h
    exact ⟨bcirc_injective (by simpa using h1), bcirc_injective (by simpa using h2)⟩

theorem isOrthogonalTensor_identityTensor (m p : ℕ) [NeZero p] :
    IsOrthogonalTensor (identityTensor m p) := by
  simp

theorem IsOrthogonalTensor.tTranspose {m p : ℕ} [NeZero p] {U : Tensor3 m m p}
    (hU : IsOrthogonalTensor U) :
    IsOrthogonalTensor (tTranspose U) := by
  rw [isOrthogonalTensor_iff] at hU ⊢
  simpa using hU.symm

theorem IsOrthogonalTensor.tProd {m p : ℕ} [NeZero p] {U V : Tensor3 m m p}
    (hU : IsOrthogonalTensor U) (hV : IsOrthogonalTensor V) :
    IsOrthogonalTensor (tProd U V) := by
  rw [isOrthogonalTensor_iff_bcirc_mem_orthogonalGroup] at hU hV ⊢
  rw [bcirc_tProd]
  exact Submonoid.mul_mem _ hU hV

/-- The orthogonal tensor group `O(m, m, p)` as the subtype of `Tensor3 m m p` satisfying
`IsOrthogonalTensor`. -/
abbrev OrthogonalTensorGroup (m p : ℕ) [NeZero p] : Type :=
  { U : Tensor3 m m p // IsOrthogonalTensor U }

instance instOneOrthogonalTensorGroup (m p : ℕ) [NeZero p] : One (OrthogonalTensorGroup m p) where
  one := ⟨identityTensor m p, by exact isOrthogonalTensor_identityTensor m p⟩

instance instMulOrthogonalTensorGroup (m p : ℕ) [NeZero p] : Mul (OrthogonalTensorGroup m p) where
  mul U V := ⟨tProd U.1 V.1, by exact U.2.tProd V.2⟩

instance instInvOrthogonalTensorGroup (m p : ℕ) [NeZero p] : Inv (OrthogonalTensorGroup m p) where
  inv U := ⟨tTranspose U.1, by exact U.2.tTranspose⟩

instance instGroupOrthogonalTensorGroup (m p : ℕ) [NeZero p] :
    Group (OrthogonalTensorGroup m p) where
  mul_assoc U V W := Subtype.ext (tProd_assoc U.1 V.1 W.1)
  one_mul U := Subtype.ext (identityTensor_tProd U.1)
  mul_one U := Subtype.ext (tProd_identityTensor U.1)
  inv_mul_cancel U := Subtype.ext U.2.tTranspose_tProd_self

namespace OrthogonalTensorGroup

@[ext]
theorem ext {m p : ℕ} [NeZero p] {U V : OrthogonalTensorGroup m p}
    (h : (U : Tensor3 m m p) = (V : Tensor3 m m p)) : U = V :=
  Subtype.ext h

@[simp]
theorem coe_one (m p : ℕ) [NeZero p] :
    ((1 : OrthogonalTensorGroup m p) : Tensor3 m m p) = identityTensor m p := rfl

@[simp]
theorem coe_mul {m p : ℕ} [NeZero p] (U V : OrthogonalTensorGroup m p) :
    ((U * V : OrthogonalTensorGroup m p) : Tensor3 m m p) =
      tProd (U : Tensor3 m m p) (V : Tensor3 m m p) := rfl

@[simp]
theorem coe_inv {m p : ℕ} [NeZero p] (U : OrthogonalTensorGroup m p) :
    ((U⁻¹ : OrthogonalTensorGroup m p) : Tensor3 m m p) = tTranspose (U : Tensor3 m m p) := rfl

end OrthogonalTensorGroup

/-- Cyclic mode-3 shift tensor placing the `m × m` identity matrix in frontal slice `s : Fin p` and
zeros elsewhere. -/
def cyclicShiftTensor (m p : ℕ) (s : Fin p) : Tensor3 m m p :=
  fun i j k ↦ if k = s ∧ i = j then 1 else 0

/-- Every cyclic mode-3 shift tensor `cyclicShiftTensor m p s` is orthogonal. -/
theorem isOrthogonalTensor_cyclicShiftTensor (m p : ℕ) [NeZero p] (s : Fin p) :
    IsOrthogonalTensor (cyclicShiftTensor m p s) := by
  rw [isOrthogonalTensor_iff_bcirc_mem_orthogonalGroup, Matrix.mem_orthogonalGroup_iff]
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases h : (r₁, i₁) = (r₂, i₂)
  · cases h
    rw [ite_eq_left rfl, Finset.sum_eq_single (r₁ - s)]
    · rw [Finset.sum_eq_single i₁]
      · simp [cyclicShiftTensor]
      · intro j _ hj; simp [cyclicShiftTensor, Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · intro c _ hc
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : r₁ - c ≠ s := fun heq ↦ hc (by rw [← heq, sub_sub_self])
      simp [cyclicShiftTensor, hne]
    · intro hr; exact absurd (Finset.mem_univ (r₁ - s)) hr
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Matrix.transpose_apply, bcirc_apply, cyclicShiftTensor]
    by_cases h1 : r₁ - c = s ∧ i₁ = j
    · have h2 : ¬(r₂ - c = s ∧ i₂ = j) := by
        rintro ⟨hr₂, hi₂⟩
        exact h (Prod.ext (sub_left_inj.mp (h1.1.trans hr₂.symm)) (h1.2.trans hi₂.symm))
      simp [h1, h2]
    · simp [h1]

/-- Concrete non-identity witness in `OrthogonalTensorGroup 2 2` given by the mode-3 cyclic tube
shift by `1 : Fin 2`. -/
def cyclicShiftOrthogonal22 : OrthogonalTensorGroup 2 2 :=
  ⟨cyclicShiftTensor 2 2 1, isOrthogonalTensor_cyclicShiftTensor 2 2 1⟩

/-- `cyclicShiftOrthogonal22` is strictly distinct from the group identity `1` in
`OrthogonalTensorGroup 2 2`. -/
theorem cyclicShiftOrthogonal22_ne_one :
    cyclicShiftOrthogonal22 ≠ (1 : OrthogonalTensorGroup 2 2) := by
  intro h
  have h000 := congrFun (congrFun (congrFun (congrArg Subtype.val h) 0) 0) 0
  simp [cyclicShiftOrthogonal22, cyclicShiftTensor] at h000

end Papers.arxiv_2104_05329
