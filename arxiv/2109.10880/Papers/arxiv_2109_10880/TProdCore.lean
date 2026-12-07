module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

/-!
# T-Product Tensor Algebra, Positivity, and DFT Block-Diagonalization

Core algebraic and order-theoretic foundations for third-order T-product tensors represented on
canonical `Fin p → Matrix α β R` slice carriers via `Matrix.blockCirculant` and
`Matrix.blockCirculantFreq` from `PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT`.

## Main declarations

* `Tensor3D`, `bcirc`, `bcircInv`, `unfold`, `fold`, `toComplex`: slice carrier, block-circulant
  operator, first-column inverse, block unfolding/folding, and real-to-complex embedding.
* `tProd`, `tIdentity`, `tTranspose`, `tConjTranspose`, `IsSymmetric`, `IsHermitian`,
  `IsUnitary`, `IsOrthogonal`, `IsFDiagonal`: T-product multiplication, identity, adjoints, and
  structural predicates with `bcirc` homomorphisms.
* `tInner`, `IsTPSD`, `IsTPD`, `tLe`, `bcircFreqReal`, `kronDFT`: Frobenius inner product,
  T-positive (semi)definiteness, Loewner order, and Kronecker DFT block-diagonalization.
* `isTPSD_complex_iff_freq`, `tensor_psd_iff_freq`, `isTPD_complex_iff_freq`,
  `tensor_pd_iff_freq`: equivalence between TPD / TPSD tensors and positive (semi)definite
  Fourier frequency blocks.

## Source correspondence

Read against `TProd_Major_Ind_v3.tex` (`arXiv:2109.10880v2`):

* `\label{eq:I_mmp def}`, `\label{eq:inverse tensor def}`: `tProd`, `tIdentity`, `tTranspose`,
  `tConjTranspose`, `IsSymmetric`, `IsHermitian`, `IsUnitary`, `IsOrthogonal`, `IsFDiagonal`.
* `\label{eq:DFT def}`, `\label{thm:tensor and matrix pd relation}`: `kronDFT`,
  `bcircFreqReal`, `tInner`, `IsTPSD`, `IsTPD`, `tLe`, `isTPSD_complex_iff_freq`,
  `tensor_psd_iff_freq`, `isTPD_complex_iff_freq`, `tensor_pd_iff_freq`.

## Formalization Notes

* Display (215) writes `\mathrm{unfold}(\mathcal{C})` in `\mathcal{C} \star \mathcal{D}`; the
  right factor is `\mathrm{unfold}(\mathcal{D})` (`tProd`).
* Displays (265) and (301) write `\mathbf{F}_m \otimes \mathbf{I}_m` and index `1 \le i \le m`;
  for an `m × m × p` tensor, the normalized DFT factor is `\mathbf{F}_p \otimes \mathbf{I}_m`
  with `p` frequency blocks of size `m × m` (`kronDFT p m`, `bcircFreqReal`).
-/

public section
noncomputable section

open Complex Function Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2109_10880

/-! ### 1. Third-Order T-Product Tensors and Block-Circulant Operators -/

/-- A third-order tensor of size `α × β × p` over `R`, stored as its `p` frontal slices
`Fin p → Matrix α β R`. -/
abbrev Tensor3D (α β : Type*) (p : ℕ) (R : Type*) := Fin p → Matrix α β R

section CirculantBasics

variable {α β R : Type*} {p : ℕ}

/-- Block-circulant matrix associated with a third-order tensor `C : Tensor3D α β p R`. -/
def bcirc (C : Tensor3D α β p R) : Matrix (Fin p × α) (Fin p × β) R :=
  Matrix.blockCirculant C

theorem bcirc_def (C : Tensor3D α β p R) : bcirc C = Matrix.blockCirculant C := by rfl

@[simp]
theorem bcirc_apply (C : Tensor3D α β p R) (i j : Fin p) (a : α) (b : β) :
    bcirc C (i, a) (j, b) = C (i - j) a b := by rfl

/-- First-block-column inverse of `bcirc` on `(Fin p × α) × (Fin p × β)` matrices. -/
def bcircInv [NeZero p] (A : Matrix (Fin p × α) (Fin p × β) R) : Tensor3D α β p R :=
  fun k ↦ Matrix.of fun a b ↦ A (k, a) (0, b)

theorem bcircInv_def [NeZero p] (A : Matrix (Fin p × α) (Fin p × β) R) :
    bcircInv A = fun k ↦ Matrix.of fun a b ↦ A (k, a) (0, b) := by rfl

@[simp]
theorem bcircInv_apply [NeZero p] (A : Matrix (Fin p × α) (Fin p × β) R)
    (k : Fin p) (a : α) (b : β) :
    bcircInv A k a b = A (k, a) (0, b) := by rfl

@[simp]
theorem bcircInv_bcirc [NeZero p] (C : Tensor3D α β p R) : bcircInv (bcirc C) = C := by
  ext k a b; simp [bcircInv_apply, bcirc_apply]

/-- Reconstructing `bcirc (bcircInv A)` recovers any block-circulant matrix `A`. -/
theorem bcirc_bcircInv [NeZero p] {A : Matrix (Fin p × α) (Fin p × β) R}
    (hA : Matrix.IsBlockCirculant A) : bcirc (bcircInv A) = A := by
  simpa only [bcirc_def, bcircInv_def] using (Matrix.eq_blockCirculant_of_isBlockCirculant hA).symm

/-- `bcirc` is injective whenever `p ≠ 0`. -/
theorem bcirc_injective [NeZero p] :
    Function.Injective (bcirc (α := α) (β := β) (p := p) (R := R)) :=
  fun _ _ h ↦ by simpa using congrArg bcircInv h

/-- Vertical block-unfolding `Matrix (Fin p × α) β R` of a third-order tensor. -/
def unfold (C : Tensor3D α β p R) : Matrix (Fin p × α) β R :=
  Matrix.of fun ia b ↦ C ia.1 ia.2 b

theorem unfold_def (C : Tensor3D α β p R) :
    unfold C = Matrix.of fun ia b ↦ C ia.1 ia.2 b := by rfl

@[simp]
theorem unfold_apply (C : Tensor3D α β p R) (i : Fin p) (a : α) (b : β) :
    unfold C (i, a) b = C i a b := by rfl

/-- Fold a vertically stacked matrix `Matrix (Fin p × α) β R` back into frontal slices. -/
def fold (M : Matrix (Fin p × α) β R) : Tensor3D α β p R :=
  fun k ↦ Matrix.of fun a b ↦ M (k, a) b

theorem fold_def (M : Matrix (Fin p × α) β R) :
    fold M = fun k ↦ Matrix.of fun a b ↦ M (k, a) b := by rfl

@[simp]
theorem fold_apply (M : Matrix (Fin p × α) β R) (k : Fin p) (a : α) (b : β) :
    fold M k a b = M (k, a) b := by rfl

@[simp]
theorem fold_unfold (C : Tensor3D α β p R) : fold (unfold C) = C := by ext k a b; rfl

@[simp]
theorem unfold_fold (M : Matrix (Fin p × α) β R) : unfold (fold M) = M := by ext ⟨k, a⟩ b; rfl

/-- Entrywise embedding of a real third-order tensor into a complex third-order tensor. -/
def toComplex (C : Tensor3D α β p ℝ) : Tensor3D α β p ℂ :=
  fun k ↦ (C k).map Complex.ofReal

theorem toComplex_def (C : Tensor3D α β p ℝ) :
    toComplex C = fun k ↦ (C k).map Complex.ofReal := by rfl

@[simp]
theorem toComplex_apply (C : Tensor3D α β p ℝ) (k : Fin p) (a : α) (b : β) :
    toComplex C k a b = (C k a b : ℂ) := by rfl

/-- `bcirc` commutes with `toComplex`. -/
theorem bcirc_toComplex (C : Tensor3D α β p ℝ) :
    bcirc (toComplex C) = (bcirc C).map Complex.ofReal := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [bcirc_apply, toComplex_apply]

end CirculantBasics

/-! ### 2. T-Product, Identity, Adjoints, Unitary/Orthogonal/F-Diagonal Structure -/

section TProdAlg

variable {α β γ R : Type*} {p : ℕ}

/-- The T-product `C ⋆ D = fold (bcirc C * unfold D)` of two third-order tensors. -/
def tProd [Fintype β] [NonUnitalNonAssocSemiring R]
    (C : Tensor3D α β p R) (D : Tensor3D β γ p R) : Tensor3D α γ p R :=
  fold (bcirc C * unfold D)

theorem tProd_def [Fintype β] [NonUnitalNonAssocSemiring R]
    (C : Tensor3D α β p R) (D : Tensor3D β γ p R) :
    tProd C D = fold (bcirc C * unfold D) := by rfl

@[simp]
theorem tProd_apply [Fintype β] [NonUnitalNonAssocSemiring R]
    (C : Tensor3D α β p R) (D : Tensor3D β γ p R) (k : Fin p) (a : α) (c : γ) :
    tProd C D k a c = ∑ d : Fin p, ∑ b : β, C (k - d) a b * D d b c := by
  simp [tProd_def, fold_apply, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Frontal slice expansion of `tProd C D` as cyclic convolution `∑ d, C (k - d) * D d`. -/
theorem tProd_slice [Fintype β] [NonUnitalNonAssocSemiring R]
    (C : Tensor3D α β p R) (D : Tensor3D β γ p R) (k : Fin p) :
    tProd C D k = ∑ d : Fin p, C (k - d) * D d := by
  ext a c; simp [tProd_apply, Matrix.sum_apply, Matrix.mul_apply]

/-- `bcirc` sends `tProd` to matrix multiplication of block-circulant matrices. -/
@[simp]
theorem bcirc_tProd [Fintype β] [NonUnitalNonAssocSemiring R]
    (C : Tensor3D α β p R) (D : Tensor3D β γ p R) :
    bcirc (tProd C D) = bcirc C * bcirc D := by
  rw [bcirc_def, bcirc_def, bcirc_def, Matrix.blockCirculant_mul]
  exact congrArg Matrix.blockCirculant (funext (tProd_slice C D))

/-- `toComplex` commutes with `tProd`. -/
theorem toComplex_tProd [Fintype β] (C : Tensor3D α β p ℝ) (D : Tensor3D β γ p ℝ) :
    toComplex (tProd C D) = tProd (toComplex C) (toComplex D) := by
  ext k a c; simp [toComplex_apply, tProd_apply]

/-- Identity T-product tensor (`1` in frontal slice `0` and `0` in all other slices). -/
def tIdentity [NeZero p] [DecidableEq α] [Zero R] [One R] : Tensor3D α α p R :=
  Pi.single (0 : Fin p) (1 : Matrix α α R)

theorem tIdentity_def [NeZero p] [DecidableEq α] [Zero R] [One R] :
    (tIdentity (α := α) (p := p) (R := R)) = Pi.single (0 : Fin p) (1 : Matrix α α R) := by rfl

@[simp]
theorem bcirc_tIdentity [NeZero p] [DecidableEq α] [Zero R] [One R] :
    bcirc (tIdentity (α := α) (p := p) (R := R)) = 1 := by
  simpa only [bcirc_def, tIdentity_def] using (Matrix.blockCirculant_one (N := p) (α := α) (R := R))

@[simp]
theorem toComplex_tIdentity [NeZero p] [DecidableEq α] :
    toComplex (tIdentity (α := α) (p := p) (R := ℝ)) =
      tIdentity (α := α) (p := p) (R := ℂ) := by
  refine bcirc_injective ?_
  rw [bcirc_toComplex, bcirc_tIdentity, bcirc_tIdentity]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : (i, a) = (j, b) <;> simp [Matrix.one_apply, h]

@[simp]
theorem tProd_tIdentity [NeZero p] [Fintype α] [DecidableEq α] [NonAssocSemiring R]
    (C : Tensor3D α α p R) : tProd C tIdentity = C :=
  bcirc_injective (by simp)

@[simp]
theorem tIdentity_tProd [NeZero p] [Fintype α] [DecidableEq α] [NonAssocSemiring R]
    (C : Tensor3D α α p R) : tProd tIdentity C = C :=
  bcirc_injective (by simp)

/-- Associativity of the T-product. -/
theorem tProd_assoc [NeZero p] [Fintype β] [Fintype γ] [Semiring R] {δ : Type*}
    (A : Tensor3D α β p R) (B : Tensor3D β γ p R) (C : Tensor3D γ δ p R) :
    tProd (tProd A B) C = tProd A (tProd B C) :=
  bcirc_injective (by simp [Matrix.mul_assoc])

/-- Tensor transpose reversing nonzero frontal slices and transposing each slice. -/
def tTranspose (C : Tensor3D α β p R) : Tensor3D β α p R :=
  fun k ↦ (C (-k))ᵀ

theorem tTranspose_def (C : Tensor3D α β p R) : tTranspose C = fun k ↦ (C (-k))ᵀ := by rfl

@[simp]
theorem tTranspose_apply (C : Tensor3D α β p R) (k : Fin p) (b : β) (a : α) :
    tTranspose C k b a = C (-k) a b := by rfl

@[simp]
theorem bcirc_tTranspose (C : Tensor3D α β p R) : bcirc (tTranspose C) = (bcirc C)ᵀ := by
  simpa only [bcirc_def, tTranspose_def] using (Matrix.transpose_blockCirculant C).symm

/-- Tensor conjugate transpose reversing nonzero frontal slices and conjugate-transposing each
slice. -/
def tConjTranspose [Star R] (C : Tensor3D α β p R) : Tensor3D β α p R :=
  fun k ↦ (C (-k))ᴴ

theorem tConjTranspose_def [Star R] (C : Tensor3D α β p R) :
    tConjTranspose C = fun k ↦ (C (-k))ᴴ := by rfl

@[simp]
theorem tConjTranspose_apply [Star R] (C : Tensor3D α β p R) (k : Fin p) (b : β) (a : α) :
    tConjTranspose C k b a = star (C (-k) a b) := by rfl

@[simp]
theorem bcirc_tConjTranspose [Star R] (C : Tensor3D α β p R) :
    bcirc (tConjTranspose C) = (bcirc C)ᴴ := by
  simpa only [bcirc_def, tConjTranspose_def] using (Matrix.conjTranspose_blockCirculant C).symm

/-- On real tensors, `toComplex` intertwines `tTranspose` with `tConjTranspose`. -/
theorem toComplex_tTranspose (C : Tensor3D α β p ℝ) :
    toComplex (tTranspose C) = tConjTranspose (toComplex C) := by
  ext k b a; simp [toComplex_apply]

@[simp]
theorem tConjTranspose_tConjTranspose [InvolutiveStar R] (C : Tensor3D α β p R) :
    tConjTranspose (tConjTranspose C) = C := by
  ext k a b; simp [tConjTranspose_apply]

@[simp]
theorem tTranspose_tTranspose (C : Tensor3D α β p R) : tTranspose (tTranspose C) = C := by
  ext k a b; simp [tTranspose_apply]

/-- Conjugate transpose reverses T-product order. -/
theorem tConjTranspose_tProd [NeZero p] [Fintype β] [Semiring R] [StarRing R]
    (C : Tensor3D α β p R) (D : Tensor3D β γ p R) :
    tConjTranspose (tProd C D) = tProd (tConjTranspose D) (tConjTranspose C) :=
  bcirc_injective (by simp [Matrix.conjTranspose_mul])

/-- Transpose reverses T-product order over a commutative semiring. -/
theorem tTranspose_tProd [NeZero p] [Fintype β] [CommSemiring R]
    (C : Tensor3D α β p R) (D : Tensor3D β γ p R) :
    tTranspose (tProd C D) = tProd (tTranspose D) (tTranspose C) :=
  bcirc_injective (by simp [Matrix.transpose_mul])

/-- Symmetric T-product tensor (`tTranspose C = C`). -/
def IsSymmetric (C : Tensor3D α α p R) : Prop := tTranspose C = C

theorem isSymmetric_def (C : Tensor3D α α p R) : IsSymmetric C ↔ tTranspose C = C := by rfl

/-- `C` is symmetric iff `bcirc C` is a symmetric matrix. -/
theorem isSymmetric_iff_bcirc_isSymm [NeZero p] {C : Tensor3D α α p R} :
    IsSymmetric C ↔ (bcirc C).IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ bcirc_injective ?_⟩
  · change (bcirc C)ᵀ = bcirc C; rw [← bcirc_tTranspose, h]
  · rw [bcirc_tTranspose]; exact h.eq

/-- Hermitian T-product tensor (`tConjTranspose C = C`). -/
def IsHermitian [Star R] (C : Tensor3D α α p R) : Prop := tConjTranspose C = C

theorem isHermitian_def [Star R] (C : Tensor3D α α p R) :
    IsHermitian C ↔ tConjTranspose C = C := by rfl

/-- On a ring with trivial star (such as `ℝ`), `IsHermitian` coincides with `IsSymmetric`. -/
theorem isHermitian_iff_isSymmetric [Star R] [TrivialStar R] {C : Tensor3D α α p R} :
    IsHermitian C ↔ IsSymmetric C := by
  constructor <;> intro h <;> ext k a b
  · simpa [tConjTranspose_apply, tTranspose_apply] using congr_fun (congr_fun (congr_fun h k) a) b
  · simpa [tConjTranspose_apply, tTranspose_apply] using congr_fun (congr_fun (congr_fun h k) a) b

/-- `C` is Hermitian iff `bcirc C` is a Hermitian matrix. -/
theorem isHermitian_iff_bcirc [NeZero p] [Star R] {C : Tensor3D α α p R} :
    IsHermitian C ↔ (bcirc C).IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ bcirc_injective ?_⟩
  · change (bcirc C)ᴴ = bcirc C; rw [← bcirc_tConjTranspose, h]
  · rw [bcirc_tConjTranspose]; exact h.eq

/-- `toComplex C` is Hermitian iff the real tensor `C` is symmetric. -/
@[simp]
theorem isHermitian_toComplex_iff {C : Tensor3D α α p ℝ} :
    IsHermitian (toComplex C) ↔ IsSymmetric C := by
  constructor <;> intro h <;> ext k a b
  · have := congrArg (fun T ↦ Complex.re (T k a b)) h
    simpa [tConjTranspose_apply, tTranspose_apply, toComplex_apply] using this
  · have := congrArg (fun T ↦ (T k a b : ℂ)) h
    simpa [tConjTranspose_apply, tTranspose_apply, toComplex_apply] using this

/-- Unitary T-product tensor (`Uᴴ ⋆ U = I` and `U ⋆ Uᴴ = I`). -/
def IsUnitary [NeZero p] [Fintype α] [DecidableEq α] [Semiring R] [StarRing R]
    (U : Tensor3D α α p R) : Prop :=
  tProd (tConjTranspose U) U = tIdentity ∧ tProd U (tConjTranspose U) = tIdentity

theorem isUnitary_def [NeZero p] [Fintype α] [DecidableEq α] [Semiring R] [StarRing R]
    (U : Tensor3D α α p R) :
    IsUnitary U ↔
      tProd (tConjTranspose U) U = tIdentity ∧ tProd U (tConjTranspose U) = tIdentity := by rfl

/-- `U` is a unitary tensor iff `bcirc U` belongs to `Matrix.unitaryGroup (Fin p × α) R`. -/
theorem isUnitary_iff_bcirc_mem_unitaryGroup [NeZero p] [Fintype α] [DecidableEq α]
    [CommRing R] [StarRing R] {U : Tensor3D α α p R} :
    IsUnitary U ↔ bcirc U ∈ Matrix.unitaryGroup (Fin p × α) R := by
  rw [isUnitary_def, Unitary.mem_iff, Matrix.star_eq_conjTranspose, ← bcirc_tConjTranspose,
    ← bcirc_tProd, ← bcirc_tProd, ← bcirc_tIdentity]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨congrArg bcirc h1, congrArg bcirc h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨bcirc_injective h1, bcirc_injective h2⟩⟩

/-- Orthogonal T-product tensor (`Uᵀ ⋆ U = I` and `U ⋆ Uᵀ = I`). -/
def IsOrthogonal [NeZero p] [Fintype α] [DecidableEq α] [Semiring R]
    (U : Tensor3D α α p R) : Prop :=
  tProd (tTranspose U) U = tIdentity ∧ tProd U (tTranspose U) = tIdentity

theorem isOrthogonal_def [NeZero p] [Fintype α] [DecidableEq α] [Semiring R]
    (U : Tensor3D α α p R) :
    IsOrthogonal U ↔
      tProd (tTranspose U) U = tIdentity ∧ tProd U (tTranspose U) = tIdentity := by rfl

/-- `U` is an orthogonal tensor iff `bcirc U` belongs to `Matrix.orthogonalGroup (Fin p × α) R`. -/
theorem isOrthogonal_iff_bcirc_mem_orthogonalGroup [NeZero p] [Fintype α] [DecidableEq α]
    [CommRing R] {U : Tensor3D α α p R} :
    IsOrthogonal U ↔ bcirc U ∈ Matrix.orthogonalGroup (Fin p × α) R := by
  rw [isOrthogonal_def, Matrix.mem_orthogonalGroup_iff]
  constructor
  · rintro ⟨_, h2⟩
    simpa [← bcirc_tTranspose, ← bcirc_tProd, ← bcirc_tIdentity] using congrArg bcirc h2
  · intro h2
    have h1 : (bcirc U)ᵀ * bcirc U = 1 := mul_eq_one_comm.mpr h2
    exact ⟨bcirc_injective (by simpa using h1), bcirc_injective (by simpa using h2)⟩

/-- Every real orthogonal tensor embeds via `toComplex` to a complex unitary tensor. -/
theorem IsOrthogonal.toComplex_isUnitary [NeZero p] [Fintype α] [DecidableEq α]
    {U : Tensor3D α α p ℝ} (hU : IsOrthogonal U) : IsUnitary (toComplex U) := by
  rw [isUnitary_def, ← toComplex_tTranspose, ← toComplex_tProd, ← toComplex_tProd,
    hU.1, hU.2, toComplex_tIdentity]
  exact ⟨rfl, rfl⟩

/-- F-diagonal third-order tensor: every frontal slice is a diagonal matrix. -/
def IsFDiagonal [Zero R] (D : Tensor3D α α p R) : Prop :=
  ∀ k : Fin p, ∀ i j : α, i ≠ j → D k i j = 0

theorem isFDiagonal_def [Zero R] (D : Tensor3D α α p R) :
    IsFDiagonal D ↔ ∀ k : Fin p, ∀ i j : α, i ≠ j → D k i j = 0 := by rfl

/-- `D` is F-diagonal iff each slice `D k` equals `Matrix.diagonal (Matrix.diag (D k))`. -/
theorem isFDiagonal_iff_forall_eq_diagonal [DecidableEq α] [Zero R] {D : Tensor3D α α p R} :
    IsFDiagonal D ↔ ∀ k : Fin p, D k = Matrix.diagonal (Matrix.diag (D k)) := by
  refine ⟨fun h k ↦ ?_, fun h k i j hij ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h k i j hij]
  · rw [h k, Matrix.diagonal_apply_ne _ hij]

@[simp] theorem bcirc_zero [Zero R] : bcirc (0 : Tensor3D α β p R) = 0 :=
  Matrix.blockCirculant_zero

@[simp] theorem bcirc_add [Add R] (C D : Tensor3D α β p R) : bcirc (C + D) = bcirc C + bcirc D :=
  Matrix.blockCirculant_add C D

@[simp] theorem bcirc_neg [Neg R] (C : Tensor3D α β p R) : bcirc (-C) = -bcirc C :=
  Matrix.blockCirculant_neg C

@[simp] theorem bcirc_sub [Sub R] (C D : Tensor3D α β p R) : bcirc (C - D) = bcirc C - bcirc D :=
  Matrix.blockCirculant_sub C D

@[simp] theorem bcirc_smul {S : Type*} [SMul S R] (s : S) (C : Tensor3D α β p R) :
    bcirc (s • C) = s • bcirc C :=
  Matrix.blockCirculant_smul s C

end TProdAlg

/-! ### 3. Inner Product, TPD / TPSD Order, and DFT Block-Diagonalization -/

section InnerAndPosDef

private def vecToCol {p m : ℕ} {R : Type*} (x : Fin p × Fin m → R) :
    Tensor3D (Fin m) (Fin 1) p R :=
  fold (Matrix.of fun ia _ ↦ x ia)

private lemma unfold_vecToCol {p m : ℕ} {R : Type*} (x : Fin p × Fin m → R)
    (ia : Fin p × Fin m) :
    unfold (vecToCol x) ia 0 = x ia := rfl

private lemma vecToCol_ne_zero {p m : ℕ} {R : Type*} [Zero R]
    {x : Fin p × Fin m → R} (hx : x ≠ 0) : vecToCol x ≠ 0 := by
  intro h; apply hx; ext ia
  simpa [vecToCol, fold_apply] using
    congrArg (fun T : Tensor3D (Fin m) (Fin 1) p R ↦ T ia.1 ia.2 0) h

variable {m p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Frobenius inner product of two third-order tensors `∑_{k,i,j} star (C k i j) * D k i j`. -/
def tInner {α β : Type*} [Fintype α] [Fintype β] (C D : Tensor3D α β p 𝕜) : 𝕜 :=
  ∑ k : Fin p, ∑ i : α, ∑ j : β, star (C k i j) * D k i j

theorem tInner_def {α β : Type*} [Fintype α] [Fintype β] (C D : Tensor3D α β p 𝕜) :
    tInner C D = ∑ k : Fin p, ∑ i : α, ∑ j : β, star (C k i j) * D k i j := by rfl

/-- Column-slice tensor inner product expressed as a vector dot product on `unfold`. -/
theorem tInner_eq_dotProduct_unfold {α : Type*} [Fintype α]
    (X Y : Tensor3D α (Fin 1) p 𝕜) :
    tInner X Y = star (fun ia : Fin p × α ↦ unfold X ia 0) ⬝ᵥ
      (fun ia : Fin p × α ↦ unfold Y ia 0) := by
  simp only [tInner_def, dotProduct, unfold_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
    Pi.star_apply]

/-- Quadratic form identity `⟨X, C ⋆ X⟩ = star (unfold X) ⬝ᵥ (bcirc C *ᵥ unfold X)`. -/
theorem tInner_tProd_eq_quadForm (C : Tensor3D (Fin m) (Fin m) p 𝕜)
    (X : Tensor3D (Fin m) (Fin 1) p 𝕜) :
    tInner X (tProd C X) =
      star (fun ia ↦ unfold X ia 0) ⬝ᵥ (bcirc C *ᵥ fun ia ↦ unfold X ia 0) := by
  rw [tInner_eq_dotProduct_unfold, tProd_def, unfold_fold]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- A Hermitian tensor `C` is T-positive semidefinite (TPSD) if `0 ≤ Re ⟨X, C ⋆ X⟩` for all
column-slice tensors `X`. -/
def IsTPSD (C : Tensor3D (Fin m) (Fin m) p 𝕜) : Prop :=
  IsHermitian C ∧ ∀ X : Tensor3D (Fin m) (Fin 1) p 𝕜, 0 ≤ RCLike.re (tInner X (tProd C X))

theorem isTPSD_def (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    IsTPSD C ↔
      IsHermitian C ∧
        ∀ X : Tensor3D (Fin m) (Fin 1) p 𝕜, 0 ≤ RCLike.re (tInner X (tProd C X)) := by rfl

/-- A Hermitian tensor `C` is T-positive definite (TPD) if `0 < Re ⟨X, C ⋆ X⟩` for every nonzero
column-slice tensor `X`. -/
def IsTPD (C : Tensor3D (Fin m) (Fin m) p 𝕜) : Prop :=
  IsHermitian C ∧
    ∀ X : Tensor3D (Fin m) (Fin 1) p 𝕜, X ≠ 0 → 0 < RCLike.re (tInner X (tProd C X))

theorem isTPD_def (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    IsTPD C ↔ IsHermitian C ∧
      ∀ X : Tensor3D (Fin m) (Fin 1) p 𝕜, X ≠ 0 → 0 < RCLike.re (tInner X (tProd C X)) := by rfl

/-- Every T-positive definite tensor is T-positive semidefinite. -/
theorem IsTPD.isTPSD {C : Tensor3D (Fin m) (Fin m) p 𝕜} (h : IsTPD C) : IsTPSD C :=
  ⟨h.1, fun X ↦ by
    by_cases hX : X = 0
    · subst hX; simp [tInner_def]
    · exact (h.2 X hX).le⟩

/-- Loewner partial order predicate `tLe C D` meaning `D - C` is T-positive semidefinite. -/
def tLe (C D : Tensor3D (Fin m) (Fin m) p 𝕜) : Prop := IsTPSD (D - C)

theorem tLe_def (C D : Tensor3D (Fin m) (Fin m) p 𝕜) : tLe C D ↔ IsTPSD (D - C) := by rfl

private lemma isHermitian_im_quadForm_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (x : ι → 𝕜) :
    RCLike.im (star x ⬝ᵥ (M *ᵥ x)) = 0 := by
  apply RCLike.conj_eq_iff_im.mp
  calc starRingEnd 𝕜 (star x ⬝ᵥ (M *ᵥ x))
      = ∑ i, ∑ j, x i * star (M i j) * star (x j) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ i, star (x j) * (M j i * x i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show star (M i j) = M j i from congr_fun (congr_fun hM.eq j) i]; ring
    _ = star x ⬝ᵥ (M *ᵥ x) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- `C` is T-positive semidefinite iff `bcirc C` is positive semidefinite. -/
theorem isTPSD_iff_bcirc_posSemidef [NeZero p] {C : Tensor3D (Fin m) (Fin m) p 𝕜} :
    IsTPSD C ↔ (bcirc C).PosSemidef := by
  refine ⟨fun ⟨hH, hpos⟩ ↦ ?_, fun hpsd ↦ ⟨isHermitian_iff_bcirc.mpr hpsd.isHermitian, fun X ↦ ?_⟩⟩
  · have hM : (bcirc C).IsHermitian := isHermitian_iff_bcirc.mp hH
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hM, fun x ↦ ?_⟩
    have hre : 0 ≤ RCLike.re (star x ⬝ᵥ (bcirc C *ᵥ x)) := by
      simpa only [tInner_tProd_eq_quadForm, unfold_vecToCol] using hpos (vecToCol x)
    exact RCLike.nonneg_iff.mpr ⟨hre, isHermitian_im_quadForm_eq_zero hM x⟩
  · rw [tInner_tProd_eq_quadForm]
    exact (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg _)).1

/-- `C` is T-positive definite iff `bcirc C` is positive definite. -/
theorem isTPD_iff_bcirc_posDef [NeZero p] {C : Tensor3D (Fin m) (Fin m) p 𝕜} :
    IsTPD C ↔ (bcirc C).PosDef := by
  refine ⟨fun ⟨hH, hpos⟩ ↦ ?_,
    fun hpd ↦ ⟨isHermitian_iff_bcirc.mpr hpd.isHermitian, fun X hX ↦ ?_⟩⟩
  · have hM : (bcirc C).IsHermitian := isHermitian_iff_bcirc.mp hH
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM, fun x hx ↦ ?_⟩
    have hre : 0 < RCLike.re (star x ⬝ᵥ (bcirc C *ᵥ x)) := by
      simpa only [tInner_tProd_eq_quadForm, unfold_vecToCol] using
        hpos (vecToCol x) (vecToCol_ne_zero hx)
    exact RCLike.pos_iff.mpr ⟨hre, isHermitian_im_quadForm_eq_zero hM x⟩
  · rw [tInner_tProd_eq_quadForm]
    have hx : (fun ia ↦ unfold X ia 0) ≠ 0 := by
      intro h; apply hX; ext k a b; rw [Fin.eq_zero b]; exact congr_fun h (k, a)
    exact (RCLike.pos_iff.mp (hpd.dotProduct_mulVec_pos hx)).1

/-- Tensor Loewner order `tLe C D` is equivalent to matrix Loewner order `bcirc C ≤ bcirc D`. -/
theorem tLe_iff_bcirc_le [NeZero p] {C D : Tensor3D (Fin m) (Fin m) p 𝕜} :
    tLe C D ↔ bcirc C ≤ bcirc D := by
  rw [tLe_def, isTPSD_iff_bcirc_posSemidef, bcirc_sub, Matrix.le_iff]

/-- Fourier-domain frequency slice `blockCirculantFreq (toComplex C) k` of a real tensor `C`. -/
def bcircFreqReal (C : Tensor3D (Fin m) (Fin m) p ℝ) (k : Fin p) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.blockCirculantFreq (toComplex C) k

theorem bcircFreqReal_def (C : Tensor3D (Fin m) (Fin m) p ℝ) (k : Fin p) :
    bcircFreqReal C k = Matrix.blockCirculantFreq (toComplex C) k := by rfl

/-- Kronecker unitary DFT matrix `posDFTMatrix p ⊗ₖ I_m` on `Fin p × Fin m`. -/
def kronDFT (p m : ℕ) : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
  Matrix.posDFTMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)

theorem kronDFT_def (p m : ℕ) :
    kronDFT p m = Matrix.posDFTMatrix p ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by rfl

/-- `kronDFT p m` is unitary whenever `p ≠ 0`. -/
theorem kronDFT_mem_unitaryGroup [NeZero p] :
    kronDFT p m ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kronDFT_def,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.one_kronecker_one]

/-- Conjugation by `kronDFT p m` block-diagonalizes `bcirc C` into `Matrix.blockCirculantFreq C`. -/
theorem kronDFT_mul_bcirc_mul_conjTranspose [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℂ) :
    kronDFT p m * bcirc C * (kronDFT p m)ᴴ =
      Matrix.blockDiagRect (Matrix.blockCirculantFreq C) := by
  simpa only [kronDFT_def, bcirc_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    using Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose C

/-- Inverse Kronecker DFT reconstruction of `bcirc C` from `Matrix.blockCirculantFreq C`. -/
theorem bcirc_eq_conjTranspose_kronDFT_mul_blockDiagRect [NeZero p]
    (C : Tensor3D (Fin m) (Fin m) p ℂ) :
    bcirc C = (kronDFT p m)ᴴ * Matrix.blockDiagRect (Matrix.blockCirculantFreq C) *
      kronDFT p m := by
  simpa only [kronDFT_def, bcirc_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    using Matrix.blockCirculant_eq_conjTranspose_posDFTMatrix_mul_blockDiagRect C

private lemma isHermitian_blockDiagRect_iff (B : Fin p → Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.blockDiagRect B).IsHermitian ↔ ∀ k : Fin p, (B k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagRect_conjTranspose]
  refine ⟨fun h k ↦ ?_, fun h ↦ congrArg Matrix.blockDiagRect (funext fun k ↦ (h k).eq)⟩
  ext a b
  simpa [Matrix.blockDiagRect_apply] using congr_fun (congr_fun h (k, a)) (k, b)

private lemma quadForm_blockDiagRect (B : Fin p → Matrix (Fin m) (Fin m) ℂ)
    (y : Fin p × Fin m → ℂ) :
    star y ⬝ᵥ (Matrix.blockDiagRect B *ᵥ y) =
      ∑ k : Fin p, star (fun a ↦ y (k, a)) ⬝ᵥ (B k *ᵥ fun a ↦ y (k, a)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.blockDiagRect_mulVec, Pi.star_apply]

private lemma posSemidef_blockDiagRect_iff (B : Fin p → Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.blockDiagRect B).PosSemidef ↔ ∀ k : Fin p, (B k).PosSemidef := by
  constructor
  · intro h k
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_blockDiagRect_iff B).mp h.isHermitian k, fun x ↦ ?_⟩
    let y : Fin p × Fin m → ℂ := fun ia ↦ if ia.1 = k then x ia.2 else 0
    have hy := h.dotProduct_mulVec_nonneg y
    rw [quadForm_blockDiagRect, Finset.sum_eq_single k] at hy
    · simpa [y] using hy
    · intro i _ hi
      have hyi : (fun a ↦ y (i, a)) = 0 := by ext a; simp [y, hi]
      rw [hyi]; simp
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro h
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_blockDiagRect_iff B).mpr fun k ↦ (h k).isHermitian, fun y ↦ ?_⟩
    rw [quadForm_blockDiagRect]
    exact Finset.sum_nonneg fun k _ ↦ (h k).dotProduct_mulVec_nonneg _

private lemma posDef_blockDiagRect_iff (B : Fin p → Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.blockDiagRect B).PosDef ↔ ∀ k : Fin p, (B k).PosDef := by
  constructor
  · intro h k
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_blockDiagRect_iff B).mp h.isHermitian k, fun x hx ↦ ?_⟩
    let y : Fin p × Fin m → ℂ := fun ia ↦ if ia.1 = k then x ia.2 else 0
    have hy0 : y ≠ 0 := by
      intro h0; apply hx; ext a; simpa [y] using congr_fun h0 (k, a)
    have hy := h.dotProduct_mulVec_pos hy0
    rw [quadForm_blockDiagRect, Finset.sum_eq_single k] at hy
    · simpa [y] using hy
    · intro i _ hi
      have hyi : (fun a ↦ y (i, a)) = 0 := by ext a; simp [y, hi]
      rw [hyi]; simp
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro h
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_blockDiagRect_iff B).mpr fun k ↦ (h k).isHermitian, fun y hy ↦ ?_⟩
    rw [quadForm_blockDiagRect]
    have hne : ∃ k : Fin p, (fun a ↦ y (k, a)) ≠ 0 := by
      by_contra h0; push Not at h0; apply hy; ext ⟨k, a⟩; exact congr_fun (h0 k) a
    obtain ⟨k₀, hk₀⟩ := hne
    exact Finset.sum_pos' (fun k _ ↦ (h k).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, (h k₀).dotProduct_mulVec_pos hk₀⟩

private lemma posDef_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} (hA : A.PosDef) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (U * A * Uᴴ).PosDef := by
  have hUstar : IsUnit Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]; exact (Unitary.isUnit_coe (U := ⟨U, hU⟩)).star
  have heq : U * A * Uᴴ = (Uᴴ)ᴴ * A * Uᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  exact heq ▸ hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hUstar)

/-- A complex third-order tensor `C` is T-positive semidefinite iff all of its Fourier frequency
slices `Matrix.blockCirculantFreq C k` are positive semidefinite. -/
theorem isTPSD_complex_iff_freq [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℂ) :
    IsTPSD C ↔ ∀ k : Fin p, (Matrix.blockCirculantFreq C k).PosSemidef := by
  rw [isTPSD_iff_bcirc_posSemidef, ← posSemidef_blockDiagRect_iff,
    ← kronDFT_mul_bcirc_mul_conjTranspose]
  refine ⟨fun hpsd ↦ hpsd.mul_mul_conjTranspose_same (kronDFT p m), fun hdiag ↦ ?_⟩
  have hD := kronDFT_mul_bcirc_mul_conjTranspose C
  rw [bcirc_eq_conjTranspose_kronDFT_mul_blockDiagRect C, ← hD]
  exact hdiag.conjTranspose_mul_mul_same (kronDFT p m)

/-- A complex third-order tensor `C` is T-positive definite iff all of its Fourier frequency
slices `Matrix.blockCirculantFreq C k` are positive definite. -/
theorem isTPD_complex_iff_freq [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℂ) :
    IsTPD C ↔ ∀ k : Fin p, (Matrix.blockCirculantFreq C k).PosDef := by
  rw [isTPD_iff_bcirc_posDef, ← posDef_blockDiagRect_iff,
    ← kronDFT_mul_bcirc_mul_conjTranspose]
  have hU : kronDFT p m ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ := kronDFT_mem_unitaryGroup
  refine ⟨fun hpd ↦ posDef_unitary_conj hpd hU, fun hdiag ↦ ?_⟩
  have hD := kronDFT_mul_bcirc_mul_conjTranspose C
  rw [bcirc_eq_conjTranspose_kronDFT_mul_blockDiagRect C, ← hD]
  exact hdiag.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := ⟨kronDFT p m, hU⟩)))

private lemma isHermitian_map_ofReal_iff {ι : Type*} {M : Matrix ι ι ℝ} :
    (M.map Complex.ofReal).IsHermitian ↔ M.IsHermitian := by
  constructor <;> intro h <;> ext i j
  · simpa [Matrix.conjTranspose_apply] using congrArg Complex.re (congr_fun (congr_fun h.eq i) j)
  · simpa [Matrix.conjTranspose_apply] using
      congrArg Complex.ofReal (congr_fun (congr_fun h.eq i) j)

private lemma re_quadForm_map_ofReal {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (z : ι → ℂ) :
    Complex.re (star z ⬝ᵥ (M.map Complex.ofReal *ᵥ z)) =
      (fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
    Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_re]

private lemma posSemidef_map_ofReal_iff {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ} :
    (M.map Complex.ofReal).PosSemidef ↔ M.PosSemidef := by
  cases nonempty_fintype ι
  constructor
  · intro h
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_map_ofReal_iff.mp h.isHermitian, fun x ↦ ?_⟩
    have hx := (RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (fun i ↦ (x i : ℂ)))).1
    simpa [re_quadForm_map_ofReal, dotProduct_zero] using hx
  · intro h
    have hMc : (M.map Complex.ofReal).IsHermitian :=
      isHermitian_map_ofReal_iff.mpr h.isHermitian
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hMc, fun z ↦ ?_⟩
    refine RCLike.nonneg_iff.mpr ⟨?_, isHermitian_im_quadForm_eq_zero hMc z⟩
    change 0 ≤ Complex.re (star z ⬝ᵥ (M.map Complex.ofReal *ᵥ z))
    rw [re_quadForm_map_ofReal]
    exact add_nonneg (h.dotProduct_mulVec_nonneg _) (h.dotProduct_mulVec_nonneg _)

private lemma posDef_map_ofReal_iff {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ} :
    (M.map Complex.ofReal).PosDef ↔ M.PosDef := by
  cases nonempty_fintype ι
  constructor
  · intro h
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_map_ofReal_iff.mp h.isHermitian, fun x hx ↦ ?_⟩
    have hz : (fun i ↦ (x i : ℂ)) ≠ 0 := by
      intro h0; apply hx; ext i; exact Complex.ofReal_injective (congr_fun h0 i)
    have hpos := (RCLike.pos_iff.mp (h.dotProduct_mulVec_pos hz)).1
    simpa [re_quadForm_map_ofReal, dotProduct_zero] using hpos
  · intro h
    have hMc : (M.map Complex.ofReal).IsHermitian :=
      isHermitian_map_ofReal_iff.mpr h.isHermitian
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hMc, fun z hz ↦ ?_⟩
    refine RCLike.pos_iff.mpr ⟨?_, isHermitian_im_quadForm_eq_zero hMc z⟩
    change 0 < Complex.re (star z ⬝ᵥ (M.map Complex.ofReal *ᵥ z))
    rw [re_quadForm_map_ofReal]
    have hxy : (fun i ↦ (z i).re) ≠ 0 ∨ (fun i ↦ (z i).im) ≠ 0 := by
      by_contra h0; push Not at h0; apply hz; ext i
      exact Complex.ext (congr_fun h0.1 i) (congr_fun h0.2 i)
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (h.dotProduct_mulVec_pos hx)
        (h.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (h.posSemidef.dotProduct_mulVec_nonneg _)
        (h.dotProduct_mulVec_pos hy)

/-- A real tensor `C` is T-positive semidefinite iff `toComplex C` is T-positive semidefinite. -/
@[simp]
theorem isTPSD_toComplex_iff [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ} :
    IsTPSD (toComplex C) ↔ IsTPSD C := by
  rw [isTPSD_iff_bcirc_posSemidef, isTPSD_iff_bcirc_posSemidef, bcirc_toComplex,
    posSemidef_map_ofReal_iff]

/-- A real tensor `C` is T-positive definite iff `toComplex C` is T-positive definite. -/
@[simp]
theorem isTPD_toComplex_iff [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ} :
    IsTPD (toComplex C) ↔ IsTPD C := by
  rw [isTPD_iff_bcirc_posDef, isTPD_iff_bcirc_posDef, bcirc_toComplex, posDef_map_ofReal_iff]

/-- Real-symmetric T-positive semidefinite equivalence in the Fourier domain: `C` is symmetric
and TPSD iff all frequency slices `bcircFreqReal C k` are Hermitian positive semidefinite. -/
theorem tensor_psd_iff_freq [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    IsTPSD C ↔ ∀ k : Fin p, (bcircFreqReal C k).PosSemidef := by
  simpa only [bcircFreqReal_def] using
    isTPSD_toComplex_iff.symm.trans (isTPSD_complex_iff_freq (toComplex C))

/-- Real-symmetric T-positive definite equivalence in the Fourier domain: `C` is symmetric and
TPD iff all frequency slices `bcircFreqReal C k` are Hermitian positive definite. -/
theorem tensor_pd_iff_freq [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    IsTPD C ↔ ∀ k : Fin p, (bcircFreqReal C k).PosDef := by
  simpa only [bcircFreqReal_def] using
    isTPD_toComplex_iff.symm.trans (isTPD_complex_iff_freq (toComplex C))

end InnerAndPosDef

end Papers.arxiv_2109_10880
