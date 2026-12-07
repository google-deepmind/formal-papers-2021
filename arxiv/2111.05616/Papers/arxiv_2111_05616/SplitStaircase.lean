module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

import Papers.arxiv_2111_05616.Defs
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Simultaneous Unitary Reduction to Split Staircase Form

Dependent block-partitioned matrix carriers (`SigmaBlockIdx`, `sigmaBlock`, `sigmaBlockDiag`) and
the simultaneous unitary reduction of a pair $(H, S)$ with $0 \ne H = H^* \ge 0$ and $S = -S^*$ to
the split staircase form (`SplitStaircaseForm`) for Candan Güdücü, Jörg Liesen, Volker Mehrmann,
and Daniel B. Szyld, *On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising
from Dissipative Hamiltonian DAEs* (`arXiv:2111.05616v3`), proved under standard Lean axioms.

## Main declarations

- `SigmaBlockIdx`, `sigmaBlock`, `sigmaBlock_ext`, `sigmaBlock_mul`, `sigmaBlockDiag`,
  `sigmaBlockDiag_mul`, `isUnit_sigmaBlockDiag_iff`: dependent $\Sigma$-indexed block matrix
  extractions, block-diagonal matrices, and blockwise unit characterization.
- `SplitStaircaseForm`, `SplitStaircaseForm.hBlk`, `SplitStaircaseForm.sBlk`,
  `SplitStaircaseForm.reindex_conj_add_eq`: simultaneous unitary staircase decomposition with
  $U^* H U = \mathrm{diag}(H_{11}, 0)$, $H_{11} > 0$, and block-tridiagonal skew-Hermitian
  $U^* S U$ having full-row-rank subdiagonal blocks $[\Sigma_{i,i-1}\; 0]$.
- `splitStaircaseFormOfPosDef`: direct two-block (`r = 2`, `dims = ![n, 0]`, `U = 1`) staircase
  witness when $H$ is Hermitian positive definite.
- `exists_splitStaircaseForm`, `exists_splitStaircaseForm_of_ne_zero`: existence of the
  simultaneous unitary split staircase reduction via spectral rank splitting and inductive
  singular value decompositions.

## Source correspondence

- `glms.tex`:
  - Section 4, Lemma 2 and equation (4.3), lines 521--576 (including the nonsingular $U = I$,
    $r = 2$, $n_1 = n$, $n_2 = 0$ case at line 542).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2111_05616

/-! ### 1. Sigma-indexed block matrices and simultaneous unitary split staircase form -/

/-- Dependent block index type $\Sigma_{i : \mathrm{Fin}\, r}\, \mathrm{Fin}(n_i)$ for a
block-partitioned matrix with block sizes `dims : Fin r → ℕ`. -/
abbrev SigmaBlockIdx {r : ℕ} (dims : Fin r → ℕ) : Type :=
  Σ i : Fin r, Fin (dims i)

/-- The $(i, j)$ block of a matrix indexed by `SigmaBlockIdx dims`. -/
def sigmaBlock {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*}
    (M : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r) :
    Matrix (Fin (dims i)) (Fin (dims j)) 𝕜 :=
  Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩

/-- Definitional formula for `sigmaBlock`. -/
theorem sigmaBlock_def {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*}
    (M : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r) :
    sigmaBlock M i j = Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩ := by
  rfl

/-- Entrywise evaluation of `sigmaBlock`. -/
@[simp, grind =]
theorem sigmaBlock_apply {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*}
    (M : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r)
    (a : Fin (dims i)) (b : Fin (dims j)) :
    sigmaBlock M i j a b = M ⟨i, a⟩ ⟨j, b⟩ := by
  rfl

@[simp, grind =]
theorem sigmaBlock_zero {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Zero 𝕜] (i j : Fin r) :
    sigmaBlock (0 : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) i j = 0 := by
  ext a b; rfl

@[simp, grind =]
theorem sigmaBlock_add {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Add 𝕜]
    (M N : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r) :
    sigmaBlock (M + N) i j = sigmaBlock M i j + sigmaBlock N i j := by
  ext a b; rfl

@[simp, grind =]
theorem sigmaBlock_sub {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Sub 𝕜]
    (M N : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r) :
    sigmaBlock (M - N) i j = sigmaBlock M i j - sigmaBlock N i j := by
  ext a b; rfl

@[simp, grind =]
theorem sigmaBlock_neg {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Neg 𝕜]
    (M : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r) :
    sigmaBlock (-M) i j = -sigmaBlock M i j := by
  ext a b; rfl

@[simp, grind =]
theorem sigmaBlock_smul {r : ℕ} {dims : Fin r → ℕ} {R 𝕜 : Type*} [SMul R 𝕜]
    (c : R) (M : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r) :
    sigmaBlock (c • M) i j = c • sigmaBlock M i j := by
  ext a b; rfl

@[simp, grind =]
theorem sigmaBlock_conjTranspose {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Star 𝕜]
    (M : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r) :
    sigmaBlock Mᴴ i j = (sigmaBlock M j i)ᴴ := by
  ext a b; rfl

/-- Blockwise extensionality for matrices on `SigmaBlockIdx dims`. -/
theorem sigmaBlock_ext {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*}
    {M N : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜}
    (h : ∀ i j : Fin r, sigmaBlock M i j = sigmaBlock N i j) : M = N := by
  ext ⟨i, a⟩ ⟨j, b⟩; exact congr_fun (congr_fun (h i j) a) b

/-- Blockwise formula for matrix multiplication on `SigmaBlockIdx dims`. -/
theorem sigmaBlock_mul {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (M N : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) (i j : Fin r) :
    sigmaBlock (M * N) i j = ∑ l : Fin r, sigmaBlock M i l * sigmaBlock N l j := by
  ext a b; simp only [sigmaBlock_apply, Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]

/-- Block-diagonal matrix on `SigmaBlockIdx dims` with diagonal blocks `D i`. -/
def sigmaBlockDiag {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Zero 𝕜]
    (D : ∀ i : Fin r, Matrix (Fin (dims i)) (Fin (dims i)) 𝕜) :
    Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜 :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦ if h : i = j then D i a (h ▸ b) else 0

/-- Definitional formula for `sigmaBlockDiag`. -/
theorem sigmaBlockDiag_def {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Zero 𝕜]
    (D : ∀ i : Fin r, Matrix (Fin (dims i)) (Fin (dims i)) 𝕜) :
    sigmaBlockDiag D = Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦ if h : i = j then D i a (h ▸ b) else 0 := by
  rfl

/-- Diagonal block entry of `sigmaBlockDiag`. -/
@[simp, grind =]
theorem sigmaBlockDiag_apply_same {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Zero 𝕜]
    (D : ∀ i : Fin r, Matrix (Fin (dims i)) (Fin (dims i)) 𝕜) (i : Fin r) (a b : Fin (dims i)) :
    sigmaBlockDiag D ⟨i, a⟩ ⟨i, b⟩ = D i a b := by
  simp [sigmaBlockDiag_def]

/-- Off-diagonal block entry of `sigmaBlockDiag`. -/
@[simp, grind =]
theorem sigmaBlockDiag_apply_of_ne {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Zero 𝕜]
    (D : ∀ i : Fin r, Matrix (Fin (dims i)) (Fin (dims i)) 𝕜) {i j : Fin r} (h : i ≠ j)
    (a : Fin (dims i)) (b : Fin (dims j)) :
    sigmaBlockDiag D ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  simp [sigmaBlockDiag_def, h]

/-- Extracting the $i$-th diagonal block of `sigmaBlockDiag D` recovers `D i`. -/
@[simp, grind =]
theorem sigmaBlock_sigmaBlockDiag_same {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Zero 𝕜]
    (D : ∀ i : Fin r, Matrix (Fin (dims i)) (Fin (dims i)) 𝕜) (i : Fin r) :
    sigmaBlock (sigmaBlockDiag D) i i = D i := by
  ext a b; simp

/-- Extracting an off-diagonal block of `sigmaBlockDiag D` yields `0`. -/
@[simp, grind =]
theorem sigmaBlock_sigmaBlockDiag_of_ne {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Zero 𝕜]
    (D : ∀ i : Fin r, Matrix (Fin (dims i)) (Fin (dims i)) 𝕜) {i j : Fin r} (h : i ≠ j) :
    sigmaBlock (sigmaBlockDiag D) i j = 0 := by
  ext a b; simp [h]

/-- `sigmaBlockDiag` of identity blocks is the identity matrix. -/
@[simp, grind =]
theorem sigmaBlockDiag_one {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] :
    sigmaBlockDiag (fun i : Fin r ↦ (1 : Matrix (Fin (dims i)) (Fin (dims i)) 𝕜)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨i, a⟩ : SigmaBlockIdx dims) ≠ ⟨i, b⟩ :=
        fun h ↦ hab (eq_of_heq (Sigma.mk.inj h).2)
      simp [hab, one_apply_ne hne]
  · have hne : (⟨i, a⟩ : SigmaBlockIdx dims) ≠ ⟨j, b⟩ := fun h ↦ hij (congr_arg Sigma.fst h)
    simp [hij, one_apply_ne hne]

/-- `sigmaBlockDiag` commutes with blockwise multiplication. -/
theorem sigmaBlockDiag_mul {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (D₁ D₂ : ∀ i : Fin r, Matrix (Fin (dims i)) (Fin (dims i)) 𝕜) :
    sigmaBlockDiag D₁ * sigmaBlockDiag D₂ = sigmaBlockDiag (fun i ↦ D₁ i * D₂ i) := by
  apply sigmaBlock_ext; intro i j; rw [sigmaBlock_mul]
  by_cases hij : i = j
  · subst hij
    rw [sigmaBlock_sigmaBlockDiag_same, Finset.sum_eq_single i]
    · simp
    · intro l _ hli; rw [sigmaBlock_sigmaBlockDiag_of_ne D₁ hli.symm, Matrix.zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [sigmaBlock_sigmaBlockDiag_of_ne _ hij]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hil : i = l
    · subst hil; rw [sigmaBlock_sigmaBlockDiag_of_ne D₂ hij, Matrix.mul_zero]
    · rw [sigmaBlock_sigmaBlockDiag_of_ne D₁ hil, Matrix.zero_mul]

/-- A `sigmaBlockDiag` matrix is nonsingular iff every diagonal block is nonsingular. -/
theorem isUnit_sigmaBlockDiag_iff {r : ℕ} {dims : Fin r → ℕ} {𝕜 : Type*} [Field 𝕜]
    (D : ∀ i : Fin r, Matrix (Fin (dims i)) (Fin (dims i)) 𝕜) :
    IsUnit (sigmaBlockDiag D) ↔ ∀ i : Fin r, IsUnit (D i) := by
  constructor
  · intro h i
    rcases isUnit_iff_exists.mp h with ⟨N, hMN, hNM⟩
    refine isUnit_iff_exists.mpr ⟨sigmaBlock N i i, ?_, ?_⟩
    · have hi := congr_arg (fun X ↦ sigmaBlock X i i) hMN
      rw [sigmaBlock_mul, ← sigmaBlockDiag_one, sigmaBlock_sigmaBlockDiag_same,
        Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro l _ hli; rw [sigmaBlock_sigmaBlockDiag_of_ne D hli.symm, Matrix.zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · have hi := congr_arg (fun X ↦ sigmaBlock X i i) hNM
      rw [sigmaBlock_mul, ← sigmaBlockDiag_one, sigmaBlock_sigmaBlockDiag_same,
        Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro l _ hli; rw [sigmaBlock_sigmaBlockDiag_of_ne D hli, Matrix.mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · intro h
    refine isUnit_iff_exists.mpr ⟨sigmaBlockDiag (fun i ↦ (D i)⁻¹), ?_, ?_⟩
    · rw [sigmaBlockDiag_mul]
      have h1 : (fun i : Fin r ↦ D i * (D i)⁻¹) = fun _ ↦ 1 :=
        funext fun i ↦ Matrix.mul_nonsing_inv (D i) ((Matrix.isUnit_iff_isUnit_det _).mp (h i))
      rw [h1, sigmaBlockDiag_one]
    · rw [sigmaBlockDiag_mul]
      have h1 : (fun i : Fin r ↦ (D i)⁻¹ * D i) = fun _ ↦ 1 :=
        funext fun i ↦ Matrix.nonsing_inv_mul (D i) ((Matrix.isUnit_iff_isUnit_det _).mp (h i))
      rw [h1, sigmaBlockDiag_one]

/-- Simultaneous unitary reduction of a pair $(H, S)$ with $0 \ne H = H^* \ge 0$ and $S = -S^*$ to
the split staircase form: $U^* H U = \mathrm{diag}(H_{11}, 0)$ with $H_{11} > 0$, and $U^* S U$
block tridiagonal skew-Hermitian with zero last block row/column off the diagonal and full-row-rank
subdiagonal blocks $S_{i, i-1} = [\Sigma_{i, i-1}\; 0]$ for $2 \le i \le r - 1$. -/
structure SplitStaircaseForm {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H S : Matrix (Fin n) (Fin n) 𝕜) where
  /-- Number of staircase blocks $r \ge 2$. -/
  r : ℕ
  /-- At least two blocks ($H_{11}$ and the singular remainder, possibly $0 \times 0$). -/
  two_le_r : 2 ≤ r
  /-- Block sizes $(n_1, \dots, n_r)$. -/
  dims : Fin r → ℕ
  /-- Block sizes partition $n$. -/
  sum_dims : ∑ i : Fin r, dims i = n
  /-- Strictly positive block sizes $n_1, \dots, n_{r-1} > 0$. -/
  dims_pos : ∀ i : Fin r, i.1 + 1 < r → 0 < dims i
  /-- Nonincreasing block sizes $n_1 \ge n_2 \ge \cdots \ge n_{r-1}$. -/
  dims_antitone : ∀ i j : Fin r, i ≤ j → j.1 + 1 < r → dims j ≤ dims i
  /-- Unitary similarity factor $U \in U(n)$. -/
  U : unitaryGroup (Fin n) 𝕜
  /-- Index equivalence identifying $\Sigma_i \mathrm{Fin}(n_i)$ with $\mathrm{Fin}\, n$. -/
  equiv : SigmaBlockIdx dims ≃ Fin n
  /-- Top-left $(0, 0)$ block $H_{11}$ of $U^* H U$ is Hermitian positive definite. -/
  posDef_H₀₀ : (sigmaBlock
    (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) ⟨0, by omega⟩ ⟨0, by omega⟩).PosDef
  /-- All blocks of $U^* H U$ outside $(0, 0)$ vanish. -/
  H_blk_eq_zero : ∀ i j : Fin r, (i.1 ≠ 0 ∨ j.1 ≠ 0) →
    sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) i j = 0
  /-- Every diagonal block $S_{i, i}$ of $U^* S U$ is skew-Hermitian. -/
  skew_S_diag : ∀ i : Fin r,
    sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) i i =
    -(sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) i i)ᴴ
  /-- Off-diagonal blocks in the last block row of $U^* S U$ vanish. -/
  S_blk_last_row : ∀ j : Fin r, j.1 + 1 < r →
    sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) ⟨r - 1, by omega⟩ j = 0
  /-- Off-diagonal blocks in the last block column of $U^* S U$ vanish. -/
  S_blk_last_col : ∀ i : Fin r, i.1 + 1 < r →
    sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) i ⟨r - 1, by omega⟩ = 0
  /-- Blocks of $U^* S U$ at distance greater than $1$ from the main diagonal vanish. -/
  S_blk_tridiag : ∀ i j : Fin r, (i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) →
    sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) i j = 0
  /-- Blockwise skew-Hermitian symmetry $S_{j, i} = -S_{i, j}^*$ of $U^* S U$. -/
  S_blk_skew : ∀ i j : Fin r,
    sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) j i =
    -(sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      equiv.symm equiv.symm) i j)ᴴ
  /-- Each active subdiagonal block $S_{k+1, k}$ ($k + 2 < r$) has the form $[\Sigma_{k+1, k}\; 0]$
  with nonsingular $\Sigma_{k+1, k}$. -/
  subdiag_sigma : ∀ (k : ℕ) (hk : k + 2 < r),
    ∃ Sigma_mat : Matrix (Fin (dims ⟨k + 1, by omega⟩)) (Fin (dims ⟨k + 1, by omega⟩)) 𝕜,
      IsUnit Sigma_mat ∧
      sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
        equiv.symm equiv.symm) ⟨k + 1, by omega⟩ ⟨k, by omega⟩ =
      Matrix.of fun a b ↦ if hb : b.1 < dims ⟨k + 1, by omega⟩ then Sigma_mat a ⟨b.1, hb⟩ else 0

namespace SplitStaircaseForm
variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {H S : Matrix (Fin n) (Fin n) 𝕜}

/-- Transformed Hermitian part $U^* H U$ reindexed onto `SigmaBlockIdx st.dims`. -/
@[expose] noncomputable def hBlk (st : SplitStaircaseForm H S) :
    Matrix (SigmaBlockIdx st.dims) (SigmaBlockIdx st.dims) 𝕜 :=
  (((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H * (st.U : Matrix (Fin n) (Fin n) 𝕜)).reindex
    st.equiv.symm st.equiv.symm)

/-- Definitional formula for `SplitStaircaseForm.hBlk`. -/
theorem H_blk_def (st : SplitStaircaseForm H S) :
    st.hBlk = (((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H *
      (st.U : Matrix (Fin n) (Fin n) 𝕜)).reindex st.equiv.symm st.equiv.symm) := by
  rfl

/-- Transformed skew-Hermitian part $U^* S U$ reindexed onto `SigmaBlockIdx st.dims`. -/
@[expose] noncomputable def sBlk (st : SplitStaircaseForm H S) :
    Matrix (SigmaBlockIdx st.dims) (SigmaBlockIdx st.dims) 𝕜 :=
  (((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (st.U : Matrix (Fin n) (Fin n) 𝕜)).reindex
    st.equiv.symm st.equiv.symm)

/-- Definitional formula for `SplitStaircaseForm.sBlk`. -/
theorem S_blk_def (st : SplitStaircaseForm H S) :
    st.sBlk = (((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S *
      (st.U : Matrix (Fin n) (Fin n) 𝕜)).reindex st.equiv.symm st.equiv.symm) := by
  rfl

/-- Transformed system matrix $U^* (H + S) U = H_{\mathrm{blk}} + S_{\mathrm{blk}}$ on
`SigmaBlockIdx st.dims`. -/
theorem reindex_conj_add_eq (st : SplitStaircaseForm H S) :
    (((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (H + S) * (st.U : Matrix (Fin n) (Fin n) 𝕜)).reindex
      st.equiv.symm st.equiv.symm) = st.hBlk + st.sBlk := by
  rw [H_blk_def, S_blk_def, Matrix.mul_add, Matrix.add_mul]; ext x y; simp

end SplitStaircaseForm

section StaircaseExistence
variable {𝕜 : Type*} [RCLike 𝕜]

private def finTwoPosDefEquiv (n : ℕ) : SigmaBlockIdx (![n, 0] : Fin 2 → ℕ) ≃ Fin n where
  toFun := fun ⟨i, a⟩ ↦
    Fin.cases (motive := fun l ↦ Fin (![n, 0] l) → Fin n) id
      (fun j b ↦ by have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0; exact Fin.elim0 b) i a
  invFun := fun a ↦ ⟨0, a⟩
  left_inv := fun ⟨i, a⟩ ↦ by
    refine Fin.cases (motive := fun l ↦ ∀ b : Fin (![n, 0] l),
      (⟨0, Fin.cases (motive := fun m ↦ Fin (![n, 0] m) → Fin n) id
        (fun j c ↦ by have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0; exact Fin.elim0 c)
        l b⟩ : SigmaBlockIdx ![n, 0]) = ⟨l, b⟩)
      (fun _ ↦ rfl)
      (fun j b ↦ by have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0; exact Fin.elim0 b) i a
  right_inv := fun _ ↦ rfl

@[simp]
private lemma finTwoPosDefEquiv_zero (n : ℕ) (a : Fin n) :
    finTwoPosDefEquiv n ⟨0, a⟩ = a := rfl

/-- Direct two-block split staircase form when $H$ is Hermitian positive definite ($n > 0$):
the decomposition holds trivially with $U = I$, $r = 2$, $n_1 = n$, and $n_2 = 0$. -/
noncomputable def splitStaircaseFormOfPosDef {n : ℕ} (hn : 0 < n)
    {H S : Matrix (Fin n) (Fin n) 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    SplitStaircaseForm H S where
  r := 2
  two_le_r := le_refl 2
  dims := ![n, 0]
  sum_dims := by simp [Fin.sum_univ_two]
  dims_pos := fun i hi ↦ by
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0; exact hn
  dims_antitone := fun i j hij hj ↦ by
    have hj0 : j = 0 := Fin.ext (by omega)
    have hi0 : i = 0 := Fin.ext (by simp [hj0] at hij; omega)
    subst hi0 hj0; exact le_refl _
  U := 1
  equiv := finTwoPosDefEquiv n
  posDef_H₀₀ := by
    have h1 : ((1 : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) = 1 := rfl
    have heq : sigmaBlock (((((1 : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H *
        ((1 : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).reindex
        (finTwoPosDefEquiv n).symm (finTwoPosDefEquiv n).symm)) 0 0 = H := by
      ext a b
      rw [sigmaBlock_apply, reindex_apply, submatrix_apply, h1, conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
      rfl
    change (sigmaBlock _ (0 : Fin 2) (0 : Fin 2)).PosDef
    rwa [heq]
  H_blk_eq_zero := fun i j hij ↦ by
    rcases hij with hi | hj
    · have hi1 : i = 1 := Fin.ext (by have := i.2; omega)
      subst hi1; ext a; exact Fin.elim0 a
    · have hj1 : j = 1 := Fin.ext (by have := j.2; omega)
      subst hj1; ext _ b; exact Fin.elim0 b
  skew_S_diag := fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · have h1 : ((1 : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) = 1 := rfl
      have hSeq : sigmaBlock (((((1 : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S *
          ((1 : unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).reindex
          (finTwoPosDefEquiv n).symm (finTwoPosDefEquiv n).symm)) 0 0 = S := by
        ext a b
        rw [sigmaBlock_apply, reindex_apply, submatrix_apply, h1, conjTranspose_one,
          Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
        rfl
      change sigmaBlock _ (0 : Fin 2) (0 : Fin 2) = -(sigmaBlock _ (0 : Fin 2) (0 : Fin 2))ᴴ
      rw [hSeq]
      exact hS
    · intro j; have hj0 : j = 0 := Subsingleton.elim _ _
      subst hj0; ext a; exact Fin.elim0 a
  S_blk_last_row := fun _ _ ↦ by
    change sigmaBlock _ (1 : Fin 2) _ = 0
    ext a; exact Fin.elim0 a
  S_blk_last_col := fun _ _ ↦ by
    change sigmaBlock _ _ (1 : Fin 2) = 0
    ext _ b; exact Fin.elim0 b
  S_blk_tridiag := fun i j hij ↦ by
    have := i.2; have := j.2; omega
  S_blk_skew := fun i j ↦ by
    ext a b
    simpa using congr_fun (congr_fun hS (finTwoPosDefEquiv n ⟨j, a⟩))
      (finTwoPosDefEquiv n ⟨i, b⟩)
  subdiag_sigma := fun _ hk ↦ by omega

@[simp, grind =]
theorem splitStaircaseFormOfPosDef_r {n : ℕ} (hn : 0 < n)
    {H S : Matrix (Fin n) (Fin n) 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    (splitStaircaseFormOfPosDef hn hH hS).r = 2 := by rfl

@[simp, grind =]
theorem splitStaircaseFormOfPosDef_U {n : ℕ} (hn : 0 < n)
    {H S : Matrix (Fin n) (Fin n) 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    (splitStaircaseFormOfPosDef hn hH hS).U = 1 := by rfl

theorem splitStaircaseFormOfPosDef_dims_zero {n : ℕ} (hn : 0 < n)
    {H S : Matrix (Fin n) (Fin n) 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    (splitStaircaseFormOfPosDef hn hH hS).dims
      ⟨0, by rw [splitStaircaseFormOfPosDef_r]; omega⟩ = n := by rfl

theorem splitStaircaseFormOfPosDef_dims_one {n : ℕ} (hn : 0 < n)
    {H S : Matrix (Fin n) (Fin n) 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ) :
    (splitStaircaseFormOfPosDef hn hH hS).dims
      ⟨1, by rw [splitStaircaseFormOfPosDef_r]; omega⟩ = 0 := by rfl

private lemma unitary_conjTranspose_mul_self {k : ℕ} (U : unitaryGroup (Fin k) 𝕜) :
    (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (U : Matrix (Fin k) (Fin k) 𝕜) = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma unitary_mul_conjTranspose_self {k : ℕ} (U : unitaryGroup (Fin k) 𝕜) :
    (U : Matrix (Fin k) (Fin k) 𝕜) * (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private lemma conj_skew {k : ℕ} {M : Matrix (Fin k) (Fin k) 𝕜} (hM : M = -Mᴴ)
    (Q : Matrix (Fin k) (Fin k) 𝕜) : Qᴴ * M * Q = -(Qᴴ * M * Q)ᴴ := by
  conv_lhs => rw [hM]
  simp only [Matrix.mul_neg, Matrix.neg_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private noncomputable def unitaryOfOrthonormalBasis {k : ℕ}
    (b : OrthonormalBasis (Fin k) 𝕜 (EuclideanSpace 𝕜 (Fin k))) : unitaryGroup (Fin k) 𝕜 := by
  let M : Matrix (Fin k) (Fin k) 𝕜 := Matrix.of fun i j ↦ (b j).ofLp i
  have hM : Mᴴ * M = 1 := by
    ext i j
    have hinner : ∑ l : Fin k, star ((b i).ofLp l) * (b j).ofLp l = ⟪b i, b j⟫_𝕜 := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [Matrix.mul_apply]; simp only [M, conjTranspose_apply, of_apply, hinner, b.inner_eq_ite]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact ⟨M, Matrix.mem_unitaryGroup_iff'.mpr hM⟩

private noncomputable def unitaryOfLinearIsometryEquiv {k : ℕ}
    (U_iso : EuclideanSpace 𝕜 (Fin k) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin k)) :
    unitaryGroup (Fin k) 𝕜 :=
  unitaryOfOrthonormalBasis ((EuclideanSpace.basisFun (Fin k) 𝕜).map U_iso)

private lemma toEuclideanLin_unitaryOfLinearIsometryEquiv {k : ℕ}
    (U_iso : EuclideanSpace 𝕜 (Fin k) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin k))
    (x : EuclideanSpace 𝕜 (Fin k)) :
    ((unitaryOfLinearIsometryEquiv U_iso : unitaryGroup (Fin k) 𝕜) :
      Matrix (Fin k) (Fin k) 𝕜).toEuclideanLin x = U_iso x := by
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  have hx : x = ∑ j : Fin k, x.ofLp j • e j := by
    ext i; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hsum : ∀ (f : Fin k → EuclideanSpace 𝕜 (Fin k)) (i : Fin k),
      (∑ j : Fin k, f j).ofLp i = ∑ j : Fin k, (f j).ofLp i := fun _ _ ↦ by simp
  have hsmul : ∀ (c : 𝕜) (v : EuclideanSpace 𝕜 (Fin k)) (i : Fin k),
      (c • v).ofLp i = c * v.ofLp i := fun _ _ _ ↦ rfl
  conv_rhs => rw [hx, map_sum]
  ext i; rw [hsum]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, unitaryOfLinearIsometryEquiv,
    unitaryOfOrthonormalBasis, of_apply, OrthonormalBasis.map_apply,
    LinearIsometryEquiv.map_smul, hsmul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private noncomputable def blockDiagUnitary {a b k : ℕ} (e : Fin a ⊕ Fin b ≃ Fin k)
    (U₁ : unitaryGroup (Fin a) 𝕜) (U₂ : unitaryGroup (Fin b) 𝕜) : unitaryGroup (Fin k) 𝕜 := by
  let B_mat := fromBlocks (U₁ : Matrix (Fin a) (Fin a) 𝕜) 0 0 (U₂ : Matrix (Fin b) (Fin b) 𝕜)
  let M : Matrix (Fin k) (Fin k) 𝕜 := B_mat.reindex e e
  have hMadj : Mᴴ = B_matᴴ.reindex e e := by ext x y; simp [M]
  have hM : Mᴴ * M = 1 := by
    rw [hMadj]; dsimp only [M, B_mat]
    rw [reindex_apply, reindex_apply, submatrix_mul_equiv _ _ _ e.symm,
      fromBlocks_conjTranspose, fromBlocks_multiply,
      unitary_conjTranspose_mul_self U₁, unitary_conjTranspose_mul_self U₂]
    simp [fromBlocks_one]
  exact ⟨M, Matrix.mem_unitaryGroup_iff'.mpr hM⟩

private lemma conj_blockDiagUnitary_reindex {a b k : ℕ} (e : Fin a ⊕ Fin b ≃ Fin k)
    (V : unitaryGroup (Fin a) 𝕜) (W : unitaryGroup (Fin b) 𝕜) (M : Matrix (Fin k) (Fin k) 𝕜) :
    let P := M.reindex e.symm e.symm
    let U_sub := blockDiagUnitary e V W
    (((U_sub : Matrix (Fin k) (Fin k) 𝕜)ᴴ * M *
      (U_sub : Matrix (Fin k) (Fin k) 𝕜)).reindex e.symm e.symm) =
    fromBlocks
      ((V : Matrix (Fin a) (Fin a) 𝕜)ᴴ * P.toBlocks₁₁ * (V : Matrix (Fin a) (Fin a) 𝕜))
      ((V : Matrix (Fin a) (Fin a) 𝕜)ᴴ * P.toBlocks₁₂ * (W : Matrix (Fin b) (Fin b) 𝕜))
      ((W : Matrix (Fin b) (Fin b) 𝕜)ᴴ * P.toBlocks₂₁ * (V : Matrix (Fin a) (Fin a) 𝕜))
      ((W : Matrix (Fin b) (Fin b) 𝕜)ᴴ * P.toBlocks₂₂ * (W : Matrix (Fin b) (Fin b) 𝕜)) := by
  intro P U_sub
  let B_mat := fromBlocks (V : Matrix (Fin a) (Fin a) 𝕜) 0 0 (W : Matrix (Fin b) (Fin b) 𝕜)
  have hUadj : (U_sub : Matrix (Fin k) (Fin k) 𝕜)ᴴ = B_matᴴ.submatrix e.symm e.symm := by
    ext x y; simp [U_sub, blockDiagUnitary, B_mat]
  have hUval : (U_sub : Matrix (Fin k) (Fin k) 𝕜) = B_mat.submatrix e.symm e.symm := rfl
  have hMeq : M = P.submatrix e.symm e.symm := by ext x y; simp [P]
  have houter : ∀ Q : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) 𝕜,
      (Q.submatrix e.symm e.symm).reindex e.symm e.symm = Q := fun Q ↦ by ext x y; simp
  conv_lhs => rw [hUadj, hUval, hMeq]
  rw [submatrix_mul_equiv _ _ _ e.symm, submatrix_mul_equiv _ _ _ e.symm, houter]
  dsimp only [B_mat]
  rw [← fromBlocks_toBlocks P, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp

private def sigmaConsEquiv {s : ℕ} (d₀ : ℕ) (tailDims : Fin s → ℕ) :
    SigmaBlockIdx (Fin.cons (α := fun _ ↦ ℕ) d₀ tailDims) ≃
      Fin d₀ ⊕ SigmaBlockIdx tailDims where
  toFun := fun ⟨i, a⟩ ↦
    Fin.cases (motive := fun i ↦ Fin (Fin.cons (α := fun _ ↦ ℕ) d₀ tailDims i) →
      Fin d₀ ⊕ SigmaBlockIdx tailDims)
      (fun a₀ ↦ Sum.inl a₀) (fun j aj ↦ Sum.inr ⟨j, aj⟩) i a
  invFun
    | Sum.inl a => ⟨(0 : Fin (s + 1)), a⟩
    | Sum.inr ⟨j, a⟩ => ⟨j.succ, a⟩
  left_inv := fun ⟨i, a⟩ ↦ by
    refine Fin.cases (motive := fun i' ↦
      ∀ a' : Fin (Fin.cons (α := fun _ ↦ ℕ) d₀ tailDims i'),
        (match Fin.cases (motive := fun l ↦ Fin (Fin.cons (α := fun _ ↦ ℕ) d₀ tailDims l) →
            Fin d₀ ⊕ SigmaBlockIdx tailDims)
            (fun a₀ ↦ Sum.inl a₀) (fun j aj ↦ Sum.inr ⟨j, aj⟩) i' a' with
          | Sum.inl b => (⟨(0 : Fin (s + 1)), b⟩ :
              SigmaBlockIdx (Fin.cons (α := fun _ ↦ ℕ) d₀ tailDims))
          | Sum.inr ⟨j, b⟩ => ⟨j.succ, b⟩) = ⟨i', a'⟩)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) i a
  right_inv := by rintro (a | ⟨j, a⟩) <;> rfl

private lemma antitone_pos_iff_lt_card {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) (i : Fin n) :
    0 < f i ↔ i.1 < (Finset.univ.filter fun j : Fin n ↦ 0 < f j).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun j : Fin n ↦ 0 < f j) := fun j hj ↦ by
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact lt_of_lt_of_le hi (hf hj)
    have hcard_le := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard_le; omega
  · intro hlt; by_contra hni
    have hsub : (Finset.univ.filter fun j : Fin n ↦ 0 < f j) ⊆ Finset.Iio i := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]; by_contra hji
      exact hni (lt_of_lt_of_le hj (hf (not_lt.mp hji)))
    have hcard_le := Finset.card_le_card hsub; rw [Fin.card_Iio] at hcard_le; omega

private lemma exists_posSemidef_rank_split {n : ℕ} {H : Matrix (Fin n) (Fin n) 𝕜}
    (hH : H.PosSemidef) (hH_ne : H ≠ 0) :
    ∃ n₁ : ℕ, 0 < n₁ ∧ n₁ ≤ n ∧
      ∃ (U₁ : unitaryGroup (Fin n) 𝕜) (e₀ : Fin n₁ ⊕ Fin (n - n₁) ≃ Fin n)
        (H₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜),
        H₁₁.PosDef ∧
        ((U₁ : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H * (U₁ : Matrix (Fin n) (Fin n) 𝕜)).reindex
          e₀.symm e₀.symm = fromBlocks H₁₁ 0 0 0 := by
  have hSymm : H.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  have hfr : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let b := hSymm.eigenvectorBasis hfr
  let ev : Fin n → ℝ := hSymm.eigenvalues hfr
  have hev_anti : Antitone ev := hSymm.eigenvalues_antitone hfr
  have hev_nonneg : ∀ i : Fin n, 0 ≤ ev i := fun i ↦ by
    have hray : ⟪b i, H.toEuclideanLin (b i)⟫_𝕜 = (ev i : 𝕜) := by
      rw [hSymm.apply_eigenvectorBasis hfr i, inner_smul_right, b.inner_eq_ite]
      simp [ev]
    have hdot : ⟪b i, H.toEuclideanLin (b i)⟫_𝕜 = star (b i).ofLp ⬝ᵥ H *ᵥ (b i).ofLp := by
      simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, RCLike.inner_apply,
        ← RCLike.star_def, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hnn := hH.re_dotProduct_nonneg (b i).ofLp
    rwa [← hdot, hray, RCLike.ofReal_re] at hnn
  let S_pos := Finset.univ.filter fun i : Fin n ↦ 0 < ev i
  let n₁ := S_pos.card
  have hn₁_le : n₁ ≤ n := by
    simpa [n₁, S_pos] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ 0 < ev i)
  have hn₁_pos : 0 < n₁ := by
    by_contra h0
    have hcard0 : S_pos.card = 0 := Nat.eq_zero_of_not_pos h0
    have hev_zero : ∀ i : Fin n, ev i = 0 := fun i ↦ by
      have hnot : ¬ 0 < ev i := by
        rw [antitone_pos_iff_lt_card hev_anti]; change ¬ i.1 < S_pos.card; omega
      exact le_antisymm (not_lt.mp hnot) (hev_nonneg i)
    have hLin0 : H.toEuclideanLin = 0 := b.toBasis.ext fun i ↦ by
      change H.toEuclideanLin (hSymm.eigenvectorBasis hfr i) = 0
      rw [hSymm.apply_eigenvectorBasis hfr i]; change (ev i : 𝕜) • _ = 0; simp [hev_zero i]
    apply hH_ne; ext i j
    have hij := congr_arg (fun v ↦ v.ofLp i)
      (LinearMap.congr_fun hLin0 (EuclideanSpace.single j 1))
    simpa [toEuclideanLin, EuclideanSpace.single] using hij
  let U₁ := unitaryOfOrthonormalBasis b
  have hdiag : (U₁ : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H * (U₁ : Matrix (Fin n) (Fin n) 𝕜) =
      diagonal (fun i : Fin n ↦ (ev i : 𝕜)) := by
    ext i j
    have hcol : ∀ k : Fin n, (H * (U₁ : Matrix (Fin n) (Fin n) 𝕜)) k j =
        (ev j : 𝕜) * (b j).ofLp k := fun k ↦ by
      have heig := congr_arg (fun v ↦ v.ofLp k) (hSymm.apply_eigenvectorBasis hfr j)
      change (H *ᵥ (b j).ofLp) k = (ev j : 𝕜) * (b j).ofLp k at heig
      simpa [mulVec, dotProduct, U₁, unitaryOfOrthonormalBasis, Matrix.mul_apply] using heig
    have hinner : ∑ k : Fin n, star ((b i).ofLp k) * (b j).ofLp k = ⟪b i, b j⟫_𝕜 := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hsum_eq : ∑ k : Fin n, ((U₁ : Matrix (Fin n) (Fin n) 𝕜)ᴴ i k) *
        ((H * (U₁ : Matrix (Fin n) (Fin n) 𝕜)) k j) =
        ∑ k : Fin n, star ((b i).ofLp k) * ((ev j : 𝕜) * (b j).ofLp k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]; rfl
    rw [hsum_eq]
    calc ∑ k : Fin n, star ((b i).ofLp k) * ((ev j : 𝕜) * (b j).ofLp k)
        = (ev j : 𝕜) * ∑ k : Fin n, star ((b i).ofLp k) * (b j).ofLp k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = diagonal (fun l : Fin n ↦ (ev l : 𝕜)) i j := by
          rw [hinner, b.inner_eq_ite]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
  let e₀ : Fin n₁ ⊕ Fin (n - n₁) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn₁_le))
  let H₁₁ : Matrix (Fin n₁) (Fin n₁) 𝕜 := diagonal (fun a : Fin n₁ ↦ (ev (e₀ (Sum.inl a)) : 𝕜))
  have hH₁₁_pos : H₁₁.PosDef := Matrix.posDef_diagonal_iff.mpr fun a ↦ RCLike.ofReal_pos.mpr (by
    rw [antitone_pos_iff_lt_card hev_anti]
    have hval : (e₀ (Sum.inl a)).1 = a.1 := by simp [e₀]
    rw [hval]; exact a.2)
  refine ⟨n₁, hn₁_pos, hn₁_le, U₁, e₀, H₁₁, hH₁₁_pos, ?_⟩
  rw [hdiag]; ext x y
  rcases x with a | a <;> rcases y with c | c
  · simp [H₁₁, diagonal_apply, e₀.injective.eq_iff]
  · simp [e₀.injective.eq_iff]
  · simp [e₀.injective.eq_iff]
  · simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, fromBlocks_apply₂₂]
    by_cases hac : a = c
    · subst hac
      have hge : n₁ ≤ (e₀ (Sum.inr a)).1 := by simp [e₀]
      have hnot : ¬ 0 < ev (e₀ (Sum.inr a)) := by
        rw [antitone_pos_iff_lt_card hev_anti]; change ¬ (e₀ (Sum.inr a)).1 < n₁; omega
      simp [le_antisymm (not_lt.mp hnot) (hev_nonneg _)]
    · have hne : e₀ (Sum.inr a) ≠ e₀ (Sum.inr c) :=
        fun h ↦ hac (Sum.inr_injective (e₀.injective h))
      simp [hne]

private structure StaircaseTailResult (m p : ℕ) (B : Matrix (Fin m) (Fin p) 𝕜)
    (T : Matrix (Fin m) (Fin m) 𝕜) where
  s : ℕ
  one_le_s : 1 ≤ s
  tailDims : Fin s → ℕ
  sum_tailDims : ∑ i : Fin s, tailDims i = m
  tailDims_pos : ∀ i : Fin s, i.1 + 1 < s → 0 < tailDims i
  tailDims_le_p : ∀ i : Fin s, i.1 + 1 < s → tailDims i ≤ p
  tailDims_antitone : ∀ i j : Fin s, i ≤ j → j.1 + 1 < s → tailDims j ≤ tailDims i
  V : unitaryGroup (Fin p) 𝕜
  W : unitaryGroup (Fin m) 𝕜
  tailEquiv : SigmaBlockIdx tailDims ≃ Fin m
  B_zero_outside_top : ∀ i : Fin s, (i.1 ≠ 0 ∨ i.1 + 1 = s) →
    (Matrix.of fun (a : Fin (tailDims i)) (b : Fin p) ↦
      ((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V : Matrix (Fin p) (Fin p) 𝕜))
        (tailEquiv ⟨i, a⟩) b) = 0
  B_top_sigma : ∀ _h1 : 1 < s,
    ∃ Sigma₀ : Matrix (Fin (tailDims ⟨0, by omega⟩)) (Fin (tailDims ⟨0, by omega⟩)) 𝕜,
      IsUnit Sigma₀ ∧
      (Matrix.of fun (a : Fin (tailDims ⟨0, by omega⟩)) (b : Fin p) ↦
        ((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V : Matrix (Fin p) (Fin p) 𝕜))
          (tailEquiv ⟨⟨0, by omega⟩, a⟩) b) =
      Matrix.of fun a b ↦ if hb : b.1 < tailDims ⟨0, by omega⟩ then Sigma₀ a ⟨b.1, hb⟩ else 0
  T_skew : ∀ i j : Fin s,
    sigmaBlock (((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T * (W : Matrix (Fin m) (Fin m) 𝕜)).reindex
      tailEquiv.symm tailEquiv.symm) j i =
    -(sigmaBlock (((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T * (W : Matrix (Fin m) (Fin m) 𝕜)).reindex
      tailEquiv.symm tailEquiv.symm) i j)ᴴ
  T_last_row : ∀ j : Fin s, j.1 + 1 < s →
    sigmaBlock (((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T * (W : Matrix (Fin m) (Fin m) 𝕜)).reindex
      tailEquiv.symm tailEquiv.symm) ⟨s - 1, by omega⟩ j = 0
  T_last_col : ∀ i : Fin s, i.1 + 1 < s →
    sigmaBlock (((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T * (W : Matrix (Fin m) (Fin m) 𝕜)).reindex
      tailEquiv.symm tailEquiv.symm) i ⟨s - 1, by omega⟩ = 0
  T_tridiag : ∀ i j : Fin s, (i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) →
    sigmaBlock (((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T * (W : Matrix (Fin m) (Fin m) 𝕜)).reindex
      tailEquiv.symm tailEquiv.symm) i j = 0
  T_subdiag_sigma : ∀ (k : ℕ) (hk : k + 2 < s),
    ∃ Sigma_mat : Matrix (Fin (tailDims ⟨k + 1, by omega⟩)) (Fin (tailDims ⟨k + 1, by omega⟩)) 𝕜,
      IsUnit Sigma_mat ∧
      sigmaBlock (((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T * (W : Matrix (Fin m) (Fin m) 𝕜)).reindex
        tailEquiv.symm tailEquiv.symm) ⟨k + 1, by omega⟩ ⟨k, by omega⟩ =
      Matrix.of fun a b ↦
        if hb : b.1 < tailDims ⟨k + 1, by omega⟩ then Sigma_mat a ⟨b.1, hb⟩ else 0

private lemma exists_rect_svd_matrix {m p : ℕ} (B : Matrix (Fin m) (Fin p) 𝕜) (hB : B ≠ 0) :
    ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ q ≤ p ∧
      ∃ (W₀ : unitaryGroup (Fin m) 𝕜) (V₀ : unitaryGroup (Fin p) 𝕜)
        (Sigma₀ : Matrix (Fin q) (Fin q) 𝕜), IsUnit Sigma₀ ∧
        (W₀ : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V₀ : Matrix (Fin p) (Fin p) 𝕜) =
          Matrix.of fun (a : Fin m) (b : Fin p) ↦
            if ha : a.1 < q then if hb : b.1 < q then Sigma₀ ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
            else 0 := by
  let L := B.toEuclideanLin
  let e_p := EuclideanSpace.basisFun (Fin p) 𝕜
  let e_m := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨U_iso, V_iso, hL⟩ := L.exists_linearIsometryEquiv_eq_comp_toLin_comp e_p e_m
  let q := Module.finrank 𝕜 (LinearMap.range L)
  have hL_ne : L ≠ 0 := fun h0 ↦ hB (by
    ext i j
    have hij := congr_arg (fun v ↦ v.ofLp i)
      (LinearMap.congr_fun h0 (EuclideanSpace.single j 1))
    simpa [L, toEuclideanLin, EuclideanSpace.single] using hij)
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : Module.finrank 𝕜 (LinearMap.range L) = 0 := Nat.eq_zero_of_not_pos h0
    exact hL_ne (LinearMap.range_eq_bot.mp ((Submodule.finrank_eq_zero (R := 𝕜)).mp hq0))
  have hq_m : q ≤ m := by
    simpa [q, finrank_euclideanSpace, Fintype.card_fin] using
      Submodule.finrank_le (LinearMap.range L)
  have hq_p : q ≤ p := by
    simpa [q, finrank_euclideanSpace, Fintype.card_fin] using L.finrank_range_le
  let W₀ := unitaryOfLinearIsometryEquiv U_iso
  let V₀ := unitaryOfLinearIsometryEquiv V_iso.symm
  let D_svd : Matrix (Fin m) (Fin p) 𝕜 :=
    Matrix.of fun a b ↦ if (a : ℕ) = b then (L.singularValues b : 𝕜) else 0
  have hB_eq : B = (W₀ : Matrix (Fin m) (Fin m) 𝕜) * D_svd *
      (V₀ : Matrix (Fin p) (Fin p) 𝕜)ᴴ := by
    ext i j; let x := e_p j
    have h1 : (L x).ofLp i = B i j := by
      simp [L, x, e_p, toEuclideanLin, EuclideanSpace.basisFun_apply]
    have hV : ((V₀ : Matrix (Fin p) (Fin p) 𝕜)ᴴ).toEuclideanLin x = V_iso x := by
      have hsymm := toEuclideanLin_unitaryOfLinearIsometryEquiv V_iso.symm (V_iso x)
      simp only [LinearIsometryEquiv.symm_apply_apply] at hsymm
      calc ((V₀ : Matrix (Fin p) (Fin p) 𝕜)ᴴ).toEuclideanLin x
          = ((V₀ : Matrix (Fin p) (Fin p) 𝕜)ᴴ).toEuclideanLin
              (((V₀ : Matrix (Fin p) (Fin p) 𝕜)).toEuclideanLin (V_iso x)) := by rw [hsymm]
        _ = (((V₀ : Matrix (Fin p) (Fin p) 𝕜)ᴴ *
              (V₀ : Matrix (Fin p) (Fin p) 𝕜)).toEuclideanLin) (V_iso x) := by
              simp [toEuclideanLin, toLpLin_mul_same]
        _ = V_iso x := by rw [unitary_conjTranspose_mul_self V₀]; simp [toEuclideanLin]
    have hD_lin : ∀ y : EuclideanSpace 𝕜 (Fin p),
        Matrix.toLin e_p.toBasis e_m.toBasis D_svd y = D_svd.toEuclideanLin y :=
      fun y ↦ LinearMap.congr_fun (e_p.toBasis.ext fun l ↦ by
        rw [Matrix.toLin_self]; ext r
        simp [e_p, e_m, toEuclideanLin, EuclideanSpace.basisFun_apply, mulVec, dotProduct,
          Pi.single_apply]) y
    have h2 : (L x).ofLp i = (((W₀ : Matrix (Fin m) (Fin m) 𝕜) * D_svd *
        (V₀ : Matrix (Fin p) (Fin p) 𝕜)ᴴ) *ᵥ x.ofLp) i := by
      have hLx := congr_arg (fun f ↦ (f x).ofLp i) hL
      change (L x).ofLp i =
        (U_iso (Matrix.toLin e_p.toBasis e_m.toBasis D_svd (V_iso x))).ofLp i at hLx
      rw [hLx, hD_lin, ← hV, ← toEuclideanLin_unitaryOfLinearIsometryEquiv U_iso]
      simp [W₀, toEuclideanLin, Matrix.mul_assoc]
    rw [← h1, h2]
    simp [x, e_p, EuclideanSpace.basisFun_apply, mulVec, dotProduct]
  have hWB : (W₀ : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V₀ : Matrix (Fin p) (Fin p) 𝕜) = D_svd := by
    rw [hB_eq]
    calc (W₀ : Matrix (Fin m) (Fin m) 𝕜)ᴴ *
          ((W₀ : Matrix (Fin m) (Fin m) 𝕜) * D_svd * (V₀ : Matrix (Fin p) (Fin p) 𝕜)ᴴ) *
          (V₀ : Matrix (Fin p) (Fin p) 𝕜)
        = ((W₀ : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (W₀ : Matrix (Fin m) (Fin m) 𝕜)) * D_svd *
          ((V₀ : Matrix (Fin p) (Fin p) 𝕜)ᴴ * (V₀ : Matrix (Fin p) (Fin p) 𝕜)) := by
          simp only [Matrix.mul_assoc]
      _ = D_svd := by
          rw [unitary_conjTranspose_mul_self W₀, unitary_conjTranspose_mul_self V₀,
            Matrix.one_mul, Matrix.mul_one]
  let Sigma₀ : Matrix (Fin q) (Fin q) 𝕜 := diagonal (fun c : Fin q ↦ (L.singularValues c.1 : 𝕜))
  have hSigma_unit : IsUnit Sigma₀ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro c _
    rw [RCLike.ofReal_ne_zero, ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    change ¬ q ≤ c.1; exact not_le.mpr c.2
  refine ⟨q, hq_pos, hq_m, hq_p, W₀, V₀, Sigma₀, hSigma_unit, ?_⟩
  rw [hWB]; ext a b; simp only [D_svd, Sigma₀, of_apply]
  by_cases ha : a.1 < q
  · by_cases hb : b.1 < q
    · simp only [ha, hb, ↓reduceDIte]
      by_cases hab : a.1 = b.1
      · have hfin : (⟨a.1, ha⟩ : Fin q) = ⟨b.1, hb⟩ := Fin.ext hab
        rw [hfin]; simp [hab]
      · simp [hab]
    · simp [ha, hb, show a.1 ≠ b.1 by omega]
  · by_cases hab : a.1 = b.1
    · have h0 : L.singularValues b.1 = 0 :=
        L.singularValues_eq_zero_iff_le_finrank_range.mpr (by change q ≤ b.1; omega)
      simp [hab, h0]
    · simp [ha, hab]

private lemma liftStaircaseSkewBlocks {d₀ m k : ℕ} (hd₀ : 0 < d₀) (hk : d₀ + m = k)
    (e : Fin d₀ ⊕ Fin m ≃ Fin k) {S_mat : Matrix (Fin k) (Fin k) 𝕜} (hS : S_mat = -S_matᴴ)
    (tail : StaircaseTailResult m d₀
      (S_mat.reindex e.symm e.symm).toBlocks₂₁ (S_mat.reindex e.symm e.symm).toBlocks₂₂) :
    let dims := Fin.cons (α := fun _ ↦ ℕ) d₀ tail.tailDims
    let U_sub := blockDiagUnitary e tail.V tail.W
    let equiv := (sigmaConsEquiv d₀ tail.tailDims).trans
      ((Equiv.sumCongr (Equiv.refl (Fin d₀)) tail.tailEquiv).trans e)
    let M_blk := (((U_sub : Matrix (Fin k) (Fin k) 𝕜)ᴴ * S_mat *
      (U_sub : Matrix (Fin k) (Fin k) 𝕜)).reindex equiv.symm equiv.symm)
    (∑ i : Fin (tail.s + 1), dims i = k) ∧
    (∀ i : Fin (tail.s + 1), i.1 + 1 < tail.s + 1 → 0 < dims i) ∧
    (∀ i j : Fin (tail.s + 1), i ≤ j → j.1 + 1 < tail.s + 1 → dims j ≤ dims i) ∧
    (∀ i j : Fin (tail.s + 1), sigmaBlock M_blk j i = -(sigmaBlock M_blk i j)ᴴ) ∧
    (∀ j : Fin (tail.s + 1), j.1 + 1 < tail.s + 1 →
      sigmaBlock M_blk ⟨(tail.s + 1) - 1, by omega⟩ j = 0) ∧
    (∀ i : Fin (tail.s + 1), i.1 + 1 < tail.s + 1 →
      sigmaBlock M_blk i ⟨(tail.s + 1) - 1, by omega⟩ = 0) ∧
    (∀ i j : Fin (tail.s + 1), (i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) → sigmaBlock M_blk i j = 0) ∧
    (∀ (idx : ℕ) (hidx : idx + 2 < tail.s + 1),
      ∃ Sigma_mat : Matrix (Fin (dims ⟨idx + 1, by omega⟩)) (Fin (dims ⟨idx + 1, by omega⟩)) 𝕜,
        IsUnit Sigma_mat ∧ sigmaBlock M_blk ⟨idx + 1, by omega⟩ ⟨idx, by omega⟩ =
          Matrix.of fun a b ↦
            if hb : b.1 < dims ⟨idx + 1, by omega⟩ then Sigma_mat a ⟨b.1, hb⟩ else 0) := by
  intro dims U_sub equiv M_blk
  have hblocks := conj_blockDiagUnitary_reindex e tail.V tail.W S_mat
  dsimp only at hblocks
  have hM_skew := conj_skew hS (U_sub : Matrix (Fin k) (Fin k) 𝕜)
  have hSub_succ_zero : ∀ j : Fin tail.s,
      sigmaBlock M_blk j.succ 0 = Matrix.of fun (a : Fin (tail.tailDims j)) (b : Fin d₀) ↦
        ((tail.W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (S_mat.reindex e.symm e.symm).toBlocks₂₁ *
          (tail.V : Matrix (Fin d₀) (Fin d₀) 𝕜)) (tail.tailEquiv ⟨j, a⟩) b := fun j ↦ by
    ext a b
    rw [sigmaBlock_apply]
    have h := congr_fun (congr_fun hblocks (Sum.inr (tail.tailEquiv ⟨j, a⟩))) (Sum.inl b)
    have h1 : equiv ⟨j.succ, a⟩ = e (Sum.inr (tail.tailEquiv ⟨j, a⟩)) := rfl
    have h0 : equiv ⟨0, b⟩ = e (Sum.inl b) := rfl
    simp only [M_blk, U_sub, reindex_apply, Equiv.symm_symm, submatrix_apply, h1, h0]
    exact h
  have hSub_succ_succ : ∀ i j : Fin tail.s,
      sigmaBlock M_blk i.succ j.succ = sigmaBlock (((tail.W : Matrix (Fin m) (Fin m) 𝕜)ᴴ *
        (S_mat.reindex e.symm e.symm).toBlocks₂₂ * (tail.W : Matrix (Fin m) (Fin m) 𝕜)).reindex
        tail.tailEquiv.symm tail.tailEquiv.symm) i j := fun i j ↦ by
    ext a b
    have h := congr_fun (congr_fun hblocks
      (Sum.inr (tail.tailEquiv ⟨i, a⟩))) (Sum.inr (tail.tailEquiv ⟨j, b⟩))
    have h1 : equiv ⟨i.succ, a⟩ = e (Sum.inr (tail.tailEquiv ⟨i, a⟩)) := rfl
    have h2 : equiv ⟨j.succ, b⟩ = e (Sum.inr (tail.tailEquiv ⟨j, b⟩)) := rfl
    change M_blk ⟨i.succ, a⟩ ⟨j.succ, b⟩ =
      (((tail.W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (S_mat.reindex e.symm e.symm).toBlocks₂₂ *
        (tail.W : Matrix (Fin m) (Fin m) 𝕜)).reindex tail.tailEquiv.symm tail.tailEquiv.symm)
        ⟨i, a⟩ ⟨j, b⟩
    simpa only [M_blk, U_sub, reindex_apply, Equiv.symm_symm, submatrix_apply, h1, h2,
      fromBlocks_apply₂₂] using h
  have hAllSkew : ∀ i j : Fin (tail.s + 1), sigmaBlock M_blk j i = -(sigmaBlock M_blk i j)ᴴ := by
    intro i j; ext a b
    exact congr_fun (congr_fun hM_skew (equiv ⟨j, a⟩)) (equiv ⟨i, b⟩)
  have hLastRow : ∀ j : Fin (tail.s + 1), j.1 + 1 < tail.s + 1 →
      sigmaBlock M_blk ⟨(tail.s + 1) - 1, by omega⟩ j = 0 := by
    intro j hj; have hs1 := tail.one_le_s
    let j_last : Fin tail.s := ⟨tail.s - 1, by omega⟩
    have hlast : (⟨(tail.s + 1) - 1, by omega⟩ : Fin (tail.s + 1)) = j_last.succ := by
      ext; simp [j_last]; omega
    suffices ∀ i : Fin (tail.s + 1), i = j_last.succ → sigmaBlock M_blk i j = 0 from this _ hlast
    rintro i rfl; refine Fin.cases ?_ ?_ j hj
    · intro _; rw [hSub_succ_zero]
      exact tail.B_zero_outside_top j_last (Or.inr (by simp [j_last]; omega))
    · intro j' hj'; rw [hSub_succ_succ]; exact tail.T_last_row j' (by simpa using hj')
  refine ⟨?_, ?_, ?_, hAllSkew, hLastRow,
    fun i hi ↦ by rw [hAllSkew, hLastRow i hi, conjTranspose_zero, neg_zero], ?_, ?_⟩
  · rw [Fin.sum_univ_succ]; simp only [dims, Fin.cons_zero, Fin.cons_succ, tail.sum_tailDims, hk]
  · intro i hi; refine Fin.cases (fun _ ↦ hd₀)
      (fun j hj ↦ tail.tailDims_pos j (by simpa using hj)) i hi
  · intro i j hij hj; refine Fin.cases ?_ ?_ i hij
    · refine Fin.cases (fun _ _ ↦ le_refl d₀)
        (fun j' hj' _ ↦ tail.tailDims_le_p j' (by simpa using hj')) j hj
    · intro i'; refine Fin.cases (fun _ hle ↦ absurd hle (not_le_of_gt (Fin.succ_pos i')))
        (fun j' hj' hle ↦ tail.tailDims_antitone i' j' (Fin.succ_le_succ_iff.mp hle)
          (by simpa using hj')) j hj
  · intro i j hij; refine Fin.cases ?_ ?_ i hij
    · refine Fin.cases (fun h ↦ by omega) (fun j' h ↦ ?_) j
      have hj' : j'.1 ≠ 0 := by simp at h; omega
      ext a b
      have h0 : sigmaBlock M_blk j'.succ 0 b a = 0 := by
        rw [hSub_succ_zero, tail.B_zero_outside_top j' (Or.inl hj')]; rfl
      have hs := congr_fun (congr_fun (hAllSkew j'.succ 0) a) b
      rw [Matrix.neg_apply, conjTranspose_apply, h0, star_zero, neg_zero] at hs
      simpa using hs
    · intro i'; refine Fin.cases (fun h ↦ ?_) (fun j' h ↦ ?_) j
      · rw [hSub_succ_zero]; exact tail.B_zero_outside_top i' (Or.inl (by simp at h; omega))
      · rw [hSub_succ_succ]; exact tail.T_tridiag i' j' (by simp at h; omega)
  · intro idx hidx; rcases idx with _ | k'
    · have h1 : 1 < tail.s := by omega
      let j₀ : Fin tail.s := ⟨0, by omega⟩
      suffices ∀ (i₁ i₀ : Fin (tail.s + 1)), i₁ = j₀.succ → i₀ = 0 →
          ∃ Sigma_mat : Matrix (Fin (dims i₁)) (Fin (dims i₁)) 𝕜, IsUnit Sigma_mat ∧
            sigmaBlock M_blk i₁ i₀ = Matrix.of fun a b ↦
              if hb : b.1 < dims i₁ then Sigma_mat a ⟨b.1, hb⟩ else 0 from
        this ⟨0 + 1, by omega⟩ ⟨0, by omega⟩ (by ext; simp [j₀]) (by ext; simp)
      rintro i₁ i₀ rfl rfl; rw [hSub_succ_zero]; exact tail.B_top_sigma h1
    · have hk' : k' + 2 < tail.s := by omega
      let j₁ : Fin tail.s := ⟨k' + 1, by omega⟩
      let j₀ : Fin tail.s := ⟨k', by omega⟩
      suffices ∀ (i₁ i₀ : Fin (tail.s + 1)), i₁ = j₁.succ → i₀ = j₀.succ →
          ∃ Sigma_mat : Matrix (Fin (dims i₁)) (Fin (dims i₁)) 𝕜, IsUnit Sigma_mat ∧
            sigmaBlock M_blk i₁ i₀ = Matrix.of fun a b ↦
              if hb : b.1 < dims i₁ then Sigma_mat a ⟨b.1, hb⟩ else 0 from
        this ⟨k' + 1 + 1, by omega⟩ ⟨k' + 1, by omega⟩ (by ext; simp [j₁]) (by ext; simp [j₀])
      rintro i₁ i₀ rfl rfl; rw [hSub_succ_succ]; exact tail.T_subdiag_sigma k' hk'

private theorem buildStaircaseTail :
    ∀ (m p : ℕ) (_hp : 0 < p) (B : Matrix (Fin m) (Fin p) 𝕜)
      (T : Matrix (Fin m) (Fin m) 𝕜) (_hT : T = -Tᴴ),
      Nonempty (StaircaseTailResult m p B T)
  | m, p, _, B, T, hT => by
    classical
    by_cases hB : B = 0
    · refine ⟨{
        s := 1, one_le_s := le_refl 1, tailDims := fun _ ↦ m, sum_tailDims := by simp,
        tailDims_pos := fun _ hi ↦ by omega, tailDims_le_p := fun _ hi ↦ by omega,
        tailDims_antitone := fun _ _ _ hj ↦ by omega, V := 1, W := 1,
        tailEquiv := {
          toFun := fun x ↦ x.2, invFun := fun a ↦ ⟨0, a⟩,
          left_inv := fun ⟨i, a⟩ ↦ by have hi : i = 0 := Subsingleton.elim _ _; subst hi; rfl,
          right_inv := fun _ ↦ rfl },
        B_zero_outside_top := fun _ _ ↦ by subst hB; ext a b; simp,
        B_top_sigma := fun h1 ↦ by omega,
        T_skew := fun i j ↦ by
          have hi : i = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
          subst hi hj; ext a b; simpa using congr_fun (congr_fun hT a) b,
        T_last_row := fun _ hj ↦ by omega, T_last_col := fun _ hi ↦ by omega,
        T_tridiag := fun _ _ hij ↦ by omega, T_subdiag_sigma := fun _ hk ↦ by omega }⟩
    · obtain ⟨q, hq_pos, hq_m, hq_p, W₀, V₀, Sigma₀, hSigma₀, hB_svd⟩ :=
        exists_rect_svd_matrix B hB
      have _hm_lt : m - q < m := Nat.sub_lt (lt_of_lt_of_le hq_pos hq_m) hq_pos
      let e_m : Fin q ⊕ Fin (m - q) ≃ Fin m :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hq_m))
      let T₁ : Matrix (Fin m) (Fin m) 𝕜 :=
        (W₀ : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T * (W₀ : Matrix (Fin m) (Fin m) 𝕜)
      have hT₁_skew : T₁ = -T₁ᴴ := conj_skew hT _
      have hT₂₂_skew : (T₁.reindex e_m.symm e_m.symm).toBlocks₂₂ =
          -((T₁.reindex e_m.symm e_m.symm).toBlocks₂₂)ᴴ := by
        ext a b; simpa [toBlocks₂₂] using congr_fun (congr_fun hT₁_skew (e_m (Sum.inr a)))
          (e_m (Sum.inr b))
      obtain ⟨ih⟩ := buildStaircaseTail (m - q) q hq_pos
        (T₁.reindex e_m.symm e_m.symm).toBlocks₂₁
        (T₁.reindex e_m.symm e_m.symm).toBlocks₂₂ hT₂₂_skew
      obtain ⟨hsum, hpos, hanti, hskew, hlast_r, hlast_c, htri, hsub⟩ :=
        liftStaircaseSkewBlocks hq_pos (Nat.add_sub_of_le hq_m) e_m hT₁_skew ih
      let U_sub := blockDiagUnitary e_m ih.V ih.W
      let W : unitaryGroup (Fin m) 𝕜 := W₀ * U_sub
      let tailDims := Fin.cons (α := fun _ ↦ ℕ) q ih.tailDims
      let tailEquiv := (sigmaConsEquiv q ih.tailDims).trans
        ((Equiv.sumCongr (Equiv.refl (Fin q)) ih.tailEquiv).trans e_m)
      have hWTW_eq : (W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T * (W : Matrix (Fin m) (Fin m) 𝕜) =
          (U_sub : Matrix (Fin m) (Fin m) 𝕜)ᴴ * T₁ * (U_sub : Matrix (Fin m) (Fin m) 𝕜) := by
        dsimp only [W, T₁]; simp [Matrix.mul_assoc]
      have hUadj : (U_sub : Matrix (Fin m) (Fin m) 𝕜)ᴴ =
          (fromBlocks (ih.V : Matrix (Fin q) (Fin q) 𝕜)ᴴ 0 0
            (ih.W : Matrix (Fin (m - q)) (Fin (m - q)) 𝕜)ᴴ).reindex e_m e_m := by
        ext x y
        simp only [U_sub, blockDiagUnitary, conjTranspose_apply, reindex_apply, submatrix_apply]
        rcases e_m.symm x with a | a <;> rcases e_m.symm y with b | b <;> simp
      have hW_mul : (W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V₀ : Matrix (Fin p) (Fin p) 𝕜) =
          (U_sub : Matrix (Fin m) (Fin m) 𝕜)ᴴ *
            ((W₀ : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V₀ : Matrix (Fin p) (Fin p) 𝕜)) := by
        dsimp only [W]; simp [Matrix.mul_assoc]
      have hW_conj_B_inl : ∀ (a : Fin q) (b : Fin p),
          ((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V₀ : Matrix (Fin p) (Fin p) 𝕜))
            (e_m (Sum.inl a)) b =
          if hb : b.1 < q then ((ih.V : Matrix (Fin q) (Fin q) 𝕜)ᴴ * Sigma₀) a ⟨b.1, hb⟩
          else 0 := fun a b ↦ by
        rw [hW_mul, hUadj, hB_svd, Matrix.mul_apply, ← e_m.sum_comp, Fintype.sum_sum_type]
        have hright : ∑ r : Fin (m - q),
            ((fromBlocks (ih.V : Matrix (Fin q) (Fin q) 𝕜)ᴴ 0 0
              (ih.W : Matrix (Fin (m - q)) (Fin (m - q)) 𝕜)ᴴ).reindex e_m e_m
              (e_m (Sum.inl a)) (e_m (Sum.inr r))) *
            (Matrix.of (fun (x : Fin m) (y : Fin p) ↦
              if hx : x.1 < q then if hy : y.1 < q then Sigma₀ ⟨x.1, hx⟩ ⟨y.1, hy⟩ else 0
              else 0) (e_m (Sum.inr r)) b) = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp
        rw [hright, add_zero]
        by_cases hb : b.1 < q
        · simp only [hb, ↓reduceDIte, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hl : (e_m (Sum.inl l)).1 = l.1 := by simp [e_m]
          simp [hl, l.2, hb]
        · simp only [hb, ↓reduceDIte]; refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hl : (e_m (Sum.inl l)).1 = l.1 := by simp [e_m]
          simp [hl, l.2, hb]
      have hW_conj_B_inr : ∀ (a : Fin (m - q)) (b : Fin p),
          ((W : Matrix (Fin m) (Fin m) 𝕜)ᴴ * B * (V₀ : Matrix (Fin p) (Fin p) 𝕜))
            (e_m (Sum.inr a)) b = 0 := fun a b ↦ by
        rw [hW_mul, hUadj, hB_svd, Matrix.mul_apply, ← e_m.sum_comp, Fintype.sum_sum_type]
        have h1 : ∑ l : Fin q,
            ((fromBlocks (ih.V : Matrix (Fin q) (Fin q) 𝕜)ᴴ 0 0
              (ih.W : Matrix (Fin (m - q)) (Fin (m - q)) 𝕜)ᴴ).reindex e_m e_m
              (e_m (Sum.inr a)) (e_m (Sum.inl l))) *
            (Matrix.of (fun (x : Fin m) (y : Fin p) ↦
              if hx : x.1 < q then if hy : y.1 < q then Sigma₀ ⟨x.1, hx⟩ ⟨y.1, hy⟩ else 0
              else 0) (e_m (Sum.inl l)) b) = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp
        have h2 : ∑ r : Fin (m - q),
            ((fromBlocks (ih.V : Matrix (Fin q) (Fin q) 𝕜)ᴴ 0 0
              (ih.W : Matrix (Fin (m - q)) (Fin (m - q)) 𝕜)ᴴ).reindex e_m e_m
              (e_m (Sum.inr a)) (e_m (Sum.inr r))) *
            (Matrix.of (fun (x : Fin m) (y : Fin p) ↦
              if hx : x.1 < q then if hy : y.1 < q then Sigma₀ ⟨x.1, hx⟩ ⟨y.1, hy⟩ else 0
              else 0) (e_m (Sum.inr r)) b) = 0 := Finset.sum_eq_zero fun r _ ↦ by
          have hr : ¬ (e_m (Sum.inr r)).1 < q := by simp [e_m]
          simp [hr]
        rw [h1, h2, add_zero]
      refine ⟨{
        s := ih.s + 1, one_le_s := by omega, tailDims := tailDims, sum_tailDims := hsum,
        tailDims_pos := hpos,
        tailDims_le_p := fun i hi ↦ Fin.cases (fun _ ↦ hq_p)
          (fun j hj ↦ le_trans (ih.tailDims_le_p j (by simpa using hj)) hq_p) i hi,
        tailDims_antitone := hanti, V := V₀, W := W, tailEquiv := tailEquiv,
        B_zero_outside_top := fun i hi ↦ by
          have hs1 := ih.one_le_s
          refine Fin.cases ?_ ?_ i hi
          · rintro (h0 | h1)
            · exact absurd rfl h0
            · simp only [Fin.val_zero] at h1; omega
          · intro j _; ext a b
            have h1 : tailEquiv ⟨j.succ, a⟩ = e_m (Sum.inr (ih.tailEquiv ⟨j, a⟩)) := rfl
            simpa [h1] using hW_conj_B_inr (ih.tailEquiv ⟨j, a⟩) b,
        B_top_sigma := fun _ ↦ by
          have hV_unit : IsUnit ((ih.V : Matrix (Fin q) (Fin q) 𝕜)ᴴ) :=
            isUnit_iff_exists.mpr ⟨(ih.V : Matrix (Fin q) (Fin q) 𝕜),
              unitary_conjTranspose_mul_self ih.V, unitary_mul_conjTranspose_self ih.V⟩
          refine ⟨(ih.V : Matrix (Fin q) (Fin q) 𝕜)ᴴ * Sigma₀, hV_unit.mul hSigma₀, ?_⟩
          ext a b
          have h0 : tailEquiv ⟨⟨0, by omega⟩, a⟩ = e_m (Sum.inl a) := rfl
          simp only [of_apply, h0]; exact hW_conj_B_inl a b,
        T_skew := fun i j ↦ by rw [hWTW_eq]; exact hskew i j,
        T_last_row := fun j hj ↦ by rw [hWTW_eq]; exact hlast_r j hj,
        T_last_col := fun i hi ↦ by rw [hWTW_eq]; exact hlast_c i hi,
        T_tridiag := fun i j hij ↦ by rw [hWTW_eq]; exact htri i j hij,
        T_subdiag_sigma := fun k hk ↦ by rw [hWTW_eq]; exact hsub k hk }⟩
termination_by m => m

/-- **Simultaneous unitary split staircase form**: for any $H, S \in \mathbb{K}^{n \times n}$ with
$H = H^* \ge 0$, $H \ne 0$, and $S = -S^*$, there exists a `SplitStaircaseForm H S`
simultaneously reducing $U^* H U = \mathrm{diag}(H_{11}, 0)$ with $H_{11} > 0$ and $U^* S U$ to
block tridiagonal staircase form with full-row-rank subdiagonal blocks $[\Sigma_{i, i-1}\; 0]$. -/
theorem exists_splitStaircaseForm {n : ℕ} {H S : Matrix (Fin n) (Fin n) 𝕜}
    (hH : H.PosSemidef) (hH_ne : H ≠ 0) (hS : S = -Sᴴ) :
    Nonempty (SplitStaircaseForm H S) := by
  classical
  obtain ⟨n₁, hn₁_pos, hn₁_le, U₁, e₀, H₁₁, hH₁₁_pos, hH_part⟩ :=
    exists_posSemidef_rank_split hH hH_ne
  let S₁ : Matrix (Fin n) (Fin n) 𝕜 :=
    (U₁ : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U₁ : Matrix (Fin n) (Fin n) 𝕜)
  have hS₁_skew : S₁ = -S₁ᴴ := conj_skew hS _
  have hS₂₂_skew : (S₁.reindex e₀.symm e₀.symm).toBlocks₂₂ =
      -((S₁.reindex e₀.symm e₀.symm).toBlocks₂₂)ᴴ := by
    ext a b; simpa [toBlocks₂₂] using congr_fun (congr_fun hS₁_skew (e₀ (Sum.inr a)))
      (e₀ (Sum.inr b))
  obtain ⟨tail⟩ := buildStaircaseTail (n - n₁) n₁ hn₁_pos
    (S₁.reindex e₀.symm e₀.symm).toBlocks₂₁ (S₁.reindex e₀.symm e₀.symm).toBlocks₂₂ hS₂₂_skew
  obtain ⟨hsum, hpos, hanti, hskew, hlast_r, hlast_c, htri, hsub⟩ :=
    liftStaircaseSkewBlocks hn₁_pos (Nat.add_sub_of_le hn₁_le) e₀ hS₁_skew tail
  let U_sub := blockDiagUnitary e₀ tail.V tail.W
  let U : unitaryGroup (Fin n) 𝕜 := U₁ * U_sub
  let dims := Fin.cons (α := fun _ ↦ ℕ) n₁ tail.tailDims
  let equiv := (sigmaConsEquiv n₁ tail.tailDims).trans
    ((Equiv.sumCongr (Equiv.refl (Fin n₁)) tail.tailEquiv).trans e₀)
  have hUSU_eq : (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (U : Matrix (Fin n) (Fin n) 𝕜) =
      (U_sub : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S₁ * (U_sub : Matrix (Fin n) (Fin n) 𝕜) := by
    dsimp only [U, S₁]; simp [Matrix.mul_assoc]
  let M₁ : Matrix (Fin n) (Fin n) 𝕜 :=
    (U₁ : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H * (U₁ : Matrix (Fin n) (Fin n) 𝕜)
  have hUHU_blocks :
      (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H * (U : Matrix (Fin n) (Fin n) 𝕜)).reindex
        e₀.symm e₀.symm) =
      fromBlocks ((tail.V : Matrix (Fin n₁) (Fin n₁) 𝕜)ᴴ * H₁₁ *
        (tail.V : Matrix (Fin n₁) (Fin n₁) 𝕜)) 0 0 0 := by
    have hstep : (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H * (U : Matrix (Fin n) (Fin n) 𝕜) =
        (U_sub : Matrix (Fin n) (Fin n) 𝕜)ᴴ * M₁ * (U_sub : Matrix (Fin n) (Fin n) 𝕜) := by
      dsimp only [U, M₁]; simp [Matrix.mul_assoc]
    have hblk := conj_blockDiagUnitary_reindex e₀ tail.V tail.W M₁; dsimp only at hblk
    rw [hstep, hblk, hH_part]
    have h11 : (fromBlocks H₁₁ (0 : Matrix (Fin n₁) (Fin (n - n₁)) 𝕜)
        (0 : Matrix (Fin (n - n₁)) (Fin n₁) 𝕜) 0).toBlocks₁₁ = H₁₁ := rfl
    have h12 : (fromBlocks H₁₁ (0 : Matrix (Fin n₁) (Fin (n - n₁)) 𝕜)
        (0 : Matrix (Fin (n - n₁)) (Fin n₁) 𝕜) 0).toBlocks₁₂ = 0 := rfl
    have h21 : (fromBlocks H₁₁ (0 : Matrix (Fin n₁) (Fin (n - n₁)) 𝕜)
        (0 : Matrix (Fin (n - n₁)) (Fin n₁) 𝕜) 0).toBlocks₂₁ = 0 := rfl
    have h22 : (fromBlocks H₁₁ (0 : Matrix (Fin n₁) (Fin (n - n₁)) 𝕜)
        (0 : Matrix (Fin (n - n₁)) (Fin n₁) 𝕜) 0).toBlocks₂₂ = 0 := rfl
    rw [h11, h12, h21, h22]; simp
  have hH₀₀_eq :
      sigmaBlock (((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * H *
        (U : Matrix (Fin n) (Fin n) 𝕜)).reindex equiv.symm equiv.symm)
        (0 : Fin (tail.s + 1)) (0 : Fin (tail.s + 1)) =
      (tail.V : Matrix (Fin n₁) (Fin n₁) 𝕜)ᴴ * H₁₁ * (tail.V : Matrix (Fin n₁) (Fin n₁) 𝕜) := by
    ext a b
    rw [sigmaBlock_apply]
    have h := congr_fun (congr_fun hUHU_blocks (Sum.inl a)) (Sum.inl b)
    have h1 : equiv ⟨0, a⟩ = e₀ (Sum.inl a) := rfl
    have h2 : equiv ⟨0, b⟩ = e₀ (Sum.inl b) := rfl
    simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, h1, h2]
    exact h
  have hV_inj : Function.Injective ((tail.V : Matrix (Fin n₁) (Fin n₁) 𝕜)).mulVec :=
      fun x y hxy ↦ by
    have h1 := congr_arg ((tail.V : Matrix (Fin n₁) (Fin n₁) 𝕜)ᴴ *ᵥ ·) hxy
    simpa [mulVec_mulVec, unitary_conjTranspose_mul_self tail.V] using h1
  refine ⟨{
    r := tail.s + 1, two_le_r := by have := tail.one_le_s; omega,
    dims := dims, sum_dims := hsum, dims_pos := hpos, dims_antitone := hanti,
    U := U, equiv := equiv,
    posDef_H₀₀ := by
      change (sigmaBlock _ (0 : Fin (tail.s + 1)) (0 : Fin (tail.s + 1))).PosDef
      rw [hH₀₀_eq]; exact hH₁₁_pos.conjTranspose_mul_mul_same hV_inj,
    H_blk_eq_zero := fun i j hij ↦ by
      refine Fin.cases ?_ ?_ i hij
      · refine Fin.cases (fun h0 ↦ h0.elim (absurd rfl) (absurd rfl)) (fun j' _ ↦ ?_) j
        ext a b
        rw [sigmaBlock_apply]
        have h := congr_fun (congr_fun hUHU_blocks (Sum.inl a))
          (Sum.inr (tail.tailEquiv ⟨j', b⟩))
        have h1 : equiv ⟨0, a⟩ = e₀ (Sum.inl a) := rfl
        have h2 : equiv ⟨j'.succ, b⟩ = e₀ (Sum.inr (tail.tailEquiv ⟨j', b⟩)) := rfl
        simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, h1, h2]
        exact h
      · intro i'; refine Fin.cases (fun _ ↦ ?_) (fun j' _ ↦ ?_) j
        · ext a b
          rw [sigmaBlock_apply]
          have h := congr_fun (congr_fun hUHU_blocks
            (Sum.inr (tail.tailEquiv ⟨i', a⟩))) (Sum.inl b)
          have h1 : equiv ⟨i'.succ, a⟩ = e₀ (Sum.inr (tail.tailEquiv ⟨i', a⟩)) := rfl
          have h2 : equiv ⟨0, b⟩ = e₀ (Sum.inl b) := rfl
          simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, h1, h2]
          exact h
        · ext a b
          rw [sigmaBlock_apply]
          have h := congr_fun (congr_fun hUHU_blocks
            (Sum.inr (tail.tailEquiv ⟨i', a⟩))) (Sum.inr (tail.tailEquiv ⟨j', b⟩))
          have h1 : equiv ⟨i'.succ, a⟩ = e₀ (Sum.inr (tail.tailEquiv ⟨i', a⟩)) := rfl
          have h2 : equiv ⟨j'.succ, b⟩ = e₀ (Sum.inr (tail.tailEquiv ⟨j', b⟩)) := rfl
          simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, h1, h2]
          exact h,
    skew_S_diag := fun i ↦ by rw [hUSU_eq]; exact hskew i i,
    S_blk_last_row := fun j hj ↦ by rw [hUSU_eq]; exact hlast_r j hj,
    S_blk_last_col := fun i hi ↦ by rw [hUSU_eq]; exact hlast_c i hi,
    S_blk_tridiag := fun i j hij ↦ by rw [hUSU_eq]; exact htri i j hij,
    S_blk_skew := fun i j ↦ by rw [hUSU_eq]; exact hskew i j,
    subdiag_sigma := fun k hk ↦ by rw [hUSU_eq]; exact hsub k hk }⟩

/-- Nonzero skew-Hermitian refinement of `exists_splitStaircaseForm`: when in addition $S \ne 0$,
the transformed skew-Hermitian staircase matrix `st.sBlk` is also nonzero. -/
theorem exists_splitStaircaseForm_of_ne_zero {n : ℕ} {H S : Matrix (Fin n) (Fin n) 𝕜}
    (hH : H.PosSemidef) (hH_ne : H ≠ 0) (hS : S = -Sᴴ) (hS_ne : S ≠ 0) :
    ∃ st : SplitStaircaseForm H S, st.sBlk ≠ 0 := by
  obtain ⟨st⟩ := exists_splitStaircaseForm hH hH_ne hS
  refine ⟨st, fun h0 ↦ hS_ne ?_⟩
  have hconj0 :
      (st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (st.U : Matrix (Fin n) (Fin n) 𝕜) = 0 := by
    ext i j; simpa [SplitStaircaseForm.S_blk_def] using
      congr_fun (congr_fun h0 (st.equiv.symm i)) (st.equiv.symm j)
  calc S = ((st.U : Matrix (Fin n) (Fin n) 𝕜) * (st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) * S *
          ((st.U : Matrix (Fin n) (Fin n) 𝕜) * (st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) := by
          rw [unitary_mul_conjTranspose_self st.U, Matrix.one_mul, Matrix.mul_one]
    _ = (st.U : Matrix (Fin n) (Fin n) 𝕜) *
          ((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * S * (st.U : Matrix (Fin n) (Fin n) 𝕜)) *
          (st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hconj0]; simp

end StaircaseExistence

end Papers.arxiv_2111_05616
