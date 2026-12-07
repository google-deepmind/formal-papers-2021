module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoqi Yang, Navjot Singh, Cao Xiao, Cheng
   Qian, Edgar Solomonik, Jimeng Sun, "MTC: Multiresolution Tensor Completion from Partial and
   Coarse Observations", arXiv:2106.07135 (v1), https://arxiv.org/abs/2106.07135. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coupled Tensor Completion from Partial and Coarse Observations

This module formalizes the tensor-algebraic foundations, coupled completion objectives,
expectation-maximization (EM) interim-tensor majorization-minimization surrogate, scaling
invariance and column-norm equilibration, and tensor recovery evaluation metrics for
multiresolution tensor completion (`arXiv:2106.07135v2`).

## Main declarations

* `Papers.arxiv_2106_07135.Tensor3`, `Papers.arxiv_2106_07135.idx3`,
  `Papers.arxiv_2106_07135.eval3`, `Papers.arxiv_2106_07135.of3`,
  `Papers.arxiv_2106_07135.tensor3Equiv`, `Papers.arxiv_2106_07135.tensor3_ext`,
  `Papers.arxiv_2106_07135.frobeniusInner_eq_sum_eval3`,
  `Papers.arxiv_2106_07135.sq_frobeniusNorm_eq_sum_eval3`: three-mode real coordinate tensors.
* `Papers.arxiv_2106_07135.outer3`, `Papers.arxiv_2106_07135.kruskal`,
  `Papers.arxiv_2106_07135.cpRank_kruskal_le`,
  `Papers.arxiv_2106_07135.cpRank_le_iff_exists_kruskal`,
  `Papers.arxiv_2106_07135.exists_kruskal_of_cpRank_eq`: Kruskal operator `⟦U, V, W⟧` and CP rank.
* `Papers.arxiv_2106_07135.khatriRao`, `Papers.arxiv_2106_07135.transpose_khatriRao_mul_self`,
  `Papers.arxiv_2106_07135.unfold1`, `Papers.arxiv_2106_07135.unfold2`,
  `Papers.arxiv_2106_07135.unfold3`, `Papers.arxiv_2106_07135.unfold1Flat`,
  `Papers.arxiv_2106_07135.unfold2Flat`, `Papers.arxiv_2106_07135.unfold3Flat`,
  `Papers.arxiv_2106_07135.transpose_unfold1_kruskal`,
  `Papers.arxiv_2106_07135.transpose_unfold2_kruskal`,
  `Papers.arxiv_2106_07135.transpose_unfold3_kruskal`: Khatri–Rao product and mode unfoldings.
* `Papers.arxiv_2106_07135.mode1Prod`, `Papers.arxiv_2106_07135.mode2Prod`,
  `Papers.arxiv_2106_07135.mode3Prod`, `Papers.arxiv_2106_07135.coarseDims`,
  `Papers.arxiv_2106_07135.multiModeMatrix`, `Papers.arxiv_2106_07135.multiModeProd`:
  single-mode and subset-indexed multi-mode coarse aggregations with Kruskal equivariance.
* `Papers.arxiv_2106_07135.IsBinaryMask`, `Papers.arxiv_2106_07135.IsOneHotCols`,
  `Papers.arxiv_2106_07135.oneHotOfMap`, `Papers.arxiv_2106_07135.bpremaPenalty`,
  `Papers.arxiv_2106_07135.not_isUnit_transpose_mul_self_of_lt`,
  `Papers.arxiv_2106_07135.generalCompletionLoss`,
  `Papers.arxiv_2106_07135.originalProblemLoss`, `Papers.arxiv_2106_07135.interimTensor`,
  `Papers.arxiv_2106_07135.coupledLoss`: binary masks, one-hot aggregations, Gram singularity,
  and EM surrogate majorization-minimization identities.
* `Papers.arxiv_2106_07135.scaleColumns`, `Papers.arxiv_2106_07135.colNorm`,
  `Papers.arxiv_2106_07135.equilibrateFactorNorm`, `Papers.arxiv_2106_07135.equilibrateU`,
  `Papers.arxiv_2106_07135.equilibrateV`, `Papers.arxiv_2106_07135.equilibrateW`,
  `Papers.arxiv_2106_07135.kruskal_equilibrate`,
  `Papers.arxiv_2106_07135.relativeStandardError`,
  `Papers.arxiv_2106_07135.percentageOfFitness`: CP scaling invariance, norm equilibration, and
  evaluation metrics.

## Source correspondence

Corresponds to the compiled LaTeX source of `arXiv:2106.07135v2`:
* `problem.tex` §3.1: `Tensor3`, `idx3`, `eval3`, `of3`, `tensor3Equiv`; §3.1.1 Eq. (1): `outer3`,
  `kruskal`, `cpRank_le_iff_exists_kruskal`, `exists_kruskal_of_cpRank_eq`; §3.1.2 Eq. (2):
  `mode1Prod`, `mode2Prod`, `mode3Prod`, `mode1Prod_kruskal`, `mode2Prod_kruskal`,
  `mode3Prod_kruskal`.
* `problem.tex` §3.2 (`Problem 1`, Eq. (3)): `IsBinaryMask`, `IsOneHotCols`, `oneHotOfMap`,
  `coarseDims`, `multiModeMatrix`, `multiModeProd`, `multiModeProd_pair_zero_one`,
  `generalCompletionLoss`, `generalCompletionLoss_empty`.
* `problem.tex` §3.3 Eq. (4) (``): `originalProblemLoss`,
  `generalCompletionLoss_pair_singleton_eq_originalProblemLoss`.
* `problem.tex` §3.4.1 Eqs. (5)–(7) (``, ``):
  `masked_sub_kruskal_eq`, `interimTensor`, `sq_frobeniusNorm_interimTensor_sub`, `coupledLoss`,
  `coupledLoss_interimTensor_eq_add`, `originalProblemLoss_le_coupledLoss`,
  `coupledLoss_interimTensor_self`.
* `multigrid.tex` §5.2.1 Footnote 1: `not_isUnit_transpose_mul_self_of_lt`,
  `det_transpose_mul_self_eq_zero_of_lt`.
* `experiment.tex` §6.2.2 Eq. (29): `relativeStandardError`, `percentageOfFitness`,
  `relativeStandardError_eq_zero_iff`, `percentageOfFitness_eq_one_iff`.
* `appendix.tex` §A: `khatriRao`, `khatriRao_eq_submatrix_kronecker`,
  `transpose_khatriRao_mul_khatriRao`, `unfold1`, `unfold2`, `unfold3`, `unfold1Flat`,
  `unfold2Flat`, `unfold3Flat`, `unfold1Flat_lex_apply`, `unfold2Flat_lex_apply`,
  `unfold3Flat_lex_apply`; §C.1: `IsOneHotCols.ones_vecMul_mul`, `bpremaPenalty`,
  `bpremaPenalty_eq_zero_of_oneHotCols`; §C.3: `scaleColumns`, `kruskal_scaleColumns`,
  `kruskal_two_smul_half_smul`, `colNorm`, `equilibrateFactorNorm`, `equilibrateU`, `equilibrateV`,
  `equilibrateW`, `colNorm_equilibrateU`, `colNorm_equilibrateV`, `colNorm_equilibrateW`,
  `kruskal_equilibrate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_07135

open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Three-mode real coordinate tensors -/

/-- Three-mode real coordinate tensor of size `I₁ × I₂ × I₃`, represented on
`(m : Fin 3) → Fin (![I₁, I₂, I₃] m)` so `Matrix.outerProd`, `Matrix.frobeniusInner`,
`Matrix.frobeniusNorm`, `Matrix.cpRank`, and `Matrix.multilinearContract` apply directly. -/
abbrev Tensor3 (I₁ I₂ I₃ : ℕ) : Type := ((m : Fin 3) → Fin (![I₁, I₂, I₃] m)) → ℝ

section Tensor3API
variable {I₁ I₂ I₃ : ℕ}

/-- Three-mode multi-index assembled from coordinates `(i₁, i₂, i₃) ∈ Fin I₁ × Fin I₂ × Fin I₃`. -/
def idx3 (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) : (m : Fin 3) → Fin (![I₁, I₂, I₃] m)
  | 0 => i₁ | 1 => i₂ | 2 => i₃
/-- Mode-`0` projection of `idx3 i₁ i₂ i₃`. -/
@[simp, grind =] theorem idx3_zero (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    idx3 i₁ i₂ i₃ 0 = i₁ := rfl
/-- Mode-`1` projection of `idx3 i₁ i₂ i₃`. -/
@[simp, grind =] theorem idx3_one (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    idx3 i₁ i₂ i₃ 1 = i₂ := rfl
/-- Mode-`2` projection of `idx3 i₁ i₂ i₃`. -/
@[simp, grind =] theorem idx3_two (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    idx3 i₁ i₂ i₃ 2 = i₃ := rfl

private lemma idx3_eta (x : (m : Fin 3) → Fin (![I₁, I₂, I₃] m)) : idx3 (x 0) (x 1) (x 2) = x := by
  funext m; fin_cases m <;> rfl
private def idx3Equiv (A B C : ℕ) :
    (Fin A × Fin B × Fin C) ≃ ((m : Fin 3) → Fin (![A, B, C] m)) where
  toFun p := idx3 p.1 p.2.1 p.2.2
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv := idx3_eta
private lemma idx3Equiv_apply {A B C : ℕ} (p : Fin A × Fin B × Fin C) :
    idx3Equiv A B C p = idx3 p.1 p.2.1 p.2.2 := rfl

/-- Coordinate evaluation `X(i₁, i₂, i₃)` of a three-mode tensor `X : Tensor3 I₁ I₂ I₃`. -/
def eval3 (X : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) : ℝ := X (idx3 i₁ i₂ i₃)
/-- Definitional expansion of `eval3`. -/
theorem eval3_def (X : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 X i₁ i₂ i₃ = X (idx3 i₁ i₂ i₃) := rfl
/-- Constructs a three-mode tensor `Tensor3 I₁ I₂ I₃` from `f : Fin I₁ → Fin I₂ → Fin I₃ → ℝ`. -/
def of3 (f : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : Tensor3 I₁ I₂ I₃ := fun x ↦ f (x 0) (x 1) (x 2)
/-- Definitional expansion of `of3`. -/
theorem of3_def (f : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) : of3 f = fun x ↦ f (x 0) (x 1) (x 2) := rfl
/-- Direct multi-index evaluation of `of3 f`. -/
@[simp, grind =] theorem of3_apply (f : Fin I₁ → Fin I₂ → Fin I₃ → ℝ)
    (x : (m : Fin 3) → Fin (![I₁, I₂, I₃] m)) : of3 f x = f (x 0) (x 1) (x 2) := rfl
/-- Evaluating `of3 f` at `(i₁, i₂, i₃)` returns `f i₁ i₂ i₃`. -/
@[simp, grind =] theorem eval3_of3 (f : Fin I₁ → Fin I₂ → Fin I₃ → ℝ)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) : eval3 (of3 f) i₁ i₂ i₃ = f i₁ i₂ i₃ := rfl
/-- Reassembling `eval3 X` via `of3` recovers `X`. -/
@[simp, grind =] theorem of3_eval3 (X : Tensor3 I₁ I₂ I₃) : of3 (eval3 X) = X := by
  funext x; exact congr_arg X (idx3_eta x)
/-- Coordinatewise extensionality for `Tensor3 I₁ I₂ I₃`. -/
theorem tensor3_ext {X Y : Tensor3 I₁ I₂ I₃}
    (h : ∀ i₁ i₂ i₃, eval3 X i₁ i₂ i₃ = eval3 Y i₁ i₂ i₃) : X = Y := by
  rw [← of3_eval3 X, ← of3_eval3 Y]; funext x; exact h (x 0) (x 1) (x 2)

/-- Evaluation of the zero tensor `0` at `(i₁, i₂, i₃)`. -/
@[simp, grind =] theorem eval3_zero (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (0 : Tensor3 I₁ I₂ I₃) i₁ i₂ i₃ = 0 := rfl
/-- Evaluation of the all-ones tensor `1` at `(i₁, i₂, i₃)`. -/
@[simp, grind =] theorem eval3_one (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (1 : Tensor3 I₁ I₂ I₃) i₁ i₂ i₃ = 1 := rfl
/-- Additivity of `eval3`. -/
@[simp, grind =] theorem eval3_add (X Y : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (X + Y) i₁ i₂ i₃ = eval3 X i₁ i₂ i₃ + eval3 Y i₁ i₂ i₃ := rfl
/-- Subtraction compatibility of `eval3`. -/
@[simp, grind =] theorem eval3_sub (X Y : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (X - Y) i₁ i₂ i₃ = eval3 X i₁ i₂ i₃ - eval3 Y i₁ i₂ i₃ := rfl
/-- Negation compatibility of `eval3`. -/
@[simp, grind =] theorem eval3_neg (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) : eval3 (-X) i₁ i₂ i₃ = -eval3 X i₁ i₂ i₃ := rfl
/-- Entrywise (Hadamard) product compatibility of `eval3`. -/
@[simp, grind =] theorem eval3_mul (X Y : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (X * Y) i₁ i₂ i₃ = eval3 X i₁ i₂ i₃ * eval3 Y i₁ i₂ i₃ := rfl
/-- Scalar multiplication compatibility of `eval3`. -/
@[simp, grind =] theorem eval3_smul (c : ℝ) (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) : eval3 (c • X) i₁ i₂ i₃ = c * eval3 X i₁ i₂ i₃ := rfl
/-- Finite-sum compatibility of `eval3`. -/
@[simp, grind =] theorem eval3_sum {α : Type*} (s : Finset α) (f : α → Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (∑ a ∈ s, f a) i₁ i₂ i₃ = ∑ a ∈ s, eval3 (f a) i₁ i₂ i₃ := by simp [eval3]

/-- Canonical `ℝ`-linear equivalence between `Tensor3 I₁ I₂ I₃` and `Fin I₁ → Fin I₂ → Fin I₃ → ℝ`.
-/
def tensor3Equiv (I₁ I₂ I₃ : ℕ) : Tensor3 I₁ I₂ I₃ ≃ₗ[ℝ] (Fin I₁ → Fin I₂ → Fin I₃ → ℝ) where
  toFun := eval3
  invFun := of3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := of3_eval3
  right_inv _ := rfl

/-- Definitional expansion of `tensor3Equiv`. -/
theorem tensor3Equiv_def (I₁ I₂ I₃ : ℕ) : tensor3Equiv I₁ I₂ I₃ =
    { toFun := eval3, invFun := of3, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := of3_eval3, right_inv := fun _ ↦ rfl } := rfl
/-- Forward evaluation of `tensor3Equiv`. -/
@[simp, grind =] theorem tensor3Equiv_apply (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    tensor3Equiv I₁ I₂ I₃ X i₁ i₂ i₃ = eval3 X i₁ i₂ i₃ := rfl
/-- Inverse evaluation of `tensor3Equiv`. -/
@[simp, grind =] theorem tensor3Equiv_symm_apply (f : Fin I₁ → Fin I₂ → Fin I₃ → ℝ) :
    (tensor3Equiv I₁ I₂ I₃).symm f = of3 f := rfl

/-- Triple-sum coordinate expansion of `Matrix.frobeniusInner` on `Tensor3 I₁ I₂ I₃`. -/
theorem frobeniusInner_eq_sum_eval3 (X Y : Tensor3 I₁ I₂ I₃) :
    Matrix.frobeniusInner X Y =
      ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃, eval3 X i₁ i₂ i₃ * eval3 Y i₁ i₂ i₃ := by
  rw [Matrix.frobeniusInner_def, ← (idx3Equiv I₁ I₂ I₃).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Fintype.sum_prod_type _

/-- Triple-sum coordinate expansion of the squared Frobenius norm on `Tensor3 I₁ I₂ I₃`. -/
theorem sq_frobeniusNorm_eq_sum_eval3 (X : Tensor3 I₁ I₂ I₃) :
    (Matrix.frobeniusNorm X) ^ 2 =
      ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃, (eval3 X i₁ i₂ i₃) ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, frobeniusInner_eq_sum_eval3]; simp only [sq]

end Tensor3API

/-! ### 2. CP decomposition and the Kruskal operator -/

section KruskalAPI
variable {I₁ I₂ I₃ R : ℕ}

/-- Three-way rank-one outer product `u ∘ v ∘ w` on `Tensor3 I₁ I₂ I₃`. -/
def outer3 (u : Fin I₁ → ℝ) (v : Fin I₂ → ℝ) (w : Fin I₃ → ℝ) : Tensor3 I₁ I₂ I₃ :=
  Matrix.outerProd fun | 0 => u | 1 => v | 2 => w
/-- Definitional expansion of `outer3`. -/
theorem outer3_def (u : Fin I₁ → ℝ) (v : Fin I₂ → ℝ) (w : Fin I₃ → ℝ) :
    outer3 u v w = Matrix.outerProd fun | 0 => u | 1 => v | 2 => w := rfl
/-- Coordinate evaluation of `outer3 u v w` at `(i₁, i₂, i₃)`. -/
@[simp, grind =] theorem eval3_outer3 (u : Fin I₁ → ℝ) (v : Fin I₂ → ℝ) (w : Fin I₃ → ℝ)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (outer3 u v w) i₁ i₂ i₃ = u i₁ * v i₂ * w i₃ := by
  rw [eval3, outer3, Matrix.outerProd_apply, Fin.prod_univ_three]; rfl
/-- Kruskal CP operator `⟦U, V, W⟧ = ∑ r, U(:, r) ∘ V(:, r) ∘ W(:, r)`. -/
def kruskal (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : Tensor3 I₁ I₂ I₃ :=
  ∑ r : Fin R, outer3 (fun i₁ ↦ U i₁ r) (fun i₂ ↦ V i₂ r) (fun i₃ ↦ W i₃ r)
/-- Definitional expansion of `kruskal`. -/
theorem kruskal_def (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    kruskal U V W = ∑ r : Fin R, outer3 (fun i₁ ↦ U i₁ r) (fun i₂ ↦ V i₂ r) (fun i₃ ↦ W i₃ r) := rfl
/-- Entrywise evaluation of `kruskal U V W` at `(i₁, i₂, i₃)`. -/
@[simp, grind =] theorem eval3_kruskal (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (kruskal U V W) i₁ i₂ i₃ = ∑ r : Fin R, U i₁ r * V i₂ r * W i₃ r := by simp [kruskal]
/-- At rank `R = 0`, `kruskal U V W` is the zero tensor. -/
@[simp, grind =] theorem kruskal_zero_rank (U : Matrix (Fin I₁) (Fin 0) ℝ)
    (V : Matrix (Fin I₂) (Fin 0) ℝ) (W : Matrix (Fin I₃) (Fin 0) ℝ) : kruskal U V W = 0 := by
  simp [kruskal]
/-- Every Kruskal tensor `kruskal U V W` with `R` columns admits a CP decomposition of length `R`.
-/
theorem isCPDecomp_kruskal (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : Matrix.IsCPDecomp (kruskal U V W) R := by
  rw [Matrix.isCPDecomp_iff_unweighted (by decide)]
  exact ⟨fun r ↦ fun | 0 => (fun i₁ ↦ U i₁ r) | 1 => (fun i₂ ↦ V i₂ r) | 2 => (fun i₃ ↦ W i₃ r),
    rfl⟩
/-- The CP rank of `kruskal U V W` is bounded above by the factor width `R`. -/
theorem cpRank_kruskal_le (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : Matrix.cpRank (kruskal U V W) ≤ R :=
  Matrix.cpRank_le_of_isCPDecomp (isCPDecomp_kruskal U V W)
/-- `Matrix.cpRank X ≤ R` iff `X = kruskal U V W` for some `R`-column factor matrices `U, V, W`. -/
theorem cpRank_le_iff_exists_kruskal {X : Tensor3 I₁ I₂ I₃} :
    Matrix.cpRank X ≤ R ↔
      ∃ (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
        (W : Matrix (Fin I₃) (Fin R) ℝ), X = kruskal U V W := by
  constructor
  · rw [Matrix.cpRank_le_iff, Matrix.isCPDecomp_iff_unweighted (by decide)]
    rintro ⟨u, rfl⟩
    refine ⟨Matrix.of fun i₁ r ↦ u r 0 i₁, Matrix.of fun i₂ r ↦ u r 1 i₂,
      Matrix.of fun i₃ r ↦ u r 2 i₃, ?_⟩
    rw [kruskal_def]; refine Finset.sum_congr rfl fun r _ ↦ congr_arg Matrix.outerProd ?_
    funext m; fin_cases m <;> rfl
  · rintro ⟨U, V, W, rfl⟩; exact cpRank_kruskal_le U V W
/-- Any three-mode tensor `X` of exact CP rank `R` admits an exact `R`-column Kruskal factorization.
-/
theorem exists_kruskal_of_cpRank_eq {X : Tensor3 I₁ I₂ I₃} (hR : Matrix.cpRank X = R) :
    ∃ (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
      (W : Matrix (Fin I₃) (Fin R) ℝ), X = kruskal U V W :=
  cpRank_le_iff_exists_kruskal.mp hR.le
end KruskalAPI

/-! ### 3. Khatri–Rao product, Kronecker bridge, and mode unfoldings -/

/-- Columnwise Kronecker (Khatri–Rao) product of two matrices sharing column index type `γ`. -/
def khatriRao {α β γ R : Type*} [Mul R] (A : Matrix α γ R) (B : Matrix β γ R) :
    Matrix (α × β) γ R := Matrix.of fun p r ↦ A p.1 r * B p.2 r
/-- Definitional expansion of `khatriRao`. -/
theorem khatriRao_def {α β γ R : Type*} [Mul R] (A : Matrix α γ R) (B : Matrix β γ R) :
    khatriRao A B = Matrix.of fun p r ↦ A p.1 r * B p.2 r := rfl
/-- Entrywise evaluation of `khatriRao A B`. -/
@[simp, grind =] theorem khatriRao_apply {α β γ R : Type*} [Mul R] (A : Matrix α γ R)
    (B : Matrix β γ R) (p : α × β) (r : γ) : khatriRao A B p r = A p.1 r * B p.2 r := rfl
/-- `khatriRao A B` is the column-diagonal submatrix `(r, r)` of the Kronecker product `A ⊗ₖ B`. -/
theorem khatriRao_eq_submatrix_kronecker {α β γ R : Type*} [Mul R]
    (A : Matrix α γ R) (B : Matrix β γ R) :
    khatriRao A B = (A ⊗ₖ B).submatrix id (fun r ↦ (r, r)) := rfl
/-- Mixed Gram identity `(khatriRao A₁ B₁)ᵀ * khatriRao A₂ B₂ = (A₁ᵀ * A₂) ⊙ (B₁ᵀ * B₂)`. -/
theorem transpose_khatriRao_mul_khatriRao {α β γ₁ γ₂ R : Type*} [Fintype α] [Fintype β]
    [CommSemiring R] (A₁ : Matrix α γ₁ R) (B₁ : Matrix β γ₁ R)
    (A₂ : Matrix α γ₂ R) (B₂ : Matrix β γ₂ R) :
    (khatriRao A₁ B₁)ᵀ * khatriRao A₂ B₂ = (A₁ᵀ * A₂) ⊙ (B₁ᵀ * B₂) := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, khatriRao_apply, Matrix.hadamard_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Symmetric Khatri–Rao Gram identity `(khatriRao A B)ᵀ * khatriRao A B = (Aᵀ * A) ⊙ (Bᵀ * B)`. -/
theorem transpose_khatriRao_mul_self {α β γ R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (A : Matrix α γ R) (B : Matrix β γ R) :
    (khatriRao A B)ᵀ * khatriRao A B = (Aᵀ * A) ⊙ (Bᵀ * B) :=
  transpose_khatriRao_mul_khatriRao A B A B

section UnfoldAPI
variable {I₁ I₂ I₃ R : ℕ}

/-- Mode-1 matricization of `X : Tensor3 I₁ I₂ I₃` with product column index `Fin I₂ × Fin I₃`. -/
def unfold1 (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₁) (Fin I₂ × Fin I₃) ℝ :=
  Matrix.of fun i₁ p ↦ eval3 X i₁ p.1 p.2
/-- Mode-2 matricization of `X : Tensor3 I₁ I₂ I₃` with product column index `Fin I₁ × Fin I₃`. -/
def unfold2 (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₂) (Fin I₁ × Fin I₃) ℝ :=
  Matrix.of fun i₂ p ↦ eval3 X p.1 i₂ p.2
/-- Mode-3 matricization of `X : Tensor3 I₁ I₂ I₃` with product column index `Fin I₁ × Fin I₂`. -/
def unfold3 (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₃) (Fin I₁ × Fin I₂) ℝ :=
  Matrix.of fun i₃ p ↦ eval3 X p.1 p.2 i₃
/-- Definitional expansion of `unfold1`. -/
theorem unfold1_def (X : Tensor3 I₁ I₂ I₃) : unfold1 X = Matrix.of fun i₁ p ↦ eval3 X i₁ p.1 p.2 :=
  rfl
/-- Definitional expansion of `unfold2`. -/
theorem unfold2_def (X : Tensor3 I₁ I₂ I₃) : unfold2 X = Matrix.of fun i₂ p ↦ eval3 X p.1 i₂ p.2 :=
  rfl
/-- Definitional expansion of `unfold3`. -/
theorem unfold3_def (X : Tensor3 I₁ I₂ I₃) : unfold3 X = Matrix.of fun i₃ p ↦ eval3 X p.1 p.2 i₃ :=
  rfl
/-- Entrywise evaluation of `unfold1 X`. -/
@[simp, grind =] theorem unfold1_apply (X : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) (p : Fin I₂ × Fin I₃) :
    unfold1 X i₁ p = eval3 X i₁ p.1 p.2 := rfl
/-- Entrywise evaluation of `unfold2 X`. -/
@[simp, grind =] theorem unfold2_apply (X : Tensor3 I₁ I₂ I₃) (i₂ : Fin I₂) (p : Fin I₁ × Fin I₃) :
    unfold2 X i₂ p = eval3 X p.1 i₂ p.2 := rfl
/-- Entrywise evaluation of `unfold3 X`. -/
@[simp, grind =] theorem unfold3_apply (X : Tensor3 I₁ I₂ I₃) (i₃ : Fin I₃) (p : Fin I₁ × Fin I₂) :
    unfold3 X i₃ p = eval3 X p.1 p.2 i₃ := rfl
/-- Flat lexicographic mode-1 matricization `Matrix (Fin I₁) (Fin (I₂ * I₃)) ℝ`. -/
def unfold1Flat (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₁) (Fin (I₂ * I₃)) ℝ :=
  (unfold1 X).submatrix id finProdFinEquiv.symm
/-- Flat lexicographic mode-2 matricization `Matrix (Fin I₂) (Fin (I₁ * I₃)) ℝ`. -/
def unfold2Flat (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₂) (Fin (I₁ * I₃)) ℝ :=
  (unfold2 X).submatrix id finProdFinEquiv.symm
/-- Flat lexicographic mode-3 matricization `Matrix (Fin I₃) (Fin (I₁ * I₂)) ℝ`. -/
def unfold3Flat (X : Tensor3 I₁ I₂ I₃) : Matrix (Fin I₃) (Fin (I₁ * I₂)) ℝ :=
  (unfold3 X).submatrix id finProdFinEquiv.symm
/-- Definitional expansion of `unfold1Flat`. -/
theorem unfold1Flat_def (X : Tensor3 I₁ I₂ I₃) :
    unfold1Flat X = (unfold1 X).submatrix id finProdFinEquiv.symm := rfl
/-- Definitional expansion of `unfold2Flat`. -/
theorem unfold2Flat_def (X : Tensor3 I₁ I₂ I₃) :
    unfold2Flat X = (unfold2 X).submatrix id finProdFinEquiv.symm := rfl
/-- Definitional expansion of `unfold3Flat`. -/
theorem unfold3Flat_def (X : Tensor3 I₁ I₂ I₃) :
    unfold3Flat X = (unfold3 X).submatrix id finProdFinEquiv.symm := rfl
/-- Entrywise evaluation of `unfold1Flat X`. -/
@[simp, grind =] theorem unfold1Flat_apply (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (q : Fin (I₂ * I₃)) :
    unfold1Flat X i₁ q = eval3 X i₁ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 := rfl
/-- Entrywise evaluation of `unfold2Flat X`. -/
@[simp, grind =] theorem unfold2Flat_apply (X : Tensor3 I₁ I₂ I₃)
    (i₂ : Fin I₂) (q : Fin (I₁ * I₃)) :
    unfold2Flat X i₂ q = eval3 X (finProdFinEquiv.symm q).1 i₂ (finProdFinEquiv.symm q).2 := rfl
/-- Entrywise evaluation of `unfold3Flat X`. -/
@[simp, grind =] theorem unfold3Flat_apply (X : Tensor3 I₁ I₂ I₃)
    (i₃ : Fin I₃) (q : Fin (I₁ * I₂)) :
    unfold3Flat X i₃ q = eval3 X (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 i₃ := rfl

/-- Lexicographic column-index formula `X₁(i₁, i₂ * I₃ + i₃) = X(i₁, i₂, i₃)` for `unfold1Flat`. -/
theorem unfold1Flat_lex_apply (X : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃)
    (h : i₂.1 * I₃ + i₃.1 < I₂ * I₃) :
    unfold1Flat X i₁ ⟨i₂.1 * I₃ + i₃.1, h⟩ = eval3 X i₁ i₂ i₃ := by
  have hfin : (⟨i₂.1 * I₃ + i₃.1, h⟩ : Fin (I₂ * I₃)) = finProdFinEquiv (i₂, i₃) := by
    ext; simp [finProdFinEquiv]; ring
  rw [hfin, unfold1Flat_apply, Equiv.symm_apply_apply]
/-- Lexicographic column-index formula `X₂(i₂, i₁ * I₃ + i₃) = X(i₁, i₂, i₃)` for `unfold2Flat`. -/
theorem unfold2Flat_lex_apply (X : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃)
    (h : i₁.1 * I₃ + i₃.1 < I₁ * I₃) :
    unfold2Flat X i₂ ⟨i₁.1 * I₃ + i₃.1, h⟩ = eval3 X i₁ i₂ i₃ := by
  have hfin : (⟨i₁.1 * I₃ + i₃.1, h⟩ : Fin (I₁ * I₃)) = finProdFinEquiv (i₁, i₃) := by
    ext; simp [finProdFinEquiv]; ring
  rw [hfin, unfold2Flat_apply, Equiv.symm_apply_apply]
/-- Lexicographic column-index formula `X₃(i₃, i₁ * I₂ + i₂) = X(i₁, i₂, i₃)` for `unfold3Flat`. -/
theorem unfold3Flat_lex_apply (X : Tensor3 I₁ I₂ I₃) (i₁ : Fin I₁) (i₂ : Fin I₂) (i₃ : Fin I₃)
    (h : i₁.1 * I₂ + i₂.1 < I₁ * I₂) :
    unfold3Flat X i₃ ⟨i₁.1 * I₂ + i₂.1, h⟩ = eval3 X i₁ i₂ i₃ := by
  have hfin : (⟨i₁.1 * I₂ + i₂.1, h⟩ : Fin (I₁ * I₂)) = finProdFinEquiv (i₁, i₂) := by
    ext; simp [finProdFinEquiv]; ring
  rw [hfin, unfold3Flat_apply, Equiv.symm_apply_apply]

/-- `unfold1` maps `0` to `0`. -/
@[simp, grind =] theorem unfold1_zero : unfold1 (0 : Tensor3 I₁ I₂ I₃) = 0 := by ext; simp
/-- `unfold2` maps `0` to `0`. -/
@[simp, grind =] theorem unfold2_zero : unfold2 (0 : Tensor3 I₁ I₂ I₃) = 0 := by ext; simp
/-- `unfold3` maps `0` to `0`. -/
@[simp, grind =] theorem unfold3_zero : unfold3 (0 : Tensor3 I₁ I₂ I₃) = 0 := by ext; simp
/-- Additivity of `unfold1`. -/
theorem unfold1_add (X Y : Tensor3 I₁ I₂ I₃) : unfold1 (X + Y) = unfold1 X + unfold1 Y := by
  ext; simp
/-- Additivity of `unfold2`. -/
theorem unfold2_add (X Y : Tensor3 I₁ I₂ I₃) : unfold2 (X + Y) = unfold2 X + unfold2 Y := by
  ext; simp
/-- Additivity of `unfold3`. -/
theorem unfold3_add (X Y : Tensor3 I₁ I₂ I₃) : unfold3 (X + Y) = unfold3 X + unfold3 Y := by
  ext; simp
/-- Subtraction compatibility of `unfold1`. -/
theorem unfold1_sub (X Y : Tensor3 I₁ I₂ I₃) : unfold1 (X - Y) = unfold1 X - unfold1 Y := by
  ext; simp
/-- Subtraction compatibility of `unfold2`. -/
theorem unfold2_sub (X Y : Tensor3 I₁ I₂ I₃) : unfold2 (X - Y) = unfold2 X - unfold2 Y := by
  ext; simp
/-- Subtraction compatibility of `unfold3`. -/
theorem unfold3_sub (X Y : Tensor3 I₁ I₂ I₃) : unfold3 (X - Y) = unfold3 X - unfold3 Y := by
  ext; simp
/-- Scalar linearity of `unfold1`. -/
theorem unfold1_smul (c : ℝ) (X : Tensor3 I₁ I₂ I₃) : unfold1 (c • X) = c • unfold1 X := by
  ext; simp
/-- Scalar linearity of `unfold2`. -/
theorem unfold2_smul (c : ℝ) (X : Tensor3 I₁ I₂ I₃) : unfold2 (c • X) = c • unfold2 X := by
  ext; simp
/-- Scalar linearity of `unfold3`. -/
theorem unfold3_smul (c : ℝ) (X : Tensor3 I₁ I₂ I₃) : unfold3 (c • X) = c • unfold3 X := by
  ext; simp
/-- Hadamard product compatibility of `unfold1`. -/
theorem unfold1_mul (X Y : Tensor3 I₁ I₂ I₃) : unfold1 (X * Y) = unfold1 X ⊙ unfold1 Y := by
  ext; simp
/-- Hadamard product compatibility of `unfold2`. -/
theorem unfold2_mul (X Y : Tensor3 I₁ I₂ I₃) : unfold2 (X * Y) = unfold2 X ⊙ unfold2 Y := by
  ext; simp
/-- Hadamard product compatibility of `unfold3`. -/
theorem unfold3_mul (X Y : Tensor3 I₁ I₂ I₃) : unfold3 (X * Y) = unfold3 X ⊙ unfold3 Y := by
  ext; simp

private lemma sq_frobenius_norm_matrix {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]
private lemma sq_frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [sq_frobenius_norm_matrix, sq_frobenius_norm_matrix]
  simpa only [Matrix.transpose_apply] using Finset.sum_comm

/-- Mode-1 unfolding preserves the squared Frobenius norm. -/
theorem sq_frobenius_norm_unfold1 (X : Tensor3 I₁ I₂ I₃) :
    ‖unfold1 X‖ ^ 2 = (Matrix.frobeniusNorm X) ^ 2 := by
  rw [sq_frobenius_norm_matrix, sq_frobeniusNorm_eq_sum_eval3]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Fintype.sum_prod_type _
/-- Transposed mode-1 unfolding preserves the squared Frobenius norm. -/
theorem sq_frobenius_norm_transpose_unfold1 (X : Tensor3 I₁ I₂ I₃) :
    ‖(unfold1 X)ᵀ‖ ^ 2 = (Matrix.frobeniusNorm X) ^ 2 := by
  rw [sq_frobenius_norm_transpose, sq_frobenius_norm_unfold1]
/-- Mode-2 unfolding preserves the squared Frobenius norm. -/
theorem sq_frobenius_norm_unfold2 (X : Tensor3 I₁ I₂ I₃) :
    ‖unfold2 X‖ ^ 2 = (Matrix.frobeniusNorm X) ^ 2 := by
  rw [sq_frobenius_norm_matrix, sq_frobeniusNorm_eq_sum_eval3]
  calc ∑ i₂ : Fin I₂, ∑ p : Fin I₁ × Fin I₃, (eval3 X p.1 i₂ p.2) ^ 2
      = ∑ i₂ : Fin I₂, ∑ i₁ : Fin I₁, ∑ i₃ : Fin I₃, (eval3 X i₁ i₂ i₃) ^ 2 :=
        Finset.sum_congr rfl fun i₂ _ ↦ Fintype.sum_prod_type _
    _ = ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃, (eval3 X i₁ i₂ i₃) ^ 2 := Finset.sum_comm
/-- Transposed mode-2 unfolding preserves the squared Frobenius norm. -/
theorem sq_frobenius_norm_transpose_unfold2 (X : Tensor3 I₁ I₂ I₃) :
    ‖(unfold2 X)ᵀ‖ ^ 2 = (Matrix.frobeniusNorm X) ^ 2 := by
  rw [sq_frobenius_norm_transpose, sq_frobenius_norm_unfold2]
/-- Mode-3 unfolding preserves the squared Frobenius norm. -/
theorem sq_frobenius_norm_unfold3 (X : Tensor3 I₁ I₂ I₃) :
    ‖unfold3 X‖ ^ 2 = (Matrix.frobeniusNorm X) ^ 2 := by
  rw [sq_frobenius_norm_matrix, sq_frobeniusNorm_eq_sum_eval3]
  calc ∑ i₃ : Fin I₃, ∑ p : Fin I₁ × Fin I₂, (eval3 X p.1 p.2 i₃) ^ 2
      = ∑ i₃ : Fin I₃, ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, (eval3 X i₁ i₂ i₃) ^ 2 :=
        Finset.sum_congr rfl fun i₃ _ ↦ Fintype.sum_prod_type _
    _ = ∑ i₁ : Fin I₁, ∑ i₃ : Fin I₃, ∑ i₂ : Fin I₂, (eval3 X i₁ i₂ i₃) ^ 2 := Finset.sum_comm
    _ = ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃, (eval3 X i₁ i₂ i₃) ^ 2 :=
        Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
/-- Transposed mode-3 unfolding preserves the squared Frobenius norm. -/
theorem sq_frobenius_norm_transpose_unfold3 (X : Tensor3 I₁ I₂ I₃) :
    ‖(unfold3 X)ᵀ‖ ^ 2 = (Matrix.frobeniusNorm X) ^ 2 := by
  rw [sq_frobenius_norm_transpose, sq_frobenius_norm_unfold3]

/-- Mode-1 Kruskal unfolding identity `(unfold1 (kruskal U V W))ᵀ = khatriRao V W * Uᵀ`. -/
theorem transpose_unfold1_kruskal (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (unfold1 (kruskal U V W))ᵀ = khatriRao V W * Uᵀ := by
  ext p i₁; simp only [Matrix.transpose_apply, unfold1_apply, eval3_kruskal, Matrix.mul_apply,
    khatriRao_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by ring
/-- Mode-2 Kruskal unfolding identity `(unfold2 (kruskal U V W))ᵀ = khatriRao U W * Vᵀ`. -/
theorem transpose_unfold2_kruskal (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (unfold2 (kruskal U V W))ᵀ = khatriRao U W * Vᵀ := by
  ext p i₂; simp only [Matrix.transpose_apply, unfold2_apply, eval3_kruskal, Matrix.mul_apply,
    khatriRao_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by ring
/-- Mode-3 Kruskal unfolding identity `(unfold3 (kruskal U V W))ᵀ = khatriRao U V * Wᵀ`. -/
theorem transpose_unfold3_kruskal (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (unfold3 (kruskal U V W))ᵀ = khatriRao U V * Wᵀ := by
  ext p i₃; simp only [Matrix.transpose_apply, unfold3_apply, eval3_kruskal, Matrix.mul_apply,
    khatriRao_apply]

end UnfoldAPI

/-! ### 4. Single-mode products and subset-indexed multi-mode aggregation -/

section ModeProdAPI
variable {I₁ I₂ I₃ J₁ J₂ J₃ K₁ K₂ K₃ R : ℕ}

/-- Mode-1 matrix–tensor product `X ×₁ P₁`. -/
def mode1Prod (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃) : Tensor3 J₁ I₂ I₃ :=
  of3 fun j₁ i₂ i₃ ↦ ∑ i₁ : Fin I₁, P₁ j₁ i₁ * eval3 X i₁ i₂ i₃
/-- Mode-2 matrix–tensor product `X ×₂ P₂`. -/
def mode2Prod (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃) : Tensor3 I₁ J₂ I₃ :=
  of3 fun i₁ j₂ i₃ ↦ ∑ i₂ : Fin I₂, P₂ j₂ i₂ * eval3 X i₁ i₂ i₃
/-- Mode-3 matrix–tensor product `X ×₃ P₃`. -/
def mode3Prod (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃) : Tensor3 I₁ I₂ J₃ :=
  of3 fun i₁ i₂ j₃ ↦ ∑ i₃ : Fin I₃, P₃ j₃ i₃ * eval3 X i₁ i₂ i₃
/-- Definitional expansion of `mode1Prod`. -/
theorem mode1Prod_def (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode1Prod P₁ X = of3 fun j₁ i₂ i₃ ↦ ∑ i₁ : Fin I₁, P₁ j₁ i₁ * eval3 X i₁ i₂ i₃ := rfl
/-- Definitional expansion of `mode2Prod`. -/
theorem mode2Prod_def (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode2Prod P₂ X = of3 fun i₁ j₂ i₃ ↦ ∑ i₂ : Fin I₂, P₂ j₂ i₂ * eval3 X i₁ i₂ i₃ := rfl
/-- Definitional expansion of `mode3Prod`. -/
theorem mode3Prod_def (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode3Prod P₃ X = of3 fun i₁ i₂ j₃ ↦ ∑ i₃ : Fin I₃, P₃ j₃ i₃ * eval3 X i₁ i₂ i₃ := rfl
/-- Coordinate fiber contraction formula for `mode1Prod`. -/
@[simp, grind =] theorem eval3_mode1Prod (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃)
    (j₁ : Fin J₁) (i₂ : Fin I₂) (i₃ : Fin I₃) :
    eval3 (mode1Prod P₁ X) j₁ i₂ i₃ = ∑ i₁ : Fin I₁, P₁ j₁ i₁ * eval3 X i₁ i₂ i₃ := rfl
/-- Coordinate fiber contraction formula for `mode2Prod`. -/
@[simp, grind =] theorem eval3_mode2Prod (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (j₂ : Fin J₂) (i₃ : Fin I₃) :
    eval3 (mode2Prod P₂ X) i₁ j₂ i₃ = ∑ i₂ : Fin I₂, P₂ j₂ i₂ * eval3 X i₁ i₂ i₃ := rfl
/-- Coordinate fiber contraction formula for `mode3Prod`. -/
@[simp, grind =] theorem eval3_mode3Prod (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃)
    (i₁ : Fin I₁) (i₂ : Fin I₂) (j₃ : Fin J₃) :
    eval3 (mode3Prod P₃ X) i₁ i₂ j₃ = ∑ i₃ : Fin I₃, P₃ j₃ i₃ * eval3 X i₁ i₂ i₃ := rfl

/-- Bridge from `mode1Prod` to `Matrix.multilinearContract`. -/
theorem mode1Prod_eq_multilinearContract (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode1Prod P₁ X = Matrix.multilinearContract (fun
      | 0 => P₁ | 1 => (1 : Matrix (Fin I₂) (Fin I₂) ℝ)
      | 2 => (1 : Matrix (Fin I₃) (Fin I₃) ℝ)) X := by
  apply tensor3_ext; intro j₁ i₂ i₃
  rw [eval3_mode1Prod, eval3_def, Matrix.multilinearContract_apply,
    ← (idx3Equiv I₁ I₂ I₃).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i₂]
  · rw [Finset.sum_eq_single i₃]
    · rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3, eval3]; simp
    · intro x₃ _ hx₃; rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3]; simp [Ne.symm hx₃]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro x₂ _ hx₂; refine Finset.sum_eq_zero fun x₃ _ ↦ ?_
    rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3]; simp [Matrix.one_apply, Ne.symm hx₂]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Bridge from `mode2Prod` to `Matrix.multilinearContract`. -/
theorem mode2Prod_eq_multilinearContract (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode2Prod P₂ X = Matrix.multilinearContract (fun
      | 0 => (1 : Matrix (Fin I₁) (Fin I₁) ℝ) | 1 => P₂
      | 2 => (1 : Matrix (Fin I₃) (Fin I₃) ℝ)) X := by
  apply tensor3_ext; intro i₁ j₂ i₃
  rw [eval3_mode2Prod, eval3_def, Matrix.multilinearContract_apply,
    ← (idx3Equiv I₁ I₂ I₃).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
  · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_eq_single i₃]
    · rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3, eval3]; simp
    · intro x₃ _ hx₃; rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3]; simp [Ne.symm hx₃]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro x₁ _ hx₁; rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x₂ _ ↦ Finset.sum_eq_zero fun x₃ _ ↦ ?_
    rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3]; simp [Matrix.one_apply, Ne.symm hx₁]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Bridge from `mode3Prod` to `Matrix.multilinearContract`. -/
theorem mode3Prod_eq_multilinearContract (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode3Prod P₃ X = Matrix.multilinearContract (fun
      | 0 => (1 : Matrix (Fin I₁) (Fin I₁) ℝ) | 1 => (1 : Matrix (Fin I₂) (Fin I₂) ℝ)
      | 2 => P₃) X := by
  apply tensor3_ext; intro i₁ i₂ j₃
  rw [eval3_mode3Prod, eval3_def, Matrix.multilinearContract_apply,
    ← (idx3Equiv I₁ I₂ I₃).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i₂]
    · refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
      rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3, eval3]; simp
    · intro x₂ _ hx₂; refine Finset.sum_eq_zero fun x₃ _ ↦ ?_
      rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3]; simp [Ne.symm hx₂]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro x₁ _ hx₁; rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x₂ _ ↦ Finset.sum_eq_zero fun x₃ _ ↦ ?_
    rw [Fin.prod_univ_three, idx3Equiv_apply]; dsimp [idx3]; simp [Matrix.one_apply, Ne.symm hx₁]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- `mode1Prod P₁` maps `0` to `0`. -/
@[simp, grind =] theorem mode1Prod_zero (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) :
    mode1Prod P₁ (0 : Tensor3 I₁ I₂ I₃) = 0 := by apply tensor3_ext; simp
/-- `mode2Prod P₂` maps `0` to `0`. -/
@[simp, grind =] theorem mode2Prod_zero (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) :
    mode2Prod P₂ (0 : Tensor3 I₁ I₂ I₃) = 0 := by apply tensor3_ext; simp
/-- `mode3Prod P₃` maps `0` to `0`. -/
@[simp, grind =] theorem mode3Prod_zero (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) :
    mode3Prod P₃ (0 : Tensor3 I₁ I₂ I₃) = 0 := by apply tensor3_ext; simp
/-- Additivity of `mode1Prod`. -/
theorem mode1Prod_add (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (X Y : Tensor3 I₁ I₂ I₃) :
    mode1Prod P₁ (X + Y) = mode1Prod P₁ X + mode1Prod P₁ Y := by
  apply tensor3_ext; intro j₁ i₂ i₃; simp [mul_add, Finset.sum_add_distrib]
/-- Additivity of `mode2Prod`. -/
theorem mode2Prod_add (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (X Y : Tensor3 I₁ I₂ I₃) :
    mode2Prod P₂ (X + Y) = mode2Prod P₂ X + mode2Prod P₂ Y := by
  apply tensor3_ext; intro i₁ j₂ i₃; simp [mul_add, Finset.sum_add_distrib]
/-- Additivity of `mode3Prod`. -/
theorem mode3Prod_add (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (X Y : Tensor3 I₁ I₂ I₃) :
    mode3Prod P₃ (X + Y) = mode3Prod P₃ X + mode3Prod P₃ Y := by
  apply tensor3_ext; intro i₁ i₂ j₃; simp [mul_add, Finset.sum_add_distrib]
/-- Subtraction compatibility of `mode1Prod`. -/
theorem mode1Prod_sub (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (X Y : Tensor3 I₁ I₂ I₃) :
    mode1Prod P₁ (X - Y) = mode1Prod P₁ X - mode1Prod P₁ Y := by
  apply tensor3_ext; intro j₁ i₂ i₃; simp [mul_sub, Finset.sum_sub_distrib]
/-- Subtraction compatibility of `mode2Prod`. -/
theorem mode2Prod_sub (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (X Y : Tensor3 I₁ I₂ I₃) :
    mode2Prod P₂ (X - Y) = mode2Prod P₂ X - mode2Prod P₂ Y := by
  apply tensor3_ext; intro i₁ j₂ i₃; simp [mul_sub, Finset.sum_sub_distrib]
/-- Subtraction compatibility of `mode3Prod`. -/
theorem mode3Prod_sub (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (X Y : Tensor3 I₁ I₂ I₃) :
    mode3Prod P₃ (X - Y) = mode3Prod P₃ X - mode3Prod P₃ Y := by
  apply tensor3_ext; intro i₁ i₂ j₃; simp [mul_sub, Finset.sum_sub_distrib]
/-- Scalar linearity of `mode1Prod`. -/
theorem mode1Prod_smul (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (c : ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode1Prod P₁ (c • X) = c • mode1Prod P₁ X := by
  apply tensor3_ext; intro j₁ i₂ i₃; simp only [eval3_mode1Prod, eval3_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Scalar linearity of `mode2Prod`. -/
theorem mode2Prod_smul (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (c : ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode2Prod P₂ (c • X) = c • mode2Prod P₂ X := by
  apply tensor3_ext; intro i₁ j₂ i₃; simp only [eval3_mode2Prod, eval3_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Scalar linearity of `mode3Prod`. -/
theorem mode3Prod_smul (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (c : ℝ) (X : Tensor3 I₁ I₂ I₃) :
    mode3Prod P₃ (c • X) = c • mode3Prod P₃ X := by
  apply tensor3_ext; intro i₁ i₂ j₃; simp only [eval3_mode3Prod, eval3_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Distinct-mode commutativity between `mode1Prod` and `mode2Prod`. -/
theorem mode2Prod_mode1Prod (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ)
    (X : Tensor3 I₁ I₂ I₃) : mode2Prod P₂ (mode1Prod P₁ X) = mode1Prod P₁ (mode2Prod P₂ X) := by
  apply tensor3_ext; intro j₁ j₂ i₃; simp only [eval3_mode2Prod, eval3_mode1Prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
/-- Distinct-mode commutativity between `mode1Prod` and `mode3Prod`. -/
theorem mode3Prod_mode1Prod (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ)
    (X : Tensor3 I₁ I₂ I₃) : mode3Prod P₃ (mode1Prod P₁ X) = mode1Prod P₁ (mode3Prod P₃ X) := by
  apply tensor3_ext; intro j₁ i₂ j₃; simp only [eval3_mode3Prod, eval3_mode1Prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ by ring
/-- Distinct-mode commutativity between `mode2Prod` and `mode3Prod`. -/
theorem mode3Prod_mode2Prod (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ)
    (X : Tensor3 I₁ I₂ I₃) : mode3Prod P₃ (mode2Prod P₂ X) = mode2Prod P₂ (mode3Prod P₃ X) := by
  apply tensor3_ext; intro i₁ j₂ j₃; simp only [eval3_mode3Prod, eval3_mode2Prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ by ring
/-- Same-mode composition for `mode1Prod`. -/
theorem mode1Prod_mode1Prod (S₁ : Matrix (Fin K₁) (Fin J₁) ℝ) (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ)
    (X : Tensor3 I₁ I₂ I₃) : mode1Prod S₁ (mode1Prod P₁ X) = mode1Prod (S₁ * P₁) X := by
  apply tensor3_ext; intro k₁ i₂ i₃
  simp only [eval3_mode1Prod, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
/-- Same-mode composition for `mode2Prod`. -/
theorem mode2Prod_mode2Prod (S₂ : Matrix (Fin K₂) (Fin J₂) ℝ) (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ)
    (X : Tensor3 I₁ I₂ I₃) : mode2Prod S₂ (mode2Prod P₂ X) = mode2Prod (S₂ * P₂) X := by
  apply tensor3_ext; intro i₁ k₂ i₃
  simp only [eval3_mode2Prod, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
/-- Same-mode composition for `mode3Prod`. -/
theorem mode3Prod_mode3Prod (S₃ : Matrix (Fin K₃) (Fin J₃) ℝ) (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ)
    (X : Tensor3 I₁ I₂ I₃) : mode3Prod S₃ (mode3Prod P₃ X) = mode3Prod (S₃ * P₃) X := by
  apply tensor3_ext; intro i₁ i₂ k₃
  simp only [eval3_mode3Prod, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦ by ring
/-- Unfolding compatibility `unfold1 (mode1Prod P₁ X) = P₁ * unfold1 X`. -/
theorem unfold1_mode1Prod (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    unfold1 (mode1Prod P₁ X) = P₁ * unfold1 X := by ext j₁ p; simp [Matrix.mul_apply]
/-- Unfolding compatibility `unfold2 (mode2Prod P₂ X) = P₂ * unfold2 X`. -/
theorem unfold2_mode2Prod (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    unfold2 (mode2Prod P₂ X) = P₂ * unfold2 X := by ext j₂ p; simp [Matrix.mul_apply]
/-- Unfolding compatibility `unfold3 (mode3Prod P₃ X) = P₃ * unfold3 X`. -/
theorem unfold3_mode3Prod (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    unfold3 (mode3Prod P₃ X) = P₃ * unfold3 X := by ext j₃ p; simp [Matrix.mul_apply]

/-- Mode-1 Kruskal equivariance: `mode1Prod P₁ (kruskal U V W) = kruskal (P₁ * U) V W`. -/
theorem mode1Prod_kruskal (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    mode1Prod P₁ (kruskal U V W) = kruskal (P₁ * U) V W := by
  apply tensor3_ext; intro j₁ i₂ i₃
  simp only [eval3_mode1Prod, eval3_kruskal, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ by ring
/-- Mode-2 Kruskal equivariance: `mode2Prod P₂ (kruskal U V W) = kruskal U (P₂ * V) W`. -/
theorem mode2Prod_kruskal (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    mode2Prod P₂ (kruskal U V W) = kruskal U (P₂ * V) W := by
  apply tensor3_ext; intro i₁ j₂ i₃
  simp only [eval3_mode2Prod, eval3_kruskal, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
/-- Mode-3 Kruskal equivariance: `mode3Prod P₃ (kruskal U V W) = kruskal U V (P₃ * W)`. -/
theorem mode3Prod_kruskal (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    mode3Prod P₃ (kruskal U V W) = kruskal U V (P₃ * W) := by
  apply tensor3_ext; intro i₁ i₂ j₃
  simp only [eval3_mode3Prod, eval3_kruskal, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ by ring

end ModeProdAPI

/-- Coarse dimension profile along a subset of aggregated modes `H ⊆ Fin 3`. -/
def coarseDims (I J : Fin 3 → ℕ) (H : Finset (Fin 3)) : Fin 3 → ℕ :=
  fun m ↦ if m ∈ H then J m else I m
/-- Definitional expansion of `coarseDims`. -/
theorem coarseDims_def (I J : Fin 3 → ℕ) (H : Finset (Fin 3)) :
    coarseDims I J H = fun m ↦ if m ∈ H then J m else I m := rfl
/-- Evaluation of `coarseDims I J H` at mode `m`. -/
@[simp, grind =] theorem coarseDims_apply (I J : Fin 3 → ℕ) (H : Finset (Fin 3)) (m : Fin 3) :
    coarseDims I J H m = if m ∈ H then J m else I m := rfl
/-- Along the empty mode subset `∅`, `coarseDims I J ∅` equals `I`. -/
@[simp, grind =] theorem coarseDims_empty (I J : Fin 3 → ℕ) : coarseDims I J ∅ = I := by
  funext m; simp [coarseDims]
/-- Along `H = {0}`, `coarseDims ![I₁, I₂, I₃] J {0} = ![J 0, I₂, I₃]`. -/
theorem coarseDims_singleton_zero (I₁ I₂ I₃ : ℕ) (J : Fin 3 → ℕ) :
    coarseDims ![I₁, I₂, I₃] J {0} = ![J 0, I₂, I₃] := by
  funext m; fin_cases m <;> simp [coarseDims]
/-- Along `H = {1}`, `coarseDims ![I₁, I₂, I₃] J {1} = ![I₁, J 1, I₃]`. -/
theorem coarseDims_singleton_one (I₁ I₂ I₃ : ℕ) (J : Fin 3 → ℕ) :
    coarseDims ![I₁, I₂, I₃] J {1} = ![I₁, J 1, I₃] := by
  funext m; fin_cases m <;> simp [coarseDims]
/-- Along `H = {2}`, `coarseDims ![I₁, I₂, I₃] J {2} = ![I₁, I₂, J 2]`. -/
theorem coarseDims_singleton_two (I₁ I₂ I₃ : ℕ) (J : Fin 3 → ℕ) :
    coarseDims ![I₁, I₂, I₃] J {2} = ![I₁, I₂, J 2] := by
  funext m; fin_cases m <;> simp [coarseDims]
/-- Along `H = {0, 1}`, `coarseDims ![I₁, I₂, I₃] J {0, 1} = ![J 0, J 1, I₃]`. -/
theorem coarseDims_pair_zero_one (I₁ I₂ I₃ : ℕ) (J : Fin 3 → ℕ) :
    coarseDims ![I₁, I₂, I₃] J {0, 1} = ![J 0, J 1, I₃] := by
  funext m; fin_cases m <;> simp [coarseDims]
/-- On an aggregated mode `m ∈ H`, `coarseDims I J H m` equals `J m`. -/
theorem coarseDims_of_mem {I J : Fin 3 → ℕ} {H : Finset (Fin 3)} {m : Fin 3} (hm : m ∈ H) :
    coarseDims I J H m = J m := by simp [coarseDims, hm]
/-- On an unaggregated mode `m ∉ H`, `coarseDims I J H m` equals `I m`. -/
theorem coarseDims_of_notMem {I J : Fin 3 → ℕ} {H : Finset (Fin 3)} {m : Fin 3} (hm : m ∉ H) :
    coarseDims I J H m = I m := by simp [coarseDims, hm]

/-- Mode-matrix family equal to `P m` on `m ∈ H` and Kronecker delta on `m ∉ H`. -/
def multiModeMatrix {I J : Fin 3 → ℕ} (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (I m)) ℝ)
    (H : Finset (Fin 3)) (m : Fin 3) : Matrix (Fin (coarseDims I J H m)) (Fin (I m)) ℝ :=
  Matrix.of fun j i ↦
    if hm : m ∈ H then P m (Fin.cast (coarseDims_of_mem hm) j) i
    else if j.1 = i.1 then 1 else 0
/-- Definitional expansion of `multiModeMatrix`. -/
theorem multiModeMatrix_def {I J : Fin 3 → ℕ} (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (I m)) ℝ)
    (H : Finset (Fin 3)) (m : Fin 3) :
    multiModeMatrix P H m = Matrix.of fun j i ↦
      if hm : m ∈ H then P m (Fin.cast (coarseDims_of_mem hm) j) i
      else if j.1 = i.1 then 1 else 0 := rfl
/-- Entrywise evaluation of `multiModeMatrix P H m`. -/
@[simp, grind =] theorem multiModeMatrix_apply {I J : Fin 3 → ℕ}
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (I m)) ℝ) (H : Finset (Fin 3)) (m : Fin 3)
    (j : Fin (coarseDims I J H m)) (i : Fin (I m)) :
    multiModeMatrix P H m j i =
      if hm : m ∈ H then P m (Fin.cast (coarseDims_of_mem hm) j) i
      else if j.1 = i.1 then 1 else 0 := rfl

/-- Subset-indexed multi-mode aggregation `X ×_{h ∈ H} P_h` via `Matrix.multilinearContract`. -/
def multiModeProd {I J : Fin 3 → ℕ} (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (I m)) ℝ)
    (H : Finset (Fin 3)) (X : ((m : Fin 3) → Fin (I m)) → ℝ) :
    ((m : Fin 3) → Fin (coarseDims I J H m)) → ℝ :=
  Matrix.multilinearContract (multiModeMatrix P H) X
/-- Definitional expansion of `multiModeProd`. -/
theorem multiModeProd_def {I J : Fin 3 → ℕ} (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (I m)) ℝ)
    (H : Finset (Fin 3)) (X : ((m : Fin 3) → Fin (I m)) → ℝ) :
    multiModeProd P H X = Matrix.multilinearContract (multiModeMatrix P H) X := rfl

/-- Multi-mode aggregation over `∅` leaves every coordinate tensor unchanged. -/
theorem multiModeProd_empty {I J : Fin 3 → ℕ} (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (I m)) ℝ)
    (X : ((m : Fin 3) → Fin (I m)) → ℝ) :
    Matrix.castDimTensor (coarseDims_empty I J) (multiModeProd P ∅ X) = X := by
  ext y
  have h1 : X y = Matrix.multilinearContract (fun m ↦ (1 : Matrix (Fin (I m)) (Fin (I m)) ℝ)) X y :=
    by rw [Matrix.multilinearContract_one]
  rw [Matrix.castDimTensor_apply, multiModeProd_def, h1, Matrix.multilinearContract_apply,
    Matrix.multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * X θ) (Finset.prod_congr rfl fun m _ ↦ ?_)
  rw [multiModeMatrix_apply]; simp [Matrix.one_apply, Fin.ext_iff]

/-- Rank-one outer-product action of `multiModeProd`. -/
theorem multiModeProd_outerProd {I J : Fin 3 → ℕ}
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (I m)) ℝ) (H : Finset (Fin 3))
    (u : (m : Fin 3) → Fin (I m) → ℝ) :
    multiModeProd P H (Matrix.outerProd u) =
      Matrix.outerProd (fun m ↦ multiModeMatrix P H m *ᵥ u m) :=
  Matrix.multilinearContract_outerProd (multiModeMatrix P H) u

/-- Specialization of `multiModeProd` to `H = {0}` recovers `mode1Prod (P 0) X`. -/
theorem multiModeProd_singleton_zero {I₁ I₂ I₃ : ℕ} {J : Fin 3 → ℕ}
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    Matrix.castDimTensor (coarseDims_singleton_zero I₁ I₂ I₃ J) (multiModeProd P {0} X) =
      mode1Prod (P 0) X := by
  let P₀ : Matrix (Fin (J 0)) (Fin I₁) ℝ := P 0
  change Matrix.castDimTensor _ (multiModeProd P {0} X) = mode1Prod P₀ X
  rw [mode1Prod_eq_multilinearContract]
  ext y; rw [Matrix.castDimTensor_apply, multiModeProd_def, Matrix.multilinearContract_apply,
    Matrix.multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * X θ) ?_
  let y₀ : Fin (J 0) := y 0; let y₁ : Fin I₂ := y 1; let y₂ : Fin I₃ := y 2
  let θ₀ : Fin I₁ := θ 0; let θ₁ : Fin I₂ := θ 1; let θ₂ : Fin I₃ := θ 2
  rw [Fin.prod_univ_three, Fin.prod_univ_three,
    multiModeMatrix_apply, multiModeMatrix_apply, multiModeMatrix_apply]
  change _ = P₀ y₀ θ₀ * (1 : Matrix (Fin I₂) (Fin I₂) ℝ) y₁ θ₁ *
    (1 : Matrix (Fin I₃) (Fin I₃) ℝ) y₂ θ₂
  simp only [Matrix.one_apply, Fin.ext_iff]; dsimp [P₀, y₀, y₁, y₂, θ₀, θ₁, θ₂, Fin.cast]
  (by_cases h1 : (y 1).1 = (θ 1).1 <;> by_cases h2 : (y 2).1 = (θ 2).1 <;> simp [h1, h2]); rfl
/-- Specialization of `multiModeProd` to `H = {1}` recovers `mode2Prod (P 1) X`. -/
theorem multiModeProd_singleton_one {I₁ I₂ I₃ : ℕ} {J : Fin 3 → ℕ}
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    Matrix.castDimTensor (coarseDims_singleton_one I₁ I₂ I₃ J) (multiModeProd P {1} X) =
      mode2Prod (P 1) X := by
  let P₁ : Matrix (Fin (J 1)) (Fin I₂) ℝ := P 1
  change Matrix.castDimTensor _ (multiModeProd P {1} X) = mode2Prod P₁ X
  rw [mode2Prod_eq_multilinearContract]
  ext y; rw [Matrix.castDimTensor_apply, multiModeProd_def, Matrix.multilinearContract_apply,
    Matrix.multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * X θ) ?_
  let y₀ : Fin I₁ := y 0; let y₁ : Fin (J 1) := y 1; let y₂ : Fin I₃ := y 2
  let θ₀ : Fin I₁ := θ 0; let θ₁ : Fin I₂ := θ 1; let θ₂ : Fin I₃ := θ 2
  rw [Fin.prod_univ_three, Fin.prod_univ_three,
    multiModeMatrix_apply, multiModeMatrix_apply, multiModeMatrix_apply]
  change _ = (1 : Matrix (Fin I₁) (Fin I₁) ℝ) y₀ θ₀ * P₁ y₁ θ₁ *
    (1 : Matrix (Fin I₃) (Fin I₃) ℝ) y₂ θ₂
  simp only [Matrix.one_apply, Fin.ext_iff]; dsimp [P₁, y₀, y₁, y₂, θ₀, θ₁, θ₂, Fin.cast]
  (by_cases h0 : (y 0).1 = (θ 0).1 <;> by_cases h2 : (y 2).1 = (θ 2).1 <;> simp [h0, h2]); rfl
/-- Specialization of `multiModeProd` to `H = {2}` recovers `mode3Prod (P 2) X`. -/
theorem multiModeProd_singleton_two {I₁ I₂ I₃ : ℕ} {J : Fin 3 → ℕ}
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    Matrix.castDimTensor (coarseDims_singleton_two I₁ I₂ I₃ J) (multiModeProd P {2} X) =
      mode3Prod (P 2) X := by
  let P₂ : Matrix (Fin (J 2)) (Fin I₃) ℝ := P 2
  change Matrix.castDimTensor _ (multiModeProd P {2} X) = mode3Prod P₂ X
  rw [mode3Prod_eq_multilinearContract]
  ext y; rw [Matrix.castDimTensor_apply, multiModeProd_def, Matrix.multilinearContract_apply,
    Matrix.multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * X θ) ?_
  let y₀ : Fin I₁ := y 0; let y₁ : Fin I₂ := y 1; let y₂ : Fin (J 2) := y 2
  let θ₀ : Fin I₁ := θ 0; let θ₁ : Fin I₂ := θ 1; let θ₂ : Fin I₃ := θ 2
  rw [Fin.prod_univ_three, Fin.prod_univ_three,
    multiModeMatrix_apply, multiModeMatrix_apply, multiModeMatrix_apply]
  change _ = (1 : Matrix (Fin I₁) (Fin I₁) ℝ) y₀ θ₀ *
    (1 : Matrix (Fin I₂) (Fin I₂) ℝ) y₁ θ₁ * P₂ y₂ θ₂
  simp only [Matrix.one_apply, Fin.ext_iff]; dsimp [P₂, y₀, y₁, y₂, θ₀, θ₁, θ₂, Fin.cast]
  (by_cases h0 : (y 0).1 = (θ 0).1 <;> by_cases h1 : (y 1).1 = (θ 1).1 <;> simp [h0, h1]); rfl
/-- Specialization of `multiModeProd` to `H = {0, 1}` recovers
`mode2Prod (P 1) (mode1Prod (P 0) X)`. -/
theorem multiModeProd_pair_zero_one {I₁ I₂ I₃ : ℕ} {J : Fin 3 → ℕ}
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) (X : Tensor3 I₁ I₂ I₃) :
    Matrix.castDimTensor (coarseDims_pair_zero_one I₁ I₂ I₃ J) (multiModeProd P {0, 1} X) =
      mode2Prod (P 1) (mode1Prod (P 0) X) := by
  let P₀ : Matrix (Fin (J 0)) (Fin I₁) ℝ := P 0
  let P₁ : Matrix (Fin (J 1)) (Fin I₂) ℝ := P 1
  change Matrix.castDimTensor _ (multiModeProd P {0, 1} X) = mode2Prod P₁ (mode1Prod P₀ X)
  have h12 : mode2Prod P₁ (mode1Prod P₀ X) =
      Matrix.multilinearContract
        (fun | 0 => P₀ | 1 => P₁ | 2 => (1 : Matrix (Fin I₃) (Fin I₃) ℝ)) X := by
    rw [mode2Prod_eq_multilinearContract, mode1Prod_eq_multilinearContract,
      Matrix.multilinearContract_multilinearContract]
    congr 1; funext m; rcases m with ⟨_ | _ | _ | m, hm⟩
    · exact Matrix.one_mul P₀
    · exact Matrix.mul_one P₁
    · exact Matrix.one_mul (1 : Matrix (Fin I₃) (Fin I₃) ℝ)
    · omega
  rw [h12]
  ext y; rw [Matrix.castDimTensor_apply, multiModeProd_def, Matrix.multilinearContract_apply,
    Matrix.multilinearContract_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ congr_arg (· * X θ) ?_
  let y₀ : Fin (J 0) := y 0; let y₁ : Fin (J 1) := y 1; let y₂ : Fin I₃ := y 2
  let θ₀ : Fin I₁ := θ 0; let θ₁ : Fin I₂ := θ 1; let θ₂ : Fin I₃ := θ 2
  rw [Fin.prod_univ_three, Fin.prod_univ_three,
    multiModeMatrix_apply, multiModeMatrix_apply, multiModeMatrix_apply]
  change _ = P₀ y₀ θ₀ * P₁ y₁ θ₁ * (1 : Matrix (Fin I₃) (Fin I₃) ℝ) y₂ θ₂
  simp only [Matrix.one_apply, Fin.ext_iff]; dsimp [P₀, P₁, y₀, y₁, y₂, θ₀, θ₁, θ₂, Fin.cast]
  (by_cases h2 : (y 2).1 = (θ 2).1 <;> simp [h2]); rfl

/-! ### 5. Binary masks, one-hot aggregations, completion losses, and EM surrogate -/

section MaskAndOneHotAPI
variable {I₁ I₂ I₃ J I J₁ J₂ R : ℕ}

/-- A three-mode tensor `M` is a binary observation mask if every entry belongs to `{0, 1}`. -/
def IsBinaryMask (M : Tensor3 I₁ I₂ I₃) : Prop := ∀ x, M x = 0 ∨ M x = 1
/-- Definitional expansion of `IsBinaryMask`. -/
theorem isBinaryMask_def (M : Tensor3 I₁ I₂ I₃) : IsBinaryMask M ↔ ∀ x, M x = 0 ∨ M x = 1 :=
  Iff.rfl
/-- Simplification equivalence for `IsBinaryMask`. -/
@[simp, grind =] theorem isBinaryMask_iff {M : Tensor3 I₁ I₂ I₃} :
    IsBinaryMask M ↔ ∀ x, M x = 0 ∨ M x = 1 := Iff.rfl

/-- Complement closure: if `M` is a binary mask, then `1 - M` is a binary mask. -/
theorem IsBinaryMask.one_sub {M : Tensor3 I₁ I₂ I₃} (hM : IsBinaryMask M) : IsBinaryMask (1 - M) :=
  fun x ↦ by rcases hM x with h | h <;> simp [h]
/-- Entrywise idempotence `M * M = M` of a binary mask. -/
theorem IsBinaryMask.mul_self {M : Tensor3 I₁ I₂ I₃} (hM : IsBinaryMask M) : M * M = M := by
  funext x; rcases hM x with h | h <;> simp [h]
/-- Entrywise disjointness `M * (1 - M) = 0` of a binary mask and its complement. -/
theorem IsBinaryMask.mul_one_sub_eq_zero {M : Tensor3 I₁ I₂ I₃} (hM : IsBinaryMask M) :
    M * (1 - M) = 0 := by funext x; rcases hM x with h | h <;> simp [h]
/-- Orthogonal Frobenius norm decomposition of `X` along a binary mask `M` and `1 - M`. -/
theorem IsBinaryMask.sq_frobeniusNorm_eq_add {M : Tensor3 I₁ I₂ I₃} (hM : IsBinaryMask M)
    (X : Tensor3 I₁ I₂ I₃) :
    (Matrix.frobeniusNorm X) ^ 2 =
      (Matrix.frobeniusNorm (M * X)) ^ 2 + (Matrix.frobeniusNorm ((1 - M) * X)) ^ 2 := by
  simp only [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def, Pi.mul_apply, Pi.sub_apply,
    Pi.one_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rcases hM x with h | h <;> simp [h]

/-- `P : Matrix (Fin J) (Fin I) ℝ` has one-hot columns if its entries are `{0, 1}` and each column
sums to `1`. -/
def IsOneHotCols (P : Matrix (Fin J) (Fin I) ℝ) : Prop :=
  (∀ j i, P j i = 0 ∨ P j i = 1) ∧ ∀ i, ∑ j : Fin J, P j i = 1
/-- Definitional expansion of `IsOneHotCols`. -/
theorem isOneHotCols_def (P : Matrix (Fin J) (Fin I) ℝ) :
    IsOneHotCols P ↔ (∀ j i, P j i = 0 ∨ P j i = 1) ∧ ∀ i, ∑ j : Fin J, P j i = 1 := Iff.rfl
/-- Simplification equivalence for `IsOneHotCols`. -/
@[simp, grind =] theorem isOneHotCols_iff {P : Matrix (Fin J) (Fin I) ℝ} :
    IsOneHotCols P ↔ (∀ j i, P j i = 0 ∨ P j i = 1) ∧ ∀ i, ∑ j : Fin J, P j i = 1 := Iff.rfl
/-- Canonical one-hot aggregation matrix associated to `φ : Fin I → Fin J`. -/
def oneHotOfMap (φ : Fin I → Fin J) : Matrix (Fin J) (Fin I) ℝ :=
  Matrix.of fun j i ↦ if j = φ i then 1 else 0
/-- Definitional expansion of `oneHotOfMap`. -/
theorem oneHotOfMap_def (φ : Fin I → Fin J) :
    oneHotOfMap φ = Matrix.of fun j i ↦ if j = φ i then 1 else 0 := rfl
/-- Entrywise evaluation of `oneHotOfMap φ`. -/
@[simp, grind =] theorem oneHotOfMap_apply (φ : Fin I → Fin J) (j : Fin J) (i : Fin I) :
    oneHotOfMap φ j i = if j = φ i then 1 else 0 := rfl
/-- Every assignment map `φ : Fin I → Fin J` induces a one-hot column matrix `oneHotOfMap φ`. -/
theorem isOneHotCols_oneHotOfMap (φ : Fin I → Fin J) : IsOneHotCols (oneHotOfMap φ) := by
  refine ⟨fun j i ↦ ?_, fun i ↦ by simp [oneHotOfMap]⟩
  by_cases h : j = φ i <;> simp [oneHotOfMap, h]
/-- `IsOneHotCols P` holds iff `P = oneHotOfMap φ` for some `φ : Fin I → Fin J`. -/
theorem isOneHotCols_iff_exists_map {P : Matrix (Fin J) (Fin I) ℝ} :
    IsOneHotCols P ↔ ∃ φ : Fin I → Fin J, P = oneHotOfMap φ := by
  classical
  refine ⟨fun ⟨hbin, hsum⟩ ↦ ?_, fun ⟨φ, hP⟩ ↦ hP ▸ isOneHotCols_oneHotOfMap φ⟩
  have hex : ∀ i : Fin I, ∃ j : Fin J, P j i = 1 := fun i ↦ by
    by_contra! hnot1
    have h0 : ∑ j : Fin J, P j i = 0 :=
      Finset.sum_eq_zero fun j _ ↦ (hbin j i).resolve_right (hnot1 j)
    linarith [hsum i]
  refine ⟨fun i ↦ (hex i).choose, ?_⟩
  ext j i; let j₀ : Fin J := (hex i).choose
  have hchoose : P j₀ i = 1 := (hex i).choose_spec
  have hnn : ∀ k : Fin J, 0 ≤ P k i := fun k ↦ by rcases hbin k i with h | h <;> linarith
  by_cases hj : j = j₀
  · simp [j₀, hj, hchoose]
  · have herase : ∑ k ∈ Finset.univ.erase j₀, P k i = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ P k i) (Finset.mem_univ j₀)
      linarith [hsum i, hchoose]
    have hj0 : P j i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp herase j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    simp [j₀, hj, hj0]
/-- Column-sum conservation `1ᵀ (P U) = 1ᵀ U` under one-hot aggregation `P`. -/
theorem IsOneHotCols.ones_vecMul_mul {P : Matrix (Fin J) (Fin I) ℝ} (hP : IsOneHotCols P)
    (U : Matrix (Fin I) (Fin R) ℝ) :
    (fun _ : Fin J ↦ (1 : ℝ)) ᵥ* (P * U) = (fun _ : Fin I ↦ (1 : ℝ)) ᵥ* U := by
  funext r; simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, one_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hP.2 i, one_mul]
/-- Column-sum consistency penalty `β₁ ‖1ᵀ Q₁ - 1ᵀ U‖₂² + β₂ ‖1ᵀ Q₂ - 1ᵀ V‖₂²`. -/
def bpremaPenalty (β₁ β₂ : ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) : ℝ :=
  β₁ * (∑ r : Fin R,
      (((fun _ : Fin J₁ ↦ (1 : ℝ)) ᵥ* Q₁) r - ((fun _ : Fin I₁ ↦ (1 : ℝ)) ᵥ* U) r) ^ 2) +
    β₂ * (∑ r : Fin R,
      (((fun _ : Fin J₂ ↦ (1 : ℝ)) ᵥ* Q₂) r - ((fun _ : Fin I₂ ↦ (1 : ℝ)) ᵥ* V) r) ^ 2)
/-- Definitional expansion of `bpremaPenalty`. -/
theorem bpremaPenalty_def (β₁ β₂ : ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (Q₁ : Matrix (Fin J₁) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) :
    bpremaPenalty β₁ β₂ U V Q₁ Q₂ =
      β₁ * (∑ r : Fin R,
          (((fun _ : Fin J₁ ↦ (1 : ℝ)) ᵥ* Q₁) r - ((fun _ : Fin I₁ ↦ (1 : ℝ)) ᵥ* U) r) ^ 2) +
        β₂ * (∑ r : Fin R,
          (((fun _ : Fin J₂ ↦ (1 : ℝ)) ᵥ* Q₂) r - ((fun _ : Fin I₂ ↦ (1 : ℝ)) ᵥ* V) r) ^ 2) := rfl
/-- `bpremaPenalty` vanishes when `Q₁ = P₁ * U` and `Q₂ = P₂ * V` for one-hot `P₁, P₂`. -/
theorem bpremaPenalty_eq_zero_of_oneHotCols (β₁ β₂ : ℝ) {P₁ : Matrix (Fin J₁) (Fin I₁) ℝ}
    {P₂ : Matrix (Fin J₂) (Fin I₂) ℝ} (hP₁ : IsOneHotCols P₁) (hP₂ : IsOneHotCols P₂)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ) :
    bpremaPenalty β₁ β₂ U V (P₁ * U) (P₂ * V) = 0 := by
  rw [bpremaPenalty_def, hP₁.ones_vecMul_mul, hP₂.ones_vecMul_mul]; simp
/-- Whenever `J < I`, the Gram matrix `Pᵀ * P` of `P : Matrix (Fin J) (Fin I) ℝ` is not a unit. -/
theorem not_isUnit_transpose_mul_self_of_lt (P : Matrix (Fin J) (Fin I) ℝ) (hJI : J < I) :
    ¬ IsUnit (Pᵀ * P) := by
  rintro ⟨u, hu⟩
  let B : Matrix (Fin I) (Fin I) ℝ := ↑(u⁻¹)
  have hBP : B * (Pᵀ * P) = 1 := by rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hleft (v : Fin I → ℝ) : B *ᵥ ((Pᵀ * P) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hBP, Matrix.one_mulVec]
  have hinj : Function.Injective P.mulVecLin := fun x y hxy ↦ by
    have hPx : P *ᵥ x = P *ᵥ y := hxy
    have hgram : (Pᵀ * P) *ᵥ x = (Pᵀ * P) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPx]
    rw [← hleft x, hgram, hleft y]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle; omega
/-- Whenever `J < I`, `(Pᵀ * P).det = 0` for every `P : Matrix (Fin J) (Fin I) ℝ`. -/
theorem det_transpose_mul_self_eq_zero_of_lt (P : Matrix (Fin J) (Fin I) ℝ) (hJI : J < I) :
    (Pᵀ * P).det = 0 := by
  by_contra hne
  exact not_isUnit_transpose_mul_self_of_lt P hJI
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
end MaskAndOneHotAPI

section CompletionAndEMAPI
variable {I₁ I₂ I₃ J₁ J₂ J₃ R : ℕ}

/-- General Frobenius-norm completion objective over a partial masked observation `MX` with mask `M`
and a finite family `ℋ` of multi-mode coarse observations `C H`. -/
noncomputable def generalCompletionLoss {J : Fin 3 → ℕ} (ℋ : Finset (Finset (Fin 3)))
    (MX M : Tensor3 I₁ I₂ I₃)
    (C : (H : Finset (Fin 3)) → ((m : Fin 3) → Fin (coarseDims ![I₁, I₂, I₃] J H m)) → ℝ)
    (lam : Finset (Fin 3) → ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ)
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) : ℝ :=
  (Matrix.frobeniusNorm (MX - M * kruskal U V W)) ^ 2 +
    ∑ H ∈ ℋ, lam H * (Matrix.frobeniusNorm (C H - multiModeProd P H (kruskal U V W))) ^ 2
/-- Definitional expansion of `generalCompletionLoss`. -/
theorem generalCompletionLoss_def {J : Fin 3 → ℕ} (ℋ : Finset (Finset (Fin 3)))
    (MX M : Tensor3 I₁ I₂ I₃)
    (C : (H : Finset (Fin 3)) → ((m : Fin 3) → Fin (coarseDims ![I₁, I₂, I₃] J H m)) → ℝ)
    (lam : Finset (Fin 3) → ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ)
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) :
    generalCompletionLoss ℋ MX M C lam U V W P =
      (Matrix.frobeniusNorm (MX - M * kruskal U V W)) ^ 2 +
        ∑ H ∈ ℋ, lam H * (Matrix.frobeniusNorm (C H - multiModeProd P H (kruskal U V W))) ^ 2 := rfl
/-- Rewrite of `generalCompletionLoss` when `MX = M * X`. -/
theorem generalCompletionLoss_masked_eq {J : Fin 3 → ℕ} (ℋ : Finset (Finset (Fin 3)))
    (M X : Tensor3 I₁ I₂ I₃)
    (C : (H : Finset (Fin 3)) → ((m : Fin 3) → Fin (coarseDims ![I₁, I₂, I₃] J H m)) → ℝ)
    (lam : Finset (Fin 3) → ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ)
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) :
    generalCompletionLoss ℋ (M * X) M C lam U V W P =
      (Matrix.frobeniusNorm (M * (X - kruskal U V W))) ^ 2 +
        ∑ H ∈ ℋ, lam H * (Matrix.frobeniusNorm (C H - multiModeProd P H (kruskal U V W))) ^ 2 := by
  rw [generalCompletionLoss_def, mul_sub]
/-- When `ℋ = ∅` and `MX = M * X`, `generalCompletionLoss` reduces to masked CP completion. -/
theorem generalCompletionLoss_empty {J : Fin 3 → ℕ} (M X : Tensor3 I₁ I₂ I₃)
    (C : (H : Finset (Fin 3)) → ((m : Fin 3) → Fin (coarseDims ![I₁, I₂, I₃] J H m)) → ℝ)
    (lam : Finset (Fin 3) → ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ)
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) :
    generalCompletionLoss ∅ (M * X) M C lam U V W P =
      (Matrix.frobeniusNorm (M * (X - kruskal U V W))) ^ 2 := by
  simp [generalCompletionLoss_masked_eq]
/-- Nonnegativity of `generalCompletionLoss` when `∀ H ∈ ℋ, 0 ≤ lam H`. -/
theorem generalCompletionLoss_nonneg {J : Fin 3 → ℕ} {ℋ : Finset (Finset (Fin 3))}
    (MX M : Tensor3 I₁ I₂ I₃)
    (C : (H : Finset (Fin 3)) → ((m : Fin 3) → Fin (coarseDims ![I₁, I₂, I₃] J H m)) → ℝ)
    {lam : Finset (Fin 3) → ℝ} (hlam : ∀ H ∈ ℋ, 0 ≤ lam H)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ)
    (P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ) :
    0 ≤ generalCompletionLoss ℋ MX M C lam U V W P :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun H hH ↦ mul_nonneg (hlam H hH) (sq_nonneg _))
/-- Exact vanishing of `generalCompletionLoss` at exact CP and coarse observations. -/
theorem generalCompletionLoss_eq_zero_of_exact {J : Fin 3 → ℕ} (ℋ : Finset (Finset (Fin 3)))
    {MX M X : Tensor3 I₁ I₂ I₃}
    {C : (H : Finset (Fin 3)) → ((m : Fin 3) → Fin (coarseDims ![I₁, I₂, I₃] J H m)) → ℝ}
    (lam : Finset (Fin 3) → ℝ) {U : Matrix (Fin I₁) (Fin R) ℝ} {V : Matrix (Fin I₂) (Fin R) ℝ}
    {W : Matrix (Fin I₃) (Fin R) ℝ}
    {P : (m : Fin 3) → Matrix (Fin (J m)) (Fin (![I₁, I₂, I₃] m)) ℝ}
    (hX : X = kruskal U V W) (hMX : MX = M * X) (hC : ∀ H ∈ ℋ, C H = multiModeProd P H X) :
    generalCompletionLoss ℋ MX M C lam U V W P = 0 := by
  subst hX; subst hMX
  rw [generalCompletionLoss_def, sub_self, Matrix.frobeniusNorm_zero, zero_pow two_ne_zero,
    zero_add]
  refine Finset.sum_eq_zero fun H hH ↦ ?_
  rw [hC H hH, sub_self, Matrix.frobeniusNorm_zero, zero_pow two_ne_zero, mul_zero]

/-- Two-coarse-tensor completion objective combining `M * X` with `C₁` and `C₂`. -/
noncomputable def originalProblemLoss (M X : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ)
    (lam₁ lam₂ : ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) : ℝ :=
  (Matrix.frobeniusNorm (M * (X - kruskal U V W))) ^ 2 +
    lam₁ * (Matrix.frobeniusNorm (C₁ - kruskal (P₁ * U) V W)) ^ 2 +
    lam₂ * (Matrix.frobeniusNorm (C₂ - kruskal U (P₂ * V) W)) ^ 2
/-- Definitional expansion of `originalProblemLoss`. -/
theorem originalProblemLoss_def (M X : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ)
    (lam₁ lam₂ : ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) :
    originalProblemLoss M X C₁ C₂ P₂ lam₁ lam₂ U V W P₁ =
      (Matrix.frobeniusNorm (M * (X - kruskal U V W))) ^ 2 +
        lam₁ * (Matrix.frobeniusNorm (C₁ - kruskal (P₁ * U) V W)) ^ 2 +
        lam₂ * (Matrix.frobeniusNorm (C₂ - kruskal U (P₂ * V) W)) ^ 2 := rfl

private lemma frobeniusNorm_castDimTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n₁ n₂ : ι → ℕ} (h : n₁ = n₂) (G : ((d : ι) → Fin (n₁ d)) → ℝ) :
    Matrix.frobeniusNorm (Matrix.castDimTensor h G) = Matrix.frobeniusNorm G := by subst h; simp
private lemma castDimTensor_sub {ι : Type*} {n₁ n₂ : ι → ℕ} (h : n₁ = n₂)
    (A B : ((d : ι) → Fin (n₁ d)) → ℝ) :
    Matrix.castDimTensor h (A - B) = Matrix.castDimTensor h A - Matrix.castDimTensor h B := by
  subst h; simp

/-- Specializing `generalCompletionLoss` to `ℋ = {{0}, {1}}` recovers `originalProblemLoss`. -/
theorem generalCompletionLoss_pair_singleton_eq_originalProblemLoss
    (M X : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (C : (H : Finset (Fin 3)) →
      ((m : Fin 3) → Fin (coarseDims ![I₁, I₂, I₃] ![J₁, J₂, J₃] H m)) → ℝ)
    (lam : Finset (Fin 3) → ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ)
    (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (P₃ : Matrix (Fin J₃) (Fin I₃) ℝ)
    (hC₁ : Matrix.castDimTensor (coarseDims_singleton_zero I₁ I₂ I₃ ![J₁, J₂, J₃]) (C {0}) = C₁)
    (hC₂ : Matrix.castDimTensor (coarseDims_singleton_one I₁ I₂ I₃ ![J₁, J₂, J₃]) (C {1}) = C₂) :
    generalCompletionLoss {{0}, {1}} (M * X) M C lam U V W (fun | 0 => P₁ | 1 => P₂ | 2 => P₃) =
      originalProblemLoss M X C₁ C₂ P₂ (lam {0}) (lam {1}) U V W P₁ := by
  let P : (m : Fin 3) → Matrix (Fin (![J₁, J₂, J₃] m)) (Fin (![I₁, I₂, I₃] m)) ℝ :=
    fun | 0 => P₁ | 1 => P₂ | 2 => P₃
  rw [generalCompletionLoss_masked_eq, Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {1}),
    originalProblemLoss_def]
  have h0 : Matrix.frobeniusNorm (C {0} - multiModeProd P {0} (kruskal U V W)) =
      Matrix.frobeniusNorm (C₁ - kruskal (P₁ * U) V W) := by
    rw [← frobeniusNorm_castDimTensor (coarseDims_singleton_zero I₁ I₂ I₃ ![J₁, J₂, J₃]),
      castDimTensor_sub, hC₁, multiModeProd_singleton_zero]
    change Matrix.frobeniusNorm (C₁ - mode1Prod P₁ (kruskal U V W)) = _; rw [mode1Prod_kruskal]
  have h1 : Matrix.frobeniusNorm (C {1} - multiModeProd P {1} (kruskal U V W)) =
      Matrix.frobeniusNorm (C₂ - kruskal U (P₂ * V) W) := by
    rw [← frobeniusNorm_castDimTensor (coarseDims_singleton_one I₁ I₂ I₃ ![J₁, J₂, J₃]),
      castDimTensor_sub, hC₂, multiModeProd_singleton_one]
    change Matrix.frobeniusNorm (C₂ - mode2Prod P₂ (kruskal U V W)) = _; rw [mode2Prod_kruskal]
  rw [h0, h1, add_assoc]

/-- Exact algebraic decomposition of the masked residual. -/
theorem masked_sub_kruskal_eq (M X : Tensor3 I₁ I₂ I₃) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    M * (X - kruskal U V W) = M * X + (1 - M) * kruskal U V W - kruskal U V W := by ring

/-- Expectation-maximization (EM) interim tensor `M * X + (1 - M) * kruskal Uₖ Vₖ Wₖ`. -/
def interimTensor (M X : Tensor3 I₁ I₂ I₃) (Uₖ : Matrix (Fin I₁) (Fin R) ℝ)
    (Vₖ : Matrix (Fin I₂) (Fin R) ℝ) (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) : Tensor3 I₁ I₂ I₃ :=
  M * X + (1 - M) * kruskal Uₖ Vₖ Wₖ
/-- Definitional expansion of `interimTensor`. -/
theorem interimTensor_def (M X : Tensor3 I₁ I₂ I₃) (Uₖ : Matrix (Fin I₁) (Fin R) ℝ)
    (Vₖ : Matrix (Fin I₂) (Fin R) ℝ) (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) :
    interimTensor M X Uₖ Vₖ Wₖ = M * X + (1 - M) * kruskal Uₖ Vₖ Wₖ := rfl
/-- `interimTensor` depends on `X` solely through its observed masked projection `M * X`. -/
theorem interimTensor_congr_masked {M X Y : Tensor3 I₁ I₂ I₃} (h : M * X = M * Y)
    (Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) :
    interimTensor M X Uₖ Vₖ Wₖ = interimTensor M Y Uₖ Vₖ Wₖ := by
  rw [interimTensor_def, interimTensor_def, h]
/-- At `(U, V, W) = (Uₖ, Vₖ, Wₖ)`, the interim-tensor residual equals `M * (X - kruskal U V W)`. -/
theorem interimTensor_sub_self (M X : Tensor3 I₁ I₂ I₃) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    interimTensor M X U V W - kruskal U V W = M * (X - kruskal U V W) := by
  rw [interimTensor_def]; ring

/-- Orthogonal decomposition of squared Frobenius error against `interimTensor M X Uₖ Vₖ Wₖ`. -/
theorem sq_frobeniusNorm_interimTensor_sub {M : Tensor3 I₁ I₂ I₃} (hM : IsBinaryMask M)
    (X : Tensor3 I₁ I₂ I₃) (Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    (Matrix.frobeniusNorm (interimTensor M X Uₖ Vₖ Wₖ - kruskal U V W)) ^ 2 =
      (Matrix.frobeniusNorm (M * (X - kruskal U V W))) ^ 2 +
        (Matrix.frobeniusNorm ((1 - M) * (kruskal Uₖ Vₖ Wₖ - kruskal U V W))) ^ 2 := by
  rw [hM.sq_frobeniusNorm_eq_add (interimTensor M X Uₖ Vₖ Wₖ - kruskal U V W)]
  have hobs : M * (interimTensor M X Uₖ Vₖ Wₖ - kruskal U V W) = M * (X - kruskal U V W) := by
    calc M * (interimTensor M X Uₖ Vₖ Wₖ - kruskal U V W)
        = (M * M) * (X - kruskal U V W) +
            (M * (1 - M)) * (kruskal Uₖ Vₖ Wₖ - kruskal U V W) := by rw [interimTensor_def]; ring
      _ = M * (X - kruskal U V W) := by rw [hM.mul_self, hM.mul_one_sub_eq_zero]; ring
  have hunobs : (1 - M) * (interimTensor M X Uₖ Vₖ Wₖ - kruskal U V W) =
      (1 - M) * (kruskal Uₖ Vₖ Wₖ - kruskal U V W) := by
    calc (1 - M) * (interimTensor M X Uₖ Vₖ Wₖ - kruskal U V W)
        = (M * (1 - M)) * (X - kruskal U V W) +
            ((1 - M) * (1 - M)) * (kruskal Uₖ Vₖ Wₖ - kruskal U V W) := by
          rw [interimTensor_def]; ring
      _ = (1 - M) * (kruskal Uₖ Vₖ Wₖ - kruskal U V W) := by
          rw [hM.mul_one_sub_eq_zero, hM.one_sub.mul_self]; ring
  rw [hobs, hunobs]

/-- Coupled five-factor tensor decomposition surrogate loss over `(U, V, W, Q₁, Q₂)`. -/
noncomputable def coupledLoss (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₁ lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) : ℝ :=
  (Matrix.frobeniusNorm (Xtilde - kruskal U V W)) ^ 2 +
    lam₁ * (Matrix.frobeniusNorm (C₁ - kruskal Q₁ V W)) ^ 2 +
    lam₂ * (Matrix.frobeniusNorm (C₂ - kruskal U Q₂ W)) ^ 2
/-- Definitional expansion of `coupledLoss`. -/
theorem coupledLoss_def (Xtilde : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (lam₁ lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) :
    coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ =
      (Matrix.frobeniusNorm (Xtilde - kruskal U V W)) ^ 2 +
        lam₁ * (Matrix.frobeniusNorm (C₁ - kruskal Q₁ V W)) ^ 2 +
        lam₂ * (Matrix.frobeniusNorm (C₂ - kruskal U Q₂ W)) ^ 2 := rfl
/-- Exact EM majorization decomposition relating `coupledLoss` to `originalProblemLoss`. -/
theorem coupledLoss_interimTensor_eq_add {M : Tensor3 I₁ I₂ I₃} (hM : IsBinaryMask M)
    (X : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (lam₁ lam₂ : ℝ)
    (Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) :
    coupledLoss (interimTensor M X Uₖ Vₖ Wₖ) C₁ C₂ lam₁ lam₂ U V W (P₁ * U) (P₂ * V) =
      originalProblemLoss M X C₁ C₂ P₂ lam₁ lam₂ U V W P₁ +
        (Matrix.frobeniusNorm ((1 - M) * (kruskal Uₖ Vₖ Wₖ - kruskal U V W))) ^ 2 := by
  rw [coupledLoss_def, originalProblemLoss_def, sq_frobeniusNorm_interimTensor_sub hM]; ring
/-- EM majorization inequality: `coupledLoss` upper-bounds `originalProblemLoss`. -/
theorem originalProblemLoss_le_coupledLoss {M : Tensor3 I₁ I₂ I₃} (hM : IsBinaryMask M)
    (X : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ) (lam₁ lam₂ : ℝ)
    (Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) :
    originalProblemLoss M X C₁ C₂ P₂ lam₁ lam₂ U V W P₁ ≤
      coupledLoss (interimTensor M X Uₖ Vₖ Wₖ) C₁ C₂ lam₁ lam₂ U V W (P₁ * U) (P₂ * V) := by
  rw [coupledLoss_interimTensor_eq_add hM]
  linarith [sq_nonneg (Matrix.frobeniusNorm ((1 - M) * (kruskal Uₖ Vₖ Wₖ - kruskal U V W)))]
/-- EM tangency identity: at `(Uₖ, Vₖ, Wₖ)`, `coupledLoss` equals `originalProblemLoss`. -/
theorem coupledLoss_interimTensor_self (M X : Tensor3 I₁ I₂ I₃)
    (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃) (P₂ : Matrix (Fin J₂) (Fin I₂) ℝ)
    (lam₁ lam₂ : ℝ) (Uₖ : Matrix (Fin I₁) (Fin R) ℝ) (Vₖ : Matrix (Fin I₂) (Fin R) ℝ)
    (Wₖ : Matrix (Fin I₃) (Fin R) ℝ) (P₁ : Matrix (Fin J₁) (Fin I₁) ℝ) :
    coupledLoss (interimTensor M X Uₖ Vₖ Wₖ) C₁ C₂ lam₁ lam₂ Uₖ Vₖ Wₖ (P₁ * Uₖ) (P₂ * Vₖ) =
      originalProblemLoss M X C₁ C₂ P₂ lam₁ lam₂ Uₖ Vₖ Wₖ P₁ := by
  rw [coupledLoss_def, originalProblemLoss_def, interimTensor_sub_self]

end CompletionAndEMAPI

/-! ### 6. CPD scaling invariance, norm equilibration, and completion metrics -/

section EquilibrationAndMetricsAPI
variable {I I₁ I₂ I₃ R : ℕ}

/-- Scales each column `r` of `A : Matrix (Fin I) (Fin R) ℝ` by `α r`. -/
def scaleColumns (α : Fin R → ℝ) (A : Matrix (Fin I) (Fin R) ℝ) : Matrix (Fin I) (Fin R) ℝ :=
  Matrix.of fun i r ↦ α r * A i r
/-- Definitional expansion of `scaleColumns`. -/
theorem scaleColumns_def (α : Fin R → ℝ) (A : Matrix (Fin I) (Fin R) ℝ) :
    scaleColumns α A = Matrix.of fun i r ↦ α r * A i r := rfl
/-- Entrywise evaluation of `scaleColumns α A`. -/
@[simp, grind =] theorem scaleColumns_apply (α : Fin R → ℝ) (A : Matrix (Fin I) (Fin R) ℝ)
    (i : Fin I) (r : Fin R) : scaleColumns α A i r = α r * A i r := rfl
/-- CP column-scaling invariance when `∀ r, α r * β r * γ r = 1`. -/
theorem kruskal_scaleColumns {α β γ : Fin R → ℝ} (h : ∀ r : Fin R, α r * β r * γ r = 1)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    kruskal (scaleColumns α U) (scaleColumns β V) (scaleColumns γ W) = kruskal U V W := by
  apply tensor3_ext; intro i₁ i₂ i₃; simp only [eval3_kruskal, scaleColumns_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc (α r * U i₁ r) * (β r * V i₂ r) * (γ r * W i₃ r)
      = (α r * β r * γ r) * (U i₁ r * V i₂ r * W i₃ r) := by ring
    _ = U i₁ r * V i₂ r * W i₃ r := by rw [h r, one_mul]
/-- Concrete CP scaling invariance `kruskal (2 • U) ((1 / 2) • V) W = kruskal U V W`. -/
theorem kruskal_two_smul_half_smul (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    kruskal ((2 : ℝ) • U) ((1 / 2 : ℝ) • V) W = kruskal U V W := by
  have hU : (2 : ℝ) • U = scaleColumns (fun _ ↦ 2) U := by ext; simp
  have hV : (1 / 2 : ℝ) • V = scaleColumns (fun _ ↦ 1 / 2) V := by ext; simp
  have hW : W = scaleColumns (fun _ ↦ 1) W := by ext; simp
  conv_lhs => rw [hU, hV, hW]; exact kruskal_scaleColumns (fun _ ↦ by norm_num) U V W

/-- Euclidean `ℓ²` norm of column `r` of `A : Matrix (Fin I) (Fin R) ℝ`. -/
noncomputable def colNorm (A : Matrix (Fin I) (Fin R) ℝ) (r : Fin R) : ℝ :=
  Real.sqrt (∑ i : Fin I, (A i r) ^ 2)
/-- Definitional expansion of `colNorm`. -/
theorem colNorm_def (A : Matrix (Fin I) (Fin R) ℝ) (r : Fin R) :
    colNorm A r = Real.sqrt (∑ i : Fin I, (A i r) ^ 2) := rfl
/-- Nonnegativity of `colNorm A r`. -/
theorem colNorm_nonneg (A : Matrix (Fin I) (Fin R) ℝ) (r : Fin R) : 0 ≤ colNorm A r :=
  Real.sqrt_nonneg _
/-- Definiteness: `colNorm A r = 0` iff every entry in column `r` is `0`. -/
@[simp, grind =] theorem colNorm_eq_zero_iff {A : Matrix (Fin I) (Fin R) ℝ} {r : Fin R} :
    colNorm A r = 0 ↔ ∀ i : Fin I, A i r = 0 := by
  rw [colNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (A i r)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (A i r)]
  simp
/-- Absolute homogeneity of `colNorm` under `scaleColumns`. -/
theorem colNorm_scaleColumns (α : Fin R → ℝ) (A : Matrix (Fin I) (Fin R) ℝ) (r : Fin R) :
    colNorm (scaleColumns α A) r = |α r| * colNorm A r := by
  rw [colNorm_def, colNorm_def]
  have hsum : (∑ i : Fin I, (scaleColumns α A i r) ^ 2) = (α r) ^ 2 * ∑ i : Fin I, (A i r) ^ 2 := by
    simp only [scaleColumns_apply, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg (α r)), Real.sqrt_sq_eq_abs]

/-- Geometric-mean norm equilibration factor `(‖U(:, r)‖₂ ‖V(:, r)‖₂ ‖W(:, r)‖₂)^(1/3)`. -/
noncomputable def equilibrateFactorNorm (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) (r : Fin R) : ℝ :=
  (colNorm U r * colNorm V r * colNorm W r) ^ (1 / 3 : ℝ)
/-- Definitional expansion of `equilibrateFactorNorm`. -/
theorem equilibrateFactorNorm_def (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (r : Fin R) :
    equilibrateFactorNorm U V W r = (colNorm U r * colNorm V r * colNorm W r) ^ (1 / 3 : ℝ) := rfl
private lemma equilibrateFactorNorm_nonneg (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) (r : Fin R) :
    0 ≤ equilibrateFactorNorm U V W r :=
  Real.rpow_nonneg
    (mul_nonneg (mul_nonneg (colNorm_nonneg U r) (colNorm_nonneg V r)) (colNorm_nonneg W r)) _
private lemma equilibrateFactorNorm_pow_three (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) (r : Fin R) :
    (equilibrateFactorNorm U V W r) ^ 3 = colNorm U r * colNorm V r * colNorm W r := by
  have hnn : 0 ≤ colNorm U r * colNorm V r * colNorm W r :=
    mul_nonneg (mul_nonneg (colNorm_nonneg U r) (colNorm_nonneg V r)) (colNorm_nonneg W r)
  rw [equilibrateFactorNorm_def, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]; norm_num
private lemma colNorm_rescale_div {f : Fin R → ℝ} (hf : ∀ s, 0 ≤ f s)
    (A : Matrix (Fin I) (Fin R) ℝ) (r : Fin R) (hzero : colNorm A r = 0 → f r = 0) :
    colNorm (Matrix.of fun i s ↦ f s * (A i s / colNorm A s)) r = f r := by
  have hsc : (Matrix.of fun i s ↦ f s * (A i s / colNorm A s)) =
      scaleColumns (fun s ↦ f s / colNorm A s) A := by ext; simp; ring
  rw [hsc, colNorm_scaleColumns]
  by_cases hA : colNorm A r = 0
  · simp [hA, hzero hA]
  · rw [abs_of_nonneg (div_nonneg (hf r) (colNorm_nonneg A r)), div_mul_cancel₀ _ hA]

/-- Equilibrated mode-1 factor matrix. -/
noncomputable def equilibrateU (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : Matrix (Fin I₁) (Fin R) ℝ :=
  Matrix.of fun i₁ r ↦ equilibrateFactorNorm U V W r * (U i₁ r / colNorm U r)
/-- Equilibrated mode-2 factor matrix. -/
noncomputable def equilibrateV (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : Matrix (Fin I₂) (Fin R) ℝ :=
  Matrix.of fun i₂ r ↦ equilibrateFactorNorm U V W r * (V i₂ r / colNorm V r)
/-- Equilibrated mode-3 factor matrix. -/
noncomputable def equilibrateW (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : Matrix (Fin I₃) (Fin R) ℝ :=
  Matrix.of fun i₃ r ↦ equilibrateFactorNorm U V W r * (W i₃ r / colNorm W r)
/-- Definitional expansion of `equilibrateU`. -/
theorem equilibrateU_def (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : equilibrateU U V W =
      Matrix.of fun i₁ r ↦ equilibrateFactorNorm U V W r * (U i₁ r / colNorm U r) := rfl
/-- Definitional expansion of `equilibrateV`. -/
theorem equilibrateV_def (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : equilibrateV U V W =
      Matrix.of fun i₂ r ↦ equilibrateFactorNorm U V W r * (V i₂ r / colNorm V r) := rfl
/-- Definitional expansion of `equilibrateW`. -/
theorem equilibrateW_def (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) : equilibrateW U V W =
      Matrix.of fun i₃ r ↦ equilibrateFactorNorm U V W r * (W i₃ r / colNorm W r) := rfl
/-- Every column `r` of `equilibrateU U V W` has Euclidean norm `equilibrateFactorNorm U V W r`. -/
@[simp, grind =] theorem colNorm_equilibrateU (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) (r : Fin R) :
    colNorm (equilibrateU U V W) r = equilibrateFactorNorm U V W r :=
  colNorm_rescale_div (equilibrateFactorNorm_nonneg U V W) U r fun hU ↦ by
    rw [equilibrateFactorNorm_def, hU, zero_mul, zero_mul, Real.zero_rpow (by norm_num)]
/-- Every column `r` of `equilibrateV U V W` has Euclidean norm `equilibrateFactorNorm U V W r`. -/
@[simp, grind =] theorem colNorm_equilibrateV (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) (r : Fin R) :
    colNorm (equilibrateV U V W) r = equilibrateFactorNorm U V W r :=
  colNorm_rescale_div (equilibrateFactorNorm_nonneg U V W) V r fun hV ↦ by
    rw [equilibrateFactorNorm_def, hV, mul_zero, zero_mul, Real.zero_rpow (by norm_num)]
/-- Every column `r` of `equilibrateW U V W` has Euclidean norm `equilibrateFactorNorm U V W r`. -/
@[simp, grind =] theorem colNorm_equilibrateW (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) (r : Fin R) :
    colNorm (equilibrateW U V W) r = equilibrateFactorNorm U V W r :=
  colNorm_rescale_div (equilibrateFactorNorm_nonneg U V W) W r fun hW ↦ by
    rw [equilibrateFactorNorm_def, hW, mul_zero, Real.zero_rpow (by norm_num)]
/-- Exact reconstruction invariance of `kruskal` under componentwise norm equilibration. -/
@[simp, grind =] theorem kruskal_equilibrate (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ) :
    kruskal (equilibrateU U V W) (equilibrateV U V W) (equilibrateW U V W) = kruskal U V W := by
  apply tensor3_ext; intro i₁ i₂ i₃
  simp only [eval3_kruskal, equilibrateU, equilibrateV, equilibrateW, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hprod : colNorm U r * colNorm V r * colNorm W r = 0
  · have hf : equilibrateFactorNorm U V W r = 0 := by
      rw [equilibrateFactorNorm_def, hprod, Real.zero_rpow (by norm_num)]
    rcases mul_eq_zero.mp hprod with hUV | hW
    · rcases mul_eq_zero.mp hUV with hU | hV
      · simp [hf, colNorm_eq_zero_iff.mp hU i₁]
      · simp [hf, colNorm_eq_zero_iff.mp hV i₂]
    · simp [hf, colNorm_eq_zero_iff.mp hW i₃]
  · calc (equilibrateFactorNorm U V W r * (U i₁ r / colNorm U r)) *
          (equilibrateFactorNorm U V W r * (V i₂ r / colNorm V r)) *
          (equilibrateFactorNorm U V W r * (W i₃ r / colNorm W r))
        = ((equilibrateFactorNorm U V W r) ^ 3 /
            (colNorm U r * colNorm V r * colNorm W r)) * (U i₁ r * V i₂ r * W i₃ r) := by ring
      _ = U i₁ r * V i₂ r * W i₃ r := by
          rw [equilibrateFactorNorm_pow_three, div_self hprod, one_mul]

/-- Relative standard error `‖X - R‖_F / ‖X‖_F`. -/
noncomputable def relativeStandardError (X R : Tensor3 I₁ I₂ I₃) : ℝ :=
  Matrix.frobeniusNorm (X - R) / Matrix.frobeniusNorm X
/-- Definitional expansion of `relativeStandardError`. -/
theorem relativeStandardError_def (X R : Tensor3 I₁ I₂ I₃) :
    relativeStandardError X R = Matrix.frobeniusNorm (X - R) / Matrix.frobeniusNorm X := rfl
/-- Percentage of fitness `1 - relativeStandardError X R`. -/
noncomputable def percentageOfFitness (X R : Tensor3 I₁ I₂ I₃) : ℝ :=
  1 - relativeStandardError X R
/-- Definitional expansion of `percentageOfFitness`. -/
theorem percentageOfFitness_def (X R : Tensor3 I₁ I₂ I₃) :
    percentageOfFitness X R = 1 - relativeStandardError X R := rfl
/-- Nonnegativity of `relativeStandardError X R`. -/
theorem relativeStandardError_nonneg (X R : Tensor3 I₁ I₂ I₃) : 0 ≤ relativeStandardError X R :=
  div_nonneg (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)
/-- Upper bound `percentageOfFitness X R ≤ 1`. -/
theorem percentageOfFitness_le_one (X R : Tensor3 I₁ I₂ I₃) : percentageOfFitness X R ≤ 1 :=
  sub_le_self 1 (relativeStandardError_nonneg X R)
/-- For any nonzero target tensor `X ≠ 0`, `relativeStandardError X R = 0` iff `R = X`. -/
theorem relativeStandardError_eq_zero_iff {X R : Tensor3 I₁ I₂ I₃} (hX : X ≠ 0) :
    relativeStandardError X R = 0 ↔ R = X := by
  have hnorm : Matrix.frobeniusNorm X ≠ 0 := mt (Matrix.frobeniusNorm_eq_zero X).mp hX
  rw [relativeStandardError_def, div_eq_zero_iff, or_iff_left hnorm,
    Matrix.frobeniusNorm_eq_zero, sub_eq_zero, eq_comm]
/-- For any nonzero target tensor `X ≠ 0`, `percentageOfFitness X R = 1` iff `R = X`. -/
theorem percentageOfFitness_eq_one_iff {X R : Tensor3 I₁ I₂ I₃} (hX : X ≠ 0) :
    percentageOfFitness X R = 1 ↔ R = X := by
  rw [percentageOfFitness_def, sub_eq_self, relativeStandardError_eq_zero_iff hX]
/-- Norm equilibration preserves `percentageOfFitness` of any CP reconstruction `kruskal U V W`. -/
theorem percentageOfFitness_equilibrate (X : Tensor3 I₁ I₂ I₃)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) :
    percentageOfFitness X (kruskal (equilibrateU U V W) (equilibrateV U V W) (equilibrateW U V W)) =
      percentageOfFitness X (kruskal U V W) := by rw [kruskal_equilibrate]

end EquilibrationAndMetricsAPI

/-! ### 7. Non-degenerate coupled completion witness -/

/-- Joint non-vacuity witness on a `3 × 3 × 2` tensor with partial binary mask (`M ≠ 0`, `M ≠ 1`),
`2 × 3` one-hot aggregation matrices (`P₁`, `P₂` with singular Gram matrix `P₂ᵀ * P₂`), nonzero
rank-2 CP factors, zero coupled completion loss, and unit percentage of fitness after norm
equilibration. -/
theorem exists_nontrivial_coupledCompletion_witness :
    ∃ (M X : Tensor3 3 3 2) (P₁ P₂ : Matrix (Fin 2) (Fin 3) ℝ)
      (U V : Matrix (Fin 3) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      IsBinaryMask M ∧ M ≠ 0 ∧ M ≠ 1 ∧
      IsOneHotCols P₁ ∧ IsOneHotCols P₂ ∧ ¬ IsUnit (P₂ᵀ * P₂) ∧
      X = kruskal U V W ∧ X ≠ 0 ∧ (∀ r : Fin 2, colNorm U r ≠ 0) ∧
      originalProblemLoss M X (mode1Prod P₁ X) (mode2Prod P₂ X) P₂ 1 1 U V W P₁ = 0 ∧
      percentageOfFitness X
        (kruskal (equilibrateU U V W) (equilibrateV U V W) (equilibrateW U V W)) = 1 := by
  let M : Tensor3 3 3 2 := of3 fun i₁ _ _ ↦ if i₁ = 0 then 1 else 0
  let φ : Fin 3 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  let P : Matrix (Fin 2) (Fin 3) ℝ := oneHotOfMap φ
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i r ↦ if i.1 = r.1 then 1 else 0
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i r ↦ if i.1 = r.1 then 2 else 0
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : Tensor3 3 3 2 := kruskal U V W
  have hM : IsBinaryMask M := fun x ↦ by
    let i₁ : Fin 3 := x 0; by_cases h : i₁ = 0 <;> simp [M, i₁, h]
  have hM0 : M ≠ 0 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 0 0 0) h; simp [M] at hval
  have hM1 : M ≠ 1 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 1 0 0) h; simp [M] at hval
  have hX0 : X ≠ 0 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 0 0 0) h; simp [X, U, V, W, Fin.sum_univ_two] at hval
  have hcolU : ∀ r : Fin 2, colNorm U r ≠ 0 := fun r hr ↦ by
    have h0 := colNorm_eq_zero_iff.mp hr ⟨r.1, Nat.lt_trans r.2 (by decide)⟩; simp [U] at h0
  refine ⟨M, X, P, P, U, V, W, hM, hM0, hM1, isOneHotCols_oneHotOfMap φ,
    isOneHotCols_oneHotOfMap φ, not_isUnit_transpose_mul_self_of_lt P (by decide), rfl, hX0, hcolU,
    ?_, ?_⟩
  · dsimp only [X]; rw [originalProblemLoss_def, mode1Prod_kruskal, mode2Prod_kruskal]; simp
  · rw [percentageOfFitness_equilibrate, (percentageOfFitness_eq_one_iff hX0).mpr rfl]

end Papers.arxiv_2106_07135
