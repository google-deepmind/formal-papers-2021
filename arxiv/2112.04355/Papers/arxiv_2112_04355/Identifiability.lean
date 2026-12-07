module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Carvalho, Claudia Soares, Pedro
   Lourenço, Rodrigo Ventura, "COSMIC: fast closed-form identification from large-scale data for
   LTV systems", arXiv:2112.04355 (v1), https://arxiv.org/abs/2112.04355. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04355.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Empirical Covariance, Vectorized Hessian, Identifiability, and Index Errata for LTV Systems

This module formalizes the identifiability theory for regularized least-squares identification of
discrete-time linear time-variant (LTV) systems under standard Lean axioms, establishing:

- the per-trajectory and total empirical sample covariances and their Gram-matrix identities;
- the exact nullspace characterization of the temporal difference operator `diffMat` and its
  weighted graph Laplacian `(diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q`;
- the Kronecker-product vectorization of the regularized least-squares cost and Hessian;
- unconditional existence of global minimizers for nonnegative regularization weights;
- exact equivalence between strict convexity / unique global solvability / invertibility of
  `systemMat` and positive definiteness of the empirical covariance `empiricalCov`;
- full-rank sufficient and necessary-and-sufficient conditions in terms of `p + q` linearly
  independent joint state-control sample vectors;
- explicit noiseless LTV trajectory counterexamples witnessing two index typographical discrepancies
  in the source paper's covariance sums.

## Main declarations

- **Empirical covariance and Gram identities**:
  `trajEmpiricalCov`, `trajEmpiricalCov_def`, `trajEmpiricalCov_apply`,
  `empiricalCov`, `empiricalCov_def`, `empiricalCov_apply`,
  `isSymm_trajEmpiricalCov`, `posSemidef_trajEmpiricalCov`,
  `isSymm_empiricalCov`, `isHermitian_empiricalCov`, `posSemidef_empiricalCov`,
  `nsmul_empiricalCov_eq_sum_transpose_mul`, `nsmul_dotProduct_mulVec_empiricalCov`,
  `dotProduct_blockDataMat_transpose_mul_self`.
- **Difference-operator nullspace, Kronecker Hessian, and positive definiteness**:
  `constBlockVec`, `constBlockVec_def`, `constBlockVec_apply`, `constBlockVec_eq_zero_iff`,
  `diffMat_mulVec_apply`, `diffMat_mulVec_eq_zero_iff_exists_const`,
  `ker_regLaplacian_iff_exists_const`, `posDef_systemMat_iff_posDef_empiricalCov`,
  `isUnit_systemMat_iff_posDef_empiricalCov`, `vecMatrixLinearEquiv`,
  `vecMatrixLinearEquiv_apply`, `vecMatrixLinearEquiv_symm_apply`,
  `dotProduct_vecMatrixLinearEquiv`, `dotProduct_self_vecMatrixLinearEquiv`,
  `kronecker_one_mulVec_vecMatrixLinearEquiv`, `costWithSum_eq_vectorized`,
  `vectorizedHessian`, `vectorizedHessian_def`, `vectorizedHessian_eq_normalMat_kronecker_one`,
  `dotProduct_mulVec_vectorizedHessian`, `posDef_kronecker_one_iff`,
  `posDef_vectorizedHessian_iff`.
- **Unconditional existence, strict convexity, and unique solvability**:
  `exists_isMinOn_costWithSum_univ`,
  `strictConvexOn_costWithSum_iff_posDef_empiricalCov`,
  `existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov_general`,
  `existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov`.
- **Source index errata counterexamples**:
  `empiricalCov_upper_index_N_counterexample`,
  `empiricalCov_lower_index_one_counterexample`.
- **Full-rank sample conditions and invertibility**:
  `posDef_empiricalCov_iff_span_eq_top`,
  `posDef_empiricalCov_iff_exists_linearIndependent_pairs`,
  `isUnit_systemMat_iff_exists_linearIndependent_pairs`,
  `isUnit_systemMat_of_exists_linearIndependent_pairs`.

## Source correspondence

In `autosam.tex`:
-  (lines 364–381): `trajEmpiricalCov`, `empiricalCov`, symmetry, positive
  semidefiniteness, and Gram sum identities.
- , , and
  (lines 362–431): `vecMatrixLinearEquiv`, `costWithSum_eq_vectorized`, `vectorizedHessian`,
  `posDef_vectorizedHessian_iff`, `diffMat_mulVec_eq_zero_iff_exists_const`,
  `ker_regLaplacian_iff_exists_const`, `posDef_systemMat_iff_posDef_empiricalCov`,
  `exists_isMinOn_costWithSum_univ`, `strictConvexOn_costWithSum_iff_posDef_empiricalCov`,
  `existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov_general`, and
  `existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov`.
-  and Remark 2 (lines 441–501):
  `isUnit_systemMat_of_exists_linearIndependent_pairs`, `posDef_empiricalCov_iff_span_eq_top`,
  `posDef_empiricalCov_iff_exists_linearIndependent_pairs`, and
  `isUnit_systemMat_iff_exists_linearIndependent_pairs`.

## Formalization Notes

In `autosam.tex` (arXiv:2112.04355v2):
1.  (line 370) writes the upper summation bound `k = 0..N` rather than `k = 0..N-1`
   (as in line 366). Including `k = N` in `empiricalCov` can make the `k = 0..N` covariance
   positive definite even when the `k = 0..N-1` regression dataset fails to yield a unique
   minimizer (`empiricalCov_upper_index_N_counterexample`).
2. Lines 412, 417, and 422 write the lower summation bound `k = 1..N-1` rather than `k = 0..N-1`.
   Omitting `k = 0` can leave `∑_{k=1}^{N-1} D(k)ᵀ D(k)` singular (even zero) on a trajectory
   dataset whose full `k = 0..N-1` problem has a unique minimizer
   (`empiricalCov_lower_index_one_counterexample`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Kronecker Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2112_04355

/-! ### 1. Trajectory and Total Empirical Covariance -/

section EmpiricalCovariance

variable {N L p q : ℕ}

/-- Empirical sample covariance matrix of trajectory `ℓ`,
`(1 / N) • ∑_{k=0}^{N-1} [x_ℓ(k); u_ℓ(k)] [x_ℓ(k); u_ℓ(k)]ᵀ ∈ ℝ^{(p + q) × (p + q)}`. -/
def trajEmpiricalCov (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    (ℓ : Fin L) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  (1 / (N : ℝ)) •
    ∑ k : Fin N, Matrix.vecMulVec (jointSampleVec x u ℓ k) (jointSampleVec x u ℓ k)

/-- Definitional unfolding of `trajEmpiricalCov`. -/
theorem trajEmpiricalCov_def (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (ℓ : Fin L) :
    trajEmpiricalCov x u ℓ =
      (1 / (N : ℝ)) •
        ∑ k : Fin N, Matrix.vecMulVec (jointSampleVec x u ℓ k) (jointSampleVec x u ℓ k) :=
  rfl

/-- Entrywise evaluation of `trajEmpiricalCov`. -/
@[simp, grind =]
lemma trajEmpiricalCov_apply (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (ℓ : Fin L) (i j : Fin p ⊕ Fin q) :
    trajEmpiricalCov x u ℓ i j =
      (1 / (N : ℝ)) * ∑ k : Fin N, jointSampleVec x u ℓ k i * jointSampleVec x u ℓ k j := by
  simp [trajEmpiricalCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Total empirical covariance matrix `Σ = ∑_{ℓ=0}^{L-1} Σ_ℓ ∈ ℝ^{(p + q) × (p + q)}`. -/
def empiricalCov (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  ∑ ℓ : Fin L, trajEmpiricalCov x u ℓ

/-- Definitional unfolding of `empiricalCov`. -/
theorem empiricalCov_def (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) :
    empiricalCov x u = ∑ ℓ : Fin L, trajEmpiricalCov x u ℓ :=
  rfl

/-- Entrywise evaluation of `empiricalCov`. -/
theorem empiricalCov_apply (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (i j : Fin p ⊕ Fin q) :
    empiricalCov x u i j = ∑ ℓ : Fin L, trajEmpiricalCov x u ℓ i j := by
  rw [empiricalCov_def, Matrix.sum_apply]

/-- Symmetry of each trajectory empirical covariance matrix `trajEmpiricalCov x u ℓ`. -/
theorem isSymm_trajEmpiricalCov (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (ℓ : Fin L) :
    (trajEmpiricalCov x u ℓ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, trajEmpiricalCov_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Positive semidefiniteness of each trajectory empirical covariance `trajEmpiricalCov x u ℓ`. -/
theorem posSemidef_trajEmpiricalCov (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (ℓ : Fin L) :
    (trajEmpiricalCov x u ℓ).PosSemidef := by
  rw [trajEmpiricalCov_def]
  refine (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_).smul (by positivity)
  simpa using Matrix.posSemidef_vecMulVec_self_star (jointSampleVec x u ℓ k)

/-- Symmetry of the total empirical covariance matrix `empiricalCov x u`. -/
theorem isSymm_empiricalCov (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) :
    (empiricalCov x u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, empiricalCov_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact congr_fun (congr_fun (isSymm_trajEmpiricalCov x u ℓ) i) j

/-- Hermitian property of the real matrix `empiricalCov x u`. -/
theorem isHermitian_empiricalCov (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) :
    (empiricalCov x u).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_empiricalCov x u)

/-- Positive semidefiniteness of the total empirical covariance `empiricalCov x u`. -/
theorem posSemidef_empiricalCov (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) :
    (empiricalCov x u).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun ℓ _ ↦ posSemidef_trajEmpiricalCov x u ℓ

/-- Gram sum identity linking the empirical covariance to the step-wise regressor matrices `D(k)`:
`N • empiricalCov x u = ∑ k : Fin N, (stepDataMat x u k)ᵀ * stepDataMat x u k`. -/
theorem nsmul_empiricalCov_eq_sum_transpose_mul (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) :
    (N : ℝ) • empiricalCov x u = ∑ k : Fin N, (stepDataMat x u k)ᵀ * stepDataMat x u k := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, empiricalCov_apply, trajEmpiricalCov_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, stepDataMat_apply]
    rw [Finset.mul_sum]
    trans ∑ ℓ : Fin L, ∑ k : Fin N, jointSampleVec x u ℓ k i * jointSampleVec x u ℓ k j
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← mul_assoc, mul_one_div_cancel hNr, one_mul]
    · exact Finset.sum_comm

/-- Quadratic-form identity for `empiricalCov x u`:
`N * v ⬝ᵥ (empiricalCov x u *ᵥ v) = ∑ k : Fin N, ∑ ℓ : Fin L, (jointSampleVec x u ℓ k ⬝ᵥ v) ^ 2`.
-/
theorem nsmul_dotProduct_mulVec_empiricalCov (x : Fin L → Fin (N + 1) → Fin p → ℝ)
    (u : Fin L → Fin N → Fin q → ℝ) (v : Fin p ⊕ Fin q → ℝ) :
    (N : ℝ) * dotProduct v (empiricalCov x u *ᵥ v) =
      ∑ k : Fin N, ∑ ℓ : Fin L, (dotProduct (jointSampleVec x u ℓ k) v) ^ 2 := by
  have hgram := nsmul_empiricalCov_eq_sum_transpose_mul x u
  calc
    (N : ℝ) * dotProduct v (empiricalCov x u *ᵥ v)
      = dotProduct v (((N : ℝ) • empiricalCov x u) *ᵥ v) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = dotProduct v ((∑ k : Fin N, (stepDataMat x u k)ᵀ * stepDataMat x u k) *ᵥ v) := by
          rw [hgram]
    _ = ∑ k : Fin N, dotProduct v (((stepDataMat x u k)ᵀ * stepDataMat x u k) *ᵥ v) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
    _ = ∑ k : Fin N, dotProduct (stepDataMat x u k *ᵥ v) (stepDataMat x u k *ᵥ v) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ k : Fin N, ∑ ℓ : Fin L, (dotProduct (jointSampleVec x u ℓ k) v) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, stepDataMat_apply, sq]

/-- Quadratic form of the block-diagonal data Gram matrix `(blockDataMat D)ᵀ * blockDataMat D` on
any stacked vector `η : Fin N × (Fin p ⊕ Fin q) → ℝ`. -/
theorem dotProduct_blockDataMat_transpose_mul_self
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (η : Fin N × (Fin p ⊕ Fin q) → ℝ) :
    dotProduct η (((blockDataMat D)ᵀ * blockDataMat D) *ᵥ η) =
      ∑ k : Fin N, ∑ ℓ : Fin L, (dotProduct (D k ℓ) (fun z ↦ η (k, z))) ^ 2 := by
  have hmul :
      ∀ k : Fin N, ∀ ℓ : Fin L,
        ((blockDataMat D) *ᵥ η) (k, ℓ) = dotProduct (D k ℓ) (fun z ↦ η (k, z)) := by
    intro k ℓ
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp [dotProduct]
    · intro k' _ hk'
      simp [hk'.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  calc
    dotProduct η (((blockDataMat D)ᵀ * blockDataMat D) *ᵥ η)
      = dotProduct ((blockDataMat D) *ᵥ η) ((blockDataMat D) *ᵥ η) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ k : Fin N, ∑ ℓ : Fin L, (((blockDataMat D) *ᵥ η) (k, ℓ)) ^ 2 := by
          simp only [dotProduct, Fintype.sum_prod_type, sq]
    _ = ∑ k : Fin N, ∑ ℓ : Fin L, (dotProduct (D k ℓ) (fun z ↦ η (k, z))) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [hmul k ℓ]

end EmpiricalCovariance

/-! ### 2. Nullspace of `F`, Kronecker Vectorization, and Positive Definiteness of `𝒜` -/

section NullspaceAndKronecker

variable {N L p q : ℕ}

/-- Constant-block stacked vector `N c` repeating `c : Fin p ⊕ Fin q → ℝ` across all `N` time
steps. -/
def constBlockVec (c : Fin p ⊕ Fin q → ℝ) : Fin N × (Fin p ⊕ Fin q) → ℝ :=
  fun kz ↦ c kz.2

/-- Definitional unfolding of `constBlockVec`. -/
theorem constBlockVec_def (c : Fin p ⊕ Fin q → ℝ) :
    constBlockVec (N := N) c = fun kz ↦ c kz.2 :=
  rfl

/-- Evaluation of `constBlockVec c` at `(k, z)`. -/
@[simp, grind =]
lemma constBlockVec_apply (c : Fin p ⊕ Fin q → ℝ) (kz : Fin N × (Fin p ⊕ Fin q)) :
    constBlockVec c kz = c kz.2 :=
  rfl

/-- When `0 < N`, `constBlockVec c = 0` holds if and only if `c = 0`. -/
theorem constBlockVec_eq_zero_iff (hN : 0 < N) (c : Fin p ⊕ Fin q → ℝ) :
    constBlockVec (N := N) c = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ funext fun z ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr_fun h (⟨0, hN⟩, z)
  · ext kz
    simp [h]

/-- Entrywise action of the first-difference matrix `diffMat N p q` on a stacked vector `η`. -/
@[simp, grind =]
theorem diffMat_mulVec_apply (η : Fin N × (Fin p ⊕ Fin q) → ℝ)
    (r : Fin (N - 1)) (z : Fin p ⊕ Fin q) :
    (diffMat N p q *ᵥ η) (r, z) = η (⟨r.1 + 1, by omega⟩, z) - η (⟨r.1, by omega⟩, z) := by
  have hmat := diffMat_mul_apply (Matrix.replicateCol Unit η) r z ()
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmat

/-- Kernel characterization of `diffMat N p q`: `diffMat N p q *ᵥ η = 0` if and only if `η` is
constant across all `N` time steps. -/
theorem diffMat_mulVec_eq_zero_iff_exists_const (η : Fin N × (Fin p ⊕ Fin q) → ℝ) :
    diffMat N p q *ᵥ η = 0 ↔ ∃ c : Fin p ⊕ Fin q → ℝ, η = constBlockVec c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · by_cases hN : N = 0
    · subst hN
      refine ⟨0, funext fun ⟨k, _⟩ ↦ Fin.elim0 k⟩
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      refine ⟨fun z ↦ η (⟨0, hNpos⟩, z), funext fun ⟨k, z⟩ ↦ ?_⟩
      have hind : ∀ m : ℕ, ∀ hm : m < N, η (⟨m, hm⟩, z) = η (⟨0, hNpos⟩, z) := by
        intro m
        induction m with
        | zero =>
            intro _
            rfl
        | succ m ih =>
            intro hm
            have hm' : m < N := Nat.lt_of_succ_lt hm
            have hr : (diffMat N p q *ᵥ η) (⟨m, by omega⟩, z) = 0 := by
              rw [h, Pi.zero_apply]
            rw [diffMat_mulVec_apply] at hr
            have hstep : η (⟨m + 1, hm⟩, z) = η (⟨m, hm'⟩, z) := sub_eq_zero.mp hr
            exact hstep.trans (ih hm')
      exact hind k.1 k.2
  · subst hc
    ext ⟨r, z⟩
    simp

private lemma transpose_mul_mulVec_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (η : n → ℝ) :
    (Mᵀ * M) *ᵥ η = 0 ↔ M *ᵥ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hdot : dotProduct (M *ᵥ η) (M *ᵥ η) = 0 := by
    calc
      dotProduct (M *ᵥ η) (M *ᵥ η)
        = dotProduct (η ᵥ* Mᵀ) (M *ᵥ η) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct η (Mᵀ *ᵥ (M *ᵥ η)) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct η ((Mᵀ * M) *ᵥ η) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct η 0 := by rw [h]
      _ = 0 := dotProduct_zero η
  exact dotProduct_self_eq_zero.mp hdot

/-- Kernel characterization of the weighted graph Laplacian `Fᵀ Υ F` for strictly positive
regularization weights `∀ r, 0 < lam r`: `(Fᵀ Υ F) *ᵥ η = 0` if and only if `η` is constant
across all time steps. -/
theorem ker_regLaplacian_iff_exists_const {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 < lam r)
    (η : Fin N × (Fin p ⊕ Fin q) → ℝ) :
    ((diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q) *ᵥ η = 0 ↔
      ∃ c : Fin p ⊕ Fin q → ℝ, η = constBlockVec c := by
  let W := regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q
  have hWW : Wᵀ * W = (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q :=
    transpose_regWeightSqrtMat_mul_diffMat_mul_self fun r ↦ (hlam r).le
  have hWker : (Wᵀ * W) *ᵥ η = 0 ↔ W *ᵥ η = 0 :=
    transpose_mul_mulVec_eq_zero_iff W η
  have hWdiff : W *ᵥ η = 0 ↔ diffMat N p q *ᵥ η = 0 := by
    refine ⟨fun h ↦ funext fun ⟨r, z⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hr : (W *ᵥ η) (r, z) = 0 := by rw [h, Pi.zero_apply]
      have hW_entry :
          (W *ᵥ η) (r, z) = Real.sqrt (lam r) * (diffMat N p q *ᵥ η) (r, z) := by
        have hmat :=
          regWeightSqrtMat_mul_apply lam (Matrix.replicateCol Unit (diffMat N p q *ᵥ η)) r z ()
        have hvec :
            (W *ᵥ η) (r, z) =
              (regWeightSqrtMat (p := p) (q := q) lam *
                Matrix.replicateCol Unit (diffMat N p q *ᵥ η)) (r, z) () := by
          change ((regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q) *ᵥ η) (r, z) = _
          rw [← Matrix.mulVec_mulVec]
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hvec, hmat]
        rfl
      rw [hW_entry] at hr
      exact (mul_eq_zero.mp hr).resolve_left (Real.sqrt_pos.mpr (hlam r)).ne'
    · change (regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q) *ᵥ η = 0
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [← hWW, hWker, hWdiff, diffMat_mulVec_eq_zero_iff_exists_const]

/-- Positive definiteness of the system matrix `systemMat (stepDataMat x u) lam` is equivalent to
positive definiteness of the empirical covariance `empiricalCov x u` whenever `0 < N` and
`∀ r, 0 < lam r`. -/
theorem posDef_systemMat_iff_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 < lam r) :
    (systemMat (stepDataMat x u) lam).PosDef ↔ (empiricalCov x u).PosDef := by
  let A := (blockDataMat (stepDataMat x u))ᵀ * blockDataMat (stepDataMat x u)
  let B := (diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q
  have hA : A.PosSemidef := by
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (blockDataMat (stepDataMat x u))
  have hB : B.PosSemidef := by
    let W := regWeightSqrtMat (p := p) (q := q) lam * diffMat N p q
    have hWW : Wᵀ * W = B :=
      transpose_regWeightSqrtMat_mul_diffMat_mul_self fun r ↦ (hlam r).le
    rw [← hWW]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self W
  have hker := pos_on_ker_iff_posDef_add hA hB
  have hsys : systemMat (stepDataMat x u) lam = A + B := systemMat_def (stepDataMat x u) lam
  rw [hsys, ← hker]
  refine ⟨fun h ↦ Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_empiricalCov x u)
    fun c hc ↦ ?_, fun h η hBη hη ↦ ?_⟩
  · have hconst_ne : constBlockVec (N := N) c ≠ 0 := by
      rwa [Ne, constBlockVec_eq_zero_iff hN]
    have hconst_ker : B *ᵥ constBlockVec (N := N) c = 0 :=
      (ker_regLaplacian_iff_exists_const hlam _).mpr ⟨c, rfl⟩
    have hpos := h (constBlockVec (N := N) c) hconst_ker hconst_ne
    have hquad :
        dotProduct (constBlockVec (N := N) c) (A *ᵥ constBlockVec (N := N) c) =
          (N : ℝ) * dotProduct c (empiricalCov x u *ᵥ c) := by
      rw [dotProduct_blockDataMat_transpose_mul_self (stepDataMat x u) (constBlockVec c),
        nsmul_dotProduct_mulVec_empiricalCov]
      rfl
    rw [hquad] at hpos
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simpa only [star_trivial] using pos_of_mul_pos_right hpos hNr.le
  · obtain ⟨c, rfl⟩ := (ker_regLaplacian_iff_exists_const hlam η).mp hBη
    have hc : c ≠ 0 := fun hc0 ↦ hη ((constBlockVec_eq_zero_iff hN c).mpr hc0)
    have hquad :
        dotProduct (constBlockVec (N := N) c) (A *ᵥ constBlockVec (N := N) c) =
          (N : ℝ) * dotProduct c (empiricalCov x u *ᵥ c) := by
      rw [dotProduct_blockDataMat_transpose_mul_self (stepDataMat x u) (constBlockVec c),
        nsmul_dotProduct_mulVec_empiricalCov]
      rfl
    rw [hquad]
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hpos : 0 < dotProduct c (empiricalCov x u *ᵥ c) := by
      simpa using h.dotProduct_mulVec_pos hc
    exact mul_pos hNr hpos

/-- Invertibility of `systemMat (stepDataMat x u) lam` is equivalent to positive definiteness of
`empiricalCov x u` whenever `0 < N` and `∀ r, 0 < lam r`. -/
theorem isUnit_systemMat_iff_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 < lam r) :
    IsUnit (systemMat (stepDataMat x u) lam) ↔ (empiricalCov x u).PosDef := by
  have hpsd : (systemMat (stepDataMat x u) lam).PosSemidef :=
    posSemidef_systemMat (stepDataMat x u) fun r ↦ (hlam r).le
  rw [← hpsd.posDef_iff_isUnit, posDef_systemMat_iff_posDef_empiricalCov hN x u hlam]

/-- Row-wise matrix vectorization linear equivalence `Matrix α (Fin p) ℝ ≃ₗ[ℝ] (α × Fin p → ℝ)`
compatible with left Kronecker multiplication `M ⊗ₖ 1`. -/
def vecMatrixLinearEquiv {α : Type*} {p : ℕ} :
    Matrix α (Fin p) ℝ ≃ₗ[ℝ] (α × Fin p → ℝ) where
  toFun M ij := M ij.1 ij.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `vecMatrixLinearEquiv`. -/
@[simp, grind =]
lemma vecMatrixLinearEquiv_apply {α : Type*} {p : ℕ} (M : Matrix α (Fin p) ℝ)
    (ij : α × Fin p) :
    vecMatrixLinearEquiv M ij = M ij.1 ij.2 :=
  rfl

/-- Inverse evaluation of `vecMatrixLinearEquiv`. -/
@[simp, grind =]
lemma vecMatrixLinearEquiv_symm_apply {α : Type*} {p : ℕ} (v : α × Fin p → ℝ)
    (i : α) (j : Fin p) :
    vecMatrixLinearEquiv.symm v i j = v (i, j) :=
  rfl

/-- Dot product of vectorized matrices equals their Frobenius inner product. -/
theorem dotProduct_vecMatrixLinearEquiv {α : Type*} [Fintype α] {p : ℕ}
    (A B : Matrix α (Fin p) ℝ) :
    dotProduct (vecMatrixLinearEquiv A) (vecMatrixLinearEquiv B) = ⟪A, B⟫_ℝ := by
  rw [dotProduct, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  rfl

/-- Squared Euclidean norm of a vectorized matrix equals its squared Frobenius norm. -/
theorem dotProduct_self_vecMatrixLinearEquiv {α : Type*} [Fintype α] {p : ℕ}
    (A : Matrix α (Fin p) ℝ) :
    dotProduct (vecMatrixLinearEquiv A) (vecMatrixLinearEquiv A) = ‖A‖ ^ 2 := by
  rw [dotProduct_vecMatrixLinearEquiv, real_inner_self_eq_norm_sq]

/-- Kronecker compatibility `(M ⊗ₖ I_p) *ᵥ vec(A) = vec(M * A)`. -/
theorem kronecker_one_mulVec_vecMatrixLinearEquiv {α γ : Type*} [Fintype α] {p : ℕ}
    (M : Matrix γ α ℝ) (A : Matrix α (Fin p) ℝ) :
    (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ vecMatrixLinearEquiv A =
      vecMatrixLinearEquiv (M * A) := by
  ext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  trans ∑ a : α, M i a * A a j
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [Matrix.one_apply_ne (Ne.symm hj')]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · simp [Matrix.mul_apply]

/-- Vectorized reformulation of `costWithSum` via `(D(k) ⊗ₖ 1)` and `vecMatrixLinearEquiv`. -/
theorem costWithSum_eq_vectorized
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) (lam : Fin (N - 1) → ℝ)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    costWithSum (blockDataMat (stepDataMat x u)) X' lam C =
      (1 / 2 : ℝ) * ∑ k : Fin N,
        (let r := vecMatrixLinearEquiv (unstackBlocks X' k) -
          (stepDataMat x u k ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
            vecMatrixLinearEquiv (unstackBlocks C k)
        dotProduct r r) +
      (1 / 2 : ℝ) * ∑ r : Fin (N - 1),
        (let d := Real.sqrt (lam r) •
          (vecMatrixLinearEquiv (unstackBlocks C ⟨r.1 + 1, by omega⟩) -
            vecMatrixLinearEquiv (unstackBlocks C ⟨r.1, by omega⟩))
        dotProduct d d) := by
  rw [costWithSum_def]
  have h1 :
      ‖blockDataMat (stepDataMat x u) * C - X'‖ ^ 2 =
        ∑ k : Fin N,
          dotProduct
            (vecMatrixLinearEquiv (unstackBlocks X' k) -
              (stepDataMat x u k ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
                vecMatrixLinearEquiv (unstackBlocks C k))
            (vecMatrixLinearEquiv (unstackBlocks X' k) -
              (stepDataMat x u k ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
                vecMatrixLinearEquiv (unstackBlocks C k)) := by
    rw [frobenius_norm_sq_eq_sum_unstackBlocks]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kronecker_one_mulVec_vecMatrixLinearEquiv, ← map_sub, dotProduct_self_vecMatrixLinearEquiv]
    have hnorm :
        ‖unstackBlocks (blockDataMat (stepDataMat x u) * C - X') k‖ =
          ‖unstackBlocks X' k - stepDataMat x u k * unstackBlocks C k‖ := by
      have hsub :
          unstackBlocks (blockDataMat (stepDataMat x u) * C - X') k =
            -(unstackBlocks X' k - stepDataMat x u k * unstackBlocks C k) := by
        ext ℓ j
        simp [blockDataMat_mul_apply]
      rw [hsub, norm_neg]
    rw [hnorm]
  have h2 :
      ∑ r : Fin (N - 1),
        ‖Real.sqrt (lam r) •
          (unstackBlocks C ⟨r.1 + 1, by omega⟩ - unstackBlocks C ⟨r.1, by omega⟩)‖ ^ 2 =
      ∑ r : Fin (N - 1),
        dotProduct
          (Real.sqrt (lam r) •
            (vecMatrixLinearEquiv (unstackBlocks C ⟨r.1 + 1, by omega⟩) -
              vecMatrixLinearEquiv (unstackBlocks C ⟨r.1, by omega⟩)))
          (Real.sqrt (lam r) •
            (vecMatrixLinearEquiv (unstackBlocks C ⟨r.1 + 1, by omega⟩) -
              vecMatrixLinearEquiv (unstackBlocks C ⟨r.1, by omega⟩))) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← map_sub, ← map_smul, dotProduct_self_vecMatrixLinearEquiv]
  rw [h1, h2]

/-- Vectorized Hessian matrix `(Vᵀ * V) ⊗ₖ I_p + (Fᵀ * Υ * F) ⊗ₖ I_p`. -/
def vectorizedHessian (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    Matrix ((Fin N × (Fin p ⊕ Fin q)) × Fin p) ((Fin N × (Fin p ⊕ Fin q)) × Fin p) ℝ :=
  (Vᵀ * V) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) +
    ((diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional unfolding of `vectorizedHessian`. -/
theorem vectorizedHessian_def (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    vectorizedHessian V lam =
      (Vᵀ * V) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) +
        ((diffMat N p q)ᵀ * regWeightMat lam * diffMat N p q) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) :=
  rfl

/-- Factorization `vectorizedHessian V lam = normalMat V lam ⊗ₖ 1`. -/
theorem vectorizedHessian_eq_normalMat_kronecker_one
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ) (lam : Fin (N - 1) → ℝ) :
    vectorizedHessian V lam = normalMat V lam ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [vectorizedHessian_def, normalMat_def, Matrix.add_kronecker]

/-- Quadratic form identity connecting `vectorizedHessian V lam` on `vecMatrixLinearEquiv Δ` to
the matrix trace quadratic form `(Δᵀ * normalMat V lam * Δ).trace`. -/
theorem dotProduct_mulVec_vectorizedHessian
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ) (lam : Fin (N - 1) → ℝ)
    (Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    dotProduct (vecMatrixLinearEquiv Δ) (vectorizedHessian V lam *ᵥ vecMatrixLinearEquiv Δ) =
      (Δᵀ * normalMat V lam * Δ).trace := by
  rw [vectorizedHessian_eq_normalMat_kronecker_one, kronecker_one_mulVec_vecMatrixLinearEquiv,
    dotProduct_vecMatrixLinearEquiv, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- For `0 < p`, the Kronecker product `M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)` is positive definite
if and only if `M` is positive definite. -/
theorem posDef_kronecker_one_iff {α : Type*} [Finite α] {p : ℕ} (hp : 0 < p)
    (M : Matrix α α ℝ) :
    (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef ↔ M.PosDef := by
  classical
  have := Fintype.ofFinite α
  have hherm :
      (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian ↔ M.IsHermitian := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i j
      have hij := congr_fun (congr_fun h (i, ⟨0, hp⟩)) (j, ⟨0, hp⟩)
      simpa using hij
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, h.eq, Matrix.conjTranspose_one]
  have hquad :
      ∀ w : α × Fin p → ℝ,
        dotProduct w ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ w) =
          ∑ j : Fin p, dotProduct (fun i ↦ w (i, j)) (M *ᵥ fun i ↦ w (i, j)) := by
    intro w
    have hmul :
        (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ w =
          vecMatrixLinearEquiv (M * vecMatrixLinearEquiv.symm w) := by
      simpa using kronecker_one_mulVec_vecMatrixLinearEquiv M (vecMatrixLinearEquiv.symm w)
    rw [hmul, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply]
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec, hherm]
  refine ⟨fun ⟨hh, hpos⟩ ↦ ⟨hh, fun v hv ↦ ?_⟩, fun ⟨hh, hpos⟩ ↦ ⟨hh, fun w hw ↦ ?_⟩⟩
  · let w : α × Fin p → ℝ := fun ij ↦ if ij.2.1 = 0 then v ij.1 else 0
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      ext i
      simpa [w] using congr_fun h0 (i, ⟨0, hp⟩)
    have hwpos : 0 < dotProduct w ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ w) := by
      simpa using hpos hw
    rw [hquad w] at hwpos
    have hsingle :
        ∑ j : Fin p, dotProduct (fun i ↦ w (i, j)) (M *ᵥ fun i ↦ w (i, j)) =
          dotProduct v (M *ᵥ v) := by
      rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
      · simp [w]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp [w, hj0]
      · intro h0
        exact absurd (Finset.mem_univ (⟨0, hp⟩ : Fin p)) h0
    rwa [hsingle] at hwpos
  · obtain ⟨⟨i₀, j₀⟩, hj₀⟩ := Function.ne_iff.mp hw
    have hcol_ne : (fun i ↦ w (i, j₀)) ≠ 0 := fun h0 ↦ hj₀ (congr_fun h0 i₀)
    have hnonneg :
        ∀ j : Fin p, 0 ≤ dotProduct (fun i ↦ w (i, j)) (M *ᵥ fun i ↦ w (i, j)) := by
      intro j
      by_cases hj : (fun i ↦ w (i, j)) = 0
      · simp [hj]
      · exact le_of_lt (by simpa using hpos hj)
    have hj₀_pos : 0 < dotProduct (fun i ↦ w (i, j₀)) (M *ᵥ fun i ↦ w (i, j₀)) := by
      simpa using hpos hcol_ne
    have hsum_pos :
        0 < ∑ j : Fin p, dotProduct (fun i ↦ w (i, j)) (M *ᵥ fun i ↦ w (i, j)) :=
      Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
    simpa [hquad w] using hsum_pos

/-- For `0 < p`, the vectorized Hessian `vectorizedHessian (blockDataMat (stepDataMat x u)) lam` is
positive definite if and only if `(systemMat (stepDataMat x u) lam).PosDef`. -/
theorem posDef_vectorizedHessian_iff (hp : 0 < p)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    (lam : Fin (N - 1) → ℝ) :
    (vectorizedHessian (blockDataMat (stepDataMat x u)) lam).PosDef ↔
      (systemMat (stepDataMat x u) lam).PosDef := by
  rw [vectorizedHessian_eq_normalMat_kronecker_one, posDef_kronecker_one_iff hp,
    systemMat_eq_normalMat]

end NullspaceAndKronecker

/-! ### 3. Unconditional Existence, Strict Convexity, and Unique Solvability -/

section ExistenceAndUniqueness

variable {N L p q : ℕ}

/-- Unconditional existence of a global minimizer for the regularized least-squares problem when
`∀ r, 0 ≤ lam r`, proved via orthogonal projection of the stacked target onto the column space of
the augmented least-squares design matrix. -/
theorem exists_isMinOn_costWithSum_univ
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r) :
    ∃ C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ,
      IsMinOn (costWithSum V X' lam) Set.univ C := by
  let W :
      Matrix ((Fin N × Fin L) ⊕ (Fin (N - 1) × (Fin p ⊕ Fin q)))
        (Fin N × (Fin p ⊕ Fin q)) ℝ :=
    Matrix.fromRows V (regWeightSqrtMat lam * diffMat N p q)
  let B :
      Matrix ((Fin N × Fin L) ⊕ (Fin (N - 1) × (Fin p ⊕ Fin q))) (Fin p) ℝ :=
    Matrix.fromRows X' 0
  let E := EuclideanSpace ℝ ((Fin N × Fin L) ⊕ (Fin (N - 1) × (Fin p ⊕ Fin q)))
  let T : (Fin N × (Fin p ⊕ Fin q) → ℝ) →ₗ[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ W.mulVecLin
  let S : Submodule ℝ E := LinearMap.range T
  have hcol : ∀ j : Fin p, ∃ c : Fin N × (Fin p ⊕ Fin q) → ℝ,
      Wᵀ *ᵥ (W *ᵥ c) = Wᵀ *ᵥ (fun s ↦ B s j) := by
    intro j
    let y : E := WithLp.toLp 2 (fun s ↦ B s j)
    have hyS : S.starProjection y ∈ S := Submodule.starProjection_apply_mem S y
    obtain ⟨c, hc⟩ := hyS
    refine ⟨c, funext fun i ↦ ?_⟩
    have hiS : T (Pi.single i 1) ∈ S := LinearMap.mem_range_self T (Pi.single i 1)
    have horth : ⟪y - S.starProjection y, T (Pi.single i 1)⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero y (T (Pi.single i 1)) hiS
    have hdiff : y - S.starProjection y = WithLp.toLp 2 (fun s ↦ B s j - (W *ᵥ c) s) := by
      rw [← hc]
      rfl
    have hT : T (Pi.single i 1) = WithLp.toLp 2 (fun s ↦ W s i) := by
      ext s
      simp [T, Matrix.mulVec_single]
    rw [hdiff, hT, EuclideanSpace.inner_toLp_toLp] at horth
    have hdot :
        dotProduct (fun s ↦ W s i) (fun s ↦ B s j - (W *ᵥ c) s) =
          (Wᵀ *ᵥ (fun s ↦ B s j) - Wᵀ *ᵥ (W *ᵥ c)) i := by
      simp only [Pi.sub_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_sub,
        Finset.sum_sub_distrib]
    rw [star_trivial, hdot] at horth
    exact (sub_eq_zero.mp horth).symm
  choose c hc using hcol
  let C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ := Matrix.of fun i j ↦ c j i
  refine ⟨C, (isMinOn_costWithSum_univ_iff_normalMat_mul_eq V X' hlam C).mpr ?_⟩
  have hWTW : Wᵀ * W = normalMat V lam := by
    ext i k
    rw [Matrix.mul_apply, Fintype.sum_sum_type, normalMat_def, Matrix.add_apply, Matrix.mul_apply,
      ← transpose_regWeightSqrtMat_mul_diffMat_mul_self hlam, Matrix.mul_apply]
    simp [W]
  have hWTB : Wᵀ * B = Vᵀ * X' := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
    simp [W, B]
  rw [← hWTW, ← hWTB]
  ext i j
  rw [Matrix.mul_apply]
  trans ((Wᵀ * W) *ᵥ c j) i
  · simp [Matrix.mulVec, dotProduct, C]
  · rw [← Matrix.mulVec_mulVec, hc j]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma costWithSum_convex_combo_diff
    (V : Matrix (Fin N × Fin L) (Fin N × (Fin p ⊕ Fin q)) ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ) {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 ≤ lam r)
    (C₁ C₂ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * costWithSum V X' lam C₁ + b * costWithSum V X' lam C₂ -
        costWithSum V X' lam (a • C₁ + b • C₂) =
      (1 / 2 : ℝ) * (a * b * ((C₁ - C₂)ᵀ * normalMat V lam * (C₁ - C₂)).trace) := by
  let C := a • C₁ + b • C₂
  let Δ := C₁ - C₂
  have hb : b = 1 - a := by linarith
  have hC₁ : C₁ = C + b • Δ := by
    ext i j
    simp [C, Δ, hb]
    ring
  have hC₂ : C₂ = C + (-a) • Δ := by
    ext i j
    simp [C, Δ, hb]
    ring
  have hexp₁ := costWithSum_add V X' hlam C (b • Δ)
  have hexp₂ := costWithSum_add V X' hlam C ((-a) • Δ)
  have htr_smul : ∀ t : ℝ,
      ((t • Δ)ᵀ * normalMat V lam * (t • Δ)).trace =
        t ^ 2 * (Δᵀ * normalMat V lam * Δ).trace := by
    intro t
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, sq]
    ring
  have hin_smul : ∀ t : ℝ,
      ⟪costGrad V X' lam C, t • Δ⟫_ℝ = t * ⟪costGrad V X' lam C, Δ⟫_ℝ := by
    intro t
    simp [Finset.mul_sum, mul_assoc]
  rw [← hC₁, htr_smul b, hin_smul b] at hexp₁
  rw [← hC₂, htr_smul (-a), hin_smul (-a)] at hexp₂
  change a * costWithSum V X' lam C₁ + b * costWithSum V X' lam C₂ - costWithSum V X' lam C =
    (1 / 2 : ℝ) * (a * b * (Δᵀ * normalMat V lam * Δ).trace)
  rw [hexp₁, hexp₂, hb]
  ring

/-- Strict convexity of `costWithSum (blockDataMat (stepDataMat x u)) X' lam` on `Set.univ` is
equivalent to positive definiteness of `empiricalCov x u` whenever `0 < N`, `0 < p`, and
`∀ r, 0 < lam r`. -/
theorem strictConvexOn_costWithSum_iff_posDef_empiricalCov
    (hN : 0 < N) (hp : 0 < p)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 < lam r) :
    StrictConvexOn ℝ Set.univ (costWithSum (blockDataMat (stepDataMat x u)) X' lam) ↔
      (empiricalCov x u).PosDef := by
  let V := blockDataMat (stepDataMat x u)
  have hlam0 : ∀ r, 0 ≤ lam r := fun r ↦ (hlam r).le
  rw [← posDef_systemMat_iff_posDef_empiricalCov hN x u hlam, systemMat_eq_normalMat]
  refine ⟨fun hsc ↦ ?_, fun hpd ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_normalMat V lam) fun η hη ↦ ?_
    let Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ :=
      Matrix.of fun kz j ↦ if j = ⟨0, hp⟩ then η kz else 0
    have hΔ0 : (0 : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) ≠ Δ := by
      intro h0
      apply hη
      ext kz
      have hval := congr_fun (congr_fun h0 kz) ⟨0, hp⟩
      simpa [Δ] using hval.symm
    have hlt := hsc.2 (Set.mem_univ 0) (Set.mem_univ Δ) hΔ0
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hdiff :=
      costWithSum_convex_combo_diff V X' hlam0 0 Δ (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have htr_pos : 0 < ((0 - Δ)ᵀ * normalMat V lam * (0 - Δ)).trace := by
      have hpos_rhs :
          0 < (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) *
            ((0 - Δ)ᵀ * normalMat V lam * (0 - Δ)).trace) := by
        rw [← hdiff]
        simp only [smul_eq_mul] at hlt
        linarith
      linarith
    have htr_eq :
        ((0 - Δ)ᵀ * normalMat V lam * (0 - Δ)).trace = dotProduct η (normalMat V lam *ᵥ η) := by
      have hneg : (0 - Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) = -Δ := zero_sub Δ
      rw [hneg]
      simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [trace_transpose_mul_normalMat_mul_eq_sum_dotProduct]
      rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
      · simp [Δ]
      · intro j _ hj
        have hcol : (fun i ↦ Δ i j) = 0 := by
          ext i
          simp [Δ, hj]
        simp [hcol]
      · intro h0
        exact absurd (Finset.mem_univ (⟨0, hp⟩ : Fin p)) h0
    simp only [star_trivial]
    rwa [← htr_eq]
  · refine ⟨(convexOn_costWithSum V X' lam).1, fun C₁ _ C₂ _ hne a b ha hb hab ↦ ?_⟩
    have hdiff := costWithSum_convex_combo_diff V X' hlam0 C₁ C₂ hab
    have hΔ_ne : C₁ - C₂ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hΔ_ne
    obtain ⟨j₀, hij₀⟩ := Function.ne_iff.mp hi₀
    have hcol_ne : (fun i ↦ (C₁ - C₂) i j₀) ≠ 0 := fun h0 ↦ hij₀ (congr_fun h0 i₀)
    have hnonneg :
        ∀ j : Fin p,
          0 ≤ dotProduct (fun i ↦ (C₁ - C₂) i j) (normalMat V lam *ᵥ fun i ↦ (C₁ - C₂) i j) := by
      intro j
      simpa using hpd.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (C₁ - C₂) i j)
    have hj₀_pos :
        0 < dotProduct (fun i ↦ (C₁ - C₂) i j₀) (normalMat V lam *ᵥ fun i ↦ (C₁ - C₂) i j₀) := by
      simpa using hpd.dotProduct_mulVec_pos hcol_ne
    have htr_pos : 0 < ((C₁ - C₂)ᵀ * normalMat V lam * (C₁ - C₂)).trace := by
      rw [trace_transpose_mul_normalMat_mul_eq_sum_dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
    have hcomb_pos :
        0 < (1 / 2 : ℝ) * (a * b * ((C₁ - C₂)ᵀ * normalMat V lam * (C₁ - C₂)).trace) :=
      mul_pos (by norm_num) (mul_pos (mul_pos ha hb) htr_pos)
    rw [← hdiff] at hcomb_pos
    simp only [smul_eq_mul]
    linarith

/-- General-target uniqueness characterization: for any target matrix
`X' : Matrix (Fin N × Fin L) (Fin p) ℝ`, the regularized least-squares problem admits a unique
global minimizer if and only if `(empiricalCov x u).PosDef`, provided `0 < N`, `0 < p`, and
`∀ r, 0 < lam r`. -/
theorem existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov_general
    (hN : 0 < N) (hp : 0 < p)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    (X' : Matrix (Fin N × Fin L) (Fin p) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 < lam r) :
    (∃! C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ,
      IsMinOn (costWithSum (blockDataMat (stepDataMat x u)) X' lam) Set.univ C) ↔
      (empiricalCov x u).PosDef := by
  let V := blockDataMat (stepDataMat x u)
  have hlam0 : ∀ r, 0 ≤ lam r := fun r ↦ (hlam r).le
  rw [← isUnit_systemMat_iff_posDef_empiricalCov hN x u hlam, systemMat_eq_normalMat]
  refine ⟨fun ⟨C₀, hC₀, huniq⟩ ↦ ?_, fun hunit ↦
    existsUnique_isMinOn_costWithSum_univ_of_isUnit X' hlam0 hunit⟩
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ η : Fin N × (Fin p ⊕ Fin q) → ℝ, normalMat V lam *ᵥ η = 0 → η = 0 := by
    intro η hη
    let Δ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ :=
      Matrix.of fun kz j ↦ if j = ⟨0, hp⟩ then η kz else 0
    have hMΔ : normalMat V lam * Δ = 0 := by
      ext kz j
      by_cases hj : j = ⟨0, hp⟩
      · subst hj
        have hrow : (normalMat V lam * Δ) kz ⟨0, hp⟩ = (normalMat V lam *ᵥ η) kz := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Δ]
        rw [hrow, hη, Pi.zero_apply, Matrix.zero_apply]
      · simp [Matrix.mul_apply, Δ, hj]
    have hC₀_eq : normalMat V lam * C₀ = Vᵀ * X' :=
      (isMinOn_costWithSum_univ_iff_normalMat_mul_eq V X' hlam0 C₀).mp hC₀
    have hC₁_eq : normalMat V lam * (C₀ + Δ) = Vᵀ * X' := by
      rw [Matrix.mul_add, hC₀_eq, hMΔ, add_zero]
    have hC₁_min : IsMinOn (costWithSum V X' lam) Set.univ (C₀ + Δ) :=
      (isMinOn_costWithSum_univ_iff_normalMat_mul_eq V X' hlam0 (C₀ + Δ)).mpr hC₁_eq
    have hΔ0 : Δ = 0 := by
      have hsum := huniq (C₀ + Δ) hC₁_min
      exact add_eq_left.mp hsum
    ext kz
    simpa [Δ] using congr_fun (congr_fun hΔ0 kz) ⟨0, hp⟩
  intro η₁ η₂ h
  exact sub_eq_zero.mp (hker (η₁ - η₂) (by rw [Matrix.mulVec_sub, h, sub_self]))

/-- Uniqueness and empirical-covariance characterization: under `0 < N`, `0 < p`, and
`∀ r, 0 < lam r`, the LTV regularized least-squares problem with trajectory next-state target
`stackedNextState (nextStateDataMat x)` has a unique global minimizer if and only if
`(empiricalCov x u).PosDef`. -/
theorem existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov
    (hN : 0 < N) (hp : 0 < p)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 < lam r) :
    (∃! C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ,
      IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
        (stackedNextState (nextStateDataMat x)) lam) Set.univ C) ↔
      (empiricalCov x u).PosDef :=
  existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov_general hN hp x u
    (stackedNextState (nextStateDataMat x)) hlam

end ExistenceAndUniqueness

/-! ### 4. Compiling Errata Counterexamples on Genuine Noiseless LTV Trajectories -/

section IndexErrataCounterexamples

/-- Counterexample showing that summing `k = 0..N` (rather than `k = 0..N-1`) in the empirical
covariance formula breaks uniqueness equivalence on genuine noiseless LTV trajectories: with
`N = 2`, `L = 2`, `p = 2`, `q = 1`, `λ = 1`, the `k ∈ Fin (N + 1)` covariance sum is positive
definite while the regularized least-squares problem does not admit a unique global minimizer. -/
theorem empiricalCov_upper_index_N_counterexample :
    let A_gt : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      if k = 0 then Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
      else Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let B_gt : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
    let x₀ : Fin 2 → Fin 2 → ℝ := fun ℓ i ↦ if ℓ = 0 ∧ i = 0 then 1 else 0
    let u_ext : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ k _ ↦ if ℓ = 1 ∧ k = 0 then 1 else 0
    let u : Fin 2 → Fin 2 → Fin 1 → ℝ := fun ℓ k ↦ u_ext ℓ k.castSucc
    let x : Fin 2 → Fin 3 → Fin 2 → ℝ := fun ℓ ↦ ltvRollout A_gt B_gt (x₀ ℓ) (u ℓ)
    (∀ ℓ : Fin 2, IsLTVTrajectory A_gt B_gt (x ℓ) (u ℓ)) ∧
      (∑ ℓ : Fin 2, (1 / (2 : ℝ)) • ∑ k : Fin 3,
        Matrix.vecMulVec (Sum.elim (x ℓ k) (u_ext ℓ k)) (Sum.elim (x ℓ k) (u_ext ℓ k))).PosDef ∧
      ¬ (∃! C : Matrix (Fin 2 × (Fin 2 ⊕ Fin 1)) (Fin 2) ℝ,
          IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
            (stackedNextState (nextStateDataMat x)) (fun _ ↦ 1)) Set.univ C) := by
  dsimp only
  let A_gt : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    else Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let B_gt : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ 0
  let x₀ : Fin 2 → Fin 2 → ℝ := fun ℓ i ↦ if ℓ = 0 ∧ i = 0 then 1 else 0
  let u_ext : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ k _ ↦ if ℓ = 1 ∧ k = 0 then 1 else 0
  let u : Fin 2 → Fin 2 → Fin 1 → ℝ := fun ℓ k ↦ u_ext ℓ k.castSucc
  let x : Fin 2 → Fin 3 → Fin 2 → ℝ := fun ℓ ↦ ltvRollout A_gt B_gt (x₀ ℓ) (u ℓ)
  have htraj : ∀ ℓ : Fin 2, IsLTVTrajectory A_gt B_gt (x ℓ) (u ℓ) := by
    intro ℓ
    exact (isLTVTrajectory_iff_eq_ltvRollout A_gt B_gt (x ℓ) (u ℓ)).mpr (by simp [x])
  have hx00 : x 0 0 = fun i ↦ if i = 0 then 1 else 0 := by
    ext i
    simp [x, x₀]
  have hx01 : x 0 1 = fun i ↦ if i = 0 then 1 else 0 := by
    change x 0 (Fin.succ 0) = _
    simp only [x, ltvRollout_succ, ltvStep_apply, Fin.castSucc_zero]
    rw [show ltvRollout A_gt B_gt (x₀ 0) (u 0) 0 = x₀ 0 from ltvRollout_zero _ _ _ _]
    ext i
    fin_cases i <;> simp [A_gt, B_gt, x₀, Matrix.mulVec, dotProduct]
  have hx02 : x 0 2 = fun i ↦ if i = 1 then 1 else 0 := by
    change x 0 (Fin.succ 1) = _
    simp only [x, ltvRollout_succ]
    have hprev : ltvRollout A_gt B_gt (x₀ 0) (u 0) (Fin.castSucc 1) = x 0 1 := rfl
    rw [hprev, hx01]
    ext i
    fin_cases i <;> simp [A_gt, B_gt, Matrix.mulVec, dotProduct]
  have hx10 : x 1 0 = 0 := by
    ext i
    simp [x, x₀]
  have hx11 : x 1 1 = 0 := by
    change x 1 (Fin.succ 0) = 0
    simp only [x, ltvRollout_succ, Fin.castSucc_zero, ltvRollout_zero, ltvStep_apply]
    ext i
    simp [B_gt, x₀, Matrix.mulVec, dotProduct]
  have hx12 : x 1 2 = 0 := by
    change x 1 (Fin.succ 1) = 0
    simp only [x, ltvRollout_succ]
    have hprev : ltvRollout A_gt B_gt (x₀ 1) (u 1) (Fin.castSucc 1) = x 1 1 := rfl
    rw [hprev, hx11]
    ext i
    simp [B_gt]
  let covPlus :=
    ∑ ℓ : Fin 2, (1 / (2 : ℝ)) • ∑ k : Fin 3,
      Matrix.vecMulVec (Sum.elim (x ℓ k) (u_ext ℓ k)) (Sum.elim (x ℓ k) (u_ext ℓ k))
  have hcovPlus_herm : covPlus.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    simp [covPlus, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_comm]
  have hcovPlus_pd : covPlus.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hcovPlus_herm fun v hv ↦ ?_
    have hquad :
        dotProduct v (covPlus *ᵥ v) =
          (v (Sum.inl 0)) ^ 2 + (1 / 2 : ℝ) * (v (Sum.inl 1)) ^ 2 +
            (1 / 2 : ℝ) * (v (Sum.inr 0)) ^ 2 := by
      have hterm : ∀ w : Fin 2 ⊕ Fin 1 → ℝ,
          dotProduct v (Matrix.vecMulVec w w *ᵥ v) = (dotProduct w v) ^ 2 := by
        intro w
        have hmul : Matrix.vecMulVec w w *ᵥ v = (dotProduct w v) • w := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
        rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]
      simp only [covPlus, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.add_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hterm]
      have hd00 : dotProduct (Sum.elim (x 0 0) (u_ext 0 0)) v = v (Sum.inl 0) := by
        simp [hx00, u_ext, dotProduct]
      have hd01 : dotProduct (Sum.elim (x 0 1) (u_ext 0 1)) v = v (Sum.inl 0) := by
        simp [hx01, u_ext, dotProduct]
      have hd02 : dotProduct (Sum.elim (x 0 2) (u_ext 0 2)) v = v (Sum.inl 1) := by
        simp [hx02, u_ext, dotProduct]
      have hd10 : dotProduct (Sum.elim (x 1 0) (u_ext 1 0)) v = v (Sum.inr 0) := by
        simp [hx10, u_ext, dotProduct]
      have hd11 : dotProduct (Sum.elim (x 1 1) (u_ext 1 1)) v = 0 := by
        simp [hx11, u_ext, dotProduct]
      have hd12 : dotProduct (Sum.elim (x 1 2) (u_ext 1 2)) v = 0 := by
        simp [hx12, u_ext, dotProduct]
      rw [hd00, hd01, hd02, hd10, hd11, hd12]
      ring
    simp only [star_trivial, hquad]
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
    rcases z with i | j
    · fin_cases i
      · dsimp only at hz
        have hsq : 0 < (v (Sum.inl 0)) ^ 2 := sq_pos_of_ne_zero hz
        nlinarith [sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0))]
      · dsimp only at hz
        have hsq : 0 < (v (Sum.inl 1)) ^ 2 := sq_pos_of_ne_zero hz
        nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]
    · fin_cases j
      dsimp only at hz
      have hsq : 0 < (v (Sum.inr 0)) ^ 2 := sq_pos_of_ne_zero hz
      nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1))]
  have hnot_uniq :
      ¬ (∃! C : Matrix (Fin 2 × (Fin 2 ⊕ Fin 1)) (Fin 2) ℝ,
          IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
            (stackedNextState (nextStateDataMat x)) (fun _ ↦ 1)) Set.univ C) := by
    rw [existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov (by omega) (by omega) x u
      (fun _ ↦ by norm_num)]
    intro hpd
    have hdiag : 0 < empiricalCov x u (Sum.inl 1) (Sum.inl 1) := hpd.diag_pos
    have hzero : empiricalCov x u (Sum.inl 1) (Sum.inl 1) = 0 := by
      simp [empiricalCov_apply, trajEmpiricalCov_apply, jointSampleVec_inl,
        Fin.sum_univ_two, hx00, hx01, hx10, hx11]
    linarith
  exact ⟨htraj, hcovPlus_pd, hnot_uniq⟩

/-- Counterexample showing that starting the regression Gram sum at `k = 1` (omitting `k = 0`) fails
uniqueness equivalence on genuine noiseless LTV trajectories: with `N = 2`, `L = 2`, `p = 1`,
`q = 1`, `λ = 1`, the full `k = 0..1` regularized least-squares problem has a unique global
minimizer while the `k = 1` partial sum `(stepDataMat x u 1)ᵀ * stepDataMat x u 1` vanishes
identically and is not positive definite. -/
theorem empiricalCov_lower_index_one_counterexample :
    let A_gt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B_gt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let x₀ : Fin 2 → Fin 1 → ℝ := fun ℓ _ ↦ if ℓ = 0 then 1 else 0
    let u : Fin 2 → Fin 2 → Fin 1 → ℝ := fun ℓ k _ ↦ if ℓ = 1 ∧ k = 0 then 1 else 0
    let x : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ ↦ ltvRollout A_gt B_gt (x₀ ℓ) (u ℓ)
    (∀ ℓ : Fin 2, IsLTVTrajectory A_gt B_gt (x ℓ) (u ℓ)) ∧
      (∃! C : Matrix (Fin 2 × (Fin 1 ⊕ Fin 1)) (Fin 1) ℝ,
        IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
          (stackedNextState (nextStateDataMat x)) (fun _ ↦ 1)) Set.univ C) ∧
      (stepDataMat x u 1)ᵀ * stepDataMat x u 1 = 0 ∧
      ¬ ((stepDataMat x u 1)ᵀ * stepDataMat x u 1).PosDef := by
  dsimp only
  let A_gt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let B_gt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let x₀ : Fin 2 → Fin 1 → ℝ := fun ℓ _ ↦ if ℓ = 0 then 1 else 0
  let u : Fin 2 → Fin 2 → Fin 1 → ℝ := fun ℓ k _ ↦ if ℓ = 1 ∧ k = 0 then 1 else 0
  let x : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ ↦ ltvRollout A_gt B_gt (x₀ ℓ) (u ℓ)
  have htraj : ∀ ℓ : Fin 2, IsLTVTrajectory A_gt B_gt (x ℓ) (u ℓ) := by
    intro ℓ
    exact (isLTVTrajectory_iff_eq_ltvRollout A_gt B_gt (x ℓ) (u ℓ)).mpr (by simp [x])
  have hx00 : x 0 0 = fun _ ↦ 1 := by
    ext i
    simp [x, x₀]
  have hx01 : x 0 1 = 0 := by
    change x 0 (Fin.succ 0) = 0
    simp only [x, ltvRollout_succ, ltvStep_apply]
    ext i
    simp [A_gt, B_gt]
  have hx10 : x 1 0 = 0 := by
    ext i
    simp [x, x₀]
  have hx11 : x 1 1 = 0 := by
    change x 1 (Fin.succ 0) = 0
    simp only [x, ltvRollout_succ, ltvStep_apply]
    ext i
    simp [A_gt, B_gt]
  have hcov_pd : (empiricalCov x u).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_empiricalCov x u) fun v hv ↦ ?_
    have h2 :
        (2 : ℝ) * dotProduct v (empiricalCov x u *ᵥ v) =
          (v (Sum.inl 0)) ^ 2 + (v (Sum.inr 0)) ^ 2 := by
      have hns := nsmul_dotProduct_mulVec_empiricalCov x u v
      change (2 : ℝ) * dotProduct v (empiricalCov x u *ᵥ v) =
        ∑ k : Fin 2, ∑ ℓ : Fin 2, (dotProduct (jointSampleVec x u ℓ k) v) ^ 2 at hns
      rw [hns, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hd00 : dotProduct (jointSampleVec x u 0 0) v = v (Sum.inl 0) := by
        simp [jointSampleVec_def, dotProduct, hx00, u]
      have hd10 : dotProduct (jointSampleVec x u 1 0) v = v (Sum.inr 0) := by
        simp [jointSampleVec_def, dotProduct, hx10, u]
      have hd01 : dotProduct (jointSampleVec x u 0 1) v = 0 := by
        simp [jointSampleVec_def, dotProduct, hx01, u]
      have hd11 : dotProduct (jointSampleVec x u 1 1) v = 0 := by
        simp [jointSampleVec_def, dotProduct, hx11, u]
      rw [hd00, hd10, hd01, hd11]
      ring
    simp only [star_trivial]
    have hpos2 : 0 < (2 : ℝ) * dotProduct v (empiricalCov x u *ᵥ v) := by
      rw [h2]
      obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
      rcases z with i | j
      · fin_cases i
        simp only [Fin.zero_eta, Pi.zero_apply] at hz
        nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (v (Sum.inr 0))]
      · fin_cases j
        simp only [Fin.zero_eta, Pi.zero_apply] at hz
        nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (v (Sum.inl 0))]
    linarith
  have huniq :
      ∃! C : Matrix (Fin 2 × (Fin 1 ⊕ Fin 1)) (Fin 1) ℝ,
        IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
          (stackedNextState (nextStateDataMat x)) (fun _ ↦ 1)) Set.univ C :=
    (existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov (by omega) (by omega) x u
      (fun _ ↦ by norm_num)).mpr hcov_pd
  have hstep1_zero : (stepDataMat x u 1)ᵀ * stepDataMat x u 1 = 0 := by
    have hD1 : stepDataMat x u 1 = 0 := by
      ext ℓ z
      fin_cases ℓ
      · rcases z with i | j <;> simp [stepDataMat_apply, hx01, u]
      · rcases z with i | j <;> simp [stepDataMat_apply, hx11, u]
    rw [hD1, Matrix.transpose_zero, Matrix.zero_mul]
  have hstep1_not_pd : ¬ ((stepDataMat x u 1)ᵀ * stepDataMat x u 1).PosDef := by
    rw [hstep1_zero]
    intro hpd
    have hdiag : (0 : ℝ) < (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (Sum.inl 0) (Sum.inl 0) :=
      hpd.diag_pos
    simp at hdiag
  exact ⟨htraj, huniq, hstep1_zero, hstep1_not_pd⟩

end IndexErrataCounterexamples

/-! ### 5. Full-Rank Sample Conditions and System-Matrix Invertibility -/

section FullRankAndSpan

variable {N L p q : ℕ}

/-- Positive definiteness of `empiricalCov x u` is equivalent to the joint sample vectors
`jointSampleVec x u ℓ k` spanning `Fin p ⊕ Fin q → ℝ`, provided `0 < N`. -/
theorem posDef_empiricalCov_iff_span_eq_top (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ) :
    (empiricalCov x u).PosDef ↔
      Submodule.span ℝ (Set.range fun s : Fin L × Fin N ↦ jointSampleVec x u s.1 s.2) = ⊤ := by
  let E := EuclideanSpace ℝ (Fin p ⊕ Fin q)
  let f : Fin L × Fin N → E := fun s ↦ WithLp.toLp 2 (jointSampleVec x u s.1 s.2)
  let M : Submodule ℝ E := Submodule.span ℝ (Set.range f)
  have hspan_equiv :
      Submodule.span ℝ (Set.range fun s : Fin L × Fin N ↦ jointSampleVec x u s.1 s.2) = ⊤ ↔
        M = ⊤ := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin p ⊕ Fin q → ℝ)).symm
    have himg :
        Submodule.map e.toLinearMap
            (Submodule.span ℝ (Set.range fun s : Fin L × Fin N ↦ jointSampleVec x u s.1 s.2)) =
          M := by
      rw [LinearMap.map_span, ← Set.range_comp]
      rfl
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_iff'.mpr fun v ↦ ?_⟩
    · rw [← himg, h, Submodule.map_top, LinearMap.range_eq_top]
      exact e.surjective
    · have hvM : e v ∈ M := h ▸ Submodule.mem_top
      rw [← himg, Submodule.mem_map] at hvM
      obtain ⟨w, hw, hew⟩ := hvM
      exact e.injective hew ▸ hw
  rw [hspan_equiv, ← Submodule.orthogonal_eq_bot_iff]
  have horth_iff :
      ∀ v : E, v ∈ Mᗮ ↔
        dotProduct (WithLp.ofLp v) (empiricalCov x u *ᵥ WithLp.ofLp v) = 0 := by
    intro v
    rw [Submodule.mem_orthogonal]
    have hinner :
        (∀ w ∈ M, ⟪w, v⟫_ℝ = 0) ↔
          ∀ s : Fin L × Fin N, dotProduct (jointSampleVec x u s.1 s.2) (WithLp.ofLp v) = 0 := by
      refine ⟨fun h s ↦ ?_, fun h w hw ↦ ?_⟩
      · have hs := h (f s) (Submodule.subset_span ⟨s, rfl⟩)
        change ⟪WithLp.toLp 2 (jointSampleVec x u s.1 s.2), v⟫_ℝ = 0 at hs
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hs
        exact hs
      · refine Submodule.span_induction (fun z hz ↦ ?_) (inner_zero_left v)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial, ha, mul_zero])
          hw
        obtain ⟨s, rfl⟩ := hz
        change ⟪WithLp.toLp 2 (jointSampleVec x u s.1 s.2), v⟫_ℝ = 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        exact h s
    rw [hinner]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsum :
        (∀ s : Fin L × Fin N, dotProduct (jointSampleVec x u s.1 s.2) (WithLp.ofLp v) = 0) ↔
          ∑ k : Fin N, ∑ ℓ : Fin L,
            (dotProduct (jointSampleVec x u ℓ k) (WithLp.ofLp v)) ^ 2 = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg _]
      simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ ↦ sq_nonneg _, sq_eq_zero_iff]
      refine ⟨fun h k _ ℓ _ ↦ h (ℓ, k),
        fun h ⟨ℓ, k⟩ ↦ h k (Finset.mem_univ k) ℓ (Finset.mem_univ ℓ)⟩
    rw [hsum, ← nsmul_dotProduct_mulVec_empiricalCov, mul_eq_zero]
    simp [hNr]
  refine ⟨fun hpd ↦ (Submodule.eq_bot_iff Mᗮ).mpr fun v hv ↦ ?_, fun hbot ↦ ?_⟩
  · have hzero := (horth_iff v).mp hv
    by_contra hv0
    have hv' : WithLp.ofLp v ≠ 0 := fun h ↦ hv0 ((WithLp.linearEquiv 2 ℝ _).injective h)
    have hpos : 0 < dotProduct (WithLp.ofLp v) (empiricalCov x u *ᵥ WithLp.ofLp v) := by
      simpa using hpd.dotProduct_mulVec_pos hv'
    linarith
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_empiricalCov x u) fun c hc ↦ ?_
    have hc_psd : 0 ≤ dotProduct c (empiricalCov x u *ᵥ c) := by
      simpa using (posSemidef_empiricalCov x u).dotProduct_mulVec_nonneg c
    refine lt_of_le_of_ne hc_psd fun h0 ↦ hc ?_
    let v : E := WithLp.toLp 2 c
    have hvM : v ∈ Mᗮ := (horth_iff v).mpr (by simpa [v] using h0.symm)
    rw [hbot, Submodule.mem_bot] at hvM
    simpa [v] using congr_arg WithLp.ofLp hvM

/-- Positive definiteness of `empiricalCov x u` is equivalent to the existence of `p + q` linearly
independent joint state-control sample vectors among `(ℓ, k) : Fin L × Fin N`, provided `0 < N`. -/
theorem posDef_empiricalCov_iff_exists_linearIndependent_pairs (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ) :
    (empiricalCov x u).PosDef ↔
      ∃ S : Finset (Fin L × Fin N), S.card = p + q ∧
        LinearIndependent ℝ (fun s : S ↦ jointSampleVec x u s.1.1 s.1.2) := by
  rw [posDef_empiricalCov_iff_span_eq_top hN x u]
  let V := Fin p ⊕ Fin q → ℝ
  let f : Fin L × Fin N → V := fun s ↦ jointSampleVec x u s.1 s.2
  have hfinrank : Module.finrank ℝ V = p + q := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  refine ⟨fun hspan ↦ ?_, fun ⟨S, hcard, hS⟩ ↦ ?_⟩
  · have hrank_span : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = p + q := by
      rw [hspan, finrank_top, hfinrank]
    obtain ⟨g, hgrange, _, hgli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range f)
    have hidx : ∀ i : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range f))),
        ∃ s : Fin L × Fin N, f s = g i :=
      fun i ↦ hgrange i
    choose idx hidx_eq using hidx
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      apply hgli.injective
      rw [← hidx_eq i, ← hidx_eq j, hij]
    let S : Finset (Fin L × Fin N) := Finset.univ.image idx
    have hScard : S.card = p + q := by
      rw [Finset.card_image_of_injective Finset.univ hidx_inj, Finset.card_fin, hrank_span]
    refine ⟨S, hScard, ?_⟩
    let e : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range f))) → S :=
      fun i ↦ ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩
    have he_bij : Function.Bijective e := by
      refine ⟨fun i j hij ↦ hidx_inj (congr_arg Subtype.val hij), fun ⟨s, hs⟩ ↦ ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
      exact ⟨i, Subtype.ext hi⟩
    let eqv := Equiv.ofBijective e he_bij
    have hcomp : (fun s : S ↦ f s.1) = g ∘ eqv.symm := by
      funext s
      have hs := eqv.apply_symm_apply s
      have hval : (e (eqv.symm s)).1 = s.1 := congr_arg Subtype.val hs
      change f s.1 = g (eqv.symm s)
      rw [← hval]
      exact hidx_eq (eqv.symm s)
    rw [hcomp]
    exact hgli.comp eqv.symm eqv.symm.injective
  · by_cases hpq : p + q = 0
    · have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0 hq0
      exact Subsingleton.elim _ _
    · have hS_pos : 0 < Fintype.card S := by
        rw [Fintype.card_coe, hcard]
        exact Nat.pos_of_ne_zero hpq
      have : Nonempty S := Fintype.card_pos_iff.mp hS_pos
      have hcard_eq : Fintype.card S = Module.finrank ℝ V := by
        rw [Fintype.card_coe, hcard, hfinrank]
      have hspanS := hS.span_eq_top_of_card_eq_finrank hcard_eq
      refine top_unique (hspanS.symm.le.trans (Submodule.span_mono ?_))
      rintro v ⟨⟨s, _⟩, rfl⟩
      exact ⟨s, rfl⟩

/-- Under `0 < N` and `∀ r, 0 < lam r`, invertibility of `systemMat (stepDataMat x u) lam` is
equivalent to the existence of `p + q` linearly independent sample vectors in the dataset. -/
theorem isUnit_systemMat_iff_exists_linearIndependent_pairs (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 < lam r) :
    IsUnit (systemMat (stepDataMat x u) lam) ↔
      ∃ S : Finset (Fin L × Fin N), S.card = p + q ∧
        LinearIndependent ℝ (fun s : S ↦ jointSampleVec x u s.1.1 s.1.2) := by
  rw [isUnit_systemMat_iff_posDef_empiricalCov hN x u hlam,
    posDef_empiricalCov_iff_exists_linearIndependent_pairs hN x u]

/-- Sufficient full-rank invertibility criterion: if `∀ r, 0 < lam r` and the dataset contains
`p + q` linearly independent joint state-control sample vectors `[x_ℓ(k); u_ℓ(k)]` for pairs
`(ℓ, k) : Fin L × Fin N`, then `systemMat (stepDataMat x u) lam` is invertible (`IsUnit`). -/
theorem isUnit_systemMat_of_exists_linearIndependent_pairs
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r, 0 < lam r)
    (hli : ∃ S : Finset (Fin L × Fin N), S.card = p + q ∧
      LinearIndependent ℝ (fun s : S ↦ jointSampleVec x u s.1.1 s.1.2)) :
    IsUnit (systemMat (stepDataMat x u) lam) := by
  by_cases hpq : p + q = 0
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0 hq0
    have h_eq : systemMat (stepDataMat x u) lam = 1 := by
      ext ⟨_, z⟩ ⟨_, _⟩
      exact z.elim Fin.elim0 Fin.elim0
    rw [h_eq]
    exact isUnit_one
  · obtain ⟨S, hcard, hS⟩ := hli
    have hS_ne : S.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hpq)
    obtain ⟨⟨_, k₀⟩, _⟩ := hS_ne
    have hN : 0 < N := Fin.pos k₀
    exact (isUnit_systemMat_iff_exists_linearIndependent_pairs hN x u hlam).mpr ⟨S, hcard, hS⟩

end FullRankAndSpan

end Papers.arxiv_2112_04355
