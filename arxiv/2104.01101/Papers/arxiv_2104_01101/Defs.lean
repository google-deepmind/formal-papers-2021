module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Edgar Solomonik, "Fast and
   Accurate Randomized Algorithms for Low-rank Tensor Decompositions", arXiv:2104.01101,
   https://arxiv.org/abs/2104.01101. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Tensor-Matrix Definitions and Randomized Decomposition Algorithms

This module formalizes the core matrix-tensor operators, deterministic and randomized alternating
least-squares algorithms, and structural identities of Linjian Ma and Edgar Solomonik, *Fast and
Accurate Randomized Algorithms for Low-rank Tensor Decompositions* (`arXiv:2104.01101v2`), under
standard Lean axioms:
1. **Kronecker chain matrices (`kronChainMatrix`)**: mixed-radix bridge, transpose, product,
   column-orthonormality, Frobenius norm, and Khatri-Rao multiplication laws.
2. **Tucker, HOOI, and Tucker-ALS**: `tuckerObjective`, `compModeKronOp`, `ttmcExcept`,
   `ttmcExceptMatrix`, `hooi_subproblem_eq`, `hosvdInit`, `hooiSweepStep`, and `tuckerALS`.
3. **CP, CP-ALS, and CP-via-Tucker**: `cpEval`, `cpObjective`, `cpModeDesign`, `cpALSUpdate`,
   `cpALS`, `cpSketchTuckerFactors`, `multilinearContract_cpFactors`, and `hosvd_exact_of_cpEval`.
4. **Randomized ALS & Projectors**: `rsvdLRLS`, `initRRF`, `sketchTuckerALS`, `cpSketchTucker`,
   and `colSpaceProjector` (`colSpaceProjector_eq_mul_transpose_of_orthonormal_basis`).
-/

public section

namespace Papers.arxiv_2104_01101

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Kronecker Chain Matrices and Khatri-Rao Bridges -/

/-- Mixed-radix Kronecker product chain `A^{(1)} ⊗ ⋯ ⊗ A^{(d)}` indexed via `colMajorEquiv`. -/
def kronChainMatrix {d : ℕ} {s R : Fin d → ℕ}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    Matrix (Fin (∏ k, s k)) (Fin (∏ k, R k)) ℝ :=
  (Matrix.modeKronOp A).submatrix (Matrix.colMajorEquiv s).symm (Matrix.colMajorEquiv R).symm
/-- Definitional expansion of `kronChainMatrix`. -/
theorem kronChainMatrix_def {d : ℕ} {s R : Fin d → ℕ}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    kronChainMatrix A = (Matrix.modeKronOp A).submatrix (Matrix.colMajorEquiv s).symm
      (Matrix.colMajorEquiv R).symm := by rfl
/-- Entrywise product formula for `kronChainMatrix`. -/
@[simp, grind =] theorem kronChainMatrix_apply {d : ℕ} {s R : Fin d → ℕ}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (i : Fin (∏ k, s k)) (j : Fin (∏ k, R k)) :
    kronChainMatrix A i j =
      ∏ k : Fin d, A k ((Matrix.colMajorEquiv s).symm i k) ((Matrix.colMajorEquiv R).symm j k) :=
  Matrix.modeKronOp_apply A _ _
/-- Transpose of `kronChainMatrix` distributes modewise. -/
@[simp] theorem kronChainMatrix_transpose {d : ℕ} {s R : Fin d → ℕ}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    (kronChainMatrix A)ᵀ = kronChainMatrix (fun k ↦ (A k)ᵀ) := by
  ext j i; simp [kronChainMatrix_apply]
/-- Mixed-product rule for `kronChainMatrix`. -/
theorem kronChainMatrix_mul {d : ℕ} {s R T : Fin d → ℕ}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (B : (k : Fin d) → Matrix (Fin (R k)) (Fin (T k)) ℝ) :
    kronChainMatrix A * kronChainMatrix B = kronChainMatrix (fun k ↦ A k * B k) := by
  rw [kronChainMatrix_def, kronChainMatrix_def, kronChainMatrix_def,
    Matrix.submatrix_mul_equiv, Matrix.modeKronOp_mul]
/-- The Kronecker chain of identity matrices is the identity matrix. -/
@[simp] theorem kronChainMatrix_one {d : ℕ} {R : Fin d → ℕ} :
    kronChainMatrix (fun k : Fin d ↦ (1 : Matrix (Fin (R k)) (Fin (R k)) ℝ)) = 1 := by
  rw [kronChainMatrix_def, Matrix.modeKronOp_one, Matrix.submatrix_one_equiv]

/-- Squared Frobenius norm of any real matrix with orthonormal columns equals its column count. -/
theorem frobenius_norm_sq_of_isOrthonormalCols {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q.IsOrthonormalCols) :
    ‖Q‖ ^ 2 = (Fintype.card n : ℝ) := by
  have hconj : Qᴴ = Qᵀ := by ext i j; simp
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hconj,
    Matrix.isOrthonormalCols_iff.mp hQ, Matrix.trace_one]

/-- Modewise column-orthonormality implies column-orthonormality and squared Frobenius norm
`∏ k, R k` for `kronChainMatrix`. -/
theorem kronChainMatrix_isOrthonormalCols {d : ℕ} {s R : Fin d → ℕ}
    {A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols) :
    (kronChainMatrix A).IsOrthonormalCols ∧ ‖kronChainMatrix A‖ ^ 2 = ((∏ k, R k : ℕ) : ℝ) := by
  have horth : (kronChainMatrix A).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, kronChainMatrix_transpose, kronChainMatrix_mul]
    have h1 : (fun k ↦ (A k)ᵀ * A k) = fun k ↦ (1 : Matrix (Fin (R k)) (Fin (R k)) ℝ) :=
      funext fun k ↦ Matrix.isOrthonormalCols_iff.mp (hA k)
    rw [h1, kronChainMatrix_one]
  exact ⟨horth, by rw [frobenius_norm_sq_of_isOrthonormalCols horth, Fintype.card_fin]⟩

/-- Mixed Kronecker–Khatri-Rao product identity on `kronChainMatrix` and `Matrix.piKhatriRao`. -/
theorem kronChainMatrix_mul_khatriRao {d : ℕ} {s R : Fin d → ℕ} {κ : Type*}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (F : (k : Fin d) → Matrix (Fin (R k)) κ ℝ) :
    kronChainMatrix A * (Matrix.piKhatriRao F).submatrix (Matrix.colMajorEquiv R).symm id =
      (Matrix.piKhatriRao (fun k ↦ A k * F k)).submatrix (Matrix.colMajorEquiv s).symm id := by
  ext i c; rw [Matrix.mul_apply]
  simp only [kronChainMatrix_apply, Matrix.submatrix_apply, id_eq, Matrix.piKhatriRao_apply]
  refine (Equiv.sum_comp (Matrix.colMajorEquiv R).symm
    (fun j ↦ (∏ k, A k ((Matrix.colMajorEquiv s).symm i k) (j k)) * ∏ k, F k (j k) c)).trans ?_
  refine (Finset.sum_congr rfl fun x _ ↦ Finset.prod_mul_distrib.symm).trans ?_
  refine (Fintype.prod_sum (fun k r ↦
    A k ((Matrix.colMajorEquiv s).symm i k) r * F k r c)).symm.trans ?_
  exact Finset.prod_congr rfl fun k _ ↦ Matrix.mul_apply.symm

/-! ### 2. Tucker Decomposition, HOOI Subproblem, and Tucker-ALS -/

/-- Squared-residual Tucker objective `(1 / 2) * ‖T - C ×₁ A₁ ⋯ ×_d A_d‖_F^2`. -/
noncomputable def tuckerObjective {d : ℕ} {s R : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (C : ((k : Fin d) → Fin (R k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.frobeniusNorm (T - Matrix.multilinearContract A C) ^ 2
/-- Unapplied definitional expansion of `tuckerObjective`. -/
theorem tuckerObjective_def {d : ℕ} {s R : Fin d → ℕ} :
    tuckerObjective (d := d) (s := s) (R := R) = fun T C A ↦
      (1 / 2 : ℝ) * Matrix.frobeniusNorm (T - Matrix.multilinearContract A C) ^ 2 := by rfl
/-- Evaluation formula for `tuckerObjective`. -/
@[simp, grind =] theorem tuckerObjective_apply {d : ℕ} {s R : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (C : ((k : Fin d) → Fin (R k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    tuckerObjective T C A =
      (1 / 2 : ℝ) * Matrix.frobeniusNorm (T - Matrix.multilinearContract A C) ^ 2 := by rfl

/-- Complementary Kronecker operator `P^{(n)} = ⨂_{j ≠ n} A^{(j)}` for mode `n`. -/
def compModeKronOp {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    Matrix ((j : {j : Fin d // j ≠ n}) → Fin (s j.1))
      ((j : {j : Fin d // j ≠ n}) → Fin (R j.1)) ℝ :=
  Matrix.modeKronOp (fun j : {j : Fin d // j ≠ n} ↦ A j.1)
/-- Definitional expansion of `compModeKronOp`. -/
theorem compModeKronOp_def {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    compModeKronOp n A = Matrix.modeKronOp (fun j : {j : Fin d // j ≠ n} ↦ A j.1) := by rfl
/-- Entrywise formula for `compModeKronOp`. -/
@[simp, grind =] theorem compModeKronOp_apply {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (i : (j : {j : Fin d // j ≠ n}) → Fin (s j.1))
    (col : (j : {j : Fin d // j ≠ n}) → Fin (R j.1)) :
    compModeKronOp n A i col = ∏ j : {j : Fin d // j ≠ n}, A j.1 (i j) (col j) :=
  Matrix.modeKronOp_apply _ i col

private def ttmcExceptFactors {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) (k : Fin d) :
    Matrix (Fin (Function.update R n (s n) k)) (Fin (s k)) ℝ :=
  Matrix.of fun i j ↦ if h : k = n then if i.1 = j.1 then 1 else 0
    else (A k)ᵀ (Fin.cast (Function.update_of_ne h (s n) R) i) j

/-- Tensor-times-matrix-chain (`TTMc`) contracting `T` along every mode `j ≠ n` with `(A j)ᵀ`. -/
def ttmcExcept {d : ℕ} {s R : Fin d → ℕ} (n : Fin d) (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    ((k : Fin d) → Fin (Function.update R n (s n) k)) → ℝ :=
  Matrix.multilinearContract (ttmcExceptFactors n A) T
/-- Entrywise contraction formula for `ttmcExcept`. -/
@[simp, grind =] theorem ttmcExcept_apply {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (idx : (k : Fin d) → Fin (Function.update R n (s n) k)) :
    ttmcExcept n T A idx = ∑ ω : (k : Fin d) → Fin (s k),
      (∏ k : Fin d, if h : k = n then (if (idx k).1 = (ω k).1 then 1 else 0)
        else (A k)ᵀ (Fin.cast (Function.update_of_ne h (s n) R) (idx k)) (ω k)) * T ω :=
  Matrix.multilinearContract_apply _ T idx
/-- Unapplied definitional characterization of `ttmcExcept`. -/
theorem ttmcExcept_def {d : ℕ} {s R : Fin d → ℕ} (n : Fin d) (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    ttmcExcept n T A = fun idx ↦ ∑ ω : (k : Fin d) → Fin (s k),
      (∏ k : Fin d, if h : k = n then (if (idx k).1 = (ω k).1 then 1 else 0)
        else (A k)ᵀ (Fin.cast (Function.update_of_ne h (s n) R) (idx k)) (ω k)) * T ω :=
  funext (ttmcExcept_apply n T A)

/-- Mode-`n` matricization of `ttmcExcept n T A` cast to `Fin (s n) × ((j ≠ n) → Fin (R j))`. -/
def ttmcExceptMatrix {d : ℕ} {s R : Fin d → ℕ} (n : Fin d) (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    Matrix (Fin (s n)) ((j : {j : Fin d // j ≠ n}) → Fin (R j.1)) ℝ :=
  (Matrix.modeUnfold n (ttmcExcept n T A)).submatrix
    (Fin.cast (Function.update_self n (s n) R).symm)
    (fun rest j ↦ Fin.cast (Function.update_of_ne j.2 (s n) R).symm (rest j))
/-- Definitional expansion of `ttmcExceptMatrix`. -/
theorem ttmcExceptMatrix_def {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    ttmcExceptMatrix n T A = (Matrix.modeUnfold n (ttmcExcept n T A)).submatrix
      (Fin.cast (Function.update_self n (s n) R).symm)
      (fun rest j ↦ Fin.cast (Function.update_of_ne j.2 (s n) R).symm (rest j)) := by rfl
/-- Exact matrix product formula `Y^{(n)}_{(n)} = T_{(n)} * P^{(n)}` for `ttmcExceptMatrix`. -/
@[simp, grind =] theorem ttmcExceptMatrix_eq {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    ttmcExceptMatrix n T A = Matrix.modeUnfold n T * compModeKronOp n A := by
  ext i rest
  rw [ttmcExceptMatrix_def, Matrix.submatrix_apply, ttmcExcept,
    Matrix.modeUnfold_multilinearContract]
  let M := Matrix.modeUnfold n T *
    (Matrix.modeKronOp (fun j : {j : Fin d // j ≠ n} ↦ ttmcExceptFactors n A j.1))ᵀ
  have hcond : ∀ x : Fin (s n), ((i : ℕ) = (x : ℕ)) ↔ x = i :=
    fun x ↦ by rw [← Fin.ext_iff, eq_comm]
  have hrow : (ttmcExceptFactors n A n * M) (Fin.cast (Function.update_self n (s n) R).symm i)
      (fun j ↦ Fin.cast (Function.update_of_ne j.2 (s n) R).symm (rest j)) =
      M i (fun j ↦ Fin.cast (Function.update_of_ne j.2 (s n) R).symm (rest j)) := by
    rw [Matrix.mul_apply]; simp [ttmcExceptFactors, hcond]
  rw [Matrix.mul_assoc, hrow]; dsimp only [M]; rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun col _ ↦ congrArg (Matrix.modeUnfold n T i col * ·) ?_
  rw [Matrix.transpose_apply, Matrix.modeKronOp_apply, compModeKronOp_apply]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [ttmcExceptFactors, j.2]

/-- Mode-`n` HOOI least-squares objective `(1 / 2) * ‖P^{(n)} * B - T_{(n)}ᵀ‖_F^2`. -/
noncomputable def hooiModeObjective {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (B : Matrix ((j : {j : Fin d // j ≠ n}) → Fin (R j.1)) (Fin (s n)) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖compModeKronOp n A * B - (Matrix.modeUnfold n T)ᵀ‖ ^ 2
/-- Unapplied definitional expansion of `hooiModeObjective`. -/
theorem hooiModeObjective_def {d : ℕ} {s R : Fin d → ℕ} (n : Fin d) :
    hooiModeObjective (d := d) (s := s) (R := R) n = fun T A B ↦
      (1 / 2 : ℝ) * ‖compModeKronOp n A * B - (Matrix.modeUnfold n T)ᵀ‖ ^ 2 := by rfl
/-- Evaluation formula for `hooiModeObjective`. -/
@[simp, grind =] theorem hooiModeObjective_apply {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (B : Matrix ((j : {j : Fin d // j ≠ n}) → Fin (R j.1)) (Fin (s n)) ℝ) :
    hooiModeObjective n T A B =
      (1 / 2 : ℝ) * ‖compModeKronOp n A * B - (Matrix.modeUnfold n T)ᵀ‖ ^ 2 := by rfl

private theorem frobenius_norm_sq_transpose_modeUnfold {d : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (X : ((k : Fin d) → Fin (s k)) → ℝ) :
    ‖(Matrix.modeUnfold n X)ᵀ‖ ^ 2 = Matrix.frobeniusNorm X ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  let f : Fin (s n) × ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) → ℝ :=
    fun p ↦ Matrix.modeUnfold n X p.1 p.2 * Matrix.modeUnfold n X p.1 p.2
  refine Finset.sum_comm.trans ((Fintype.sum_prod_type f).symm.trans ?_)
  refine (Fintype.sum_equiv (Equiv.piSplitAt n (fun k ↦ Fin (s k)))
    (fun idx ↦ X idx * X idx) f fun idx ↦ ?_).symm
  have hidx : (fun j ↦ if h : j = n then h ▸ idx n else idx j) = idx := funext fun j ↦ by
    by_cases hj : j = n
    · subst hj; simp
    · simp [hj]
  simp [f, Matrix.modeUnfold_apply, Equiv.piSplitAt_apply, hidx]

/-- Exact mode-`n` unfolding identity relating `tuckerObjective` to `hooiModeObjective`. -/
theorem tuckerObjective_eq_hooiModeObjective {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (C : ((k : Fin d) → Fin (R k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    tuckerObjective T C A = hooiModeObjective n T A ((Matrix.modeUnfold n C)ᵀ * (A n)ᵀ) := by
  rw [tuckerObjective_apply, hooiModeObjective_apply,
    ← frobenius_norm_sq_transpose_modeUnfold n (T - Matrix.multilinearContract A C)]
  have hsub : Matrix.modeUnfold n (T - Matrix.multilinearContract A C) =
      Matrix.modeUnfold n T - Matrix.modeUnfold n (Matrix.multilinearContract A C) := by
    ext i col; simp [Matrix.modeUnfold_apply]
  have hunf : (Matrix.modeUnfold n (T - Matrix.multilinearContract A C))ᵀ =
      (Matrix.modeUnfold n T)ᵀ - compModeKronOp n A * ((Matrix.modeUnfold n C)ᵀ * (A n)ᵀ) := by
    rw [hsub, Matrix.modeUnfold_multilinearContract, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, ← compModeKronOp_def]
  rw [hunf, norm_sub_rev]

private theorem proj_eq_of_isTopLeftSingularBasis_of_rank_le {m α : Type*} [Fintype m]
    [DecidableEq m] [Fintype α] [DecidableEq α] {M : Matrix m α ℝ} {r : ℕ} (hrank : M.rank ≤ r)
    {U : Matrix m (Fin r) ℝ} (hU : Matrix.IsTopLeftSingularBasis M r U) :
    U * Uᵀ * M = M := by
  rw [Matrix.isTopLeftSingularBasis_def] at hU
  have hker : ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ, Mᵀ.toEuclideanLin y = 0 := fun y hy ↦ by
    have hle := hU.2.2.2 y hy
    rw [Matrix.singularValue_eq_zero_of_rank_le hrank, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hle : LinearMap.range M.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range U.toEuclideanLin)]
    rintro _ ⟨v, rfl⟩ y hy
    have hconj : Mᴴ = Mᵀ := by ext i j; simp
    rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj, hker y hy, inner_zero_right]
  apply Matrix.toEuclideanLin.injective; ext v i
  have hm : (U * Uᵀ * M).toEuclideanLin v = (U * Uᵀ).toEuclideanLin (M.toEuclideanLin v) :=
    WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
  rw [hm]
  exact congrArg (fun w : EuclideanSpace ℝ m ↦ w i)
    ((ContinuousLinearMap.ext_iff.mp hU.1.toEuclideanLin_mul_transpose_eq_starProjection
      (M.toEuclideanLin v)).trans (Submodule.starProjection_eq_self_iff.mpr (hle ⟨v, rfl⟩)))

/-- Equivalence of the mode-`n` HOOI subproblem over `(C, A_n)` with `A_n` column-orthonormal and
the rank-constrained least-squares problem over `B` with `B.rank ≤ R n`. -/
theorem hooi_subproblem_eq {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) {A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ}
    (hA : ∀ k, (A k).IsOrthonormalCols) :
    {v : ℝ | ∃ (C : ((k : Fin d) → Fin (R k)) → ℝ) (An : Matrix (Fin (s n)) (Fin (R n)) ℝ),
      An.IsOrthonormalCols ∧ v = tuckerObjective T C (Function.update A n An)} =
    {v : ℝ | ∃ B : Matrix ((j : {j : Fin d // j ≠ n}) → Fin (R j.1)) (Fin (s n)) ℝ,
      B.rank ≤ R n ∧ v = hooiModeObjective n T A B} := by
  have hcomp : ∀ An, compModeKronOp n (Function.update A n An) = compModeKronOp n A := fun An ↦ by
    ext i col; rw [compModeKronOp_apply, compModeKronOp_apply]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [Function.update_of_ne j.2]
  ext v; constructor
  · rintro ⟨C, An, _, rfl⟩
    refine ⟨(Matrix.modeUnfold n C)ᵀ * Anᵀ, (Matrix.rank_mul_le_right _ _).trans
      (by simpa [Matrix.rank_transpose] using Matrix.rank_le_width An), ?_⟩
    rw [tuckerObjective_eq_hooiModeObjective n, Function.update_self, hooiModeObjective_apply,
      hooiModeObjective_apply, hcomp]
  · rintro ⟨B, hBrank, rfl⟩
    obtain ⟨An, hAn⟩ := Matrix.exists_isTopLeftSingularBasis Bᵀ (by simpa using (hA n).le_of_fin)
    have hproj : B * An * Anᵀ = B := by
      have ht := congrArg Matrix.transpose
        (proj_eq_of_isTopLeftSingularBasis_of_rank_le (by rwa [Matrix.rank_transpose]) hAn)
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using ht
    let C : ((k : Fin d) → Fin (R k)) → ℝ := fun idx ↦ (Anᵀ * Bᵀ) (idx n) (fun j ↦ idx j.1)
    have hunfC : Matrix.modeUnfold n C = Anᵀ * Bᵀ := by
      ext r rest; simp only [Matrix.modeUnfold_apply, C, dite_true]
      exact congrArg ((Anᵀ * Bᵀ) r) (funext fun j ↦ by simp [j.2])
    refine ⟨C, An, (Matrix.isTopLeftSingularBasis_def _ _ _).mp hAn |>.1, ?_⟩
    rw [tuckerObjective_eq_hooiModeObjective n, Function.update_self, hunfC,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc B, hproj, hooiModeObjective_apply,
      hooiModeObjective_apply, hcomp]

/-- Unconstrained least-squares optimality of `(ttmcExceptMatrix n T A)ᵀ` for the mode-`n` HOOI
design matrix `compModeKronOp n A` when all factor matrices have orthonormal columns. -/
theorem isMatrixLeastSquaresSol_ttmcExcept {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) {A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ}
    (hA : ∀ k, (A k).IsOrthonormalCols)
    (B : Matrix ((j : {j : Fin d // j ≠ n}) → Fin (R j.1)) (Fin (s n)) ℝ) :
    (compModeKronOp n A).IsMatrixLeastSquaresSol (Matrix.modeUnfold n T)ᵀ B ↔
      B = (ttmcExceptMatrix n T A)ᵀ := by
  have hconj : (compModeKronOp n A)ᴴ = (compModeKronOp n A)ᵀ := by ext i j; simp
  have horth : (compModeKronOp n A).IsOrthonormalCols :=
    Matrix.IsOrthonormalCols.modeKronOp (fun j ↦ hA j.1)
  have hu : (compModeKronOp n A).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, hconj]; exact Matrix.isOrthonormalCols_iff.mp horth
  rw [hu.isMatrixLeastSquaresSol_iff, hconj, ttmcExceptMatrix_eq, Matrix.transpose_mul]

/-- Extract the `r` leading left singular vectors of `M : Matrix (Fin m) α ℝ` when `r ≤ m`. -/
noncomputable def leadingLeftSingularVectors {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Fin m) α ℝ) (r : ℕ) : Matrix (Fin m) (Fin r) ℝ :=
  if hr : r ≤ m then (Matrix.exists_isTopLeftSingularBasis M (r := r) (by simpa using hr)).choose
  else 0
/-- Definitional expansion of `leadingLeftSingularVectors`. -/
theorem leadingLeftSingularVectors_def {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Fin m) α ℝ) (r : ℕ) :
    leadingLeftSingularVectors M r = if hr : r ≤ m then
      (Matrix.exists_isTopLeftSingularBasis M (r := r) (by simpa using hr)).choose else 0 := by rfl
/-- When `r ≤ m`, `leadingLeftSingularVectors M r` is a top-`r` left singular basis of `M`. -/
theorem isTopLeftSingularBasis_leadingLeftSingularVectors {m : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (M : Matrix (Fin m) α ℝ) {r : ℕ} (hr : r ≤ m) :
    Matrix.IsTopLeftSingularBasis M r (leadingLeftSingularVectors M r) := by
  rw [leadingLeftSingularVectors_def]; split_ifs
  exact (Matrix.exists_isTopLeftSingularBasis M (r := r) (by simpa using hr)).choose_spec

/-- HOSVD factor initialization setting `A^{(n)}` to the `R n` leading left singular vectors. -/
noncomputable def hosvdInit {d : ℕ} {s : Fin d → ℕ} (R : Fin d → ℕ)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (n : Fin d) : Matrix (Fin (s n)) (Fin (R n)) ℝ :=
  leadingLeftSingularVectors (Matrix.modeUnfold n T) (R n)
/-- Unapplied definitional expansion of `hosvdInit`. -/
theorem hosvdInit_def {d : ℕ} {s : Fin d → ℕ} (R : Fin d → ℕ)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) :
    hosvdInit R T = fun n ↦ leadingLeftSingularVectors (Matrix.modeUnfold n T) (R n) := by rfl
/-- Modewise evaluation of `hosvdInit`. -/
@[simp, grind =] theorem hosvdInit_apply {d : ℕ} {s : Fin d → ℕ} (R : Fin d → ℕ)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (n : Fin d) :
    hosvdInit R T n = leadingLeftSingularVectors (Matrix.modeUnfold n T) (R n) := by rfl

/-- One HOOI sweep updating modes `n = 0, …, d - 1` sequentially. -/
noncomputable def hooiSweepStep {d : ℕ} {s R : Fin d → ℕ} (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ :=
  (List.finRange d).foldl (fun cur n ↦
    Function.update cur n (leadingLeftSingularVectors (ttmcExceptMatrix n T cur) (R n))) A
/-- Definitional expansion of `hooiSweepStep`. -/
theorem hooiSweepStep_def {d : ℕ} {s R : Fin d → ℕ} (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    hooiSweepStep T A = (List.finRange d).foldl (fun cur n ↦
      Function.update cur n (leadingLeftSingularVectors (ttmcExceptMatrix n T cur) (R n))) A := by
  rfl

/-- Full Tucker-ALS (HOOI) algorithm initialized via `hosvdInit` and run for `numSweeps` sweeps. -/
noncomputable def tuckerALS {d : ℕ} {s : Fin d → ℕ} (R : Fin d → ℕ)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (numSweeps : ℕ) : Matrix.TuckerDecomp d s R ℝ :=
  let A := (hooiSweepStep T)^[numSweeps] (hosvdInit R T)
  ⟨Matrix.multilinearContract (fun k ↦ (A k)ᵀ) T, A⟩
/-- Definitional expansion of `tuckerALS`. -/
theorem tuckerALS_def {d : ℕ} {s : Fin d → ℕ} (R : Fin d → ℕ)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (numSweeps : ℕ) :
    tuckerALS R T numSweeps =
      let A := (hooiSweepStep T)^[numSweeps] (hosvdInit R T)
      ⟨Matrix.multilinearContract (fun k ↦ (A k)ᵀ) T, A⟩ := by rfl

/-! ### 3. CP Decomposition, CP-ALS, and CP-via-Tucker -/

/-- Reconstructed tensor `∑_{t=1}^r A^{(1)}(:, t) ∘ ⋯ ∘ A^{(d)}(:, t)` of CP factor matrices `A`. -/
def cpEval {d r : ℕ} {s : Fin d → ℕ}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) : ((k : Fin d) → Fin (s k)) → ℝ :=
  ∑ t : Fin r, Matrix.outerProd (fun k i ↦ A k i t)
/-- Unapplied definitional expansion of `cpEval`. -/
theorem cpEval_def {d r : ℕ} {s : Fin d → ℕ} (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) :
    cpEval A = ∑ t : Fin r, Matrix.outerProd (fun k i ↦ A k i t) := by rfl
/-- Entrywise evaluation of `cpEval`. -/
@[simp, grind =] theorem cpEval_apply {d r : ℕ} {s : Fin d → ℕ}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) (idx : (k : Fin d) → Fin (s k)) :
    cpEval A idx = ∑ t : Fin r, ∏ k : Fin d, A k (idx k) t := by
  simp [cpEval, Matrix.outerProd_apply]

/-- Squared-residual CP objective `(1 / 2) * ‖T - cpEval A‖_F^2`. -/
noncomputable def cpObjective {d r : ℕ} {s : Fin d → ℕ} (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.frobeniusNorm (T - cpEval A) ^ 2
/-- Unapplied definitional expansion of `cpObjective`. -/
theorem cpObjective_def {d r : ℕ} {s : Fin d → ℕ} :
    cpObjective (d := d) (r := r) (s := s) =
      fun T A ↦ (1 / 2 : ℝ) * Matrix.frobeniusNorm (T - cpEval A) ^ 2 := by rfl
/-- Evaluation formula for `cpObjective`. -/
@[simp, grind =] theorem cpObjective_apply {d r : ℕ} {s : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) :
    cpObjective T A = (1 / 2 : ℝ) * Matrix.frobeniusNorm (T - cpEval A) ^ 2 := by rfl

/-- Complementary Khatri-Rao design matrix `P^{(n)} = ⨀_{j ≠ n} A^{(j)}` for mode-`n` CP-ALS. -/
def cpModeDesign {d r : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) :
    Matrix ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) (Fin r) ℝ :=
  Matrix.piKhatriRao (fun j : {j : Fin d // j ≠ n} ↦ A j.1)
/-- Definitional expansion of `cpModeDesign`. -/
theorem cpModeDesign_def {d r : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) :
    cpModeDesign n A = Matrix.piKhatriRao (fun j : {j : Fin d // j ≠ n} ↦ A j.1) := by rfl
/-- Entrywise formula for `cpModeDesign`. -/
@[simp, grind =] theorem cpModeDesign_apply {d r : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ)
    (row : (j : {j : Fin d // j ≠ n}) → Fin (s j.1)) (t : Fin r) :
    cpModeDesign n A row t = ∏ j : {j : Fin d // j ≠ n}, A j.1 (row j) t :=
  Matrix.piKhatriRao_apply _ row t

/-- Mode-`n` matricization of a CP tensor factors as `A n * (cpModeDesign n A)ᵀ`. -/
@[simp, grind =] theorem modeUnfold_cpEval {d r : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) :
    Matrix.modeUnfold n (cpEval A) = A n * (cpModeDesign n A)ᵀ := by
  ext i row
  simp only [Matrix.modeUnfold_apply, cpEval_apply, Matrix.mul_apply, Matrix.transpose_apply,
    cpModeDesign_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ n]; simp only [dite_true]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp [j.2]

/-- Exact reformulation of `cpObjective` as the mode-`n` Khatri-Rao linear least-squares
subproblem `(1 / 2) * ‖P^{(n)} * Anᵀ - T_{(n)}ᵀ‖_F^2`. -/
theorem cpObjective_eq_modeSubproblem {d r : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ)
    (An : Matrix (Fin (s n)) (Fin r) ℝ) :
    cpObjective T (Function.update A n An) =
      (1 / 2 : ℝ) * ‖cpModeDesign n A * Anᵀ - (Matrix.modeUnfold n T)ᵀ‖ ^ 2 := by
  rw [cpObjective_apply, ← frobenius_norm_sq_transpose_modeUnfold n]
  have hdes : cpModeDesign n (Function.update A n An) = cpModeDesign n A := by
    ext row t; rw [cpModeDesign_apply, cpModeDesign_apply]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [Function.update_of_ne j.2]
  have hsub : ∀ X Y : ((k : Fin d) → Fin (s k)) → ℝ,
      (Matrix.modeUnfold n (X - Y))ᵀ = (Matrix.modeUnfold n X)ᵀ - (Matrix.modeUnfold n Y)ᵀ := by
    intro X Y; ext row i; simp [Matrix.modeUnfold_apply]
  rw [hsub T _, modeUnfold_cpEval, Function.update_self, hdes, Matrix.transpose_mul,
    Matrix.transpose_transpose, norm_sub_rev]

/-- Minimum-norm least-squares mode-`n` CP-ALS update `((P^{(n)})⁺ * T_{(n)}ᵀ)ᵀ`. -/
noncomputable def cpALSUpdate {d r : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) :
    Matrix (Fin (s n)) (Fin r) ℝ :=
  ((cpModeDesign n A).pinv * (Matrix.modeUnfold n T)ᵀ)ᵀ
/-- Definitional expansion of `cpALSUpdate`. -/
theorem cpALSUpdate_def {d r : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) :
    cpALSUpdate n T A = ((cpModeDesign n A).pinv * (Matrix.modeUnfold n T)ᵀ)ᵀ := by rfl
/-- `(cpALSUpdate n T A)ᵀ` solves the mode-`n` CP-ALS matrix least-squares subproblem. -/
theorem isMatrixLeastSquaresSol_cpALSUpdate {d r : ℕ} {s : Fin d → ℕ} (n : Fin d)
    (T : ((k : Fin d) → Fin (s k)) → ℝ) (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) :
    (cpModeDesign n A).IsMatrixLeastSquaresSol (Matrix.modeUnfold n T)ᵀ (cpALSUpdate n T A)ᵀ := by
  rw [cpALSUpdate_def, Matrix.transpose_transpose]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul _ _

/-- CP-ALS run for `numSweeps` sweeps of sequential mode updates `0, …, d - 1` from `A₀`. -/
noncomputable def cpALS {d r : ℕ} {s : Fin d → ℕ} (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (A₀ : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) (numSweeps : ℕ) :
    (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ :=
  (fun A ↦ (List.finRange d).foldl (fun cur n ↦ Function.update cur n (cpALSUpdate n T cur)) A)^[
    numSweeps] A₀
/-- Definitional expansion of `cpALS`. -/
theorem cpALS_def {d r : ℕ} {s : Fin d → ℕ} (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (A₀ : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ) (numSweeps : ℕ) :
    cpALS T A₀ numSweeps = (fun A ↦ (List.finRange d).foldl
      (fun cur n ↦ Function.update cur n (cpALSUpdate n T cur)) A)^[numSweeps] A₀ := by rfl

/-- CP-Sketch-Tucker factor lift mapping Tucker factors `B` and core CP factors `A` to
`fun k ↦ B k * A k`. -/
def cpSketchTuckerFactors {d r : ℕ} {s R : Fin d → ℕ}
    (B : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (A : (k : Fin d) → Matrix (Fin (R k)) (Fin r) ℝ) :
    (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ := fun k ↦ B k * A k
/-- Definitional expansion of `cpSketchTuckerFactors`. -/
theorem cpSketchTuckerFactors_def {d r : ℕ} {s R : Fin d → ℕ}
    (B : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (A : (k : Fin d) → Matrix (Fin (R k)) (Fin r) ℝ) :
    cpSketchTuckerFactors B A = fun k ↦ B k * A k := by rfl
/-- Modewise evaluation of `cpSketchTuckerFactors`. -/
@[simp, grind =] theorem cpSketchTuckerFactors_apply {d r : ℕ} {s R : Fin d → ℕ}
    (B : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (A : (k : Fin d) → Matrix (Fin (R k)) (Fin r) ℝ) (k : Fin d) :
    cpSketchTuckerFactors B A k = B k * A k := by rfl

/-- Contracting `cpEval A` along every mode with `B` gives `cpEval (cpSketchTuckerFactors B A)`. -/
theorem multilinearContract_cpFactors {d r : ℕ} {s R : Fin d → ℕ}
    (B : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (A : (k : Fin d) → Matrix (Fin (R k)) (Fin r) ℝ) :
    Matrix.multilinearContract B (cpEval A) = cpEval (cpSketchTuckerFactors B A) := by
  ext idx
  simp only [Matrix.multilinearContract_apply, cpEval_apply, cpSketchTuckerFactors_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine (Finset.sum_congr rfl fun x _ ↦ Finset.prod_mul_distrib.symm).trans ?_
  refine (Fintype.prod_sum (fun k r ↦ B k (idx k) r * A k r t)).symm.trans ?_
  exact Finset.prod_congr rfl fun k _ ↦ Matrix.mul_apply.symm

private theorem modeEndo_eq_self_of_mul_modeUnfold {d : ℕ} {s : Fin d → ℕ} (k : Fin d)
    {P : Matrix (Fin (s k)) (Fin (s k)) ℝ} {X : ((j : Fin d) → Fin (s j)) → ℝ}
    (hP : P * Matrix.modeUnfold k X = Matrix.modeUnfold k X) :
    Matrix.modeEndo k P X = X := by
  ext idx; rw [Matrix.modeEndo_apply]
  let rest : (j : {j : Fin d // j ≠ k}) → Fin (s j.1) := fun j ↦ idx j.1
  have hentry : ∀ a : Fin (s k), X (Function.update idx k a) = Matrix.modeUnfold k X a rest := by
    intro a; rw [Matrix.modeUnfold_apply]; refine congrArg X (funext fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, rest]
  have hsum : (∑ a : Fin (s k), P (idx k) a * X (Function.update idx k a)) =
      (P * Matrix.modeUnfold k X) (idx k) rest := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (P (idx k) a * ·) (hentry a)
  rw [hsum, hP, ← hentry (idx k), Function.update_eq_self]

/-- Exact HOSVD Tucker compression of `T = cpEval A` when `r ≤ R n ≤ s n` for all `n`:
`hosvdInit R T` produces column-orthonormal factors `B` whose contracted core `C` reconstructs `T`
exactly, and any exact CP decomposition `cpEval A_core = C` lifts to `T`. -/
theorem hosvd_exact_of_cpEval {d r : ℕ} {s R : Fin d → ℕ}
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ)
    (hrR : ∀ n : Fin d, r ≤ R n) (hRs : ∀ n : Fin d, R n ≤ s n) :
    let B := hosvdInit R (cpEval A)
    let C := Matrix.multilinearContract (fun k ↦ (B k)ᵀ) (cpEval A)
    (∀ n : Fin d, (B n).IsOrthonormalCols) ∧ Matrix.multilinearContract B C = cpEval A ∧
    ∀ A_core : (k : Fin d) → Matrix (Fin (R k)) (Fin r) ℝ,
      cpEval A_core = C → cpEval (cpSketchTuckerFactors B A_core) = cpEval A := by
  intro B C
  have htop : ∀ n : Fin d, Matrix.IsTopLeftSingularBasis (Matrix.modeUnfold n (cpEval A))
      (R n) (B n) := fun n ↦ isTopLeftSingularBasis_leadingLeftSingularVectors _ (hRs n)
  have hB : ∀ n : Fin d, (B n).IsOrthonormalCols :=
    fun n ↦ (Matrix.isTopLeftSingularBasis_def _ _ _).mp (htop n) |>.1
  have hproj_mode : ∀ n : Fin d,
      B n * (B n)ᵀ * Matrix.modeUnfold n (cpEval A) = Matrix.modeUnfold n (cpEval A) := by
    intro n; refine proj_eq_of_isTopLeftSingularBasis_of_rank_le ?_ (htop n)
    rw [modeUnfold_cpEval]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width (A n)).trans (hrR n))
  have hrec : Matrix.multilinearContract B C = cpEval A := by
    rw [show Matrix.multilinearContract B C =
        Matrix.multilinearContract (fun k ↦ B k * (B k)ᵀ) (cpEval A) by
      dsimp only [C]; rw [Matrix.multilinearContract_multilinearContract]]
    have hsq := Matrix.sq_frobeniusNorm_sub_multilinearContract_proj_eq_sum hB (cpEval A)
    have hsum0 : (∑ k : Fin d, Matrix.frobeniusNorm
        (Matrix.multilinearContract (Matrix.prefixProjMatrix B k.1) (cpEval A) -
          Matrix.modeEndo k (B k * (B k)ᵀ)
            (Matrix.multilinearContract (Matrix.prefixProjMatrix B k.1) (cpEval A))) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hendo : Matrix.modeEndo k (B k * (B k)ᵀ)
          (Matrix.multilinearContract (Matrix.prefixProjMatrix B k.1) (cpEval A)) =
          Matrix.multilinearContract (Matrix.prefixProjMatrix B k.1) (cpEval A) := by
        apply modeEndo_eq_self_of_mul_modeUnfold
        rw [Matrix.modeUnfold_multilinearContract, Matrix.prefixProjMatrix_of_le B le_rfl,
          Matrix.one_mul, ← Matrix.mul_assoc, hproj_mode k]
      rw [hendo, sub_self, Matrix.frobeniusNorm_zero, zero_pow two_ne_zero]
    rw [hsum0, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def] at hsq
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun idx _ ↦ mul_self_nonneg _).mp hsq
    ext idx; exact (sub_eq_zero.mp (mul_self_eq_zero.mp (hall idx (Finset.mem_univ idx)))).symm
  exact ⟨hB, hrec, fun A_core hcore ↦ by rw [← multilinearContract_cpFactors, hcore, hrec]⟩

/-! ### 4. Randomized ALS Routines (`RSVD-LRLS`, `Init-RRF`, `Sketch-Tucker-ALS`) -/

/-- Randomized-SVD low-rank least-squares solver (`RSVD-LRLS`). -/
noncomputable def rsvdLRLS {m r s k : ℕ} (Z : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) (R : ℕ) (G : Matrix (Fin s) (Fin k) ℝ) :
    Matrix (Fin r) (Fin R) ℝ × Matrix (Fin s) (Fin R) ℝ :=
  let B : Matrix (Fin r) (Fin r) ℝ := (Zᵀ * Z)⁻¹
  let Q : Matrix (Fin r) (Fin (min r k)) ℝ := (Matrix.exists_real_rank_qr (B * Zᵀ * Y * G)).choose
  let svd := Matrix.canonicalFullSVD (Qᵀ * B * Zᵀ * Y)
  let U_R : Matrix (Fin (min r k)) (Fin R) ℝ :=
    Matrix.of fun i j ↦ if hj : j.1 < min r k then svd.U i ⟨j.1, hj⟩ else 0
  let sig_R : Matrix (Fin R) (Fin R) ℝ :=
    Matrix.diagonal fun j : Fin R ↦ if hj : j.1 < min (min r k) s then svd.s ⟨j.1, hj⟩ else 0
  let V_R : Matrix (Fin s) (Fin R) ℝ :=
    Matrix.of fun i j ↦ if hj : j.1 < s then svd.V i ⟨j.1, hj⟩ else 0
  (Q * U_R * sig_R, V_R)
/-- Definitional expansion of `rsvdLRLS`. -/
theorem rsvdLRLS_def {m r s k : ℕ} (Z : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ)
    (R : ℕ) (G : Matrix (Fin s) (Fin k) ℝ) : rsvdLRLS Z Y R G =
      let B : Matrix (Fin r) (Fin r) ℝ := (Zᵀ * Z)⁻¹
      let Q := (Matrix.exists_real_rank_qr (B * Zᵀ * Y * G)).choose
      let svd := Matrix.canonicalFullSVD (Qᵀ * B * Zᵀ * Y)
      (Q * Matrix.of (fun i j ↦ if hj : j.1 < min r k then svd.U i ⟨j.1, hj⟩ else 0) *
        Matrix.diagonal (fun j : Fin R ↦
          if hj : j.1 < min (min r k) s then svd.s ⟨j.1, hj⟩ else 0),
        Matrix.of fun i j ↦ if hj : j.1 < s then svd.V i ⟨j.1, hj⟩ else 0) := by rfl

/-- Randomized range finder initialization (`Init-RRF`). -/
noncomputable def initRRF {n k : ℕ} {α : Type*} [Fintype α]
    (M : Matrix (Fin n) α ℝ) (R : ℕ) (S : Matrix α (Fin k) ℝ) : Matrix (Fin n) (Fin R) ℝ :=
  leadingLeftSingularVectors (M * S) R
/-- Definitional expansion of `initRRF`. -/
theorem initRRF_def {n k : ℕ} {α : Type*} [Fintype α]
    (M : Matrix (Fin n) α ℝ) (R : ℕ) (S : Matrix α (Fin k) ℝ) :
    initRRF M R S = leadingLeftSingularVectors (M * S) R := by rfl

/-- Sketched ALS procedure for Tucker decomposition (`Sketch-Tucker-ALS`). -/
noncomputable def sketchTuckerALS {d numSweeps : ℕ} {s R m k_init k_rsvd : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (S_init : (n : Fin d) → Matrix ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) (Fin (k_init n)) ℝ)
    (S_sketch : Fin numSweeps → (n : Fin d) →
      Matrix (Fin (m n)) ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) ℝ)
    (G_rsvd : Fin numSweeps → (n : Fin d) → Matrix (Fin (s n)) (Fin (k_rsvd n)) ℝ) :
    Matrix.TuckerDecomp d s R ℝ :=
  let A₀ : (n : Fin d) → Matrix (Fin (s n)) (Fin (R n)) ℝ :=
    fun n ↦ if 0 < n.1 then initRRF (Matrix.modeUnfold n T) (R n) (S_init n) else 0
  (List.finRange numSweeps).foldl (fun (state : Matrix.TuckerDecomp d s R ℝ) (sw : Fin numSweeps) ↦
    (List.finRange d).foldl (fun (cur : Matrix.TuckerDecomp d s R ℝ) (n : Fin d) ↦
      let e := Fintype.equivFin ((j : {j : Fin d // j ≠ n}) → Fin (R j.1))
      let Z := (S_sketch sw n * compModeKronOp n cur.factors).submatrix id e.symm
      let res := rsvdLRLS Z (S_sketch sw n * (Matrix.modeUnfold n T)ᵀ) (R n) (G_rsvd sw n)
      ⟨fun idx ↦ res.1 (e (fun j ↦ idx j.1)) (idx n), Function.update cur.factors n res.2⟩) state)
    ⟨0, A₀⟩
/-- Definitional expansion of `sketchTuckerALS`. -/
theorem sketchTuckerALS_def {d numSweeps : ℕ} {s R m k_init k_rsvd : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (S_init : (n : Fin d) → Matrix ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) (Fin (k_init n)) ℝ)
    (S_sketch : Fin numSweeps → (n : Fin d) →
      Matrix (Fin (m n)) ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) ℝ)
    (G_rsvd : Fin numSweeps → (n : Fin d) → Matrix (Fin (s n)) (Fin (k_rsvd n)) ℝ) :
    sketchTuckerALS T S_init S_sketch G_rsvd =
      let A₀ : (n : Fin d) → Matrix (Fin (s n)) (Fin (R n)) ℝ :=
        fun n ↦ if 0 < n.1 then initRRF (Matrix.modeUnfold n T) (R n) (S_init n) else 0
      (List.finRange numSweeps).foldl
        (fun (state : Matrix.TuckerDecomp d s R ℝ) (sw : Fin numSweeps) ↦
          (List.finRange d).foldl (fun (cur : Matrix.TuckerDecomp d s R ℝ) (n : Fin d) ↦
            let e := Fintype.equivFin ((j : {j : Fin d // j ≠ n}) → Fin (R j.1))
            let Z := (S_sketch sw n * compModeKronOp n cur.factors).submatrix id e.symm
            let res := rsvdLRLS Z (S_sketch sw n * (Matrix.modeUnfold n T)ᵀ) (R n) (G_rsvd sw n)
            ⟨fun idx ↦ res.1 (e (fun j ↦ idx j.1)) (idx n), Function.update cur.factors n res.2⟩)
            state) ⟨0, A₀⟩ := by rfl

/-- Sketched Tucker-accelerated CP decomposition (`CP-Sketch-Tucker`). -/
noncomputable def cpSketchTucker {d r numTuckerSweeps : ℕ} {s R m k_init k_rsvd : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (S_init : (n : Fin d) → Matrix ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) (Fin (k_init n)) ℝ)
    (S_sketch : Fin numTuckerSweeps → (n : Fin d) →
      Matrix (Fin (m n)) ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) ℝ)
    (G_rsvd : Fin numTuckerSweeps → (n : Fin d) → Matrix (Fin (s n)) (Fin (k_rsvd n)) ℝ)
    (A_core₀ : (k : Fin d) → Matrix (Fin (R k)) (Fin r) ℝ) (numCPSweeps : ℕ) :
    (k : Fin d) → Matrix (Fin (s k)) (Fin r) ℝ :=
  let tucker := sketchTuckerALS T S_init S_sketch G_rsvd
  cpSketchTuckerFactors tucker.factors (cpALS tucker.core A_core₀ numCPSweeps)
/-- Definitional expansion of `cpSketchTucker`. -/
theorem cpSketchTucker_def {d r numTuckerSweeps : ℕ} {s R m k_init k_rsvd : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (S_init : (n : Fin d) → Matrix ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) (Fin (k_init n)) ℝ)
    (S_sketch : Fin numTuckerSweeps → (n : Fin d) →
      Matrix (Fin (m n)) ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) ℝ)
    (G_rsvd : Fin numTuckerSweeps → (n : Fin d) → Matrix (Fin (s n)) (Fin (k_rsvd n)) ℝ)
    (A_core₀ : (k : Fin d) → Matrix (Fin (R k)) (Fin r) ℝ) (numCPSweeps : ℕ) :
    cpSketchTucker T S_init S_sketch G_rsvd A_core₀ numCPSweeps =
      let tucker := sketchTuckerALS T S_init S_sketch G_rsvd
      cpSketchTuckerFactors tucker.factors (cpALS tucker.core A_core₀ numCPSweeps) := by rfl
/-- Modewise evaluation of `cpSketchTucker`. -/
@[simp, grind =] theorem cpSketchTucker_apply {d r numTuckerSweeps : ℕ}
    {s R m k_init k_rsvd : Fin d → ℕ} (T : ((k : Fin d) → Fin (s k)) → ℝ)
    (S_init : (n : Fin d) → Matrix ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) (Fin (k_init n)) ℝ)
    (S_sketch : Fin numTuckerSweeps → (n : Fin d) →
      Matrix (Fin (m n)) ((j : {j : Fin d // j ≠ n}) → Fin (s j.1)) ℝ)
    (G_rsvd : Fin numTuckerSweeps → (n : Fin d) → Matrix (Fin (s n)) (Fin (k_rsvd n)) ℝ)
    (A_core₀ : (k : Fin d) → Matrix (Fin (R k)) (Fin r) ℝ) (numCPSweeps : ℕ) (k : Fin d) :
    cpSketchTucker T S_init S_sketch G_rsvd A_core₀ numCPSweeps k =
      (sketchTuckerALS T S_init S_sketch G_rsvd).factors k *
        cpALS (sketchTuckerALS T S_init S_sketch G_rsvd).core A_core₀ numCPSweeps k := by rfl

/-! ### 5. Orthogonal Column-Space Projector (`colSpaceProjector`) -/

/-- Orthogonal projector `P * P.pinv` onto the column space of `P : Matrix α β ℝ`. -/
noncomputable def colSpaceProjector {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) : Matrix α α ℝ := P * P.pinv
/-- Definitional expansion of `colSpaceProjector`. -/
theorem colSpaceProjector_def {α β : Type*} [Fintype α] [Fintype β] (P : Matrix α β ℝ) :
    colSpaceProjector P = P * P.pinv := by rfl
/-- Entrywise evaluation of `colSpaceProjector`. -/
@[simp, grind =] theorem colSpaceProjector_apply {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) (i j : α) : colSpaceProjector P i j = (P * P.pinv) i j := by rfl
/-- `colSpaceProjector P` fixes every column of `P`: `colSpaceProjector P * P = P`. -/
@[simp] theorem colSpaceProjector_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) : colSpaceProjector P * P = P := by
  rw [colSpaceProjector_def, Matrix.mul_pinv_mul_self]
/-- `colSpaceProjector P` is symmetric over `ℝ`: `(colSpaceProjector P)ᵀ = colSpaceProjector P`. -/
@[simp] theorem colSpaceProjector_transpose {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) : (colSpaceProjector P)ᵀ = colSpaceProjector P := by
  have hconj : (P * P.pinv)ᵀ = (P * P.pinv)ᴴ := by ext i j; simp
  rw [colSpaceProjector_def, hconj, (Matrix.isHermitian_mul_pinv P).eq]
/-- `colSpaceProjector P` is idempotent. -/
@[simp] theorem colSpaceProjector_mul_colSpaceProjector {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α β ℝ) : colSpaceProjector P * colSpaceProjector P = colSpaceProjector P := by
  rw [colSpaceProjector_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- For any column-orthonormal basis `Q` of `LinearMap.range P.toEuclideanLin`,
`colSpaceProjector P = Q * Qᵀ`. -/
theorem colSpaceProjector_eq_mul_transpose_of_orthonormal_basis {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {P : Matrix α β ℝ} {Q : Matrix α γ ℝ} (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q.toEuclideanLin) :
    colSpaceProjector P = Q * Qᵀ := by
  classical
  apply Matrix.toEuclideanLin.injective; ext x i
  obtain ⟨y, hy, z, hz, rfl⟩ := (LinearMap.range P.toEuclideanLin).exists_add_mem_mem_orthogonal x
  have hPy : (colSpaceProjector P).toEuclideanLin y = y := by
    rcases hy with ⟨v, rfl⟩
    exact WithLp.ofLp_injective 2 (by
      have hmul := congrArg (fun M ↦ M *ᵥ v.ofLp) (colSpaceProjector_mul_self P)
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hmul)
  have hPz : (colSpaceProjector P).toEuclideanLin z = 0 := by
    have hPtz : Pᵀ.toEuclideanLin z = 0 := ext_inner_left ℝ fun v ↦ by
      have hconj : Pᵀ = Pᴴ := by ext a b; simp
      rw [inner_zero_right, hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hz _ ⟨v, rfl⟩
    rw [show colSpaceProjector P = P.pinvᵀ * Pᵀ by
      rw [← colSpaceProjector_transpose P, colSpaceProjector_def, Matrix.transpose_mul]]
    exact WithLp.ofLp_injective 2 (by
      have hz0 : Pᵀ *ᵥ z.ofLp = 0 := congrArg WithLp.ofLp hPtz
      change (P.pinvᵀ * Pᵀ) *ᵥ z.ofLp = 0; rw [← Matrix.mulVec_mulVec, hz0, Matrix.mulVec_zero])
  have hQy : (Q * Qᵀ).toEuclideanLin y = y :=
    (ContinuousLinearMap.ext_iff.mp hQ.toEuclideanLin_mul_transpose_eq_starProjection y).trans
      (Submodule.starProjection_eq_self_iff.mpr (hrange ▸ hy))
  have hQz : (Q * Qᵀ).toEuclideanLin z = 0 := by
    have hQtz : Qᵀ.toEuclideanLin z = 0 := ext_inner_left ℝ fun v ↦ by
      have hconj : Qᵀ = Qᴴ := by ext a b; simp
      rw [inner_zero_right, hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, real_inner_comm]
      have hzQ : z ∈ (LinearMap.range Q.toEuclideanLin)ᗮ := hrange ▸ hz
      exact (Submodule.mem_orthogonal' _ _).mp hzQ _ ⟨v, rfl⟩
    exact WithLp.ofLp_injective 2 (by
      have hz0 : Qᵀ *ᵥ z.ofLp = 0 := congrArg WithLp.ofLp hQtz
      change (Q * Qᵀ) *ᵥ z.ofLp = 0; rw [← Matrix.mulVec_mulVec, hz0, Matrix.mulVec_zero])
  rw [map_add, map_add, hPy, hPz, hQy, hQz]

end Papers.arxiv_2104_01101
