module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navneet Garg, Tharmalingam Ratnarajah,
   "Low-complexity Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge
   Caching", arXiv:2101.12146 (v3), https://arxiv.org/abs/2101.12146. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2101_12146.CircularUnfolding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified Frank-Wolfe Subproblems and Block-Diagonal SVD Factor Updates

Modified Frank-Wolfe subproblems for Tensor-Ring (TR) latent nuclear norm completion from Navneet
Garg and Tharmalingam Ratnarajah, *"Low-complexity Rank-Efficient Tensor Completion For Prediction
And Online Wireless Edge Caching"* (`arXiv:2101.12146v3`), proved under standard Lean axioms on
canonical `PaperLib` matrix SVD, nuclear-norm, and multiway Frobenius carriers.

## Main declarations
* `maxSingularValue`, `unfoldMaxSingularValue`, `IsMaxSingularValueMode`, `rankOneFWDirection`,
  `abs_frobeniusInner_le_trLatentNuclearNorm_mul_sup`, `truncatedSVD`, `truncatedSingularSum`,
  `ones_mul_diagonal_mul_ones_eq_sum`, `multiRankFWMatrix`, `multiRankFWDirection`,
  `IsMinDimUnfoldMode`, `sq_frobeniusNorm_le_min_dim_mul_sq_unfoldMaxSingularValue`,
  `exists_fourthOrder_minDimMode_not_maxSingularValue`, `lineSearchQuadA`, `lineSearchQuadB`,
  `exactLineSearchStep`, `appendCompactSVD`, `updateModeCompactSVD`, `ModeFactorFamily`,
  `evalModeFactorFamily`, `updateModeFactorFamily`, `availableModeRank`.

## Source correspondence
* Section III.A.1–III.A.3 (`newfile4TNSEreject.tex`, lines 589–714, Eqs. (12)–(18)):
  `maxSingularValue`–`availableModeRank_eq_zero_iff`.

## Formalization Notes
* Section III.A.1 Remark (`arXiv:2101.12146v3`, lines 636–645, Eq. (14)): minimum-dimension modes
  maximize the worst-case bound `sq_frobeniusNorm_le_min_dim_mul_sq_unfoldMaxSingularValue`, while
  `exists_fourthOrder_minDimMode_not_maxSingularValue` gives a nonzero nonnegative tensor on
  $I = (4, 4, 2, 2)$, $d = 1$ with min-dim $\sigma_{\max} = 1 < \sqrt{2} =
  \sigma_{\max}(\mathcal{X}_{(0,1)})$.
-/

public section
namespace Papers.arxiv_2101_12146
open scoped BigOperators Matrix InnerProductSpace

/-! ### Section III.A.1: Dominant Singular Value, TR-Norm Duality, and FW Directions -/
/-- Smaller dimension $\min\{\bar{I}_k, \bar{J}_k\}$ of the mode-`k`, shift-`d` unfolding. -/
abbrev circularMinDim {N} (I : Fin N → ℕ) (k : Fin N) {d} (hd : d ≤ N) : ℕ :=
  min (circularRowDim I k hd) (circularColDim I k hd)
/-- Compact SVD of inner rank `q` on the mode-`k`, shift-`d` circular unfolding dimensions. -/
abbrev CircularModeSVD {N} (I : Fin N → ℕ) (k : Fin N) {d} (hd : d ≤ N) (q : ℕ) : Type :=
  Matrix.CompactSVD (circularRowDim I k hd) (circularColDim I k hd) q
/-- Dominant singular value $\sigma_{\max}(\mathbf{A})$ defined as the Euclidean operator norm. -/
noncomputable def maxSingularValue {m n} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖
theorem maxSingularValue_def {m n} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxSingularValue A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by rfl
@[simp, grind =] theorem maxSingularValue_zero {m n} :
    maxSingularValue (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [maxSingularValue_def]
theorem maxSingularValue_nonneg {m n} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ maxSingularValue A :=
  by exact norm_nonneg _
/-- Leading singular value characterization of `maxSingularValue` for any ordered thin SVD. -/
theorem maxSingularValue_eq_of_isOrderedThinSVD {m n} {D : Matrix.CompactSVD m n (min m n)}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD A) (h0 : 0 < min m n) :
    maxSingularValue A = D.s ⟨0, h0⟩ := by
  rw [maxSingularValue_def, hD.singularValues_zero_eq_l2_opNorm h0]
theorem maxSingularValue_eq_canonicalThinSVD_zero {m n} (A : Matrix (Fin m) (Fin n) ℝ)
    (h0 : 0 < min m n) : maxSingularValue A = (Matrix.canonicalThinSVD A).s ⟨0, h0⟩ :=
  maxSingularValue_eq_of_isOrderedThinSVD (Matrix.isOrderedThinSVD_canonicalThinSVD A) h0
private lemma norm_toLp_eq_one_of_dotProduct_self {p} {u : Fin p → ℝ} (hu : u ⬝ᵥ u = 1) :
    ‖WithLp.toLp 2 u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simpa only [RCLike.inner_apply, conj_trivial, dotProduct, one_pow] using hu
private lemma frobeniusBilin_vecMulVec_left {m n} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobeniusBilin (Fin m) (Fin n) (Matrix.vecMulVec u v) A = u ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.frobeniusBilin_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
section ModeSelection
variable {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)
/-- Dominant singular value $\sigma_{\max}(\mathcal{G}_{(k,d)})$ of a circular unfolding. -/
noncomputable def unfoldMaxSingularValue (G : OrderTensor I) (k : Fin N) : ℝ :=
  maxSingularValue (circularUnfold hd k G)
theorem unfoldMaxSingularValue_def (G : OrderTensor I) (k : Fin N) :
    unfoldMaxSingularValue hd G k = maxSingularValue (circularUnfold hd k G) := by rfl
theorem unfoldMaxSingularValue_nonneg (G : OrderTensor I) (k : Fin N) :
    0 ≤ unfoldMaxSingularValue hd G k := by exact maxSingularValue_nonneg _
/-- Predicate asserting that `kStar ∈ active` maximizes `unfoldMaxSingularValue` over `active`. -/
def IsMaxSingularValueMode (active : Finset (Fin N)) (G : OrderTensor I) (kStar : Fin N) : Prop :=
  kStar ∈ active ∧ ∀ k ∈ active, unfoldMaxSingularValue hd G k ≤ unfoldMaxSingularValue hd G kStar
theorem isMaxSingularValueMode_def (active) (G : OrderTensor I) (kStar) :
    IsMaxSingularValueMode hd active G kStar = (kStar ∈ active ∧
      ∀ k ∈ active, unfoldMaxSingularValue hd G k ≤ unfoldMaxSingularValue hd G kStar) := by rfl
@[simp, grind =] theorem isMaxSingularValueMode_iff (active) (G : OrderTensor I) (kStar) :
    IsMaxSingularValueMode hd active G kStar ↔ kStar ∈ active ∧
      ∀ k ∈ active, unfoldMaxSingularValue hd G k ≤ unfoldMaxSingularValue hd G kStar := by rfl
/-- Existence of a mode in any nonempty active set maximizing `unfoldMaxSingularValue`. -/
theorem exists_isMaxSingularValueMode {active : Finset (Fin N)} (h : active.Nonempty)
    (G : OrderTensor I) : ∃ kStar, IsMaxSingularValueMode hd active G kStar := by
  simpa [isMaxSingularValueMode_iff] using Finset.exists_max_image active _ h
private lemma abs_frobeniusInner_le_mul_trDecompositionCost {S G : OrderTensor I}
    {Scomp : Fin N → OrderTensor I} (hS : IsTensorSumDecomposition S Scomp) {M : ℝ}
    (hM : ∀ k : Fin N, unfoldMaxSingularValue hd G k ≤ M) :
    |Matrix.frobeniusInner S G| ≤ M * trDecompositionCost hd Scomp := by
  rw [isTensorSumDecomposition_iff] at hS
  have hsum : Matrix.frobeniusInner S G = ∑ k : Fin N, Matrix.frobeniusInner (Scomp k) G := by
    rw [← hS, Matrix.frobeniusInner_def]; simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Matrix.frobeniusInner_def ..).symm
  rw [hsum, trDecompositionCost_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  open scoped Matrix.Norms.L2Operator in
  have hpair : |Matrix.frobeniusInner (Scomp k) G| ≤
      unfoldMaxSingularValue hd G k * Matrix.nuclearNorm (circularUnfold hd k (Scomp k)) := by
    rw [Matrix.frobeniusInner_comm, ← frobeniusBilin_circularUnfold hd k,
      Matrix.frobeniusBilin_eq_trace_transpose_mul]
    simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, unfoldMaxSingularValue_def,
      maxSingularValue_def] using Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm
        (circularUnfold hd k G) (circularUnfold hd k (Scomp k))
  exact hpair.trans (mul_le_mul_of_nonneg_right (hM k) (Matrix.nuclearNorm_nonneg _))
/-- Dual Holder bound pairing `trLatentNuclearNorm` with the maximum mode singular value. -/
theorem abs_frobeniusInner_le_trLatentNuclearNorm_mul_sup [NeZero N] (S G : OrderTensor I)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k : Fin N, unfoldMaxSingularValue hd G k ≤ M) :
    |Matrix.frobeniusInner S G| ≤ M * trLatentNuclearNorm hd S := by
  rcases eq_or_lt_of_le hM0 with rfl | hMpos
  · simpa using abs_frobeniusInner_le_mul_trDecompositionCost hd
      (isTensorSumDecomposition_single 0 S) hM
  · rw [← div_le_iff₀' hMpos, trLatentNuclearNorm_def]
    refine le_csInf (nonempty_trDecompositionCost_set hd S) fun v ⟨Scomp, hS, hv⟩ ↦ ?_
    rw [hv, div_le_iff₀' hMpos]; exact abs_frobeniusInner_le_mul_trDecompositionCost hd hS hM
theorem frobeniusInner_le_beta_mul_unfoldMaxSingularValue [NeZero N] {β : ℝ}
    {S G : OrderTensor I} (hS : IsFWConstraintFeasible hd β S) {kStar : Fin N}
    (hk : IsMaxSingularValueMode hd Finset.univ G kStar) :
    Matrix.frobeniusInner S G ≤ β * unfoldMaxSingularValue hd G kStar := by
  rw [isMaxSingularValueMode_iff] at hk
  have hsup := abs_frobeniusInner_le_trLatentNuclearNorm_mul_sup hd S G
    (unfoldMaxSingularValue_nonneg hd G kStar) fun k ↦ hk.2 k (Finset.mem_univ k)
  nlinarith [(isFWConstraintFeasible_iff hd β S).mp hS, le_abs_self (Matrix.frobeniusInner S G),
    unfoldMaxSingularValue_nonneg hd G kStar]
section RankOneDef
variable (k : Fin N) (β : ℝ) (D : CircularModeSVD I k hd (circularMinDim I k hd))
  (h0 : 0 < circularMinDim I k hd)
/-- Rank-one Frank-Wolfe direction folded from the leading singular-vector outer product. -/
def rankOneFWDirection : OrderTensor I :=
  circularFold hd k (β • Matrix.vecMulVec (fun i ↦ D.U i ⟨0, h0⟩) (fun j ↦ D.V j ⟨0, h0⟩))
theorem rankOneFWDirection_def : rankOneFWDirection hd k β D h0 = circularFold hd k
    (β • Matrix.vecMulVec (fun i ↦ D.U i ⟨0, h0⟩) (fun j ↦ D.V j ⟨0, h0⟩)) := by rfl
@[simp, grind =] theorem rankOneFWDirection_apply (idx : TensorIndex I) :
    rankOneFWDirection hd k β D h0 idx = β * (D.U (circularFlatIndexEquiv I k hd idx).1 ⟨0, h0⟩ *
      D.V (circularFlatIndexEquiv I k hd idx).2 ⟨0, h0⟩) := by
  simp [rankOneFWDirection_def, Matrix.vecMulVec_apply]
end RankOneDef
/-- Feasibility, Frobenius inner product, and global optimality of `rankOneFWDirection`. -/
theorem isFWConstraintFeasible_rankOneFWDirection (k : Fin N) {β : ℝ} (hβ : 0 ≤ β)
    {A : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ}
    {D : CircularModeSVD I k hd (circularMinDim I k hd)} (hD : D.IsCompactSVD A)
    (h0 : 0 < circularMinDim I k hd) :
    IsFWConstraintFeasible hd β (rankOneFWDirection hd k β D h0) := by
  rw [isFWConstraintFeasible_iff]
  refine (trLatentNuclearNorm_le_nuclearNorm_circularUnfold hd k _).trans ?_
  rw [rankOneFWDirection_def, circularUnfold_circularFold, Matrix.nuclearNorm_smul,
    Matrix.nuclearNorm_vecMulVec,
    norm_toLp_eq_one_of_dotProduct_self (by simpa using hD.dotProduct_col_U ⟨0, h0⟩ ⟨0, h0⟩),
    norm_toLp_eq_one_of_dotProduct_self (by simpa using hD.dotProduct_col_V ⟨0, h0⟩ ⟨0, h0⟩),
    abs_of_nonneg hβ, mul_one, mul_one]
theorem frobeniusInner_rankOneFWDirection (k : Fin N) (β : ℝ) {G : OrderTensor I}
    {D : CircularModeSVD I k hd (circularMinDim I k hd)}
    (hD : D.IsOrderedThinSVD (circularUnfold hd k G)) (h0 : 0 < circularMinDim I k hd) :
    Matrix.frobeniusInner (rankOneFWDirection hd k β D h0) G =
      β * unfoldMaxSingularValue hd G k := by
  have hC := ((Matrix.CompactSVD.isOrderedThinSVD_iff D _).mp hD).1
  rw [← frobeniusBilin_circularUnfold hd k, rankOneFWDirection_def, circularUnfold_circularFold,
    LinearMap.map_smul₂, smul_eq_mul, frobeniusBilin_vecMulVec_left, hC.mulVec_col_V ⟨0, h0⟩,
    dotProduct_smul, smul_eq_mul, show (fun i ↦ D.U i ⟨0, h0⟩) ⬝ᵥ (fun i ↦ D.U i ⟨0, h0⟩) = 1
      by simpa using hC.dotProduct_col_U ⟨0, h0⟩ ⟨0, h0⟩,
    mul_one, unfoldMaxSingularValue_def, maxSingularValue_eq_of_isOrderedThinSVD hD h0]
theorem frobeniusInner_le_rankOneFWDirection [NeZero N] {β : ℝ} (hβ : 0 ≤ β) {G : OrderTensor I}
    {kStar : Fin N} (hk : IsMaxSingularValueMode hd Finset.univ G kStar)
    {D : CircularModeSVD I kStar hd (circularMinDim I kStar hd)}
    (hD : D.IsOrderedThinSVD (circularUnfold hd kStar G)) (h0 : 0 < circularMinDim I kStar hd) :
    IsFWConstraintFeasible hd β (rankOneFWDirection hd kStar β D h0) ∧
      ∀ S : OrderTensor I, IsFWConstraintFeasible hd β S →
        Matrix.frobeniusInner S G ≤
          Matrix.frobeniusInner (rankOneFWDirection hd kStar β D h0) G :=
  ⟨isFWConstraintFeasible_rankOneFWDirection hd kStar hβ
    (((Matrix.CompactSVD.isOrderedThinSVD_iff D _).mp hD).1) h0, fun _ hS ↦ by
    rw [frobeniusInner_rankOneFWDirection hd kStar β hD h0]
    exact frobeniusInner_le_beta_mul_unfoldMaxSingularValue hd hS hk⟩
end ModeSelection
/-! ### Multi-Rank Truncated SVD Direction -/
section TruncatedMatrix
variable {m n q r : ℕ}
section TruncatedDefs
variable (β : ℝ) (D : Matrix.CompactSVD m n q) (hr : r ≤ q)
/-- Rank-`r` prefix truncation of a compact SVD `D` of inner rank `q` (`r ≤ q`). -/
def truncatedSVD : Matrix.CompactSVD m n r :=
  ⟨D.U.submatrix id (Fin.castLE hr), fun i ↦ D.s (Fin.castLE hr i),
    D.V.submatrix id (Fin.castLE hr)⟩
theorem truncatedSVD_def : truncatedSVD D hr = ⟨D.U.submatrix id (Fin.castLE hr),
    fun i ↦ D.s (Fin.castLE hr i), D.V.submatrix id (Fin.castLE hr)⟩ := by rfl
@[simp, grind =] theorem truncatedSVD_U :
    (truncatedSVD D hr).U = D.U.submatrix id (Fin.castLE hr) := by rfl
@[simp, grind =] theorem truncatedSVD_s :
    (truncatedSVD D hr).s = fun i ↦ D.s (Fin.castLE hr i) := by rfl
@[simp, grind =] theorem truncatedSVD_V :
    (truncatedSVD D hr).V = D.V.submatrix id (Fin.castLE hr) := by rfl
/-- Sum $\sum_{i < r} \tilde{\sigma}_i$ of the first `r` singular values of `D`. -/
def truncatedSingularSum (D : Matrix.CompactSVD m n q) {r : ℕ} (hr : r ≤ q) : ℝ :=
  ∑ i : Fin r, D.s (Fin.castLE hr i)
theorem truncatedSingularSum_def (D : Matrix.CompactSVD m n q) {r : ℕ} (hr : r ≤ q) :
    truncatedSingularSum D hr = ∑ i : Fin r, D.s (Fin.castLE hr i) := by rfl
/-- Multi-rank Frank-Wolfe direction matrix normalized by `truncatedSingularSum D hr`. -/
noncomputable def multiRankFWMatrix : Matrix (Fin m) (Fin n) ℝ :=
  (β / truncatedSingularSum D hr) • (truncatedSVD D hr).eval
theorem multiRankFWMatrix_def : multiRankFWMatrix β D hr =
    (β / truncatedSingularSum D hr) • (truncatedSVD D hr).eval := by rfl
@[simp, grind =] theorem multiRankFWMatrix_apply (i : Fin m) (j : Fin n) :
    multiRankFWMatrix β D hr i j =
      (β / truncatedSingularSum D hr) * (truncatedSVD D hr).eval i j := by rfl
theorem multiRankFWMatrix_eq_smul_one :
    multiRankFWMatrix β D hr = β • multiRankFWMatrix 1 D hr := by
  ext i j; simp [multiRankFWMatrix_apply, div_eq_mul_inv, mul_assoc]
end TruncatedDefs
/-- All-ones bilinear identity `(1_r ⬝ᵥ (diag σ *ᵥ 1_r)) = ∑ i, σ i`. -/
theorem ones_mul_diagonal_mul_ones_eq_sum (σ : Fin r → ℝ) :
    (fun _ : Fin r ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal σ *ᵥ fun _ ↦ 1) = ∑ i : Fin r, σ i := by
  simp [dotProduct, Matrix.mulVec_diagonal]
/-- Orthonormality and compact-SVD validity of `truncatedSVD D hr` on its evaluation matrix. -/
theorem isCompactSVD_truncatedSVD {D : Matrix.CompactSVD m n q} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (hr : r ≤ q) :
    (truncatedSVD D hr).IsCompactSVD (truncatedSVD D hr).eval := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D A).mp hD with ⟨hU, hV, hs, -⟩
  have hcol {p} {M : Matrix (Fin p) (Fin q) ℝ} (hM : Mᵀ * M = 1) :
      (M.submatrix id (Fin.castLE hr))ᵀ * M.submatrix id (Fin.castLE hr) = 1 := by
    ext x y; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      congrFun (congrFun hM (Fin.castLE hr x)) (Fin.castLE hr y)
  exact (Matrix.CompactSVD.isCompactSVD_iff _ _).mpr ⟨hcol hU, hcol hV, fun _ ↦ hs _, rfl⟩
theorem rank_multiRankFWMatrix_le (β : ℝ) (D : Matrix.CompactSVD m n q) (hr : r ≤ q) :
    (multiRankFWMatrix β D hr).rank ≤ r := by
  have heval : (truncatedSVD D hr).eval.rank ≤ r := by
    rw [Matrix.CompactSVD.eval_def]; exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin r))
  rw [multiRankFWMatrix_def]; by_cases hc : β / truncatedSingularSum D hr = 0
  · simp [hc]
  · rwa [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
/-- Exact nuclear norm `‖multiRankFWMatrix β D hr‖_* = β` when `0 < truncatedSingularSum D hr`. -/
theorem nuclearNorm_multiRankFWMatrix {β : ℝ} (hβ : 0 ≤ β) {D : Matrix.CompactSVD m n q}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) {hr : r ≤ q}
    (hpos : 0 < truncatedSingularSum D hr) :
    Matrix.nuclearNorm (multiRankFWMatrix β D hr) = β := by
  rw [multiRankFWMatrix_def, Matrix.nuclearNorm_smul,
    (isCompactSVD_truncatedSVD hD hr).nuclearNorm_eq, truncatedSVD_s, ← truncatedSingularSum_def,
    abs_of_nonneg (div_nonneg hβ hpos.le), div_mul_cancel₀ β hpos.ne']
theorem nuclearNorm_multiRankFWMatrix_le {β : ℝ} (hβ : 0 ≤ β) {D : Matrix.CompactSVD m n q}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hr : r ≤ q) :
    Matrix.nuclearNorm (multiRankFWMatrix β D hr) ≤ β := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D A).mp hD with ⟨-, -, hs, -⟩
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hs (Fin.castLE hr i)) with hzero | hpos
  · rw [multiRankFWMatrix_def, truncatedSingularSum_def, ← hzero, div_zero, zero_smul,
      Matrix.nuclearNorm_zero]; exact hβ
  · exact (nuclearNorm_multiRankFWMatrix hβ hD hpos).le
end TruncatedMatrix
section MultiRankDirection
variable {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) (k : Fin N)
/-- Multi-rank Frank-Wolfe direction tensor folded along mode `k` and shift `d`. -/
noncomputable def multiRankFWDirection (β : ℝ) {q r : ℕ} (D : CircularModeSVD I k hd q)
    (hr : r ≤ q) : OrderTensor I := circularFold hd k (multiRankFWMatrix β D hr)
theorem multiRankFWDirection_def (β : ℝ) {q r : ℕ} (D : CircularModeSVD I k hd q) (hr : r ≤ q) :
    multiRankFWDirection hd k β D hr = circularFold hd k (multiRankFWMatrix β D hr) := by rfl
@[simp, grind =] theorem multiRankFWDirection_apply (β : ℝ) {q r : ℕ}
    (D : CircularModeSVD I k hd q) (hr : r ≤ q) (idx : TensorIndex I) :
    multiRankFWDirection hd k β D hr idx = (β / truncatedSingularSum D hr) *
      (truncatedSVD D hr).eval (circularFlatIndexEquiv I k hd idx).1
        (circularFlatIndexEquiv I k hd idx).2 := by
  rw [multiRankFWDirection_def, circularFold_apply, multiRankFWMatrix_apply]
/-- Feasibility, Frobenius inner product, rank-`1` specialization, and `β`-scaling. -/
theorem isFWConstraintFeasible_multiRankFWDirection {β : ℝ} (hβ : 0 ≤ β) {q r : ℕ}
    {A : Matrix (Fin (circularRowDim I k hd)) (Fin (circularColDim I k hd)) ℝ}
    {D : CircularModeSVD I k hd q} (hD : D.IsCompactSVD A) (hr : r ≤ q) :
    IsFWConstraintFeasible hd β (multiRankFWDirection hd k β D hr) := by
  rw [isFWConstraintFeasible_iff, multiRankFWDirection_def]
  exact (trLatentNuclearNorm_le_nuclearNorm_circularUnfold hd k _).trans
    (by rw [circularUnfold_circularFold]; exact nuclearNorm_multiRankFWMatrix_le hβ hD hr)
theorem frobeniusInner_multiRankFWDirection (β : ℝ) {G : OrderTensor I} {q r : ℕ}
    {D : CircularModeSVD I k hd q} (hD : D.IsCompactSVD (circularUnfold hd k G)) (hr : r ≤ q) :
    Matrix.frobeniusInner (multiRankFWDirection hd k β D hr) G =
      β * (∑ i : Fin r, D.s (Fin.castLE hr i) ^ 2) / truncatedSingularSum D hr := by
  rw [← frobeniusBilin_circularUnfold hd k, multiRankFWDirection_def, circularUnfold_circularFold,
    multiRankFWMatrix_def, LinearMap.map_smul₂, smul_eq_mul,
    Matrix.CompactSVD.eval_eq_sum_vecMulVec, map_sum, LinearMap.sum_apply]
  have hsum : (∑ i : Fin r, Matrix.frobeniusBilin _ _ ((truncatedSVD D hr).s i •
      Matrix.vecMulVec (fun a ↦ (truncatedSVD D hr).U a i) (fun b ↦ (truncatedSVD D hr).V b i))
      (circularUnfold hd k G)) = ∑ i : Fin r, D.s (Fin.castLE hr i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      let j := Fin.castLE hr i
      rw [LinearMap.map_smul₂, smul_eq_mul, frobeniusBilin_vecMulVec_left]
      change D.s j * ((fun a ↦ D.U a j) ⬝ᵥ (circularUnfold hd k G *ᵥ fun b ↦ D.V b j)) = D.s j ^ 2
      rw [hD.mulVec_col_V j, dotProduct_smul, smul_eq_mul,
        show (fun a ↦ D.U a j) ⬝ᵥ (fun a ↦ D.U a j) = 1 by simpa using hD.dotProduct_col_U j j,
        mul_one, sq]
  rw [hsum]; ring
theorem frobeniusInner_multiRankFWDirection_pos {β : ℝ} (hβ : 0 < β) {G : OrderTensor I} {q r : ℕ}
    {D : CircularModeSVD I k hd q} (hD : D.IsCompactSVD (circularUnfold hd k G)) {hr : r ≤ q}
    (hpos : 0 < truncatedSingularSum D hr) :
    0 < Matrix.frobeniusInner (multiRankFWDirection hd k β D hr) G := by
  rw [frobeniusInner_multiRankFWDirection hd k β hD hr]
  have hex : ∃ i₀ : Fin r, D.s (Fin.castLE hr i₀) ≠ 0 := by
    by_contra hall; push Not at hall; simp [truncatedSingularSum_def, hall] at hpos
  obtain ⟨i₀, hi₀⟩ := hex
  have hle := Finset.single_le_sum (f := fun i : Fin r ↦ D.s (Fin.castLE hr i) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  exact div_pos (mul_pos hβ (lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) hle)) hpos
theorem multiRankFWDirection_one_eq_rankOneFWDirection (β : ℝ)
    (D : CircularModeSVD I k hd (circularMinDim I k hd)) (hr : 1 ≤ circularMinDim I k hd)
    (hs : 0 < D.s ⟨0, hr⟩) :
    multiRankFWDirection hd k β D hr = rankOneFWDirection hd k β D hr := by
  ext idx; rw [multiRankFWDirection_apply, rankOneFWDirection_apply, truncatedSingularSum_def,
    Fin.sum_univ_one, Matrix.CompactSVD.eval_apply, Fin.sum_univ_one]
  simp only [truncatedSVD_U, truncatedSVD_s, truncatedSVD_V, Matrix.submatrix_apply, id_eq]
  change (β / D.s ⟨0, hr⟩) * (D.U (circularFlatIndexEquiv I k hd idx).1 ⟨0, hr⟩ * D.s ⟨0, hr⟩ *
      D.V (circularFlatIndexEquiv I k hd idx).2 ⟨0, hr⟩) = _; field_simp [hs.ne']
theorem multiRankFWDirection_eq_smul_one (β : ℝ) {q r : ℕ} (D : CircularModeSVD I k hd q)
    (hr : r ≤ q) : multiRankFWDirection hd k β D hr = β • multiRankFWDirection hd k 1 D hr := by
  rw [multiRankFWDirection_def, multiRankFWDirection_def, multiRankFWMatrix_eq_smul_one,
    circularFold_smul]
end MultiRankDirection
/-! ### Minimum-Dimension Unfolding Bound and Fourth-Order Discrepancy Counterexample -/
/-- Predicate asserting that `kStar` minimizes $\min\{\bar{I}_k, \bar{J}_k\}$ across all modes. -/
def IsMinDimUnfoldMode {N} (I : Fin N → ℕ) {d} (hd : d ≤ N) (kStar : Fin N) : Prop :=
  ∀ k : Fin N, circularMinDim I kStar hd ≤ circularMinDim I k hd
theorem isMinDimUnfoldMode_def {N} (I : Fin N → ℕ) {d} (hd : d ≤ N) (k₀ : Fin N) :
    IsMinDimUnfoldMode I hd k₀ = ∀ k, circularMinDim I k₀ hd ≤ circularMinDim I k hd := by rfl
@[simp, grind =] theorem isMinDimUnfoldMode_iff {N} (I : Fin N → ℕ) {d} (hd : d ≤ N) (k₀) :
    IsMinDimUnfoldMode I hd k₀ ↔ ∀ k, circularMinDim I k₀ hd ≤ circularMinDim I k hd := by rfl
theorem exists_isMinDimUnfoldMode {N} [NeZero N] (I : Fin N → ℕ) {d} (hd : d ≤ N) :
    ∃ kStar : Fin N, IsMinDimUnfoldMode I hd kStar := by
  obtain ⟨kStar, -, hk⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin N ↦ circularMinDim I k hd) Finset.univ_nonempty
  exact ⟨kStar, (isMinDimUnfoldMode_iff I hd kStar).mpr fun k ↦ hk k (Finset.mem_univ k)⟩
/-- Pigeonhole bound `‖X‖_F^2 ≤ circularMinDim I k hd * unfoldMaxSingularValue hd X k ^ 2`. -/
theorem sq_frobeniusNorm_le_min_dim_mul_sq_unfoldMaxSingularValue {N} {I : Fin N → ℕ} {d}
    (hd : d ≤ N) (k : Fin N) (X : OrderTensor I) :
    Matrix.frobeniusNorm X ^ 2 ≤
      (circularMinDim I k hd : ℝ) * unfoldMaxSingularValue hd X k ^ 2 := by
  let D := Matrix.canonicalThinSVD (circularUnfold hd k X)
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (circularUnfold hd k X)
  have hC := (Matrix.CompactSVD.isOrderedThinSVD_iff D _).mp hD
  rcases (Matrix.CompactSVD.isCompactSVD_iff D _).mp hC.1 with ⟨-, -, hs, -⟩
  have hsq : Matrix.frobeniusNorm X ^ 2 = ∑ l : Fin (circularMinDim I k hd), D.s l ^ 2 := by
    rw [← frobeniusBilin_self_circularUnfold hd k X, Matrix.frobeniusBilin_apply]
    simp_rw [← sq]; exact hC.1.sum_sq_eq_sum_sq_entries.symm
  rw [hsq]; by_cases h0 : 0 < circularMinDim I k hd
  · refine (Finset.sum_le_sum (g := fun _ ↦ unfoldMaxSingularValue hd X k ^ 2)
      fun l _ ↦ ?_).trans_eq (by simp [circularMinDim])
    rw [unfoldMaxSingularValue_def, maxSingularValue_eq_of_isOrderedThinSVD hD h0]
    exact pow_le_pow_left₀ (hs l) (hC.2 (Nat.zero_le l.val)) 2
  · have : IsEmpty (Fin (circularMinDim I k hd)) := (by omega : circularMinDim I k hd = 0) ▸
      Fin.isEmpty; rw [Fintype.sum_empty]; positivity
private lemma sum_pair_support {α : Type*} [Fintype α] {a b : α} (hab : a ≠ b) (f : α → ℝ)
    (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) : (∑ x : α, f x) = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}), Finset.sum_pair hab]
  intro x _ hx; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact h0 x hx.1 hx.2
private lemma maxSingularValue_same_row_two_ones {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (r₀ : Fin m) {c₁ c₂ : Fin n} (hc : c₁ ≠ c₂)
    (hA : ∀ r c, A r c = if (r = r₀ ∧ c = c₁) ∨ (r = r₀ ∧ c = c₂) then 1 else 0) :
    maxSingularValue A = Real.sqrt 2 := by
  have hsum : (∑ r : Fin m, ∑ c : Fin n, A r c ^ 2) = 2 := by
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hA, hr])
      (fun h ↦ (h (Finset.mem_univ r₀)).elim),
      sum_pair_support hc _ fun c h1 h2 ↦ by simp [hA, h1, h2]]; simp [hA]; norm_num
  apply le_antisymm
    (by rw [maxSingularValue_def, ← hsum]; exact Matrix.l2_opNorm_le_sqrt_sum_sq_entries A)
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun c ↦ if c = c₁ ∨ c = c₂ then (1 : ℝ) else 0
  have hv : ‖v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg v), PiLp.norm_sq_eq_of_L2,
      sum_pair_support hc _ fun c h1 h2 ↦ by simp [v, h1, h2]]; simp [v]; norm_num
  have hAv : (A.toEuclideanLin v).ofLp r₀ = 2 := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [sum_pair_support hc _ fun c h1 h2 ↦ by simp [hA, h1, h2]]; simp [hA, v]; norm_num
  have hop := (show (2 : ℝ) ≤ ‖A.toEuclideanLin v‖ by
    simpa [hAv] using PiLp.norm_apply_le (A.toEuclideanLin v) r₀).trans
    (A.toEuclideanLin.toContinuousLinearMap.le_opNorm v)
  rw [← maxSingularValue_def, hv] at hop
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
private lemma maxSingularValue_two_disjoint_ones {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {r₁ r₂ : Fin m} {c₁ c₂ : Fin n} (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂)
    (hB : ∀ r c, B r c = if (r = r₁ ∧ c = c₁) ∨ (r = r₂ ∧ c = c₂) then 1 else 0) :
    maxSingularValue B = 1 := by
  apply le_antisymm
  · rw [maxSingularValue_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, LinearMap.coe_toContinuousLinearMap']
    refine le_of_sq_le_sq ?_ (norm_nonneg x); rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hrow (r : Fin m) : (B.toEuclideanLin x).ofLp r =
        if r = r₁ then x.ofLp c₁ else if r = r₂ then x.ofLp c₂ else 0 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rcases eq_or_ne r r₁ with rfl | h1; · simp [hB, hr]
      rcases eq_or_ne r r₂ with rfl | h2; · simp [hB, h1]
      simp [hB, h1, h2]
    rw [sum_pair_support hr _ fun r h1 h2 ↦ by simp [hrow r, h1, h2],
      show (B.toEuclideanLin x).ofLp r₁ = x.ofLp c₁ by simp [hrow r₁],
      show (B.toEuclideanLin x).ofLp r₂ = x.ofLp c₂ by simp [hrow r₂, hr.symm],
      ← Finset.sum_pair (f := fun i : Fin n ↦ ‖x.ofLp i‖ ^ 2) hc]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg ‖x.ofLp i‖
  · let e₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single c₁ 1)
    have hBe₁ : (B.toEuclideanLin e₁).ofLp r₁ = 1 := by
      simp [e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hB, hr]
    simpa [← maxSingularValue_def, e₁] using (show (1 : ℝ) ≤ ‖B.toEuclideanLin e₁‖ by
      simpa [hBe₁] using PiLp.norm_apply_le (B.toEuclideanLin e₁) r₁).trans
      (B.toEuclideanLin.toContinuousLinearMap.le_opNorm e₁)
/-- Fourth-order nonnegative tensor counterexample on `![4, 4, 2, 2]` with shift `d = 1`: modes
`2` and `3` are all minimum-dimension unfolding modes (min-dim `2`), yet every minimum-dimension
mode has strictly smaller dominant singular value (`1`) than mode `0` (`√2`). -/
theorem exists_fourthOrder_minDimMode_not_maxSingularValue :
    let I : Fin 4 → ℕ := ![4, 4, 2, 2]; let hd : 1 ≤ 4 := by decide
    ∃ X : OrderTensor I, X ≠ 0 ∧ (∀ idx, 0 ≤ X idx) ∧
      min (circularRowDim I 2 hd) (circularColDim I 2 hd) = 2 ∧ IsMinDimUnfoldMode I hd 2 ∧
      (∀ k : Fin 4, IsMinDimUnfoldMode I hd k → unfoldMaxSingularValue hd X k = 1 ∧
        unfoldMaxSingularValue hd X k < unfoldMaxSingularValue hd X 0) := by
  dsimp only; let I : Fin 4 → ℕ := ![4, 4, 2, 2]; let hd : 1 ≤ 4 := by decide
  let idxA : TensorIndex I := fun m ↦ ⟨0, by fin_cases m <;> decide⟩
  let idxB : TensorIndex I := fun m ↦ ⟨if m = 0 then 0 else 1, by fin_cases m <;> decide⟩
  have hAB : idxA ≠ idxB := fun h ↦ by simpa [idxA, idxB] using congrArg Fin.val (congrFun h 1)
  let X : OrderTensor I := fun idx ↦ if idx = idxA ∨ idx = idxB then 1 else 0
  have hmin (k : Fin 4) : circularMinDim I k hd = if k = 2 ∨ k = 3 then 2 else 4 := by
    have hr : circularRowDim I k hd = I k := (circularRowDim_def ..).trans <|
      (Fin.prod_univ_one _).trans (congrArg I (circularRowMode_last (d' := 0) k hd))
    have hp : circularRowDim I k hd * circularColDim I k hd = 64 := by
      rw [circularRowDim_mul_circularColDim I k hd, Fin.prod_univ_four]; decide
    dsimp [circularMinDim]; rw [hr] at hp ⊢; fin_cases k <;> dsimp [I] at hp ⊢ <;> omega
  have hmin2 : circularMinDim I 2 hd = 2 := by rw [hmin]; decide
  have hisMin2 : IsMinDimUnfoldMode I hd 2 := by
    rw [isMinDimUnfoldMode_iff]; intro k; rw [hmin2, hmin k]; split_ifs <;> omega
  let f (k : Fin 4) := circularFlatIndexEquiv I k hd
  have hentry (k : Fin 4) (r) (c) : circularUnfold hd k X r c =
      if (r = (f k idxA).1 ∧ c = (f k idxA).2) ∨ (r = (f k idxB).1 ∧ c = (f k idxB).2)
      then 1 else 0 := by simp [circularUnfold_apply, X, f, Equiv.symm_apply_eq, Prod.ext_iff]
  have hfst (k) (idx) : (f k idx).1 = finPiFinEquiv (circularTupleEquiv I k hd idx).1 :=
    congrArg Prod.fst (circularFlatIndexEquiv_apply I k hd idx)
  have hsnd (k) (idx) : (f k idx).2 = finPiFinEquiv (circularTupleEquiv I k hd idx).2 :=
    congrArg Prod.snd (circularFlatIndexEquiv_apply I k hd idx)
  have hmode0 : unfoldMaxSingularValue hd X 0 = Real.sqrt 2 := by
    have hr0 : (f 0 idxA).1 = (f 0 idxB).1 := by
      rw [hfst, hfst]; congr 1; funext r; rw [Subsingleton.elim r (Fin.last 0),
        circularTupleEquiv_fst_apply, circularTupleEquiv_fst_apply,
        circularRowMode_last (d' := 0) (0 : Fin 4) hd]; ext; rfl
    rw [unfoldMaxSingularValue_def]
    exact maxSingularValue_same_row_two_ones (f 0 idxA).1
      (fun hc ↦ hAB ((f 0).injective (Prod.ext hr0 hc))) fun r c ↦ by rw [hentry 0 r c, ← hr0]
  have hmode23 (k : Fin 4) (hk : k = 2 ∨ k = 3) : unfoldMaxSingularValue hd X k = 1 := by
    have hrk : (f k idxA).1 ≠ (f k idxB).1 := fun hr_eq ↦ by
      rw [hfst, hfst] at hr_eq; have hl := congrFun (finPiFinEquiv.injective hr_eq) (Fin.last 0)
      rw [circularTupleEquiv_fst_apply, circularTupleEquiv_fst_apply,
        circularRowMode_last (d' := 0) k hd] at hl
      rcases hk with rfl | rfl <;> simpa [idxA, idxB] using congrArg Fin.val hl
    have hck : (f k idxA).2 ≠ (f k idxB).2 := fun hc_eq ↦ by
      rw [hsnd, hsnd] at hc_eq; have htup := finPiFinEquiv.injective hc_eq
      rcases hk with rfl | rfl
      · simpa [idxA, idxB, circularTupleEquiv_snd_apply, show circularColMode (2 : Fin 4) hd 2 = 1
          by ext; simp] using congrArg Fin.val (congrFun htup 2)
      · simpa [idxA, idxB, circularTupleEquiv_snd_apply, show circularColMode (3 : Fin 4) hd 1 = 1
          by ext; simp] using congrArg Fin.val (congrFun htup 1)
    rw [unfoldMaxSingularValue_def]; exact maxSingularValue_two_disjoint_ones hrk hck (hentry k)
  refine ⟨X, fun h0 ↦ by simpa [X] using congrFun h0 idxA,
    fun _ ↦ by dsimp [X]; split_ifs <;> norm_num, hmin2, hisMin2, fun k hk ↦ ?_⟩
  have hk' : k = 2 ∨ k = 3 := by
    have hle := (isMinDimUnfoldMode_iff I hd k).mp hk 2
    rw [hmin2, hmin k] at hle; by_contra h; simp [h] at hle
  exact ⟨hmode23 k hk', by rw [hmode23 k hk', hmode0]; exact Real.lt_sqrt_of_sq_lt (by norm_num)⟩
/-! ### Section III.A.2: Exact Nonnegative Quadratic Line Search -/
section LineSearch
variable {N : ℕ} {I : Fin N → ℕ} (mask T X S S₁ : OrderTensor I)
/-- Quadratic coefficient $\bar{a} = \|\mathcal{S}(\mathcal{I})\|_F^2$ in exact line search. -/
noncomputable def lineSearchQuadA : ℝ := Matrix.frobeniusNorm (maskedTensor mask S) ^ 2
theorem lineSearchQuadA_def :
    lineSearchQuadA mask S = Matrix.frobeniusNorm (maskedTensor mask S) ^ 2 := by rfl
theorem lineSearchQuadA_nonneg : 0 ≤ lineSearchQuadA mask S := by exact sq_nonneg _
theorem lineSearchQuadA_smul (c : ℝ) :
    lineSearchQuadA mask (c • S) = c ^ 2 * lineSearchQuadA mask S := by
  rw [lineSearchQuadA_def, lineSearchQuadA_def, maskedTensor_smul, Matrix.frobeniusNorm_smul,
    mul_pow, sq_abs]
/-- Linear coefficient `⟨completionGradient mask T X, maskedTensor mask S⟩` in line search. -/
def lineSearchQuadB : ℝ :=
  Matrix.frobeniusInner (completionGradient mask T X) (maskedTensor mask S)
theorem lineSearchQuadB_def : lineSearchQuadB mask T X S =
    Matrix.frobeniusInner (completionGradient mask T X) (maskedTensor mask S) := by rfl
theorem lineSearchQuadB_smul (c : ℝ) :
    lineSearchQuadB mask T X (c • S) = c * lineSearchQuadB mask T X S := by
  simp [lineSearchQuadB_def, maskedTensor_smul, Matrix.frobeniusInner_smul_right]
/-- Exact nonnegative Frank-Wolfe line-search step size $\gamma = \max\{\bar{b}/\bar{a}, 0\}$. -/
noncomputable def exactLineSearchStep : ℝ :=
  max (lineSearchQuadB mask T X S / lineSearchQuadA mask S) 0
theorem exactLineSearchStep_def : exactLineSearchStep mask T X S =
    max (lineSearchQuadB mask T X S / lineSearchQuadA mask S) 0 := by rfl
theorem exactLineSearchStep_nonneg : 0 ≤ exactLineSearchStep mask T X S :=
  by exact le_max_right _ _
/-- Quadratic objective difference, global optimality on `[0, ∞)`, and `β`-scaling laws. -/
theorem two_mul_completionObjective_sub_eq (γ : ℝ) : 2 * (completionObjective mask T (X - γ • S) -
    completionObjective mask T X) = lineSearchQuadA mask S * γ ^ 2 -
      2 * lineSearchQuadB mask T X S * γ := by
  rw [completionObjective_step_eq, lineSearchQuadA_def, lineSearchQuadB_def]; ring
theorem completionObjective_exactLineSearchStep_le {γ : ℝ} (hγ : 0 ≤ γ) :
    completionObjective mask T (X - exactLineSearchStep mask T X S • S) ≤
      completionObjective mask T (X - γ • S) := by
  let a := lineSearchQuadA mask S; let b := lineSearchQuadB mask T X S
  let γ₀ := exactLineSearchStep mask T X S
  suffices a * γ₀ ^ 2 - 2 * b * γ₀ ≤ a * γ ^ 2 - 2 * b * γ by
    linarith [two_mul_completionObjective_sub_eq mask T X S γ₀,
      two_mul_completionObjective_sub_eq mask T X S γ]
  rcases eq_or_lt_of_le (lineSearchQuadA_nonneg mask S) with ha0 | hapos
  · have h0 : maskedTensor mask S = 0 := (Matrix.frobeniusNorm_eq_zero _).mp
      (by nlinarith [ha0, lineSearchQuadA_def mask S])
    simp [a, b, ← ha0, lineSearchQuadB_def, h0, Matrix.frobeniusInner_def]
  · by_cases hb : b ≤ 0
    · have hγ0 : γ₀ = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg hb hapos.le)
      rw [hγ0]; nlinarith [sq_nonneg γ]
    · push Not at hb
      have hγ0 : γ₀ = b / a := max_eq_left (div_nonneg hb.le hapos.le)
      have hdiff : a * γ ^ 2 - 2 * b * γ - (a * γ₀ ^ 2 - 2 * b * γ₀) = a * (γ - b / a) ^ 2 := by
        rw [hγ0]; field_simp [show a ≠ 0 from hapos.ne']; ring
      nlinarith [mul_nonneg hapos.le (sq_nonneg (γ - b / a))]
theorem completionObjective_exactLineSearchStep_le_self : completionObjective mask T
    (X - exactLineSearchStep mask T X S • S) ≤ completionObjective mask T X := by
  simpa using completionObjective_exactLineSearchStep_le mask T X S le_rfl
theorem completionObjective_exactLineSearchStep_eq (ha : 0 < lineSearchQuadA mask S)
    (hb : 0 ≤ lineSearchQuadB mask T X S) : completionObjective mask T
      (X - exactLineSearchStep mask T X S • S) = completionObjective mask T X -
        lineSearchQuadB mask T X S ^ 2 / (2 * lineSearchQuadA mask S) := by
  let a := lineSearchQuadA mask S; let b := lineSearchQuadB mask T X S
  have hstep : exactLineSearchStep mask T X S = b / a := max_eq_left (div_nonneg hb ha.le)
  have halg : a * exactLineSearchStep mask T X S ^ 2 - 2 * b * exactLineSearchStep mask T X S =
      -2 * (b ^ 2 / (2 * a)) := by rw [hstep]; field_simp [show a ≠ 0 from ha.ne']; ring
  linarith [two_mul_completionObjective_sub_eq mask T X S (exactLineSearchStep mask T X S)]
theorem exactLineSearchStep_smul_right {β : ℝ} (hβ : 0 < β) :
    exactLineSearchStep mask T X (β • S₁) = β⁻¹ * exactLineSearchStep mask T X S₁ := by
  rw [exactLineSearchStep_def, lineSearchQuadB_smul, lineSearchQuadA_smul,
    exactLineSearchStep_def, sq, mul_assoc β β, mul_div_mul_left _ _ hβ.ne',
    show lineSearchQuadB mask T X S₁ / (β * lineSearchQuadA mask S₁) =
      β⁻¹ * (lineSearchQuadB mask T X S₁ / lineSearchQuadA mask S₁) by ring,
    mul_max_of_nonneg _ _ (inv_nonneg.mpr hβ.le), mul_zero]
theorem exactLineSearchStep_smul_mul {β : ℝ} (hβ : 0 < β) :
    exactLineSearchStep mask T X (β • S₁) * β = exactLineSearchStep mask T X S₁ := by
  rw [exactLineSearchStep_smul_right mask T X S₁ hβ, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ hβ.ne', one_mul]
theorem exactLineSearchStep_smul_smul {β : ℝ} (hβ : 0 < β) :
    exactLineSearchStep mask T X (β • S₁) • (β • S₁) = exactLineSearchStep mask T X S₁ • S₁ := by
  rw [smul_smul, exactLineSearchStep_smul_mul mask T X S₁ hβ]
end LineSearch
/-! ### Section III.A.3: Block-Diagonal SVD Factor Update and Rank Budget -/
section AppendSVD
variable {m n R q r : ℕ} (D : Matrix.CompactSVD m n R)
section AppendProps
variable (Unew : Matrix (Fin m) (Fin r) ℝ) (snew : Fin r → ℝ) (Vnew : Matrix (Fin n) (Fin r) ℝ)
/-- Compression-free block append on `Matrix.CompactSVD` along column index `Fin (R + r)`. -/
def appendCompactSVD : Matrix.CompactSVD m n (R + r) :=
  ⟨Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ D.U i j₁) (fun j₂ ↦ -Unew i j₂) j,
    Fin.addCases D.s snew,
    Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ D.V i j₁) (fun j₂ ↦ Vnew i j₂) j⟩
theorem appendCompactSVD_def : appendCompactSVD D Unew snew Vnew =
    ⟨Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ D.U i j₁) (fun j₂ ↦ -Unew i j₂) j,
      Fin.addCases D.s snew,
      Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ D.V i j₁) (fun j₂ ↦ Vnew i j₂) j⟩ := by rfl
@[simp, grind =] theorem appendCompactSVD_U_apply (i : Fin m) (j : Fin (R + r)) :
    (appendCompactSVD D Unew snew Vnew).U i j =
      Fin.addCases (fun j₁ ↦ D.U i j₁) (fun j₂ ↦ -Unew i j₂) j := by rfl
@[simp, grind =] theorem appendCompactSVD_s_apply (j : Fin (R + r)) :
    (appendCompactSVD D Unew snew Vnew).s j = Fin.addCases D.s snew j := by rfl
@[simp, grind =] theorem appendCompactSVD_V_apply (i : Fin n) (j : Fin (R + r)) :
    (appendCompactSVD D Unew snew Vnew).V i j =
      Fin.addCases (fun j₁ ↦ D.V i j₁) (fun j₂ ↦ Vnew i j₂) j := by rfl
/-- Partitioned-column, block-diagonal, and evaluation identities for `appendCompactSVD`. -/
theorem appendCompactSVD_U_eq_fromCols : (appendCompactSVD D Unew snew Vnew).U =
    (Matrix.fromCols D.U (-Unew)).submatrix id finSumFinEquiv.symm := by
  ext i j; obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
theorem appendCompactSVD_V_eq_fromCols : (appendCompactSVD D Unew snew Vnew).V =
    (Matrix.fromCols D.V Vnew).submatrix id finSumFinEquiv.symm := by
  ext i j; obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
theorem appendCompactSVD_diagonal_s_eq_fromBlocks :
    Matrix.diagonal (appendCompactSVD D Unew snew Vnew).s =
      (Matrix.fromBlocks (Matrix.diagonal D.s) 0 0 (Matrix.diagonal snew)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [Matrix.diagonal_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;>
    (intro h; have hval := congrArg Fin.val h; simp at hval; omega)
theorem appendCompactSVD_eval :
    (appendCompactSVD D Unew snew Vnew).eval = D.eval - Unew * Matrix.diagonal snew * Vnewᵀ := by
  let A := appendCompactSVD D Unew snew Vnew; ext i j
  rw [Matrix.CompactSVD.eval_apply, Fin.sum_univ_add, Matrix.sub_apply,
    Matrix.CompactSVD.eval_apply]
  have h1 : (∑ k₁ : Fin R, A.U i (Fin.castAdd r k₁) * A.s (Fin.castAdd r k₁) *
      A.V j (Fin.castAdd r k₁)) = ∑ k₁ : Fin R, D.U i k₁ * D.s k₁ * D.V j k₁ := by simp [A]
  have h2 : (∑ k₂ : Fin r, A.U i (Fin.natAdd R k₂) * A.s (Fin.natAdd R k₂) *
      A.V j (Fin.natAdd R k₂)) = -(Unew * Matrix.diagonal snew * Vnewᵀ) i j := by
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [A, Matrix.mul_diagonal]
  rw [h1, h2, sub_eq_add_neg]
end AppendProps
/-- Single-mode compact-SVD factor update appending the rank-`r` truncated SVD of `Dtilde`. -/
noncomputable def updateModeCompactSVD (Dtilde : Matrix.CompactSVD m n q) (hr : r ≤ q) (γ β : ℝ) :
    Matrix.CompactSVD m n (R + r) := appendCompactSVD D (truncatedSVD Dtilde hr).U
  (fun i ↦ (γ * β / truncatedSingularSum Dtilde hr) * Dtilde.s (Fin.castLE hr i))
  (truncatedSVD Dtilde hr).V
theorem updateModeCompactSVD_def (Dtilde : Matrix.CompactSVD m n q) (hr : r ≤ q) (γ β : ℝ) :
    updateModeCompactSVD D Dtilde hr γ β = appendCompactSVD D (truncatedSVD Dtilde hr).U
      (fun i ↦ (γ * β / truncatedSingularSum Dtilde hr) * Dtilde.s (Fin.castLE hr i))
      (truncatedSVD Dtilde hr).V := by rfl
/-- Evaluation identity `(updateModeCompactSVD ...).eval = D.eval - γ • multiRankFWMatrix`. -/
theorem updateModeCompactSVD_eval (Dtilde : Matrix.CompactSVD m n q) (hr : r ≤ q) (γ β : ℝ) :
    (updateModeCompactSVD D Dtilde hr γ β).eval = D.eval - γ • multiRankFWMatrix β Dtilde hr := by
  rw [updateModeCompactSVD_def, appendCompactSVD_eval]; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, multiRankFWMatrix_apply,
    Matrix.CompactSVD.eval_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, truncatedSVD_s]; ring

/-- Nuclear norm bound on `updateModeCompactSVD`: adding the truncated SVD block increases the
unfolding matrix nuclear norm by at most `|γ| * β`. -/
theorem nuclearNorm_updateModeCompactSVD_le {Dtilde : Matrix.CompactSVD m n q}
    {A : Matrix (Fin m) (Fin n) ℝ} (hDtilde : Dtilde.IsCompactSVD A) (hr : r ≤ q) (γ : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    Matrix.nuclearNorm (updateModeCompactSVD D Dtilde hr γ β).eval ≤
      Matrix.nuclearNorm D.eval + |γ| * β := by
  rw [updateModeCompactSVD_eval, sub_eq_add_neg]
  calc Matrix.nuclearNorm (D.eval + -(γ • multiRankFWMatrix β Dtilde hr))
      ≤ Matrix.nuclearNorm D.eval + Matrix.nuclearNorm (-(γ • multiRankFWMatrix β Dtilde hr)) :=
        Matrix.nuclearNorm_add_le _ _
    _ = Matrix.nuclearNorm D.eval + |γ| * Matrix.nuclearNorm (multiRankFWMatrix β Dtilde hr) := by
        rw [Matrix.nuclearNorm_neg, Matrix.nuclearNorm_smul]
    _ ≤ Matrix.nuclearNorm D.eval + |γ| * β := by
        gcongr; exact nuclearNorm_multiRankFWMatrix_le hβ hDtilde hr
end AppendSVD
/-- Mode-wise compact SVD factor bundle storing per-mode ranks `modeRank k` and `factor k`. -/
structure ModeFactorFamily {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N) where
  /-- Current inner rank $R_k$ along each mode $k$. -/
  modeRank : Fin N → ℕ
  /-- Compact SVD factor $\mathbf{U}_k \boldsymbol{\Sigma}_k \mathbf{V}_k^T$ along mode $k$. -/
  factor : (k : Fin N) → CircularModeSVD I k hd (modeRank k)
section FactorFamily
variable {N : ℕ} {I : Fin N → ℕ} {d : ℕ} {hd : d ≤ N}
/-- Initial zero-rank `ModeFactorFamily` representing the zero tensor across all modes. -/
def zeroModeFactorFamily (I : Fin N → ℕ) (hd : d ≤ N) : ModeFactorFamily I hd :=
  ⟨fun _ ↦ 0, fun _ ↦ ⟨0, 0, 0⟩⟩
theorem zeroModeFactorFamily_def (I : Fin N → ℕ) (hd : d ≤ N) :
    zeroModeFactorFamily I hd = ⟨fun _ ↦ 0, fun _ ↦ ⟨0, 0, 0⟩⟩ := by rfl
@[simp, grind =] theorem zeroModeFactorFamily_modeRank (I : Fin N → ℕ) (hd : d ≤ N) (k : Fin N) :
    (zeroModeFactorFamily I hd).modeRank k = 0 := by rfl
/-- Tensor reconstructed by folding each mode's compact SVD factor and summing over all modes. -/
def evalModeFactorFamily (F : ModeFactorFamily I hd) : OrderTensor I :=
  ∑ k : Fin N, circularFold hd k (F.factor k).eval
theorem evalModeFactorFamily_def (F : ModeFactorFamily I hd) :
    evalModeFactorFamily F = ∑ k : Fin N, circularFold hd k (F.factor k).eval := by rfl
@[simp, grind =] theorem evalModeFactorFamily_apply (F : ModeFactorFamily I hd) (idx) :
    evalModeFactorFamily F idx = ∑ k, circularFold hd k (F.factor k).eval idx :=
  by simp [evalModeFactorFamily_def]
@[simp, grind =] theorem evalModeFactorFamily_zeroModeFactorFamily (I : Fin N → ℕ) (hd : d ≤ N) :
    evalModeFactorFamily (zeroModeFactorFamily I hd) = 0 := by
  rw [evalModeFactorFamily_def, zeroModeFactorFamily_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : (⟨0, 0, 0⟩ : CircularModeSVD I k hd 0).eval = 0 := by
    ext; simp [Matrix.CompactSVD.eval_apply]
  exact (congrArg (circularFold hd k) h0).trans (circularFold_zero hd k)
theorem isTensorSumDecomposition_evalModeFactorFamily (F : ModeFactorFamily I hd) :
    IsTensorSumDecomposition (evalModeFactorFamily F)
      fun k ↦ circularFold hd k (F.factor k).eval := by
  rw [isTensorSumDecomposition_iff, evalModeFactorFamily_def]
section UpdateFactorProps
variable (F : ModeFactorFamily I hd) (kStar : Fin N) {q r : ℕ}
  (Dtilde : CircularModeSVD I kStar hd q) (hr : r ≤ q)
/-- Single-mode update of a `ModeFactorFamily` at `kStar` leaving all `k ≠ kStar` unchanged. -/
noncomputable def updateModeFactorFamily (γ β : ℝ) : ModeFactorFamily I hd :=
  ⟨Function.update F.modeRank kStar (F.modeRank kStar + r), fun k ↦ if hk : k = kStar then by
      subst hk; exact (updateModeCompactSVD (F.factor k) Dtilde hr γ β).castRank (by simp)
    else (F.factor k).castRank (by simp [hk])⟩
theorem updateModeFactorFamily_def (γ β : ℝ) : updateModeFactorFamily F kStar Dtilde hr γ β =
    ⟨Function.update F.modeRank kStar (F.modeRank kStar + r), fun k ↦ if hk : k = kStar then by
        subst hk; exact (updateModeCompactSVD (F.factor k) Dtilde hr γ β).castRank (by simp)
      else (F.factor k).castRank (by simp [hk])⟩ := by rfl
@[simp, grind =] theorem updateModeFactorFamily_modeRank (γ β : ℝ) :
    (updateModeFactorFamily F kStar Dtilde hr γ β).modeRank =
      Function.update F.modeRank kStar (F.modeRank kStar + r) := by rfl
/-- Equivalence between `updateModeFactorFamily` and full-tensor FW step subtraction. -/
theorem evalModeFactorFamily_updateModeFactorFamily (γ β : ℝ) :
    evalModeFactorFamily (updateModeFactorFamily F kStar Dtilde hr γ β) =
      evalModeFactorFamily F - γ • multiRankFWDirection hd kStar β Dtilde hr := by
  let U := updateModeFactorFamily F kStar Dtilde hr γ β
  have hs : (U.factor kStar).eval = (F.factor kStar).eval - γ • multiRankFWMatrix β Dtilde hr :=
    by dsimp only [U]; rw [updateModeFactorFamily_def]; simp [updateModeCompactSVD_eval]
  have hrest : (∑ k ∈ Finset.univ.erase kStar, circularFold hd k (U.factor k).eval) =
      ∑ k ∈ Finset.univ.erase kStar, circularFold hd k (F.factor k).eval :=
    Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [U]; rw [updateModeFactorFamily_def]; simp [(Finset.mem_erase.mp hk).1]
  rw [evalModeFactorFamily_def, evalModeFactorFamily_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ kStar),
    ← Finset.add_sum_erase (a := kStar) _ _ (Finset.mem_univ kStar),
    hs, hrest, circularFold_sub, circularFold_smul, ← multiRankFWDirection_def]; abel
private lemma updateModeFactorFamily_eq_of_mul_eq {γ₁ β₁ γ₂ β₂ : ℝ} (h : γ₁ * β₁ = γ₂ * β₂) :
    updateModeFactorFamily F kStar Dtilde hr γ₁ β₁ =
      updateModeFactorFamily F kStar Dtilde hr γ₂ β₂ := by
  simp only [updateModeFactorFamily_def]; congr 1; funext k
  split_ifs with hk; · subst hk; simp only [updateModeCompactSVD_def, h]
  rfl
end UpdateFactorProps
/-- Exact `β`-invariance of `updateModeFactorFamily` under `exactLineSearchStep` for `0 < β`. -/
theorem updateModeFactorFamily_exactLineSearchStep_eq_one (mask T X : OrderTensor I)
    (F : ModeFactorFamily I hd) (kStar : Fin N) {q r : ℕ} (Dtilde : CircularModeSVD I kStar hd q)
    (hr : r ≤ q) {β : ℝ} (hβ : 0 < β) :
    updateModeFactorFamily F kStar Dtilde hr
      (exactLineSearchStep mask T X (multiRankFWDirection hd kStar β Dtilde hr)) β =
      updateModeFactorFamily F kStar Dtilde hr
        (exactLineSearchStep mask T X (multiRankFWDirection hd kStar 1 Dtilde hr)) 1 :=
  updateModeFactorFamily_eq_of_mul_eq F kStar Dtilde hr <| by
    rw [multiRankFWDirection_eq_smul_one, exactLineSearchStep_smul_mul mask T X _ hβ, mul_one]
end FactorFamily
section RankBudget
variable {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N) (R : ℕ) (modeRank : Fin N → ℕ) (k : Fin N)
/-- Available rank budget $r_k = \min\{\bar{I}_k - R_k, \bar{J}_k - R_k, R - \sum_i R_i\}$. -/
def availableModeRank : ℕ :=
  min (min (circularRowDim I k hd - modeRank k) (circularColDim I k hd - modeRank k))
    (R - ∑ i : Fin N, modeRank i)
theorem availableModeRank_def : availableModeRank I hd R modeRank = fun k ↦
    min (min (circularRowDim I k hd - modeRank k) (circularColDim I k hd - modeRank k))
      (R - ∑ i : Fin N, modeRank i) := by rfl
@[simp, grind =] theorem availableModeRank_apply : availableModeRank I hd R modeRank k =
    min (min (circularRowDim I k hd - modeRank k) (circularColDim I k hd - modeRank k))
      (R - ∑ i : Fin N, modeRank i) := by rfl
theorem availableModeRank_le_min_dim :
    availableModeRank I hd R modeRank k ≤ circularMinDim I k hd := by
  dsimp [circularMinDim]; rw [availableModeRank_apply]; omega
end RankBudget
/-- Rank-budget preservation and saturation characterization under `availableModeRank`. -/
theorem update_modeRank_preserves_bounds {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) {R : ℕ}
    {modeRank : Fin N → ℕ} (hmode : ∀ k, modeRank k ≤ circularMinDim I k hd)
    (hsum : (∑ i, modeRank i) ≤ R) (kStar : Fin N) :
    let modeRank' :=
      Function.update modeRank kStar (modeRank kStar + availableModeRank I hd R modeRank kStar)
    (∀ k, modeRank' k ≤ circularMinDim I k hd) ∧ (∑ i, modeRank' i) ≤ R := by
  intro modeRank'; refine ⟨fun k ↦ ?_, ?_⟩
  · by_cases hk : k = kStar
    · subst hk; have hk0 := hmode k; dsimp [circularMinDim] at hk0 ⊢
      simp only [modeRank', Function.update_self, availableModeRank_apply]; omega
    · simpa [modeRank', Function.update_of_ne hk] using hmode k
  · have hmem := Finset.mem_univ kStar; have hsp := Finset.add_sum_erase Finset.univ modeRank hmem
    rw [← Finset.add_sum_erase _ _ hmem, show (∑ x ∈ Finset.univ.erase kStar, modeRank' x) =
      ∑ x ∈ Finset.univ.erase kStar, modeRank x from
      Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _]
    simp only [modeRank', Function.update_self, availableModeRank_apply]; omega
theorem availableModeRank_eq_zero_iff {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N) {R : ℕ}
    {modeRank : Fin N → ℕ} {k : Fin N} (hmode : modeRank k ≤ circularMinDim I k hd)
    (hsum : (∑ i, modeRank i) ≤ R) : availableModeRank I hd R modeRank k = 0 ↔
      modeRank k = circularMinDim I k hd ∨ (∑ i, modeRank i) = R := by
  dsimp [circularMinDim] at hmode ⊢; rw [availableModeRank_apply]; omega
end Papers.arxiv_2101_12146
