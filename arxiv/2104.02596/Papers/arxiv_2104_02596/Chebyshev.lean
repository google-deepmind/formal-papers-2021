module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Accelerated
   Gradient Tracking over Time-varying Graphs for Decentralized Optimization",
   arXiv:2104.02596 (v1), https://arxiv.org/abs/2104.02596. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import Papers.arxiv_2104_02596.Assumptions

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chebyshev Acceleration for Decentralized Consensus

Graph Laplacian spectral analysis, shifted Chebyshev gossip polynomials and matrices, three-term
Chebyshev vector iteration equivalence, and spectral contraction bounds for decentralized consensus,
formalized in Lean under standard Lean axioms.

## Main declarations

* **Graph Laplacian and nonzero spectrum**:
  `Papers.arxiv_2104_02596.graphLaplacian`,
  `Papers.arxiv_2104_02596.maxLaplacianEigenvalue`,
  `Papers.arxiv_2104_02596.minNonzeroLaplacianEigenvalue`,
  `Papers.arxiv_2104_02596.graphLaplacian_isSymm`,
  `Papers.arxiv_2104_02596.graphLaplacian_isHermitian`,
  `Papers.arxiv_2104_02596.graphLaplacian_mulVec_const`,
  `Papers.arxiv_2104_02596.posSemidef_graphLaplacian`,
  `Papers.arxiv_2104_02596.graphLaplacian_eigenvector_bounds`,
  `Papers.arxiv_2104_02596.graphLaplacian_eigenvalue_mem_Icc_of_ne_zero`,
  `Papers.arxiv_2104_02596.one_sub_sigma_le_minNonzeroLaplacianEigenvalue`,
  `Papers.arxiv_2104_02596.minNonzeroLaplacianEigenvalue_eq_one_sub_sigma_of_posSemidef`,
  `Papers.arxiv_2104_02596.cycleGraph4`,
  `Papers.arxiv_2104_02596.erratumCounterexampleW`,
  `Papers.arxiv_2104_02596.erratum_chebyshev_min_nonzero_eig_counterexample`.
* **Chebyshev gossip polynomial and matrix**:
  `Papers.arxiv_2104_02596.chebyshevNu`,
  `Papers.arxiv_2104_02596.chebyshevC1`,
  `Papers.arxiv_2104_02596.chebyshevC2`,
  `Papers.arxiv_2104_02596.chebyshevC3`,
  `Papers.arxiv_2104_02596.chebyshevGossipPoly`,
  `Papers.arxiv_2104_02596.chebyshevGossipMatrix`,
  `Papers.arxiv_2104_02596.chebyshevStepCount`,
  `Papers.arxiv_2104_02596.chebyshevGossipPoly_eq_sub_T_div`,
  `Papers.arxiv_2104_02596.chebyshevGossipMatrix_rowSum_one`,
  `Papers.arxiv_2104_02596.chebyshevGossipMatrix_colSum_one`,
  `Papers.arxiv_2104_02596.chebyshevGossipMatrix_isSymm`.
* **Three-term Chebyshev inner loop**:
  `Papers.arxiv_2104_02596.chebyshevScalarSeq`,
  `Papers.arxiv_2104_02596.chebyshevVecSeq`,
  `Papers.arxiv_2104_02596.chebyshevScalarSeq_eq_eval_T`,
  `Papers.arxiv_2104_02596.chebyshevVecSeq_div_scalar_eq_kronIdMap`.
* **Chebyshev spectral contraction and step-count bounds**:
  `Papers.arxiv_2104_02596.chebyshev_T_eval_c2`,
  `Papers.arxiv_2104_02596.l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le`,
  `Papers.arxiv_2104_02596.chebyshevC1_pow_le_inv_exp`,
  `Papers.arxiv_2104_02596.two_mul_div_one_add_sq_le_65_div_100`,
  `Papers.arxiv_2104_02596.l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le_65_div_100`,
  `Papers.arxiv_2104_02596.chebyshevStepCount_le_ceil_sqrt_two_div`,
  `Papers.arxiv_2104_02596.norm_consensusProj_chebyshevGossipMatrix_le`.

## Source correspondence

From `arxiv.tex` (`arXiv:2104.02596v5`), Section 2.3 (lines 417–430):

* Laplacian spectrum and Chebyshev parameters: `graphLaplacian`, `maxLaplacianEigenvalue`,
  `minNonzeroLaplacianEigenvalue`, `chebyshevNu`, `chebyshevC1`, `chebyshevC2`, `chebyshevC3`,
  `chebyshevGossipPoly`, `chebyshevGossipMatrix`, `chebyshevStepCount`.
* Three-term Chebyshev consensus loop: `chebyshevScalarSeq`, `chebyshevVecSeq`,
  `chebyshevScalarSeq_eq_eval_T`, `chebyshevVecSeq_div_scalar_eq_kronIdMap`.
* Contraction and inner communication complexity bounds: `chebyshev_T_eval_c2`,
  `l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le`, `chebyshevC1_pow_le_inv_exp`,
  `two_mul_div_one_add_sq_le_65_div_100`,
  `l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le_65_div_100`,
  `chebyshevStepCount_le_ceil_sqrt_two_div`.

## Formalization Notes

* **Section 2.3, line 419 (`arXiv:2104.02596v5`)**: The text states that for a symmetric doubly
  stochastic weight matrix `W` with second largest singular value `σ = ‖W - 1 1ᵀ / m‖₂`,
  the smallest nonzero eigenvalue `λ_{m-1}(I - W)` satisfies `λ_{m-1}(I - W) = 1 - σ`.
  When `W` has negative eigenvalues with magnitude exceeding its second largest eigenvalue, only
  the repaired inequality `1 - σ ≤ λ_{m-1}(I - W)` holds universally (with equality when `W`
  is positive semidefinite). Formalized in `one_sub_sigma_le_minNonzeroLaplacianEigenvalue`,
  `minNonzeroLaplacianEigenvalue_eq_one_sub_sigma_of_posSemidef`, and the concrete 4-cycle
  counterexample `erratum_chebyshev_min_nonzero_eig_counterexample` with
  `W = (1 / 10) I_4 + (9 / 20) A_{C_4}`, where `σ = 4 / 5`, `1 - σ = 1 / 5`, and
  `λ_3(I - W) = 9 / 10 ≠ 1 / 5`.
-/

public section

noncomputable section

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_02596

/-! ### 1. Graph Laplacian and Nonzero Spectrum Analysis -/

section GraphLaplacian

variable {ι : Type*}

/-- Graph Laplacian `L = I - W` associated with a real weight matrix `W`. -/
@[expose] def graphLaplacian [DecidableEq ι] (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - W

/-- Definitional expansion of `graphLaplacian`. -/
theorem graphLaplacian_def [DecidableEq ι] (W : Matrix ι ι ℝ) :
    graphLaplacian W = 1 - W := rfl

@[simp, grind =]
theorem graphLaplacian_apply [DecidableEq ι] (W : Matrix ι ι ℝ) (i j : ι) :
    graphLaplacian W i j = (if i = j then 1 else 0) - W i j := by
  simp [graphLaplacian, Matrix.one_apply]

/-- Transposition commutes with `graphLaplacian`. -/
theorem graphLaplacian_transpose [DecidableEq ι] (W : Matrix ι ι ℝ) :
    (graphLaplacian W)ᵀ = graphLaplacian Wᵀ := by
  ext i j
  simp [eq_comm]

/-- The graph Laplacian `1 - W` is symmetric whenever `W` is symmetric. -/
theorem graphLaplacian_isSymm [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.IsSymm) :
    (graphLaplacian W).IsSymm := by
  rw [Matrix.IsSymm, graphLaplacian_transpose, hW.eq]

/-- The graph Laplacian `1 - W` is Hermitian whenever `W` is symmetric. -/
theorem graphLaplacian_isHermitian [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.IsSymm) :
    (graphLaplacian W).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (graphLaplacian_isSymm hW)

private lemma rowStochastic_of_doublyStochastic [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) : W ∈ rowStochastic ℝ ι :=
  ⟨fun _ _ ↦ nonneg_of_mem_doublyStochastic hW, by
    ext i
    simpa [mulVec, dotProduct] using sum_row_of_mem_doublyStochastic hW i⟩

/-- Constant vectors lie in the kernel of `graphLaplacian W` when `W` is row-stochastic. -/
theorem graphLaplacian_mulVec_const [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ rowStochastic ℝ ι) (c : ℝ) :
    graphLaplacian W *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  have hWc : (W *ᵥ fun _ ↦ c) i = c := by
    simp [mulVec, dotProduct, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hW i]
  rw [graphLaplacian_def, sub_mulVec, one_mulVec, Pi.sub_apply, hWc, sub_self, Pi.zero_apply]

/-- The all-ones vector is a `0`-eigenvector of `graphLaplacian W` when `W` is row-stochastic. -/
theorem graphLaplacian_mulVec_one [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ rowStochastic ℝ ι) :
    graphLaplacian W *ᵥ 1 = 0 :=
  graphLaplacian_mulVec_const hW 1

/-- The all-ones row vector is a left `0`-eigenvector of `graphLaplacian W` when `W` is
column-stochastic. -/
theorem one_vecMul_graphLaplacian [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ colStochastic ℝ ι) :
    1 ᵥ* graphLaplacian W = 0 := by
  ext j
  have hWc : (1 ᵥ* W) j = 1 := by
    simp [vecMul, dotProduct, sum_col_of_mem_colStochastic hW j]
  rw [graphLaplacian_def, vecMul_sub, vecMul_one, Pi.sub_apply, Pi.one_apply,
    hWc, sub_self, Pi.zero_apply]

/-- Dirichlet quadratic form identity for `graphLaplacian W`:
`v ⬝ᵥ ((1 - W) *ᵥ v) = (1 / 2) ∑ i, ∑ j, W i j * (v i - v j) ^ 2`. -/
theorem dotProduct_graphLaplacian_mulVec [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_row : ∀ i, ∑ j, W i j = 1) (v : ι → ℝ) :
    v ⬝ᵥ (graphLaplacian W *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, W i j * (v i - v j) ^ 2 := by
  have h1 : ∑ i : ι, ∑ j : ι, W i j * v i ^ 2 = ∑ i : ι, v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hW_row i, one_mul]
  have h2 : ∑ i : ι, ∑ j : ι, W i j * v j ^ 2 = ∑ j : ι, v j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : ∑ i : ι, W i j = 1 := by
      simpa [hW_symm.apply] using hW_row j
    rw [← Finset.sum_mul, hcol, one_mul]
  have h3 : ∑ i : ι, ∑ j : ι, W i j * (v i * v j) = v ⬝ᵥ (W *ᵥ v) := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
  have hexp : ∑ i : ι, ∑ j : ι, W i j * (v i - v j) ^ 2 =
      2 * (v ⬝ᵥ v - v ⬝ᵥ (W *ᵥ v)) := by
    have hterm : ∀ i j : ι, W i j * (v i - v j) ^ 2 =
        W i j * v i ^ 2 - 2 * (W i j * (v i * v j)) + W i j * v j ^ 2 := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h1, h2, h3]
    simp only [dotProduct, sq]
    ring
  rw [hexp, graphLaplacian_def, sub_mulVec, one_mulVec, dotProduct_sub]
  ring

/-- `graphLaplacian W` is positive semidefinite for any symmetric doubly stochastic matrix `W`. -/
theorem posSemidef_graphLaplacian [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι) :
    (graphLaplacian W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (graphLaplacian_isHermitian hW_symm) fun v ↦ ?_
  rw [star_trivial, dotProduct_graphLaplacian_mulVec hW_symm
    (sum_row_of_mem_doublyStochastic hW_ds)]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hW_ds) (sq_nonneg _))

/-- On a connected graph `G`, the kernel of `graphLaplacian W` consists precisely of constant
vectors whenever `W` is symmetric, doubly stochastic, and decentralized on `G`. -/
theorem graphLaplacian_mulVec_eq_zero_iff [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} (hG : G.Connected) {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm)
    (hW_ds : W ∈ doublyStochastic ℝ ι) (hW_dec : IsDecentralizedMatrix G W) (v : ι → ℝ) :
    graphLaplacian W *ᵥ v = 0 ↔ ∀ i j : ι, v i = v j := by
  constructor
  · intro hv i j
    have hq : ∑ a : ι, ∑ b : ι, W a b * (v a - v b) ^ 2 = 0 := by
      have hdot := dotProduct_graphLaplacian_mulVec hW_symm
        (sum_row_of_mem_doublyStochastic hW_ds) v
      rw [hv, dotProduct_zero] at hdot
      linarith
    have hterm_nn : ∀ a b : ι, 0 ≤ W a b * (v a - v b) ^ 2 := fun a b ↦
      mul_nonneg (hW_dec.nonneg a b) (sq_nonneg _)
    have hadj : ∀ a b : ι, G.Adj a b → v a = v b := fun a b hab ↦ by
      have hrow : ∑ b' : ι, W a b' * (v a - v b') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
          Finset.sum_nonneg fun b' _ ↦ hterm_nn a' b').mp hq a (Finset.mem_univ a)
      have hab0 : W a b * (v a - v b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ hterm_nn a b').mp
          hrow b (Finset.mem_univ b)
      have hsq : (v a - v b) ^ 2 = 0 :=
        (mul_eq_zero.mp hab0).resolve_left (hW_dec.pos_of_adj hab).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hrt : Relation.ReflTransGen G.Adj i j :=
      (SimpleGraph.reachable_iff_reflTransGen i j).mp (hG.preconnected i j)
    induction hrt with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)
  · intro hconst
    cases isEmpty_or_nonempty ι with
    | inl _ => ext i; exact isEmptyElim i
    | inr hne =>
      obtain ⟨i₀⟩ := hne
      have hv : v = fun _ ↦ v i₀ := funext fun i ↦ hconst i i₀
      rw [hv]
      exact graphLaplacian_mulVec_const (rowStochastic_of_doublyStochastic hW_ds) (v i₀)

private lemma eigenvectorBasis_ne_zero [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    (⇑(hA.eigenvectorBasis i) : ι → ℝ) ≠ 0 :=
  fun h ↦ hA.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h)

private lemma eigenvalues_equiv_apply [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) k) =
      hA.eigenvalues₀ k := by
  simp [Matrix.IsHermitian.eigenvalues]

/-- Any eigenvector of `graphLaplacian W` orthogonal to the all-ones vector has eigenvalue `μ`
in `[1 - σ, 1 + σ]`, where `σ = ‖W - Matrix.completeConsensus ι‖`. -/
theorem graphLaplacian_eigenvector_bounds [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) {v : ι → ℝ} (hv0 : v ≠ 0)
    (hv_orth : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v = 0) {μ : ℝ}
    (hμ : graphLaplacian W *ᵥ v = μ • v) :
    let σ := ‖W - Matrix.completeConsensus ι‖
    1 - σ ≤ μ ∧ μ ≤ 1 + σ := by
  intro σ
  have hsum : ∑ j : ι, v j = 0 := by
    simpa [dotProduct] using hv_orth
  have hJ : Matrix.completeConsensus ι *ᵥ v = 0 :=
    (Matrix.completeConsensus_mulVec_eq_zero_iff v).mpr hsum
  have hW : W *ᵥ v = (1 - μ) • v := by
    have hsub : v - W *ᵥ v = μ • v := by
      simpa [graphLaplacian_def, sub_mulVec, one_mulVec] using hμ
    ext i
    have hi := congrFun hsub i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hB : (W - Matrix.completeConsensus ι) *ᵥ v = (1 - μ) • v := by
    rw [sub_mulVec, hW, hJ, sub_zero]
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hnorm_eq : ‖(EuclideanSpace.equiv ι ℝ).symm
      ((W - Matrix.completeConsensus ι) *ᵥ u.ofLp)‖ = |1 - μ| * ‖u‖ := by
    have hcoe : (EuclideanSpace.equiv ι ℝ).symm
        ((W - Matrix.completeConsensus ι) *ᵥ u.ofLp) = (1 - μ) • u := by
      ext i
      exact congrFun hB i
    rw [hcoe, norm_smul, Real.norm_eq_abs]
  have hle : |1 - μ| * ‖u‖ ≤ σ * ‖u‖ := by
    rw [← hnorm_eq]
    exact (W - Matrix.completeConsensus ι).l2_opNorm_mulVec u
  have habs : |1 - μ| ≤ σ := le_of_mul_le_mul_right hle hu_pos
  rw [abs_le] at habs
  constructor <;> linarith

private noncomputable def symmPart (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ)⁻¹ • (A + Aᵀ)

private lemma isHermitian_symmPart (A : Matrix ι ι ℝ) :
    (symmPart A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  ext i j
  simp [symmPart, add_comm]
  ring

private lemma symmPart_eq_of_isHermitian {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : symmPart A = A := by
  ext i j
  have hT : Aᵀ i j = A i j := congrFun (congrFun hA.isSymm i) j
  change (2 : ℝ)⁻¹ * (A i j + Aᵀ i j) = A i j
  rw [hT]
  ring

private lemma eigenvalues₀_symmPart_eq [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    (isHermitian_symmPart A).eigenvalues₀ = hA.eigenvalues₀ := by
  apply List.ofFn_inj.mp
  rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, symmPart_eq_of_isHermitian hA]

/-- Largest eigenvalue `λ_1(I - W)` of the symmetrized graph Laplacian `1 - W` (or `0` when `ι` is
empty). -/
noncomputable def maxLaplacianEigenvalue [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) : ℝ :=
  if h : 0 < Fintype.card ι then
    (isHermitian_symmPart (graphLaplacian W)).eigenvalues₀ ⟨0, h⟩
  else 0

/-- Second smallest eigenvalue `λ_{m-1}(I - W)` of the symmetrized graph Laplacian `1 - W` (the
smallest nonzero Laplacian eigenvalue on connected graphs with `2 ≤ card ι`, or `0` when
`card ι < 2`). -/
noncomputable def minNonzeroLaplacianEigenvalue [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) : ℝ :=
  if h : 2 ≤ Fintype.card ι then
    (isHermitian_symmPart (graphLaplacian W)).eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩
  else 0

/-- When `W` is symmetric and `ι` is nonempty, `maxLaplacianEigenvalue W` equals
`Matrix.largestEigenvalue` of `graphLaplacian W`. -/
theorem maxLaplacianEigenvalue_eq_largestEigenvalue [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hL : (graphLaplacian W).IsHermitian) :
    maxLaplacianEigenvalue W = Matrix.largestEigenvalue hL := by
  rw [maxLaplacianEigenvalue]
  split_ifs
  · rw [eigenvalues₀_symmPart_eq hL, Matrix.largestEigenvalue_def]
  · exact absurd Fintype.card_pos ‹_›

/-- When `W` is symmetric and `2 ≤ Fintype.card ι`, `minNonzeroLaplacianEigenvalue W` equals
`Matrix.secondSmallestEigenvalue` of `graphLaplacian W`. -/
theorem minNonzeroLaplacianEigenvalue_eq_secondSmallestEigenvalue [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hL : (graphLaplacian W).IsHermitian) (hcard : 2 ≤ Fintype.card ι) :
    minNonzeroLaplacianEigenvalue W = Matrix.secondSmallestEigenvalue hL hcard := by
  rw [minNonzeroLaplacianEigenvalue]
  split_ifs
  rw [eigenvalues₀_symmPart_eq hL, Matrix.secondSmallestEigenvalue_def]

/-- On a connected graph with `2 ≤ card ι`, `minNonzeroLaplacianEigenvalue W` is strictly
positive for any symmetric doubly stochastic decentralized matrix `W`. -/
theorem minNonzeroLaplacianEigenvalue_pos [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) :
    0 < minNonzeroLaplacianEigenvalue W := by
  have : Nonempty ι := hG.nonempty
  have hpsd := posSemidef_graphLaplacian hW_symm hW_ds
  rw [minNonzeroLaplacianEigenvalue_eq_secondSmallestEigenvalue hpsd.isHermitian hcard]
  exact Matrix.secondSmallestEigenvalue_pos hpsd
    (graphLaplacian_mulVec_const (rowStochastic_of_doublyStochastic hW_ds) 1)
    (fun x hx ↦ (graphLaplacian_mulVec_eq_zero_iff hG hW_symm hW_ds hW_dec x).mp hx) hcard

/-- For any symmetric `W` on a domain with `2 ≤ card ι`,
`minNonzeroLaplacianEigenvalue W ≤ maxLaplacianEigenvalue W`. -/
theorem minNonzeroLaplacianEigenvalue_le_maxLaplacianEigenvalue [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) :
    minNonzeroLaplacianEigenvalue W ≤ maxLaplacianEigenvalue W := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hL := graphLaplacian_isHermitian hW_symm
  rw [minNonzeroLaplacianEigenvalue_eq_secondSmallestEigenvalue hL hcard,
    maxLaplacianEigenvalue_eq_largestEigenvalue hL]
  exact Matrix.secondSmallestEigenvalue_le_largestEigenvalue hL hcard

private lemma eigenvectorBasis_sum_eq_zero_of_eigenvalue_ne_zero [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (i : ι) (hi : (graphLaplacian_isHermitian hW_symm).eigenvalues i ≠ 0) :
    (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ ⇑((graphLaplacian_isHermitian hW_symm).eigenvectorBasis i) = 0 := by
  let hL := graphLaplacian_isHermitian hW_symm
  let v : ι → ℝ := ⇑(hL.eigenvectorBasis i)
  have hL1 : graphLaplacian W *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0 :=
    graphLaplacian_mulVec_const (rowStochastic_of_doublyStochastic hW_ds) 1
  have hmul : hL.eigenvalues i * ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v) = 0 := by
    calc hL.eigenvalues i * ((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v)
        = (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (hL.eigenvalues i • v) := by
            rw [dotProduct_smul, smul_eq_mul]
      _ = (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (graphLaplacian W *ᵥ v) := by
            rw [hL.mulVec_eigenvectorBasis]
      _ = ((graphLaplacian W)ᵀ *ᵥ fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (graphLaplacian W *ᵥ fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ v := by
            rw [(graphLaplacian_isSymm hW_symm).eq]
      _ = 0 := by
            rw [hL1, zero_dotProduct]
  exact (mul_eq_zero.mp hmul).resolve_left hi

private lemma graphLaplacian_eigenvalues₀_last_eq_zero [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι) :
    (graphLaplacian_isHermitian hW_symm).eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let hL := graphLaplacian_isHermitian hW_symm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hpsd := posSemidef_graphLaplacian hW_symm hW_ds
  let u₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hu1_ne : u₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h) i₀)
  have hex : ∃ a : ι, ⟪hL.eigenvectorBasis a, u₁⟫_ℝ ≠ 0 := by
    by_contra! hall
    have hsq : ‖u₁‖ ^ 2 = 0 := by
      rw [← hL.eigenvectorBasis.sum_sq_inner_right u₁]
      simp [hall]
    exact hu1_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  obtain ⟨a, ha⟩ := hex
  have ha0 : hL.eigenvalues a = 0 := by
    by_contra hnz
    apply ha
    have hsum0 := eigenvectorBasis_sum_eq_zero_of_eigenvalue_ne_zero hW_symm hW_ds a hnz
    simpa [u₁, PiLp.inner_apply, dotProduct] using hsum0
  obtain ⟨k, rfl⟩ := e.surjective a
  have hle : hL.eigenvalues₀ last ≤ 0 := by
    rw [← ha0, eigenvalues_equiv_apply]
    exact hL.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.isLt)
  have hge : 0 ≤ hL.eigenvalues₀ last := by
    simpa [← eigenvalues_equiv_apply hL last] using hpsd.eigenvalues_nonneg (e last)
  exact le_antisymm hle hge

/-- Repaired eigenvalue lower bound: for any symmetric doubly stochastic decentralized matrix `W`
on a connected graph `G` with `2 ≤ card ι`, the smallest nonzero Laplacian eigenvalue satisfies
`1 - ‖W - Matrix.completeConsensus ι‖ ≤ minNonzeroLaplacianEigenvalue W`. -/
theorem one_sub_sigma_le_minNonzeroLaplacianEigenvalue [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) :
    1 - ‖W - Matrix.completeConsensus ι‖ ≤ minNonzeroLaplacianEigenvalue W := by
  have : Nonempty ι := hG.nonempty
  let hL := graphLaplacian_isHermitian hW_symm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k : Fin (Fintype.card ι) := ⟨Fintype.card ι - 2, by omega⟩
  have hmin_eq : minNonzeroLaplacianEigenvalue W = hL.eigenvalues (e k) := by
    rw [minNonzeroLaplacianEigenvalue_eq_secondSmallestEigenvalue hL hcard,
      Matrix.secondSmallestEigenvalue_def, eigenvalues_equiv_apply]
  have hmin_pos : 0 < hL.eigenvalues (e k) := by
    rw [← hmin_eq]
    exact minNonzeroLaplacianEigenvalue_pos hG hcard hW_symm hW_ds hW_dec
  have horth := eigenvectorBasis_sum_eq_zero_of_eigenvalue_ne_zero hW_symm hW_ds (e k) hmin_pos.ne'
  have hbounds := graphLaplacian_eigenvector_bounds W (eigenvectorBasis_ne_zero hL (e k))
    horth (hL.mulVec_eigenvectorBasis (e k))
  rw [hmin_eq]
  exact hbounds.1

/-- Every nonzero eigenvalue of `graphLaplacian W` lies in
`Set.Icc (1 - ‖W - Matrix.completeConsensus ι‖) (maxLaplacianEigenvalue W)` when `W` is
symmetric, doubly stochastic, and decentralized on a connected graph `G`. -/
theorem graphLaplacian_eigenvalue_mem_Icc_of_ne_zero [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} (hG : G.Connected) {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm)
    (hW_ds : W ∈ doublyStochastic ℝ ι) (hW_dec : IsDecentralizedMatrix G W)
    {v : ι → ℝ} (hv0 : v ≠ 0) {μ : ℝ} (hμ0 : μ ≠ 0)
    (hμ : graphLaplacian W *ᵥ v = μ • v) :
    μ ∈ Set.Icc (1 - ‖W - Matrix.completeConsensus ι‖) (maxLaplacianEigenvalue W) := by
  have : Nonempty ι := hG.nonempty
  have hcard2 : 2 ≤ Fintype.card ι := by
    by_contra hlt
    have _ : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hconst : ∀ a b : ι, v a = v b := fun a b ↦ by rw [Subsingleton.elim a b]
    have hvL : graphLaplacian W *ᵥ v = 0 :=
      (graphLaplacian_mulVec_eq_zero_iff hG hW_symm hW_ds hW_dec v).mpr hconst
    rw [hvL] at hμ
    exact hv0 ((smul_eq_zero.mp hμ.symm).resolve_left hμ0)
  let hL := graphLaplacian_isHermitian hW_symm
  let b := hL.eigenvectorBasis
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hu0 : u ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hex : ∃ i : ι, ⟪b i, u⟫_ℝ ≠ 0 := by
    by_contra! hall
    have hsq : ‖u‖ ^ 2 = 0 := by
      rw [← b.sum_sq_inner_right u]
      simp [hall]
    exact hu0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  obtain ⟨i, hi⟩ := hex
  have hinner : μ * ⟪b i, u⟫_ℝ = hL.eigenvalues i * ⟪b i, u⟫_ℝ := by
    calc μ * ⟪b i, u⟫_ℝ
        = ⟪b i, μ • u⟫_ℝ := by rw [real_inner_smul_right]
      _ = ⟪b i, WithLp.toLp 2 (graphLaplacian W *ᵥ v)⟫_ℝ := by
            congr 1; ext j; exact (congrFun hμ j).symm
      _ = ⇑(b i) ⬝ᵥ (graphLaplacian W *ᵥ v) := by
            simp [PiLp.inner_apply, dotProduct, mul_comm]
      _ = ((graphLaplacian W)ᵀ *ᵥ ⇑(b i)) ⬝ᵥ v := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (graphLaplacian W *ᵥ ⇑(b i)) ⬝ᵥ v := by
            rw [(graphLaplacian_isSymm hW_symm).eq]
      _ = (hL.eigenvalues i • ⇑(b i)) ⬝ᵥ v := by
            rw [hL.mulVec_eigenvectorBasis]
      _ = hL.eigenvalues i * ⟪b i, u⟫_ℝ := by
            simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
              Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hμ_eq : μ = hL.eigenvalues i := mul_right_cancel₀ hi hinner
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  obtain ⟨k, rfl⟩ := e.surjective i
  have hk_eq : hL.eigenvalues (e k) = hL.eigenvalues₀ k := eigenvalues_equiv_apply hL k
  have hk_ne : hL.eigenvalues₀ k ≠ 0 := by rwa [← hk_eq, ← hμ_eq]
  have hk_lt : k.val < Fintype.card ι - 1 := by
    by_contra hge
    have hlast_eq : k = ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ :=
      Fin.ext (le_antisymm (Nat.le_sub_one_of_lt k.isLt) (le_of_not_gt hge))
    exact hk_ne (hlast_eq ▸ graphLaplacian_eigenvalues₀_last_eq_zero hW_symm hW_ds)
  have hle_min : minNonzeroLaplacianEigenvalue W ≤ μ := by
    rw [minNonzeroLaplacianEigenvalue_eq_secondSmallestEigenvalue hL hcard2,
      Matrix.secondSmallestEigenvalue_def, hμ_eq, hk_eq]
    exact hL.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp only; omega))
  have hle_max : μ ≤ maxLaplacianEigenvalue W := by
    rw [maxLaplacianEigenvalue_eq_largestEigenvalue hL, Matrix.largestEigenvalue_def, hμ_eq, hk_eq]
    exact hL.eigenvalues₀_antitone (Fin.zero_le k)
  exact ⟨(one_sub_sigma_le_minNonzeroLaplacianEigenvalue hG hcard2 hW_symm hW_ds hW_dec).trans
    hle_min, hle_max⟩

private lemma l2OpNorm_le_of_orthonormalBasis [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (M : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i : ι, ∃ c : ℝ, |c| ≤ C ∧ M *ᵥ ⇑(b i) = c • ⇑(b i)) :
    ‖M‖ ≤ C := by
  choose c hc_abs hc_mul using hM
  rw [Matrix.cstar_norm_def]
  refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M).opNorm_le_bound hC fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg x))
  have hx_repr : x = ∑ i : ι, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hMx : (EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x.ofLp) =
      b.repr.symm (WithLp.toLp 2 fun i : ι ↦ ⟪b i, x⟫_ℝ * c i) := by
    rw [← b.sum_repr_symm]
    ext j
    have hsum_x : x.ofLp = ∑ i : ι, ⟪b i, x⟫_ℝ • (b i).ofLp := by
      ext a
      have ha := congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp a) hx_repr
      simpa using ha
    rw [hsum_x, mulVec_sum]
    simp only [mulVec_smul, hc_mul, smul_smul]
    simp [Finset.sum_apply]
  have hnorm_sq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M x‖ ^ 2 =
      ∑ i : ι, (⟪b i, x⟫_ℝ * c i) ^ 2 := by
    change ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 = _
    rw [hMx, b.repr.symm.norm_map, PiLp.norm_sq_eq_of_L2]
    simp_rw [Real.norm_eq_abs, sq_abs]
  rw [mul_pow, hnorm_sq, ← b.sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_pow, mul_comm (C ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc_abs i) 2

private lemma maxLaplacianEigenvalue_le_one_add_sigma [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) :
    maxLaplacianEigenvalue W ≤ 1 + ‖W - Matrix.completeConsensus ι‖ := by
  have : Nonempty ι := hG.nonempty
  let hL := graphLaplacian_isHermitian hW_symm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have hmax_pos : 0 < maxLaplacianEigenvalue W :=
    (minNonzeroLaplacianEigenvalue_pos hG hcard hW_symm hW_ds hW_dec).trans_le
      (minNonzeroLaplacianEigenvalue_le_maxLaplacianEigenvalue hcard hW_symm)
  have heq0 : maxLaplacianEigenvalue W = hL.eigenvalues (e k₀) := by
    rw [maxLaplacianEigenvalue_eq_largestEigenvalue hL, Matrix.largestEigenvalue_def,
      eigenvalues_equiv_apply]
  have horth0 := eigenvectorBasis_sum_eq_zero_of_eigenvalue_ne_zero hW_symm hW_ds (e k₀)
    (heq0 ▸ hmax_pos.ne')
  have hb0 := graphLaplacian_eigenvector_bounds W (eigenvectorBasis_ne_zero hL (e k₀)) horth0
    (hL.mulVec_eigenvectorBasis (e k₀))
  linarith [hb0.2]

private lemma mulVec_const_of_mem_rowStochastic [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (c : ℝ) :
    A *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  simp [mulVec, dotProduct, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hA i]

private lemma one_sub_eigenvalue_nonneg_of_posSemidef [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW_psd : W.PosSemidef) (hL : (graphLaplacian W).IsHermitian) (i : ι) :
    0 ≤ 1 - hL.eigenvalues i ∧
      W *ᵥ ⇑(hL.eigenvectorBasis i) = (1 - hL.eigenvalues i) • ⇑(hL.eigenvectorBasis i) := by
  let v : ι → ℝ := ⇑(hL.eigenvectorBasis i)
  have hWv : W *ᵥ v = (1 - hL.eigenvalues i) • v := by
    have hsub : v - W *ᵥ v = hL.eigenvalues i • v := by
      simpa [v, graphLaplacian_def, sub_mulVec, one_mulVec] using hL.mulVec_eigenvectorBasis i
    ext j
    have hj := congrFun hsub j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    linarith
  refine ⟨?_, hWv⟩
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hL.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hL.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simpa [v, dotProduct, sq] using h1
  have hquad : 0 ≤ v ⬝ᵥ (W *ᵥ v) := by
    simpa [star_trivial] using hW_psd.dotProduct_mulVec_nonneg v
  rw [hWv, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hquad
  exact hquad

/-- When `W` is positive semidefinite (in addition to being symmetric, doubly stochastic, and
decentralized on a connected graph `G` with `2 ≤ card ι`), the smallest nonzero Laplacian
eigenvalue equals `1 - ‖W - Matrix.completeConsensus ι‖`. -/
theorem minNonzeroLaplacianEigenvalue_eq_one_sub_sigma_of_posSemidef [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) (hW_psd : W.PosSemidef) :
    minNonzeroLaplacianEigenvalue W = 1 - ‖W - Matrix.completeConsensus ι‖ := by
  have hle := one_sub_sigma_le_minNonzeroLaplacianEigenvalue hG hcard hW_symm hW_ds hW_dec
  have : Nonempty ι := hG.nonempty
  let hL := graphLaplacian_isHermitian hW_symm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let lam_min := minNonzeroLaplacianEigenvalue W
  have hlam_pos : 0 < lam_min := minNonzeroLaplacianEigenvalue_pos hG hcard hW_symm hW_ds hW_dec
  have hsigma_le : ‖W - Matrix.completeConsensus ι‖ ≤ 1 - lam_min := by
    have h1_sub_nn : 0 ≤ 1 - lam_min := by
      let k₁ : Fin (Fintype.card ι) := ⟨Fintype.card ι - 2, by omega⟩
      have hlam_eq : lam_min = hL.eigenvalues (e k₁) := by
        dsimp only [lam_min]
        rw [minNonzeroLaplacianEigenvalue_eq_secondSmallestEigenvalue hL hcard,
          Matrix.secondSmallestEigenvalue_def, eigenvalues_equiv_apply]
      rw [hlam_eq]
      exact (one_sub_eigenvalue_nonneg_of_posSemidef hW_psd hL (e k₁)).1
    refine l2OpNorm_le_of_orthonormalBasis hL.eigenvectorBasis
      (W - Matrix.completeConsensus ι) h1_sub_nn fun i ↦ ?_
    let v : ι → ℝ := ⇑(hL.eigenvectorBasis i)
    by_cases hi0 : hL.eigenvalues i = 0
    · refine ⟨0, by simpa using h1_sub_nn, ?_⟩
      have hvL : graphLaplacian W *ᵥ v = 0 := by
        rw [hL.mulVec_eigenvectorBasis, hi0, zero_smul]
      have hconst := (graphLaplacian_mulVec_eq_zero_iff hG hW_symm hW_ds hW_dec v).mp hvL
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hv_eq : v = fun _ ↦ v i₀ := funext fun j ↦ hconst j i₀
      change (W - Matrix.completeConsensus ι) *ᵥ v = (0 : ℝ) • v
      rw [sub_mulVec, hv_eq,
        mulVec_const_of_mem_rowStochastic (rowStochastic_of_doublyStochastic hW_ds),
        mulVec_const_of_mem_rowStochastic Matrix.completeConsensus_mem_rowStochastic,
        sub_self, zero_smul]
    · obtain ⟨hW_nn, hWv⟩ := one_sub_eigenvalue_nonneg_of_posSemidef hW_psd hL i
      refine ⟨1 - hL.eigenvalues i, ?_, ?_⟩
      · have hlam_le : lam_min ≤ hL.eigenvalues i := by
          obtain ⟨k, rfl⟩ := e.surjective i
          have hk_eq : hL.eigenvalues (e k) = hL.eigenvalues₀ k := eigenvalues_equiv_apply hL k
          have hk_lt : k.val < Fintype.card ι - 1 := by
            by_contra hge
            have hlast_eq : k = ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ :=
              Fin.ext (le_antisymm (Nat.le_sub_one_of_lt k.isLt) (le_of_not_gt hge))
            exact hi0 (hk_eq.trans
              (hlast_eq ▸ graphLaplacian_eigenvalues₀_last_eq_zero hW_symm hW_ds))
          dsimp only [lam_min]
          rw [minNonzeroLaplacianEigenvalue_eq_secondSmallestEigenvalue hL hcard,
            Matrix.secondSmallestEigenvalue_def, hk_eq]
          exact hL.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp only; omega))
        rw [abs_of_nonneg hW_nn]
        linarith
      · have horth := eigenvectorBasis_sum_eq_zero_of_eigenvalue_ne_zero hW_symm hW_ds i hi0
        have hsum0 : ∑ j : ι, v j = 0 := by simpa [dotProduct] using horth
        have hJ : Matrix.completeConsensus ι *ᵥ v = 0 :=
          (Matrix.completeConsensus_mulVec_eq_zero_iff v).mpr hsum0
        change (W - Matrix.completeConsensus ι) *ᵥ v = (1 - hL.eigenvalues i) • v
        rw [sub_mulVec, hWv, hJ, sub_zero]
  linarith

/-- The 4-cycle simple graph `C_4` on `Fin 4`. -/
def cycleGraph4 : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

instance : DecidableRel cycleGraph4.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))

/-- Counterexample weight matrix `W = (1 / 10) I_4 + (9 / 20) A_{C_4}` on `Fin 4`. -/
def erratumCounterexampleW : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (1 / 10 : ℝ) else if cycleGraph4.Adj i j then (9 / 20 : ℝ) else 0

private def hadamard4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (1 / 2 : ℝ)
    else if j = 0 then (1 / 2 : ℝ)
    else if i = j then (1 / 2 : ℝ)
    else (-1 / 2 : ℝ)

/-- Counterexample refuting the claim `λ_{m-1}(I - W) = 1 - σ` on `Fin 4`:
for `W = (1 / 10) I_4 + (9 / 20) A_{C_4}` on `C_4`, `W` is symmetric, doubly stochastic, and
decentralized on the connected graph `C_4`, with `σ = ‖W - 1 1ᵀ / 4‖₂ = 4 / 5` (`1 - σ = 1 / 5`),
yet `minNonzeroLaplacianEigenvalue W = 9 / 10 ≠ 1 - σ`. -/
theorem erratum_chebyshev_min_nonzero_eig_counterexample :
    let G := cycleGraph4
    let W := erratumCounterexampleW
    let σ := ‖W - Matrix.completeConsensus (Fin 4)‖
    G.Connected ∧ W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin 4) ∧
      IsDecentralizedMatrix G W ∧ σ = 4 / 5 ∧
      minNonzeroLaplacianEigenvalue W = 9 / 10 ∧
      minNonzeroLaplacianEigenvalue W ≠ 1 - σ := by
  dsimp only
  set W := erratumCounterexampleW
  set σ := ‖W - Matrix.completeConsensus (Fin 4)‖
  have hconn : cycleGraph4.Connected := by
    refine ⟨fun i j ↦ ?_⟩
    have h01 : cycleGraph4.Adj 0 1 := by decide
    have h12 : cycleGraph4.Adj 1 2 := by decide
    have h23 : cycleGraph4.Adj 2 3 := by decide
    have h0 : ∀ k : Fin 4, cycleGraph4.Reachable 0 k := fun k ↦ by
      fin_cases k
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (h0 i).symm.trans (h0 j)
  have hsymm : W.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, erratumCounterexampleW, cycleGraph4]
  have hds : W ∈ doublyStochastic ℝ (Fin 4) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W, erratumCounterexampleW, cycleGraph4] <;> norm_num
    · fin_cases i <;>
        simp [W, erratumCounterexampleW, cycleGraph4, Fin.sum_univ_four] <;> norm_num
    · fin_cases j <;>
        simp [W, erratumCounterexampleW, cycleGraph4, Fin.sum_univ_four] <;> norm_num
  have hdec : IsDecentralizedMatrix cycleGraph4 W := by
    rw [isDecentralizedMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W, erratumCounterexampleW, cycleGraph4]
    · fin_cases i <;> fin_cases j <;> simp [W, erratumCounterexampleW, cycleGraph4]
  have hHH : hadamard4 * hadamard4 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hHT : hadamard4ᵀ = hadamard4 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard4]
  have hB_diag : W - Matrix.completeConsensus (Fin 4) =
      hadamard4 * Matrix.diagonal ![0, 1 / 10, -4 / 5, 1 / 10] * hadamard4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, erratumCounterexampleW, cycleGraph4, hadamard4, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_four] <;> norm_num
  have hsigma : σ = 4 / 5 := by
    have hB_le : σ ≤ 4 / 5 := by
      dsimp only [σ]
      rw [Matrix.cstar_norm_def]
      refine (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
        (W - Matrix.completeConsensus (Fin 4))).opNorm_le_bound (by norm_num) fun x ↦ ?_
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg x))
      let B := W - Matrix.completeConsensus (Fin 4)
      have hB_symm : B.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_sub, hsymm.eq, Matrix.transpose_completeConsensus]
      have hBB : B * B =
          hadamard4 * Matrix.diagonal ![0, 1 / 100, 16 / 25, 1 / 100] * hadamard4 := by
        dsimp only [B]; rw [hB_diag]
        have hdiag_sq : Matrix.diagonal ![0, (1 / 10 : ℝ), -4 / 5, 1 / 10] *
            Matrix.diagonal ![0, 1 / 10, -4 / 5, 1 / 10] =
            Matrix.diagonal ![0, 1 / 100, 16 / 25, 1 / 100] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc hadamard4 hadamard4, hHH, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), hdiag_sq]
      let y : Fin 4 → ℝ := hadamard4 *ᵥ x.ofLp
      have hy_sq : y ⬝ᵥ y = x.ofLp ⬝ᵥ x.ofLp := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hHT, mulVec_mulVec, hHH, one_mulVec]
      have hBx_sq : ‖Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) B x‖ ^ 2 =
          y ⬝ᵥ (Matrix.diagonal ![0, 1 / 100, 16 / 25, 1 / 100] *ᵥ y) := by
        have h1 : ‖Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) B x‖ ^ 2 =
            x.ofLp ⬝ᵥ ((B * B) *ᵥ x.ofLp) := by
          rw [PiLp.norm_sq_eq_of_L2, ← mulVec_mulVec, dotProduct_mulVec,
            ← mulVec_transpose, hB_symm.eq]
          simp [dotProduct, sq]
        rw [h1, hBB, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec, ← mulVec_transpose, hHT]
      have hx_sq : ‖x‖ ^ 2 = y ⬝ᵥ y := by
        rw [hy_sq, PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
      rw [mul_pow, hBx_sq, hx_sq]
      simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    have hB_ge : 4 / 5 ≤ σ := by
      let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
      have hu_norm : ‖u‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
        simp [u, Fin.sum_univ_four]; norm_num
      have hBu_vec : (W - Matrix.completeConsensus (Fin 4)) *ᵥ u.ofLp = (-4 / 5 : ℝ) • u.ofLp := by
        ext i; fin_cases i <;>
          simp [u, W, erratumCounterexampleW, cycleGraph4, Matrix.mulVec, dotProduct,
            Matrix.completeConsensus_apply, Fin.sum_univ_four] <;> norm_num
      have hBu_norm : ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm
          ((W - Matrix.completeConsensus (Fin 4)) *ᵥ u.ofLp)‖ = 4 / 5 := by
        have hcoe : (EuclideanSpace.equiv (Fin 4) ℝ).symm
            ((W - Matrix.completeConsensus (Fin 4)) *ᵥ u.ofLp) = (-4 / 5 : ℝ) • u := by
          ext i; exact congrFun hBu_vec i
        rw [hcoe, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]; norm_num
      have hmul := (W - Matrix.completeConsensus (Fin 4)).l2_opNorm_mulVec u
      rw [hu_norm, mul_one, hBu_norm] at hmul; exact hmul
    exact le_antisymm hB_le hB_ge
  have hL_diag : graphLaplacian W =
      hadamard4 * Matrix.diagonal ![0, 9 / 10, 9 / 5, 9 / 10] * hadamard4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [graphLaplacian, W, erratumCounterexampleW, cycleGraph4, hadamard4,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four] <;> norm_num
  have hmin : minNonzeroLaplacianEigenvalue W = 9 / 10 := by
    have hL := graphLaplacian_isHermitian hsymm
    rw [minNonzeroLaplacianEigenvalue_eq_secondSmallestEigenvalue hL (by decide),
      Matrix.secondSmallestEigenvalue_def]
    have hchar : (graphLaplacian W).charpoly =
        (Matrix.diagonal ![0, (9 / 10 : ℝ), 9 / 5, 9 / 10]).charpoly := by
      rw [hL_diag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hHH, Matrix.one_mul]
    have hroots : (graphLaplacian W).charpoly.roots =
        ↑([(9 / 5 : ℝ), 9 / 10, 9 / 10, 0]) := by
      rw [hchar, Matrix.charpoly_diagonal,
        Polynomial.roots_prod
          (fun k : Fin 4 ↦ Polynomial.X - Polynomial.C (![0, (9 / 10 : ℝ), 9 / 5, 9 / 10] k))
          Finset.univ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _)]
      simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have huniv : (Finset.univ : Finset (Fin 4)).val = ↑([0, 1, 2, 3] : List (Fin 4)) := rfl
      rw [huniv, Multiset.map_coe]
      simp only [List.map_cons, List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.cons_coe,
        Multiset.cons_swap (9 / 10 : ℝ) (9 / 5), Multiset.cons_swap (0 : ℝ) (9 / 5),
        Multiset.cons_swap (0 : ℝ) (9 / 10), ← Multiset.cons_coe (9 / 10 : ℝ) [],
        Multiset.cons_swap (0 : ℝ) (9 / 10)]
      simp only [Multiset.cons_coe]
    have hsort : List.ofFn hL.eigenvalues₀ = [(9 / 5 : ℝ), 9 / 10, 9 / 10, 0] := by
      rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hroots]
      simp only [Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real,
        Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)))
      · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp <;> norm_num
      · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp; norm_num
      · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl; simp; norm_num
      · intro y hy; cases hy
    have hlist : List.ofFn hL.eigenvalues₀ =
        [hL.eigenvalues₀ 0, hL.eigenvalues₀ 1, hL.eigenvalues₀ 2, hL.eigenvalues₀ 3] := rfl
    rw [hlist] at hsort
    injection hsort with _ htail1
    injection htail1 with _ htail2
    injection htail2 with h2 _
  refine ⟨hconn, hsymm, hds, hdec, hsigma, hmin, ?_⟩
  rw [hmin, hsigma]; norm_num

end GraphLaplacian

/-! ### 2. Chebyshev Gossip Polynomial and Matrix -/

section ChebyshevGossip

/-- Condition-number ratio `ν = (1 - σ) / λ_1` for Chebyshev consensus acceleration. -/
@[expose] def chebyshevNu (σ lam₁ : ℝ) : ℝ :=
  (1 - σ) / lam₁

theorem chebyshevNu_def (σ lam₁ : ℝ) :
    chebyshevNu σ lam₁ = (1 - σ) / lam₁ := rfl

/-- Chebyshev contraction parameter `c_1 = (1 - √ν) / (1 + √ν)`. -/
@[expose] def chebyshevC1 (ν : ℝ) : ℝ :=
  (1 - Real.sqrt ν) / (1 + Real.sqrt ν)

theorem chebyshevC1_def (ν : ℝ) :
    chebyshevC1 ν = (1 - Real.sqrt ν) / (1 + Real.sqrt ν) := rfl

/-- Chebyshev rescaling parameter `c_2 = (1 + ν) / (1 - ν)`. -/
@[expose] def chebyshevC2 (ν : ℝ) : ℝ :=
  (1 + ν) / (1 - ν)

theorem chebyshevC2_def (ν : ℝ) :
    chebyshevC2 ν = (1 + ν) / (1 - ν) := rfl

/-- Chebyshev step-size parameter `c_3 = 2 / (λ_1 + 1 - σ)`. -/
@[expose] def chebyshevC3 (σ lam₁ : ℝ) : ℝ :=
  2 / (lam₁ + (1 - σ))

theorem chebyshevC3_def (σ lam₁ : ℝ) :
    chebyshevC3 σ lam₁ = 2 / (lam₁ + (1 - σ)) := rfl

/-- Shifted Chebyshev gossip residual polynomial on `[1 - σ, λ_1]` when `1 - σ < λ_1`, and the
exact annihilating power `(1 - c_3 X)^t` when `1 - σ = λ_1`. -/
@[expose] def chebyshevGossipPoly (t : ℕ) (σ lam₁ : ℝ) : Polynomial ℝ :=
  if 1 - σ < lam₁ then
    Polynomial.chebyshevResidualPoly t (1 - σ) lam₁
  else
    (1 - Polynomial.C (chebyshevC3 σ lam₁) * Polynomial.X) ^ t

theorem chebyshevGossipPoly_def (t : ℕ) (σ lam₁ : ℝ) :
    chebyshevGossipPoly t σ lam₁ =
      if 1 - σ < lam₁ then
        Polynomial.chebyshevResidualPoly t (1 - σ) lam₁
      else
        (1 - Polynomial.C (chebyshevC3 σ lam₁) * Polynomial.X) ^ t := rfl

/-- Accelerated Chebyshev gossip weight matrix `I - P_t(c_3 L)` obtained by evaluating the
residual polynomial `chebyshevGossipPoly t σ λ_1` (`1 - P_t(c_3 X)`) at `L = graphLaplacian W`. -/
@[expose] def chebyshevGossipMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (σ lam₁ : ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  Polynomial.aeval (graphLaplacian W) (chebyshevGossipPoly t σ lam₁)

theorem chebyshevGossipMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (σ lam₁ : ℝ) (t : ℕ) :
    chebyshevGossipMatrix W σ lam₁ t =
      Polynomial.aeval (graphLaplacian W) (chebyshevGossipPoly t σ lam₁) := rfl

/-- Inner Chebyshev consensus step count `⌈1 / √ν⌉` when `1 - σ < λ_1` (and `1` when
`1 - σ = λ_1`). -/
@[expose] def chebyshevStepCount (σ lam₁ : ℝ) : ℕ :=
  if 1 - σ < lam₁ then Nat.ceil (1 / Real.sqrt (chebyshevNu σ lam₁)) else 1

theorem chebyshevStepCount_def (σ lam₁ : ℝ) :
    chebyshevStepCount σ lam₁ =
      if 1 - σ < lam₁ then Nat.ceil (1 / Real.sqrt (chebyshevNu σ lam₁)) else 1 := rfl

/-- Explicit Chebyshev polynomial ratio representation: when `0 < 1 - σ < λ_1` and `1 ≤ t`,
`chebyshevGossipPoly t σ λ_1 = T_t(c_2 (1 - c_3 X)) / T_t(c_2)`. -/
theorem chebyshevGossipPoly_eq_sub_T_div {σ lam₁ : ℝ} (hpos : 0 < 1 - σ)
    (hlt : 1 - σ < lam₁) {t : ℕ} (_ht : 1 ≤ t) :
    let ν := chebyshevNu σ lam₁
    chebyshevGossipPoly t σ lam₁ =
      Polynomial.C (((Polynomial.Chebyshev.T ℝ t).eval (chebyshevC2 ν))⁻¹) *
        (Polynomial.Chebyshev.T ℝ t).comp
          (Polynomial.C (chebyshevC2 ν) *
            (1 - Polynomial.C (chebyshevC3 σ lam₁) * Polynomial.X)) := by
  intro ν
  have hlam : 0 < lam₁ := hpos.trans hlt
  have hsub : lam₁ - (1 - σ) ≠ 0 := (sub_pos.mpr hlt).ne'
  have hadd : lam₁ + (1 - σ) ≠ 0 := by positivity
  have hc2_eq : chebyshevC2 ν = (lam₁ + (1 - σ)) / (lam₁ - (1 - σ)) := by
    change (1 + (1 - σ) / lam₁) / (1 - (1 - σ) / lam₁) = (lam₁ + (1 - σ)) / (lam₁ - (1 - σ))
    field_simp [hlam.ne', hsub]
  have haff_eq : Polynomial.C (chebyshevC2 ν) *
      (1 - Polynomial.C (chebyshevC3 σ lam₁) * Polynomial.X) =
      Polynomial.chebyshevAffineMap (1 - σ) lam₁ := by
    rw [Polynomial.chebyshevAffineMap_def, hc2_eq, chebyshevC3_def, mul_sub, mul_one,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    field_simp [hsub, hadd]
  rw [chebyshevGossipPoly_def, ite_eq_left_iff.2 fun h ↦ absurd hlt h,
    Polynomial.chebyshevResidualPoly_def, haff_eq, hc2_eq]

/-- Normalization at zero: `(chebyshevGossipPoly t σ λ_1).eval 0 = 1` for `0 < 1 - σ` and
`1 ≤ t`. -/
@[simp]
theorem chebyshevGossipPoly_eval_zero {σ lam₁ : ℝ} (hpos : 0 < 1 - σ) {t : ℕ} (ht : 1 ≤ t) :
    (chebyshevGossipPoly t σ lam₁).eval 0 = 1 := by
  rw [chebyshevGossipPoly_def]
  split_ifs with hlt
  · exact Polynomial.chebyshevResidualPoly_eval_zero ht hpos hlt
  · simp

private lemma aeval_mulVec_const_of_mulVec_const_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (P : Polynomial ℝ) :
    Polynomial.aeval L P *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_mulVec, Polynomial.eval_add, ihp, ihq]
    rfl
  | monomial n a =>
    rcases n with _ | n
    · ext i
      simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
    · have hpow : (L ^ (n + 1)) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
        rw [pow_succ, ← mulVec_mulVec, hL, mulVec_zero]
      simp [← Polynomial.C_mul_X_pow_eq_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mulVec, hpow]
      rfl

/-- Row sums of `chebyshevGossipMatrix W σ λ_1 t` equal `1` when `W` has row sums `1`,
`0 < 1 - σ`, and `1 ≤ t`. -/
theorem chebyshevGossipMatrix_rowSum_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, W i j = 1)
    {σ lam₁ : ℝ} (hpos : 0 < 1 - σ) {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    ∑ j, chebyshevGossipMatrix W σ lam₁ t i j = 1 := by
  have hL1 : graphLaplacian W *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext a
    have hWa : (W *ᵥ fun _ ↦ (1 : ℝ)) a = 1 := by
      simp [mulVec, dotProduct, hrow a]
    rw [graphLaplacian_def, sub_mulVec, one_mulVec, Pi.sub_apply, hWa, sub_self, Pi.zero_apply]
  have hmul := aeval_mulVec_const_of_mulVec_const_zero hL1 (chebyshevGossipPoly t σ lam₁)
  rw [chebyshevGossipPoly_eval_zero hpos ht] at hmul
  have hi := congrFun hmul i
  simpa [chebyshevGossipMatrix, mulVec, dotProduct] using hi

private lemma transpose_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (P : Polynomial ℝ) :
    (Polynomial.aeval A P)ᵀ = Polynomial.aeval Aᵀ P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Matrix.transpose_add, ihp, ihq]
  | monomial n a =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.transpose_smul, Matrix.transpose_pow]

/-- Column sums of `chebyshevGossipMatrix W σ λ_1 t` equal `1` when `W` has column sums `1`,
`0 < 1 - σ`, and `1 ≤ t`. -/
theorem chebyshevGossipMatrix_colSum_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hcol : ∀ j, ∑ i, W i j = 1)
    {σ lam₁ : ℝ} (hpos : 0 < 1 - σ) {t : ℕ} (ht : 1 ≤ t) (j : ι) :
    ∑ i, chebyshevGossipMatrix W σ lam₁ t i j = 1 := by
  have hWT_row : ∀ i, ∑ k, Wᵀ i k = 1 := fun i ↦ by
    simpa [Matrix.transpose_apply] using hcol i
  have hT : (chebyshevGossipMatrix W σ lam₁ t)ᵀ = chebyshevGossipMatrix Wᵀ σ lam₁ t := by
    rw [chebyshevGossipMatrix_def, transpose_aeval, graphLaplacian_transpose,
      chebyshevGossipMatrix_def]
  calc ∑ i, chebyshevGossipMatrix W σ lam₁ t i j
      = ∑ i, (chebyshevGossipMatrix W σ lam₁ t)ᵀ j i := rfl
    _ = ∑ i, chebyshevGossipMatrix Wᵀ σ lam₁ t j i := by rw [hT]
    _ = 1 := chebyshevGossipMatrix_rowSum_one hWT_row hpos ht j

/-- Symmetry of `chebyshevGossipMatrix W σ λ_1 t` whenever `W` is symmetric. -/
theorem chebyshevGossipMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (σ lam₁ : ℝ) (t : ℕ) :
    (chebyshevGossipMatrix W σ lam₁ t).IsSymm := by
  rw [Matrix.IsSymm, chebyshevGossipMatrix_def, transpose_aeval, (graphLaplacian_isSymm hW).eq]

end ChebyshevGossip

/-! ### 3. Three-Term Chebyshev Inner Loop Equivalence -/

section ChebyshevInnerLoop

/-- Scalar Chebyshev denominator sequence: `a_0 = 1`, `a_1 = c_2`,
`a_{s+2} = 2 c_2 a_{s+1} - a_s`. -/
@[expose] def chebyshevScalarSeq (c₂ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c₂
  | s + 2 => 2 * c₂ * chebyshevScalarSeq c₂ (s + 1) - chebyshevScalarSeq c₂ s

@[simp, grind =]
theorem chebyshevScalarSeq_zero (c₂ : ℝ) :
    chebyshevScalarSeq c₂ 0 = 1 := rfl

@[simp, grind =]
theorem chebyshevScalarSeq_one (c₂ : ℝ) :
    chebyshevScalarSeq c₂ 1 = c₂ := rfl

@[simp, grind =]
theorem chebyshevScalarSeq_add_two (c₂ : ℝ) (s : ℕ) :
    chebyshevScalarSeq c₂ (s + 2) =
      2 * c₂ * chebyshevScalarSeq c₂ (s + 1) - chebyshevScalarSeq c₂ s := rfl

/-- Three-term Chebyshev vector iteration on `PiLp 2 (fun _ : ι ↦ E)`:
`z^0 = x`, `z^1 = c_2 (I - c_3 L) x`, `z^{s+2} = 2 c_2 (I - c_3 L) z^{s+1} - z^s`. -/
@[expose] def chebyshevVecSeq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Matrix ι ι ℝ) (c₂ c₃ : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ℕ → PiLp 2 fun _ : ι ↦ E
  | 0 => x
  | 1 => Matrix.kronIdMap (c₂ • (1 - c₃ • L)) x
  | s + 2 =>
      Matrix.kronIdMap ((2 * c₂) • (1 - c₃ • L)) (chebyshevVecSeq L c₂ c₃ x (s + 1)) -
        chebyshevVecSeq L c₂ c₃ x s

@[simp, grind =]
theorem chebyshevVecSeq_zero {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Matrix ι ι ℝ) (c₂ c₃ : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    chebyshevVecSeq L c₂ c₃ x 0 = x := rfl

@[simp, grind =]
theorem chebyshevVecSeq_one {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Matrix ι ι ℝ) (c₂ c₃ : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    chebyshevVecSeq L c₂ c₃ x 1 = Matrix.kronIdMap (c₂ • (1 - c₃ • L)) x := rfl

@[simp, grind =]
theorem chebyshevVecSeq_add_two {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Matrix ι ι ℝ) (c₂ c₃ : ℝ) (x : PiLp 2 fun _ : ι ↦ E) (s : ℕ) :
    chebyshevVecSeq L c₂ c₃ x (s + 2) =
      Matrix.kronIdMap ((2 * c₂) • (1 - c₃ • L)) (chebyshevVecSeq L c₂ c₃ x (s + 1)) -
        chebyshevVecSeq L c₂ c₃ x s := rfl

/-- Closed form for the scalar Chebyshev sequence: `chebyshevScalarSeq c_2 s = T_s(c_2)`. -/
theorem chebyshevScalarSeq_eq_eval_T (c₂ : ℝ) (s : ℕ) :
    chebyshevScalarSeq c₂ s = (Polynomial.Chebyshev.T ℝ s).eval c₂ := by
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more s ih0 ih1 =>
    rw [chebyshevScalarSeq_add_two, ih0, ih1,
      show ((s + 2 : ℕ) : ℤ) = (s : ℤ) + 2 by omega, Polynomial.Chebyshev.T_add_two]
    simp

private lemma chebyshevVecSeq_eq_kronIdMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Matrix ι ι ℝ) (c₂ c₃ : ℝ) (x : PiLp 2 fun _ : ι ↦ E) (s : ℕ) :
    chebyshevVecSeq L c₂ c₃ x s =
      Matrix.kronIdMap
        (Polynomial.aeval L ((Polynomial.Chebyshev.T ℝ s).comp
          (Polynomial.C c₂ * (1 - Polynomial.C c₃ * Polynomial.X)))) x := by
  let Q : Polynomial ℝ := Polynomial.C c₂ * (1 - Polynomial.C c₃ * Polynomial.X)
  have hQ_eval : Polynomial.aeval L Q = c₂ • (1 - c₃ • L) := by
    simp [Q, Algebra.algebraMap_eq_smul_one]
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [chebyshevVecSeq_one]
    simp [Algebra.algebraMap_eq_smul_one]
  | more s ih0 ih1 =>
    rw [chebyshevVecSeq_add_two, ih0, ih1]
    have hT : (Polynomial.Chebyshev.T ℝ (s + 2 : ℕ)).comp Q =
        Polynomial.C 2 * Q * ((Polynomial.Chebyshev.T ℝ (s + 1 : ℕ)).comp Q) -
          (Polynomial.Chebyshev.T ℝ s).comp Q := by
      have hs1 : (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) := by omega
      have h2 : ((2 : ℕ) : Polynomial ℝ) = 2 := by norm_num
      rw [show ((s + 2 : ℕ) : ℤ) = (s : ℤ) + 2 by omega, Polynomial.Chebyshev.T_add_two, hs1,
        Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
        Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.C_ofNat, h2]
    have h2Q : Polynomial.aeval L (Polynomial.C 2 * Q) = (2 * c₂) • (1 - c₃ • L) := by
      rw [map_mul, Polynomial.aeval_C, hQ_eval, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_smul]
    rw [hT, map_sub, map_mul, h2Q, Matrix.kronIdMap_sub, Matrix.kronIdMap_mul,
      LinearMap.sub_apply, LinearMap.comp_apply]

/-- Equivalence between the three-term Chebyshev consensus loop and `chebyshevGossipMatrix`:
when `0 < 1 - σ < λ_1` and `1 ≤ t`, `a_t⁻¹ • z^t = (chebyshevGossipMatrix W σ λ_1 t ⊗ I) x`. -/
theorem chebyshevVecSeq_div_scalar_eq_kronIdMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix ι ι ℝ) {σ lam₁ : ℝ} (hpos : 0 < 1 - σ) (hlt : 1 - σ < lam₁)
    (x : PiLp 2 fun _ : ι ↦ E) {t : ℕ} (ht : 1 ≤ t) :
    let ν := chebyshevNu σ lam₁
    let c₂ := chebyshevC2 ν
    let c₃ := chebyshevC3 σ lam₁
    (chebyshevScalarSeq c₂ t)⁻¹ • chebyshevVecSeq (graphLaplacian W) c₂ c₃ x t =
      Matrix.kronIdMap (chebyshevGossipMatrix W σ lam₁ t) x := by
  intro ν c₂ c₃
  rw [chebyshevGossipMatrix_def, chebyshevGossipPoly_eq_sub_T_div hpos hlt ht,
    map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Matrix.kronIdMap_smul, LinearMap.smul_apply,
    chebyshevVecSeq_eq_kronIdMap (graphLaplacian W) c₂ c₃ x t,
    chebyshevScalarSeq_eq_eval_T c₂ t]

end ChebyshevInnerLoop

/-! ### 4. Chebyshev Spectral Contraction and Communication Complexity Bounds -/

section ChebyshevContraction

/-- Exact closed-form evaluation of `T_t(c_2)` for `0 < ν < 1`:
`T_t((1 + ν) / (1 - ν)) = (1 + c_1^{2t}) / (2 c_1^t)` where `c_1 = (1 - √ν) / (1 + √ν)`. -/
theorem chebyshev_T_eval_c2 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (t : ℕ) :
    let c₁ := chebyshevC1 ν
    (Polynomial.Chebyshev.T ℝ t).eval (chebyshevC2 ν) =
      (1 + c₁ ^ (2 * t)) / (2 * c₁ ^ t) := by
  intro c₁
  have hsq_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν0
  have hsq_lt : Real.sqrt ν < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hν1)
  have hden1 : 1 + Real.sqrt ν ≠ 0 := by positivity
  have hden2 : 1 - Real.sqrt ν ≠ 0 := (sub_pos.mpr hsq_lt).ne'
  have hc1_ne : c₁ ≠ 0 := div_ne_zero hden2 hden1
  have hsub_nu : 1 - ν ≠ 0 := (sub_pos.mpr hν1).ne'
  have hc2_eq : chebyshevC2 ν = (c₁ + c₁⁻¹) / 2 := by
    rw [chebyshevC2_def]
    have hc1_eq : c₁ = (1 - Real.sqrt ν) / (1 + Real.sqrt ν) := rfl
    rw [hc1_eq, inv_div]
    have hsq2 : Real.sqrt ν * Real.sqrt ν = ν := Real.mul_self_sqrt hν0.le
    field_simp [hden1, hden2, hsub_nu]
    nlinarith [hsq2]
  rw [hc2_eq]
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, mul_one, pow_one]
    field_simp [hc1_ne]
    ring
  | more s ih0 ih1 =>
    have hs1 : (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) := by omega
    rw [show ((s + 2 : ℕ) : ℤ) = (s : ℤ) + 2 by omega, Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [hs1, ih0, ih1]
    field_simp [hc1_ne]
    ring

/-- Reciprocal closed form `T_t(c_2)⁻¹ = 2 c_1^t / (1 + c_1^{2t})` for `0 < ν < 1`. -/
theorem inv_chebyshev_T_eval_c2 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (t : ℕ) :
    let c₁ := chebyshevC1 ν
    ((Polynomial.Chebyshev.T ℝ t).eval (chebyshevC2 ν))⁻¹ =
      2 * c₁ ^ t / (1 + c₁ ^ (2 * t)) := by
  intro c₁
  rw [chebyshev_T_eval_c2 hν0 hν1 t, inv_div]

private lemma aeval_mulVec_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) {v : ι → ℝ} {μ : ℝ} (hv : L *ᵥ v = μ • v) (P : Polynomial ℝ) :
    Polynomial.aeval L P *ᵥ v = (P.eval μ) • v := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_mulVec, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (L ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', ← mulVec_mulVec, ihk, mulVec_smul, hv, smul_smul, mul_comm, ← pow_succ']
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      hpow, smul_smul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]

/-- Chebyshev consensus contraction bound: for a symmetric doubly stochastic decentralized matrix
`W` on a connected graph `G` with `2 ≤ card ι`, `σ = ‖W - completeConsensus ι‖`,
`λ_1 = maxLaplacianEigenvalue W`, and `1 ≤ t`:
* if `1 - σ < λ_1`, then `‖chebyshevGossipMatrix W σ λ_1 t - completeConsensus ι‖ ≤
  2 * c_1^t / (1 + c_1^{2t})`;
* if `1 - σ = λ_1`, then `‖chebyshevGossipMatrix W σ λ_1 t - completeConsensus ι‖ = 0`. -/
theorem l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] {G : SimpleGraph ι} (hG : G.Connected)
    (_hcard : 2 ≤ Fintype.card ι) {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm)
    (hW_ds : W ∈ doublyStochastic ℝ ι) (hW_dec : IsDecentralizedMatrix G W)
    {t : ℕ} (ht : 1 ≤ t) :
    let σ := ‖W - Matrix.completeConsensus ι‖
    let lam₁ := maxLaplacianEigenvalue W
    let c₁ := chebyshevC1 (chebyshevNu σ lam₁)
    (1 - σ < lam₁ →
      ‖chebyshevGossipMatrix W σ lam₁ t - Matrix.completeConsensus ι‖ ≤
        2 * c₁ ^ t / (1 + c₁ ^ (2 * t))) ∧
    (1 - σ = lam₁ →
      ‖chebyshevGossipMatrix W σ lam₁ t - Matrix.completeConsensus ι‖ = 0) := by
  intro σ lam₁ c₁
  have : Nonempty ι := hG.nonempty
  have hsigma_lt : σ < 1 := static_spectral_lt_one_of_connected hG hW_ds hW_dec
  have hpos : 0 < 1 - σ := sub_pos.mpr hsigma_lt
  let hL := graphLaplacian_isHermitian hW_symm
  have hP0 : (chebyshevGossipPoly t σ lam₁).eval 0 = 1 :=
    chebyshevGossipPoly_eval_zero hpos ht
  have hspec_action : ∀ i : ι,
      (chebyshevGossipMatrix W σ lam₁ t - Matrix.completeConsensus ι) *ᵥ
        ⇑(hL.eigenvectorBasis i) =
      (if hL.eigenvalues i = 0 then 0 else
        (chebyshevGossipPoly t σ lam₁).eval (hL.eigenvalues i)) •
        ⇑(hL.eigenvectorBasis i) := fun i ↦ by
    let v : ι → ℝ := ⇑(hL.eigenvectorBasis i)
    rw [sub_mulVec, chebyshevGossipMatrix_def,
      aeval_mulVec_of_eigenvector (graphLaplacian W) (hL.mulVec_eigenvectorBasis i)]
    by_cases hi0 : hL.eigenvalues i = 0
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hi0 h, hi0, hP0, one_smul, zero_smul]
      have hvL : graphLaplacian W *ᵥ v = 0 := by
        rw [hL.mulVec_eigenvectorBasis, hi0, zero_smul]
      have hconst := (graphLaplacian_mulVec_eq_zero_iff hG hW_symm hW_ds hW_dec v).mp hvL
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hv_eq : v = fun _ ↦ v i₀ := funext fun j ↦ hconst j i₀
      have hJv : Matrix.completeConsensus ι *ᵥ v = v := by
        rw [hv_eq, mulVec_const_of_mem_rowStochastic Matrix.completeConsensus_mem_rowStochastic]
      rw [hJv, sub_self]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hi0]
      have horth := eigenvectorBasis_sum_eq_zero_of_eigenvalue_ne_zero hW_symm hW_ds i hi0
      have hsum0 : ∑ j : ι, v j = 0 := by simpa [dotProduct] using horth
      have hJv : Matrix.completeConsensus ι *ᵥ v = 0 :=
        (Matrix.completeConsensus_mulVec_eq_zero_iff v).mpr hsum0
      rw [hJv, sub_zero]
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have hlam_pos : 0 < lam₁ := hpos.trans hlt
    have hnu0 : 0 < chebyshevNu σ lam₁ := div_pos hpos hlam_pos
    have hnu1 : chebyshevNu σ lam₁ < 1 := (div_lt_one hlam_pos).mpr hlt
    have hbound_nn : 0 ≤ 2 * c₁ ^ t / (1 + c₁ ^ (2 * t)) := by
      have hc1_pos : 0 < c₁ := by
        have hsq_pos : 0 < Real.sqrt (chebyshevNu σ lam₁) := Real.sqrt_pos.mpr hnu0
        have hsq_lt : Real.sqrt (chebyshevNu σ lam₁) < 1 :=
          (Real.sqrt_lt' one_pos).mpr (by simpa using hnu1)
        exact div_pos (sub_pos.mpr hsq_lt) (by positivity)
      positivity
    refine l2OpNorm_le_of_orthonormalBasis hL.eigenvectorBasis
      (chebyshevGossipMatrix W σ lam₁ t - Matrix.completeConsensus ι) hbound_nn fun i ↦ ?_
    refine ⟨if hL.eigenvalues i = 0 then 0 else
      (chebyshevGossipPoly t σ lam₁).eval (hL.eigenvalues i), ?_, hspec_action i⟩
    split_ifs with hi0
    · simpa using hbound_nn
    · have hv0 : (⇑(hL.eigenvectorBasis i) : ι → ℝ) ≠ 0 := eigenvectorBasis_ne_zero hL i
      have hmem := graphLaplacian_eigenvalue_mem_Icc_of_ne_zero hG hW_symm hW_ds hW_dec hv0 hi0
        (hL.mulVec_eigenvectorBasis i)
      rw [chebyshevGossipPoly_def, ite_eq_left_iff.2 fun h ↦ absurd hlt h]
      have habs := Polynomial.abs_eval_chebyshevResidualPoly_le ht hpos hlt hmem
      have hc2_eq : (lam₁ + (1 - σ)) / (lam₁ - (1 - σ)) = chebyshevC2 (chebyshevNu σ lam₁) := by
        rw [chebyshevC2_def, chebyshevNu_def]
        have hsub : lam₁ - (1 - σ) ≠ 0 := (sub_pos.mpr hlt).ne'
        field_simp [hlam_pos.ne', hsub]
      rw [hc2_eq, inv_chebyshev_T_eval_c2 hnu0 hnu1 t] at habs
      exact habs
  · have hle0 : ‖chebyshevGossipMatrix W σ lam₁ t - Matrix.completeConsensus ι‖ ≤ 0 := by
      refine l2OpNorm_le_of_orthonormalBasis hL.eigenvectorBasis
        (chebyshevGossipMatrix W σ lam₁ t - Matrix.completeConsensus ι) le_rfl fun i ↦ ?_
      refine ⟨if hL.eigenvalues i = 0 then 0 else
        (chebyshevGossipPoly t σ lam₁).eval (hL.eigenvalues i), ?_, hspec_action i⟩
      split_ifs with hi0
      · simp
      · have hv0 : (⇑(hL.eigenvectorBasis i) : ι → ℝ) ≠ 0 := eigenvectorBasis_ne_zero hL i
        have hmem := graphLaplacian_eigenvalue_mem_Icc_of_ne_zero hG hW_symm hW_ds hW_dec hv0 hi0
          (hL.mulVec_eigenvectorBasis i)
        have heig_eq : hL.eigenvalues i = 1 - σ :=
          le_antisymm (heq ▸ hmem.2) hmem.1
        have hnot : ¬ (1 - σ < lam₁) := by linarith
        rw [chebyshevGossipPoly_def, ite_eq_right_iff.2 fun h ↦ absurd h hnot]
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, heig_eq]
        have hc3_mul : chebyshevC3 σ lam₁ * (1 - σ) = 1 := by
          rw [chebyshevC3_def, ← heq]
          field_simp [hpos.ne']
          ring
        rw [hc3_mul, sub_self, zero_pow (by omega), abs_zero]
    exact le_antisymm hle0 (norm_nonneg _)

/-- Exponential decay of `c_1^t` once `t ≥ chebyshevStepCount σ λ_1`:
for `0 < 1 - σ < λ_1` and `t ≥ chebyshevStepCount σ λ_1`, `c_1^t ≤ (Real.exp 1)⁻¹`. -/
theorem chebyshevC1_pow_le_inv_exp {σ lam₁ : ℝ} (hpos : 0 < 1 - σ)
    (hlt : 1 - σ < lam₁) {t : ℕ} (ht : chebyshevStepCount σ lam₁ ≤ t) :
    chebyshevC1 (chebyshevNu σ lam₁) ^ t ≤ (Real.exp 1)⁻¹ := by
  have hlam : 0 < lam₁ := hpos.trans hlt
  have hnu0 : 0 < chebyshevNu σ lam₁ := div_pos hpos hlam
  have hnu1 : chebyshevNu σ lam₁ < 1 := (div_lt_one hlam).mpr hlt
  set s := Real.sqrt (chebyshevNu σ lam₁)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnu0
  have hs_lt : s < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hnu1)
  have hc1_pos : 0 < chebyshevC1 (chebyshevNu σ lam₁) := div_pos (sub_pos.mpr hs_lt) (by positivity)
  have hc1_le : chebyshevC1 (chebyshevNu σ lam₁) ≤ 1 - s := by
    rw [chebyshevC1_def, div_le_iff₀ (by positivity)]; nlinarith
  have hexp_s : 1 - s ≤ (Real.exp s)⁻¹ := by
    rw [← Real.exp_neg]; simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-s)
  have hpow_le : chebyshevC1 (chebyshevNu σ lam₁) ^ t ≤ ((Real.exp s)⁻¹) ^ t :=
    pow_le_pow_left₀ hc1_pos.le (hc1_le.trans hexp_s) t
  have hceil : (1 : ℝ) ≤ (t : ℝ) * s := by
    have hstep : chebyshevStepCount σ lam₁ = Nat.ceil (1 / s) := by
      rw [chebyshevStepCount_def, ite_eq_left_iff.2 fun h ↦ absurd hlt h]
    have h1s : 1 / s ≤ (t : ℝ) := (Nat.le_ceil (1 / s)).trans (by exact_mod_cast (hstep ▸ ht))
    exact (div_le_iff₀ hs_pos).mp h1s
  have hinv_le : ((Real.exp s)⁻¹) ^ t ≤ (Real.exp 1)⁻¹ := by
    rw [inv_pow, ← Real.exp_nat_mul s t]
    exact inv_anti₀ (Real.exp_pos 1) (Real.exp_le_exp.mpr hceil)
  exact hpow_le.trans hinv_le

/-- Rational upper bound `2 u / (1 + u^2) ≤ 65 / 100` for `0 ≤ u ≤ (Real.exp 1)⁻¹`. -/
theorem two_mul_div_one_add_sq_le_65_div_100 {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ (Real.exp 1)⁻¹) :
    2 * u / (1 + u ^ 2) ≤ 65 / 100 := by
  have hexp_gt : (27182818283 / 10000000000 : ℝ) < Real.exp 1 :=
    lt_of_eq_of_lt (by norm_num) Real.exp_one_gt_d9
  have hu_le : u ≤ 368 / 1000 :=
    hu1.trans ((inv_anti₀ (by norm_num) hexp_gt.le).trans (by norm_num))
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hid : (65 : ℝ) * (1 + u ^ 2) - 2 * u * 100 =
      202560 / 1000000 + (368 / 1000 - u) * (200 - 65 * (368 / 1000 + u)) := by ring
  nlinarith

/-- Lower bound `1 ≤ chebyshevStepCount σ λ_1` whenever `0 < 1 - σ`. -/
theorem one_le_chebyshevStepCount {σ lam₁ : ℝ} (hpos : 0 < 1 - σ) :
    1 ≤ chebyshevStepCount σ lam₁ := by
  rw [chebyshevStepCount_def]
  split_ifs with hlt
  · exact Nat.one_le_ceil_iff.mpr
      (one_div_pos.mpr (Real.sqrt_pos.mpr (div_pos hpos (hpos.trans hlt))))
  · exact le_rfl

/-- Uniform `65 / 100` spectral contraction bound for `chebyshevGossipMatrix` after
`chebyshevStepCount` inner steps: for any symmetric doubly stochastic decentralized `W` on a
connected graph `G` with `2 ≤ card ι` and any `t ≥ chebyshevStepCount σ λ_1`,
`‖chebyshevGossipMatrix W σ λ_1 t - completeConsensus ι‖ ≤ 65 / 100`. -/
theorem l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le_65_div_100 {ι : Type*}
    [Fintype ι] [DecidableEq ι] {G : SimpleGraph ι} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card ι) {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm)
    (hW_ds : W ∈ doublyStochastic ℝ ι) (hW_dec : IsDecentralizedMatrix G W)
    {t : ℕ}
    (ht : chebyshevStepCount ‖W - Matrix.completeConsensus ι‖ (maxLaplacianEigenvalue W) ≤ t) :
    ‖chebyshevGossipMatrix W ‖W - Matrix.completeConsensus ι‖ (maxLaplacianEigenvalue W) t -
      Matrix.completeConsensus ι‖ ≤ 65 / 100 := by
  have : Nonempty ι := hG.nonempty
  set σ := ‖W - Matrix.completeConsensus ι‖
  set lam₁ := maxLaplacianEigenvalue W
  have hpos : 0 < 1 - σ := sub_pos.mpr (static_spectral_lt_one_of_connected hG hW_ds hW_dec)
  have hle_lam₁ : 1 - σ ≤ lam₁ :=
    (one_sub_sigma_le_minNonzeroLaplacianEigenvalue hG hcard hW_symm hW_ds hW_dec).trans
      (minNonzeroLaplacianEigenvalue_le_maxLaplacianEigenvalue hcard hW_symm)
  have ht1 : 1 ≤ t := (one_le_chebyshevStepCount hpos).trans ht
  rcases lt_or_eq_of_le hle_lam₁ with hlt | heq
  · have hnu1 : chebyshevNu σ lam₁ < 1 := (div_lt_one (hpos.trans hlt)).mpr hlt
    have hbound := (l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le
      hG hcard hW_symm hW_ds hW_dec ht1).1 hlt
    set c₁ := chebyshevC1 (chebyshevNu σ lam₁)
    have hc1_nn : 0 ≤ c₁ := by
      have hsq_lt : Real.sqrt (chebyshevNu σ lam₁) < 1 :=
        (Real.sqrt_lt' one_pos).mpr (by simpa using hnu1)
      exact div_nonneg (sub_nonneg.mpr hsq_lt.le) (by positivity)
    have h65 := two_mul_div_one_add_sq_le_65_div_100 (pow_nonneg hc1_nn t)
      (chebyshevC1_pow_le_inv_exp hpos hlt ht)
    rw [show 2 * t = t * 2 by ring, pow_mul] at hbound
    exact hbound.trans h65
  · rw [(l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le
      hG hcard hW_symm hW_ds hW_dec ht1).2 heq]
    norm_num

/-- Inner Chebyshev step-count upper bound: for any symmetric doubly stochastic decentralized
matrix `W` on a connected graph `G` with `2 ≤ card ι`,
`chebyshevStepCount σ λ_1 ≤ ⌈√(2 / (1 - σ))⌉`, establishing the `O(1 / √(1 - σ))` inner
communication complexity per outer iteration. -/
theorem chebyshevStepCount_le_ceil_sqrt_two_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) :
    let σ := ‖W - Matrix.completeConsensus ι‖
    let lam₁ := maxLaplacianEigenvalue W
    chebyshevStepCount σ lam₁ ≤ Nat.ceil (Real.sqrt (2 / (1 - σ))) := by
  intro σ lam₁
  have : Nonempty ι := hG.nonempty
  have hpos : 0 < 1 - σ := sub_pos.mpr (static_spectral_lt_one_of_connected hG hW_ds hW_dec)
  rw [chebyshevStepCount_def]
  split_ifs with hlt
  · have hlam_pos : 0 < lam₁ := hpos.trans hlt
    have hlam_le_two : lam₁ ≤ 2 := by
      have hmax := maxLaplacianEigenvalue_le_one_add_sigma hG hcard hW_symm hW_ds hW_dec
      linarith
    have hinv_sqrt : 1 / Real.sqrt (chebyshevNu σ lam₁) = Real.sqrt (lam₁ / (1 - σ)) := by
      rw [chebyshevNu_def, Real.sqrt_div hpos.le, one_div, inv_div, Real.sqrt_div hlam_pos.le]
    rw [hinv_sqrt]
    exact Nat.ceil_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlam_le_two hpos.le))
  · exact Nat.one_le_ceil_iff.mpr (Real.sqrt_pos.mpr (div_pos two_pos hpos))

private lemma consensusProjMatrix_mul_of_rowSum_colSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, M i j = 1) (hcol : ∀ j, ∑ i, M i j = 1) :
    Matrix.consensusProjMatrix ι * M =
      (M - Matrix.completeConsensus ι) * Matrix.consensusProjMatrix ι := by
  have hcp : Matrix.consensusProjMatrix ι = 1 - Matrix.completeConsensus ι := by
    rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix]; abel
  have hJM : Matrix.completeConsensus ι * M = Matrix.completeConsensus ι := by
    ext i j; simp [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.mul_sum, hcol j]
  have hMJ : M * Matrix.completeConsensus ι = Matrix.completeConsensus ι := by
    ext i j; simp [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.sum_mul, hrow i]
  rw [hcp, sub_mul, one_mul, mul_sub, mul_one, sub_mul, hJM, hMJ,
    Matrix.completeConsensus_mul_self]
  abel

/-- Consensus projection contraction for `chebyshevGossipMatrix` after `chebyshevStepCount` inner
steps: for any symmetric doubly stochastic decentralized `W` on a connected graph `G` with
`2 ≤ card ι` and any `t ≥ chebyshevStepCount σ λ_1`,
`‖consensusProj ((chebyshevGossipMatrix W σ λ_1 t ⊗ I) x)‖ ≤ (65 / 100) * ‖consensusProj x‖`. -/
theorem norm_consensusProj_chebyshevGossipMatrix_le {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph ι} (hG : G.Connected) (hcard : 2 ≤ Fintype.card ι)
    {W : Matrix ι ι ℝ} (hW_symm : W.IsSymm) (hW_ds : W ∈ doublyStochastic ℝ ι)
    (hW_dec : IsDecentralizedMatrix G W) {t : ℕ}
    (ht : chebyshevStepCount ‖W - Matrix.completeConsensus ι‖ (maxLaplacianEigenvalue W) ≤ t)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖consensusProj (Matrix.kronIdMap
      (chebyshevGossipMatrix W ‖W - Matrix.completeConsensus ι‖ (maxLaplacianEigenvalue W) t)
      x)‖ ≤ (65 / 100 : ℝ) * ‖consensusProj x‖ := by
  have : Nonempty ι := hG.nonempty
  set σ := ‖W - Matrix.completeConsensus ι‖
  set lam₁ := maxLaplacianEigenvalue W
  have hpos : 0 < 1 - σ := sub_pos.mpr (static_spectral_lt_one_of_connected hG hW_ds hW_dec)
  have ht1 : 1 ≤ t := (one_le_chebyshevStepCount hpos).trans ht
  have hcomm : consensusProj (Matrix.kronIdMap (chebyshevGossipMatrix W σ lam₁ t) x) =
      Matrix.kronIdMap (chebyshevGossipMatrix W σ lam₁ t - Matrix.completeConsensus ι)
        (consensusProj x) := by
    rw [consensusProj_def, consensusProj_def, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
      consensusProjMatrix_mul_of_rowSum_colSum
        (chebyshevGossipMatrix_rowSum_one (sum_row_of_mem_doublyStochastic hW_ds) hpos ht1)
        (chebyshevGossipMatrix_colSum_one (sum_col_of_mem_doublyStochastic hW_ds) hpos ht1),
      Matrix.kronIdMap_mul, LinearMap.comp_apply]
  rw [hcomm]
  exact norm_kronIdMap_le_of_l2OpNorm_le (by norm_num)
    (l2OpNorm_chebyshevGossipMatrix_sub_completeConsensus_le_65_div_100
      hG hcard hW_symm hW_ds hW_dec ht)
    (consensusProj x)

end ChebyshevContraction

end Papers.arxiv_2104_02596

end
