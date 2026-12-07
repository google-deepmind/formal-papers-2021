/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Yuan, Hui Zhang, Hongxia Wang,
   "Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence", arXiv:2101.04807 (v2),
   https://arxiv.org/abs/2101.04807, DOI: https://doi.org/10.1002/mma.7990. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_04807.NoisyConvergence

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Lean Counterexamples for Literal Source Statements in `arXiv:2101.04807v2`

Counterexamples (under standard Lean axioms) establishing that the literal source claims documented
under `## Formalization Notes` in `Papers/arxiv_2101_04807/README.md` for Algorithm ``,
Table 1, Lemma ``, and Theorem `` fail as literally written in
`docsiamart.tex` while satisfying every stated hypothesis of the
source claim (alongside `Papers.arxiv_2101_04807.lemma_inequality_errata_witnesses` in
`Preliminaries.lean` and the Theorem `` witnesses in
`Papers.arxiv_2101_04807.ErrataMain`).

## Main declarations

- **Algorithm `` (`lines 338, 377`)**:
  - `Papers.arxiv_2101_04807.erratum_algorithm_codomain_one_witness`,
  - `Papers.arxiv_2101_04807.erratum_algorithm_uniform_prob_witness`.
- **Table 1 & Lemma `` (`lines 216, 221, 225, 229, 443`)**:
  - `Papers.arxiv_2101_04807.erratum_errorbound_singVal_witness`,
  - `Papers.arxiv_2101_04807.erratum_table1_residual_norm_witness`,
  - `Papers.arxiv_2101_04807.erratum_table1_rk_residual_norm_witness`.
- **Theorem `` & Remark (`lines 547, 549, 584, 599, 613`)**:
  - `Papers.arxiv_2101_04807.erratum_noiseT_inexact_bound_witness`,
  - `Papers.arxiv_2101_04807.erratum_noiseT_exact_bound_witness`,
  - `Papers.arxiv_2101_04807.erratum_noiseT_exact_step_hyperplane_witness`,
  - `Papers.arxiv_2101_04807.erratum_noiseT_beta_ge_two_mismatch_witness`,
  - `Papers.arxiv_2101_04807.erratum_noiseT_beta_ge_two_norm_witness`,
  - `Papers.arxiv_2101_04807.erratum_noiseT_remark_ratio_witness`.

## Source correspondence

Anchored to `docsiamart.tex` (`arXiv:2101.04807v2`, `Table 1`,
``, ``, and ``). Every repaired theorem is established in
`Preliminaries.lean`, `Algorithm.lean`, `ErrorBound.lean`, `Convergence.lean`, and
`NoisyConvergence.lean`.
-/

public section

namespace Papers.arxiv_2101_04807

open Filter Finset Matrix PaperLib Set Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### Shared concrete `Fin 1`, `Fin 2`, `Fin 3` helpers -/

section Helpers

private lemma one_finOne_isBpSolution {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 < c) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ c
    let xHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 c
    (∀ i : Fin 1, ‖rowVec A i‖ = 1) ∧ b ≠ 0 ∧ IsBpSolution A b lam xHat := by
  intro A b xHat
  have hnorm : ∀ i : Fin 1, ‖rowVec A i‖ = 1 := fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [A, rowVec_apply]
  have hb_ne : b ≠ 0 := fun h0 ↦ hc.ne' (congrFun h0 0)
  have hfeas : A *ᵥ xHat.ofLp = b := by
    ext i; obtain rfl := Subsingleton.elim i 0
    simp [A, b, xHat, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ c + lam
  have hv₀_sub :
      Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective lam) xHat := by
    rw [mem_hilbertSubdiff_bpObjective_iff hlam]
    ext j; obtain rfl := Subsingleton.elim j 0
    have h0 : (Matrix.toEuclideanLin Aᵀ v₀) 0 = c + lam := by
      rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [A, v₀, colVec_apply]
    rw [EuclideanSpace.softThreshold_apply, h0, Real.softThreshold_of_ge hlam (by linarith)]
    simp [xHat, EuclideanSpace.single]
  exact ⟨hnorm, hb_ne, isBpSolution_of_mem_hilbertSubdiff_range_transpose A b lam hfeas hv₀_sub⟩

private lemma one_finOne_singVal_eq_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue = 1 ∧
      submatrixSmallestNonzeroSingularValue A = 1 := by
  intro A
  set T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hT_norm : ∀ u : EuclideanSpace ℝ (Fin 1), ‖T u‖ = ‖u‖ := fun u ↦ by
    have hcoord : T u 0 = u 0 := by
      change (Matrix.toEuclideanLin A u) 0 = u 0
      rw [toEuclideanLin_apply_eq_inner_rowVec, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_one]
      simp [A, rowVec_apply]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one, hcoord]
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have h1 := hT_norm (EuclideanSpace.single 0 1)
    rw [h0, zero_apply, norm_zero, PiLp.norm_single, norm_one] at h1
    exact zero_ne_one h1
  obtain ⟨v, _, hv_norm, hv_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hT_ne
  have hsing : T.smallestNonzeroSingularValue = 1 := by rw [← hv_eq, hT_norm v, hv_norm]
  have hinj : Function.Injective (Matrix.toEuclideanLin A) := by
    intro u v huv
    apply sub_eq_zero.mp
    rw [← norm_eq_zero, ← hT_norm (u - v)]
    change ‖Matrix.toEuclideanLin A (u - v)‖ = 0
    rw [map_sub, huv, sub_self, norm_zero]
  exact ⟨hsing, (submatrixSmallestNonzeroSingularValue_eq_of_injective hinj).trans hsing⟩

private lemma finOne_absMinNonzero_single {c : ℝ} (hc : 0 < c) :
    absMinNonzero (EuclideanSpace.single (0 : Fin 1) c) = c := by
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 c
  have hne : x ≠ 0 := fun h0 ↦ by
    have h : c = 0 := by
      simpa [x, EuclideanSpace.single] using congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
    exact hc.ne' h
  have hset : {j : Fin 1 | x j ≠ 0} = {0} := by
    ext j; obtain rfl := Subsingleton.elim j 0; simp [x, EuclideanSpace.single, hc.ne']
  have himg : ((fun j : Fin 1 ↦ |x j|) '' {j : Fin 1 | x j ≠ 0}) = {c} := by
    rw [hset]
    ext r
    simp [x, EuclideanSpace.single, abs_of_pos hc]
  rw [absMinNonzero_def, dite_eq_left hne, himg, csInf_singleton]

private lemma finOne_sskmStateDist_one (kind : SskmStepKind) (bObs : Fin 1 → ℝ) (lam : ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    sskmStateDist kind A bObs bObs lam (fun _ ↦ 1) 1 =
      Finsupp.single (sskmRowStep kind A bObs lam (0, 0) 0) 1 := by
  intro A
  have hrow : ∀ i : Fin 1, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
    simp [A, rowVec_apply] at h
  have hgr : greedyRowIndex A bObs (0 : EuclideanSpace ℝ (Fin 1)) Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨0⟩) = 0 := Subsingleton.elim _ _
  rw [sskmStateDist_succ, sskmStateDist_zero, Finsupp.linearCombination_single, one_smul,
    sskmTransitionDist_self kind le_rfl hrow bObs bObs lam (0, 0), hgr]

private lemma finOne_b_diff_norm_le {r s δ : ℝ} (h : |r - s| ≤ δ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ r) - WithLp.toLp 2 (fun _ : Fin 1 ↦ s)‖ ≤ δ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  refine Real.sqrt_le_iff.mpr ⟨(abs_nonneg _).trans h, ?_⟩
  change ‖r - s‖ ^ 2 ≤ δ ^ 2
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma one_finOne_maxRowL1Norm :
    Matrix.maxRowL1Norm (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hrow : ∀ i : Fin 1, Matrix.rowL1Norm A i = 1 := fun i ↦ by
    rw [Matrix.rowL1Norm_def, Fin.sum_univ_one]
    simp [A]
  refine le_antisymm
    ((Matrix.maxRowL1Norm_le_iff A).mpr ⟨zero_le_one, fun i ↦ le_of_eq (hrow i)⟩) ?_
  simpa only [hrow 0] using Matrix.rowL1Norm_le_maxRowL1Norm A 0

private lemma exactStep_finOne_coord {c lam r : ℝ} (hc : c ≠ 0) (hlam : 0 ≤ lam)
    {st : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hst : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
    c * (sskmRowStep .exact A (fun _ ↦ r) lam st 0).1 0 = r := by
  intro A
  have ha : rowVec A 0 ≠ 0 := fun h0 ↦ hc (by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
    simpa [A, rowVec_apply] using h)
  have hex := exactStepsize_spec one_pos (strongConvexOn_bpObjective hlam)
    (continuous_bpObjective lam) ha r hst
  have hmem : (sskmRowStep .exact A (fun _ ↦ r) lam st 0).1 ∈
      InnerProductSpace.hyperplane (rowVec A 0) r := by
    have hgrad : gradient (fenchelConj (bpObjective lam))
        (st.2 - exactStepsize (bpObjective lam) (rowVec A 0) r st.2 • rowVec A 0) =
        (sskmRowStep .exact A (fun _ ↦ r) lam st 0).1 := by
      rw [gradient_fenchelConj_bpObjective hlam, sskmRowStep_def]
    rw [← hgrad, hex.2.1]
    exact bregmanProj_mem one_pos (strongConvexOn_bpObjective hlam) (continuous_bpObjective lam)
      (InnerProductSpace.hyperplane_nonempty_of_ne_zero ha r)
      (InnerProductSpace.isClosed_hyperplane _ _) (InnerProductSpace.convex_hyperplane _ _) hst
  rw [InnerProductSpace.mem_hyperplane_iff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one] at hmem
  simpa [A, rowVec_apply, mul_comm] using hmem

private lemma one_finN_singVal_eq_one {n : ℕ} (hn : 0 < n) :
    ContinuousLinearMap.smallestNonzeroSingularValue
        (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)).toContinuousLinearMap = 1 ∧
      submatrixSmallestNonzeroSingularValue (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  set A : Matrix (Fin n) (Fin n) ℝ := 1
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hT_id : ∀ u : EuclideanSpace ℝ (Fin n), T u = u := fun u ↦ by
    ext j
    change (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) u) j = u j
    rw [Matrix.toLpLin_apply, Matrix.one_mulVec]
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u ⟨0, hn⟩)
      (by rw [← hT_id e₀, h0, zero_apply] : e₀ = 0)
    simp [e₀, EuclideanSpace.single] at h
  obtain ⟨v, _, hv_norm, hv_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hT_ne
  have hsing : T.smallestNonzeroSingularValue = 1 := by rw [← hv_eq, hT_id v, hv_norm]
  have hinj : Function.Injective (Matrix.toEuclideanLin A) := fun u v huv ↦ by
    have h : T u = T v := huv
    rwa [hT_id u, hT_id v] at h
  exact ⟨hsing, (submatrixSmallestNonzeroSingularValue_eq_of_injective hinj).trans hsing⟩

private lemma one_finN_rowVec {n : ℕ} (i : Fin n) :
    rowVec (1 : Matrix (Fin n) (Fin n) ℝ) i = EuclideanSpace.single i 1 := by
  ext j
  simp [rowVec_apply, EuclideanSpace.single, Matrix.one_apply, eq_comm]

end Helpers

/-! ### Algorithm `` counterexamples (`lines 338, 377`) -/

section AlgorithmErrata

/-- Counterexample witness for Step 1 (`line 338`): `p_k` can attain probability `1 ∉ [0, 1)`,
realized when `m = 1` and `β_k = 1`. -/
theorem erratum_algorithm_codomain_one_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i : Fin 1, ‖rowVec A i‖ = 1) ∧
      sskmSubsetProb A b 1 0 Finset.univ = 1 ∧
      sskmSubsetProb A b 1 0 Finset.univ ∉ Set.Ico (0 : ℝ) 1 := by
  intro A b
  obtain ⟨hnorm, _, _⟩ := one_finOne_isBpSolution zero_le_one zero_lt_one
  have hrow : ∀ i : Fin 1, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hprob : sskmSubsetProb A b 1 0 Finset.univ = 1 :=
    sskmSubsetProb_self le_rfl hrow b 0
  exact ⟨hnorm, hprob, by rw [hprob, Set.mem_Ico]; norm_num⟩

/-- Counterexample witness for Algorithm `` (`line 377`): `p_x(τ_k) = 1 / m` differs
from `1 / choose m β` and does not sum to `1` over `powersetCard β univ` when `m = 4, β = 2`. -/
theorem erratum_algorithm_uniform_prob_witness :
    let A : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 4 → ℝ := fun _ ↦ 1
    let xHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    (∀ i : Fin 4, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 1 xHat ∧
      (∑ _τ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)), (1 / (4 : ℝ))) = 3 / 2 ∧
      sskmSubsetProb A b 2 0 ({0, 1} : Finset (Fin 4)) = 1 / 6 ∧
      sskmSubsetProb A b 2 0 ({0, 1} : Finset (Fin 4)) ≠ 1 / (4 : ℝ) := by
  intro A b xHat
  have hnorm : ∀ i : Fin 4, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [A, rowVec_apply]
  have hb_ne : b ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hfeas : A *ᵥ xHat.ofLp = b := by
    ext i
    simp [A, b, xHat, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hv₀_sub :
      Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective 1) xHat := by
    rw [mem_hilbertSubdiff_bpObjective_iff zero_le_one]
    ext j; obtain rfl := Subsingleton.elim j 0
    have h0 : (Matrix.toEuclideanLin Aᵀ v₀) 0 = 2 := by
      rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      trans (∑ _i : Fin 4, (1 / 2 : ℝ))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [A, v₀, colVec_apply]
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
    rw [EuclideanSpace.softThreshold_apply, h0, Real.softThreshold_of_ge zero_le_one (by norm_num)]
    simp [xHat, EuclideanSpace.single]
    norm_num
  have hsol : IsBpSolution A b 1 xHat :=
    isBpSolution_of_mem_hilbertSubdiff_range_transpose A b 1 hfeas hv₀_sub
  have hsum : (∑ _τ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)), (1 / (4 : ℝ))) =
      3 / 2 := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hmem : ({0, 1} : Finset (Fin 4)) ∈
      Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)) := by decide
  have hprob : sskmSubsetProb A b 2 0 ({0, 1} : Finset (Fin 4)) = 1 / 6 := by
    rw [sskmSubsetProb_eq_one_div_choose hnorm b (by norm_num) 0 hmem,
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  exact ⟨hnorm, hb_ne, hsol, hsum, hprob, by rw [hprob]; norm_num⟩

end AlgorithmErrata

/-! ### Lemma `` and Table 1 counterexamples (`lines 216, 221, 225, 229, 443`) -/

section ErrorBoundAndTable1Errata

private lemma erratum_errorbound_singVal_ortho :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 17 / 19 else if j = 1 then 6 / 19 else 6 / 19)
      else (if j = 0 then 6 / 19 else if j = 1 then 1 / 19 else -18 / 19)
    (∀ i : Fin 2, ‖rowVec A i‖ = 1) ∧
      (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue = 1 ∧
      0 < submatrixSmallestNonzeroSingularValue A ∧
      submatrixSmallestNonzeroSingularValue A ≤ 1 / 19 := by
  intro A
  have hnorm : ∀ i : Fin 2, ‖rowVec A i‖ = 1 := fun i ↦ by
    fin_cases i <;>
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [A, rowVec_apply]; norm_num
  set S := (Matrix.toEuclideanLin A).toContinuousLinearMap
  set T := (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap
  have hT_adj : S.adjoint = T := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (inner_toEuclideanLin_transpose_eq A u z).symm
  have hT_norm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖T u‖ = ‖u‖ := fun u ↦ by
    have hc : ∀ k : Fin 3, (Matrix.toEuclideanLin Aᵀ u) k =
        if k = 0 then (17 * u 0 + 6 * u 1) / 19
        else if k = 1 then (6 * u 0 + u 1) / 19
        else (6 * u 0 - 18 * u 1) / 19 := fun k ↦ by
      rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      fin_cases k <;> simp [A, colVec_apply] <;> ring
    have hsq : ‖T u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]
      change ((Matrix.toEuclideanLin Aᵀ u) 0) ^ 2 + ((Matrix.toEuclideanLin Aᵀ u) 1) ^ 2 +
          ((Matrix.toEuclideanLin Aᵀ u) 2) ^ 2 = _
      rw [hc 0, hc 1, hc 2]
      norm_num
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have h := hT_norm (EuclideanSpace.single 0 1)
    rw [h0, zero_apply, norm_zero, PiLp.norm_single, norm_one] at h
    exact zero_ne_one h
  obtain ⟨v, _, hv_norm, hv_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hT_ne
  have hsing : S.smallestNonzeroSingularValue = 1 := by
    rw [← ContinuousLinearMap.smallestNonzeroSingularValue_adjoint S, hT_adj,
      ← hv_eq, hT_norm v, hv_norm]
  have hAne : A ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; norm_num [A] at this
  have hσ_pos : 0 < submatrixSmallestNonzeroSingularValue A :=
    (submatrixSmallestNonzeroSingularValue_pos_iff A).mpr hAne
  let J : Finset (Fin 3) := {0, 1}
  let idx0 : J := ⟨0, by simp [J]⟩
  let idx1 : J := ⟨1, by simp [J]⟩
  have hsum_J (f : J → ℝ) : (∑ j : J, f j) = f idx0 + f idx1 := by
    have heq : (Finset.univ : Finset J) = {idx0, idx1} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (by simpa [J] using hk : k = 0 ∨ k = 1) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [heq, Finset.sum_pair (fun h ↦ by
      have := congrArg Subtype.val h; norm_num [idx0, idx1] at this)]
  have hker : LinearMap.ker (colSubmatrixOp A J).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hu' : colSubmatrixOp A J u = 0 := hu
    have hu0 : colSubmatrixOp A J u 0 = 0 := by rw [hu', PiLp.zero_apply]
    have hu1 : colSubmatrixOp A J u 1 = 0 := by rw [hu', PiLp.zero_apply]
    rw [colSubmatrixOp_apply, hsum_J] at hu0 hu1
    have h0' : (17 / 19 : ℝ) * u idx0 + (6 / 19 : ℝ) * u idx1 = 0 := by
      simpa [A, idx0, idx1] using hu0
    have h1' : (6 / 19 : ℝ) * u idx0 + (1 / 19 : ℝ) * u idx1 = 0 := by
      simpa [A, idx0, idx1] using hu1
    ext ⟨k, hk⟩
    rcases (by simpa [J] using hk : k = 0 ∨ k = 1) with rfl | rfl
    · change u idx0 = 0; linarith
    · change u idx1 = 0; linarith
  let u₀ : EuclideanSpace ℝ J := WithLp.toLp 2 fun j ↦ if j.1 = 0 then (-1 : ℝ) else 3
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ J ↦ z idx0) h0
    simp [u₀, idx0] at h
  have hu₀_mem : u₀ ∈ (LinearMap.ker (colSubmatrixOp A J).toLinearMap)ᗮ := by rw [hker]; simp
  have hMu0 : colSubmatrixOp A J u₀ 0 = 1 / 19 := by
    rw [colSubmatrixOp_apply, hsum_J]
    simp [A, u₀, idx0, idx1]; norm_num
  have hMu1 : colSubmatrixOp A J u₀ 1 = -3 / 19 := by
    rw [colSubmatrixOp_apply, hsum_J]
    simp [A, u₀, idx0, idx1]; norm_num
  have hnorm_Mu : ‖colSubmatrixOp A J u₀‖ = (1 / 19 : ℝ) * ‖u₀‖ := by
    have hsq : ‖colSubmatrixOp A J u₀‖ ^ 2 = ((1 / 19 : ℝ) * ‖u₀‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, hMu0, hMu1, hsum_J]
      simp [u₀, idx0, idx1]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hJ_ne : colSubmatrixOp A J ≠ 0 := fun h0 ↦ by
    have h := hMu0; rw [h0, zero_apply, PiLp.zero_apply] at h; norm_num at h
  have hsing_le :=
    ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hu₀_mem
  rw [hnorm_Mu] at hsing_le
  exact ⟨hnorm, hsing, hσ_pos, (submatrixSmallestNonzeroSingularValue_le A hJ_ne).trans
    (le_of_mul_le_mul_right hsing_le (norm_pos_iff.mpr hu₀_ne))⟩

private lemma erratum_errorbound_singVal_bpSolution :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 17 / 19 else if j = 1 then 6 / 19 else 6 / 19)
      else (if j = 0 then 6 / 19 else if j = 1 then 1 / 19 else -18 / 19)
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1163 / 570 else 406 / 570
    let xHat : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun j : Fin 3 ↦ if j = 0 then 67 / 30 else if j = 1 then 4 / 30 else 0
    b ≠ 0 ∧ IsBpSolution A b 1 xHat ∧ absMinNonzero xHat = 4 / 30 := by
  intro A b xHat
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b] at this
  have hfeas : A *ᵥ xHat.ofLp = b := by
    ext i; fin_cases i <;>
      · simp [A, b, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 107 / 30 else 4 / 30
  have hv₀_sub :
      Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective 1) xHat := by
    rw [mem_hilbertSubdiff_bpObjective_iff zero_le_one]
    ext j
    have hv_coord (k : Fin 3) : (Matrix.toEuclideanLin Aᵀ v₀) k =
        if k = 0 then 97 / 30 else if k = 1 then 34 / 30 else 1 := by
      rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      fin_cases k <;> simp [A, v₀, colVec_apply] <;> norm_num
    fin_cases j
    · change xHat 0 = Real.softThreshold 1 ((Matrix.toEuclideanLin Aᵀ v₀) 0)
      rw [hv_coord 0, Real.softThreshold_of_ge zero_le_one (by norm_num)]
      change (67 / 30 : ℝ) = 97 / 30 - 1; norm_num
    · change xHat 1 = Real.softThreshold 1 ((Matrix.toEuclideanLin Aᵀ v₀) 1)
      rw [hv_coord 1, Real.softThreshold_of_ge zero_le_one (by norm_num)]
      change (4 / 30 : ℝ) = 34 / 30 - 1; norm_num
    · change xHat 2 = Real.softThreshold 1 ((Matrix.toEuclideanLin Aᵀ v₀) 2)
      rw [hv_coord 2, Real.softThreshold_of_abs_le (by norm_num)]
      rfl
  have hsol : IsBpSolution A b 1 xHat :=
    isBpSolution_of_mem_hilbertSubdiff_range_transpose A b 1 hfeas hv₀_sub
  have habs_min : absMinNonzero xHat = 4 / 30 := by
    have hne : xHat ≠ 0 := isBpSolution_ne_zero hb_ne hsol
    have hset : {j : Fin 3 | xHat j ≠ 0} = {0, 1} := by
      ext j; fin_cases j <;> simp [xHat]
    have himg : ((fun j : Fin 3 ↦ |xHat j|) '' {j : Fin 3 | xHat j ≠ 0}) = {67 / 30, 4 / 30} := by
      rw [hset]; ext r; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl | rfl, rfl⟩ <;> [left; right] <;> simp [xHat] <;> norm_num
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, by simp [xHat]; norm_num⟩
        · exact ⟨1, Or.inr rfl, by simp [xHat]; norm_num⟩
    rw [absMinNonzero_def, dite_eq_left hne, himg]
    exact le_antisymm (csInf_le ⟨4 / 30, by rintro z (rfl | rfl) <;> norm_num⟩ (by simp))
      (le_csInf (by simp) fun z hz ↦ by rcases hz with rfl | rfl <;> norm_num)
  exact ⟨hb_ne, hsol, habs_min⟩

/-- Counterexample witness for Table 1 (`line 216`) and Lemma `` (`line 443`):
on a `2 × 3` orthonormal-row matrix with nearly collinear first two columns
(`A = (1/19)[[17, 6, 6], [6, 1, -18]]`), `σ_min^+(A) = 1` whereas `0 < σ̃_min(A) ≤ 1/19`, and
`\eqref{error}` fails when `σ̃_min(A)` is replaced by `σ_min^+(A)`. -/
theorem erratum_errorbound_singVal_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 17 / 19 else if j = 1 then 6 / 19 else 6 / 19)
      else (if j = 0 then 6 / 19 else if j = 1 then 1 / 19 else -18 / 19)
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1163 / 570 else 406 / 570
    let xHat : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun j : Fin 3 ↦ if j = 0 then 67 / 30 else if j = 1 then 4 / 30 else 0
    let y : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 88 / 30 else 61 / 30
    let xStar : EuclideanSpace ℝ (Fin 3) := Matrix.toEuclideanLin Aᵀ y
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.softThreshold 1 xStar
    (∀ i : Fin 2, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 1 xHat ∧
      xStar ∈ Optimization.hilbertSubdiff (bpObjective 1) x ∧
      xStar ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ) ∧
      (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue = 1 ∧
      0 < submatrixSmallestNonzeroSingularValue A ∧
      submatrixSmallestNonzeroSingularValue A ≤ 1 / 19 ∧
      (1 / (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) *
          ((absMinNonzero xHat + 2 * 1) / absMinNonzero xHat) *
          ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 <
        bregmanDist (bpObjective 1) xStar x xHat := by
  intro A b xHat y xStar x
  obtain ⟨hnorm, hsing, hσ_pos, hσ_le⟩ := erratum_errorbound_singVal_ortho
  obtain ⟨hb_ne, hsol, habs_min⟩ := erratum_errorbound_singVal_bpSolution
  have hx_sub : xStar ∈ Optimization.hilbertSubdiff (bpObjective 1) x :=
    (mem_hilbertSubdiff_bpObjective_iff zero_le_one x xStar).mpr rfl
  have hxStar_c (k : Fin 3) : xStar k =
      if k = 0 then 98 / 30 else if k = 1 then 31 / 30 else -1 := by
    rw [show xStar = Matrix.toEuclideanLin Aᵀ y from rfl, ← inner_colVec,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases k <;> simp [A, y, colVec_apply] <;> norm_num
  have hx_c (k : Fin 3) : x k = if k = 0 then 68 / 30 else if k = 1 then 1 / 30 else 0 := by
    rw [show x = EuclideanSpace.softThreshold 1 xStar from rfl, EuclideanSpace.softThreshold_apply,
      hxStar_c k]
    fin_cases k
    · simpa [Real.softThreshold_of_ge zero_le_one (by norm_num : (1 : ℝ) ≤ 98 / 30)] using by
        norm_num
    · simpa [Real.softThreshold_of_ge zero_le_one (by norm_num : (1 : ℝ) ≤ 31 / 30)] using by
        norm_num
    · exact Real.softThreshold_of_abs_le (by norm_num : |(-1 : ℝ)| ≤ 1)
  have hD_lb : 1 / 180 ≤ bregmanDist (bpObjective 1) xStar x xHat := by
    have hsc := strongConvexOn_add_inner_add_sq_le (strongConvexOn_bpObjective zero_le_one)
      hx_sub (y := xHat)
    rw [bregmanDist_apply]
    have hnorm_diff : ‖x - xHat‖ ^ 2 = 1 / 90 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (x 0 - xHat 0) ^ 2 + (x 1 - xHat 1) ^ 2 + (x 2 - xHat 2) ^ 2 = 1 / 90
      rw [hx_c 0, hx_c 1, hx_c 2]
      norm_num [xHat]
    linarith
  have hres_sq : ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 = 1 / 32490 := by
    rw [norm_toEuclideanLin_sub_sq, Fin.sum_univ_two]
    have hr (i : Fin 2) : ⟪rowVec A i, x⟫_ℝ - b i = if i = 0 then -1 / 570 else 3 / 570 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial]
      change x 0 * rowVec A i 0 + x 1 * rowVec A i 1 + x 2 * rowVec A i 2 - b i = _
      rw [hx_c 0, hx_c 1, hx_c 2]
      fin_cases i <;> simp [A, rowVec_apply, b] <;> norm_num
    rw [hr 0, hr 1]
    norm_num
  refine ⟨hnorm, hb_ne, hsol, hx_sub, ⟨y, rfl⟩, hsing, hσ_pos, hσ_le, ?_⟩
  rw [hsing, habs_min, hres_sq]
  linarith [hD_lb]

/-- Counterexample witness for Table 1 (`lines 225, 229`): SRK/SSKM convergence rates contract
expected Bregman distance `D_f^{x*}(x_k, xHat)`, not the squared residual `‖A x_k - b‖²`, which
need not decrease after step 1 when `x₁ = S_λ(b) = 0`. -/
theorem erratum_table1_residual_norm_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 2
    let lam : ℝ := 10
    let xHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let β : ℕ → ℕ := fun _ ↦ 1
    (∀ i : Fin 1, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b lam xHat ∧
      sskmContractionFactor A lam 1 1 xHat *
          ‖Matrix.toEuclideanLin A 0 - WithLp.toLp 2 b‖ ^ 2 <
        distExpect (sskmStateDist .inexact A b b lam β 1)
          (fun st ↦ ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2) := by
  intro A b lam xHat β
  obtain ⟨hnorm, hb_ne, hsol⟩ :=
    one_finOne_isBpSolution (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) < 2)
  have hsing := one_finOne_singVal_eq_one
  have hq : sskmContractionFactor A lam 1 1 xHat = 21 / 22 := by
    rw [sskmContractionFactor_pos A (by norm_num : (0 : ℝ) < 10), hsing.2,
      finOne_absMinNonzero_single (by norm_num)]
    norm_num [lam]
  have hstep1 : (sskmRowStep .inexact A b lam (0, 0) 0).1 = 0 := by
    rw [sskmRowStep_inexact_of_norm_eq_one b lam (0, 0) (hnorm 0), inner_zero_right]
    ext j; obtain rfl := Subsingleton.elim j 0
    rw [EuclideanSpace.softThreshold_apply]
    exact Real.softThreshold_of_abs_le (by simp [b, lam]; norm_num)
  have hres0 : ‖Matrix.toEuclideanLin A 0 - WithLp.toLp 2 b‖ ^ 2 = 4 := by
    rw [norm_toEuclideanLin_sub_sq, Fin.sum_univ_one, inner_zero_right]
    norm_num [b]
  refine ⟨hnorm, hb_ne, hsol, ?_⟩
  rw [finOne_sskmStateDist_one .inexact b lam, distExpect_single, hstep1, hres0, hq]
  norm_num

/-- Counterexample witness for Table 1 row 1 (`RK`, `lines 216, 221`): even at `λ = 0`, RK
contracts expected iterate distance `‖x_k - xHat‖²` rather than expected squared residual
`‖A x_k - b‖²`. -/
theorem erratum_table1_rk_residual_norm_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i.1 < 2 then (if j = 0 then 1 else 0) else (if j = 0 then 3 / 5 else 4 / 5)
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then -1 else 3
    let b : Fin 3 → ℝ := fun i ↦ if i.1 < 2 then -1 else 9 / 5
    let β : ℕ → ℕ := fun _ ↦ 1
    (∀ i : Fin 3, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 0 xHat ∧
      (1 - (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 /
          (3 : ℝ)) * ‖Matrix.toEuclideanLin A 0 - WithLp.toLp 2 b‖ ^ 2 <
        distExpect (sskmStateDist .inexact A b b 0 β 1)
          (fun st ↦ ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2) := by
  intro A xHat b β
  have hnorm : ∀ i : Fin 3, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    fin_cases i
    · simp [A, rowVec_apply]
    · simp [A, rowVec_apply]
    · simp [A, rowVec_apply]; norm_num
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b] at this
  have hfeas : A *ᵥ xHat.ofLp = b := by
    ext i
    fin_cases i
    · simp [A, b, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [A, b, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [A, b, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hsol : IsBpSolution A b 0 xHat := by
    refine ⟨hfeas, fun z hz ↦ ?_⟩
    have hz0 : z 0 = -1 := by
      have h0 := congrFun hz 0
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hz1 : z 1 = 3 := by
      have h2 := congrFun hz 2
      simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
      norm_num [hz0] at h2
      linarith
    have hzeq : z = xHat := by
      ext j
      fin_cases j <;> simp [xHat, hz0, hz1]
    rw [hzeq]
  have hres0 : ‖Matrix.toEuclideanLin A 0 - WithLp.toLp 2 b‖ ^ 2 = 131 / 25 := by
    rw [norm_toEuclideanLin_sub_sq, Fin.sum_univ_three]
    simp [inner_zero_right, b]
    norm_num
  have hlhs :
      (1 - (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 /
          (3 : ℝ)) * ‖Matrix.toEuclideanLin A 0 - WithLp.toLp 2 b‖ ^ 2 ≤ 131 / 25 := by
    rw [hres0]
    have hσ_nn :
        0 ≤ (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 /
          (3 : ℝ) := by
      have hσ := ContinuousLinearMap.smallestNonzeroSingularValue_nonneg
        (Matrix.toEuclideanLin A).toContinuousLinearMap
      positivity
    nlinarith
  have hstep : ∀ i : Fin 3, (sskmRowStep .inexact A b 0 (0, 0) i).1 = b i • rowVec A i := fun i ↦ by
    rw [sskmRowStep_inexact_of_norm_eq_one b 0 (0, 0) (hnorm i), inner_zero_right,
      EuclideanSpace.softThreshold_zero_left]
    simp
  have hres_step (i : Fin 3) :
      ‖Matrix.toEuclideanLin A (sskmRowStep .inexact A b 0 (0, 0) i).1 -
          WithLp.toLp 2 b‖ ^ 2 =
        if i.1 < 2 then 144 / 25 else 5408 / 625 := by
    rw [hstep i, norm_toEuclideanLin_sub_sq, Fin.sum_univ_three]
    have hcoord (k : Fin 3) :
        ⟪rowVec A k, b i • rowVec A i⟫_ℝ - b k =
          b i * (A k 0 * A i 0 + A k 1 * A i 1) - b k := by
      rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [rowVec_apply, star_trivial, mul_comm]
    rw [hcoord 0, hcoord 1, hcoord 2]
    fin_cases i <;> simp [A, b] <;> norm_num
  have hrhs :
      distExpect (sskmStateDist .inexact A b b 0 β 1)
          (fun st ↦ ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2) =
        12608 / 1875 := by
    rw [sskmStateDist_succ, sskmStateDist_zero, Finsupp.linearCombination_single, one_smul]
    change distExpect (sskmTransitionDist .inexact A b b 0 1 (0, 0))
        (fun st ↦ ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2) = 12608 / 1875
    rw [distExpect_sskmTransitionDist_one, Fin.sum_univ_three]
    simp only [hnorm, one_pow, hres_step]
    norm_num
  exact ⟨hnorm, hb_ne, hsol, by linarith⟩

end ErrorBoundAndTable1Errata

/-! ### Theorem `` & Remark counterexamples (`lines 547, 549, 584, 599, 613`) -/

section NoisyTheoremErrata

/-- Counterexample witness for `` inexact bound (`line 547`): omitting the geometric
tail weights `∏_{j=i+1}^k q_j` and retaining `/ 2` under the square root fails already at `k = 0`
on `A = [[1]]`, `b = ![1]`, `bObs = ![101]`, `lam = 1`, `δ = 100`. -/
theorem erratum_noiseT_inexact_bound_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let bObs : Fin 1 → ℝ := fun _ ↦ 101
    let lam : ℝ := 1
    let δ : ℝ := 100
    let xHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let β : ℕ → ℕ := fun _ ↦ 1
    (∀ i : Fin 1, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b lam xHat ∧
      ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ ∧
      Real.sqrt (sskmContractionFactor A lam 1 1 xHat *
            (2 * lam * (∑ j : Fin 1, |xHat j|) + ‖xHat‖ ^ 2)) +
          Real.sqrt (sskmContractionFactor A lam 1 1 xHat * δ ^ 2 / 2) <
        distExpect (sskmStateDist .inexact A bObs bObs lam β 1) (fun st ↦ ‖st.1 - xHat‖) := by
  intro A b bObs lam δ xHat β
  obtain ⟨hnorm, hb_ne, hsol⟩ := one_finOne_isBpSolution zero_le_one zero_lt_one
  have hδ_le : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ :=
    finOne_b_diff_norm_le (by norm_num [δ])
  have hsing := one_finOne_singVal_eq_one
  have hq : sskmContractionFactor A lam 1 1 xHat = 5 / 6 := by
    rw [sskmContractionFactor_pos A zero_lt_one, hsing.2,
      finOne_absMinNonzero_single zero_lt_one]
    norm_num [lam]
  have hstep1 : (sskmRowStep .inexact A bObs lam (0, 0) 0).1 = EuclideanSpace.single 0 100 := by
    rw [sskmRowStep_inexact_of_norm_eq_one bObs lam (0, 0) (hnorm 0), inner_zero_right]
    ext j; obtain rfl := Subsingleton.elim j 0
    rw [EuclideanSpace.softThreshold_apply]
    simp [bObs, lam, EuclideanSpace.single,
      Real.softThreshold_of_ge zero_le_one (by norm_num : (1 : ℝ) ≤ 101)]
    norm_num
  have hdist1 : distExpect (sskmStateDist .inexact A bObs bObs lam β 1) (fun st ↦ ‖st.1 - xHat‖) =
      99 := by
    rw [finOne_sskmStateDist_one .inexact bObs lam, distExpect_single, hstep1,
      EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [xHat, EuclideanSpace.single]; norm_num
  have hl1 : (∑ j : Fin 1, |xHat j|) = 1 := by
    rw [Fin.sum_univ_one]; simp [xHat, EuclideanSpace.single]
  have hl2 : ‖xHat‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [xHat, EuclideanSpace.single]
  refine ⟨hnorm, hb_ne, hsol, hδ_le, ?_⟩
  rw [hdist1, hq, hl1, hl2]
  have h1 : Real.sqrt (5 / 6 * (2 * 1 * 1 + 1)) < 2 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h2 : Real.sqrt (5 / 6 * δ ^ 2 / 2) < 97 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num [δ])
  linarith

/-- Counterexample witness for `` exact bound (`line 549`): retaining quadratic `δ²`
on the `4λ‖A‖_{1,2}` exact-step bias and `/ 2` with `q₀` fails at `k = 0` on `A = [[1]]`,
`b = ![2]`, `bObs = ![102]`, `lam = 1/100`, `δ = 100`. -/
theorem erratum_noiseT_exact_bound_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 2
    let bObs : Fin 1 → ℝ := fun _ ↦ 102
    let lam : ℝ := 1 / 100
    let δ : ℝ := 100
    let xHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let β : ℕ → ℕ := fun _ ↦ 1
    (∀ i : Fin 1, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b lam xHat ∧
      ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ ∧
      Real.sqrt (sskmContractionFactor A lam 1 1 xHat *
            (2 * lam * (∑ j : Fin 1, |xHat j|) + ‖xHat‖ ^ 2)) +
          Real.sqrt (sskmContractionFactor A lam 1 1 xHat * δ ^ 2 *
            (1 + 4 * lam * Matrix.maxRowL1Norm A) / 2) <
        distExpect (sskmStateDist .exact A bObs bObs lam β 1) (fun st ↦ ‖st.1 - xHat‖) := by
  intro A b bObs lam δ xHat β
  obtain ⟨hnorm, hb_ne, hsol⟩ := one_finOne_isBpSolution (by norm_num : (0 : ℝ) ≤ 1 / 100)
    (by norm_num : (0 : ℝ) < 2)
  have hδ_le : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ :=
    finOne_b_diff_norm_le (by norm_num [δ])
  have hsing := one_finOne_singVal_eq_one
  have hq : sskmContractionFactor A lam 1 1 xHat = 51 / 101 := by
    rw [sskmContractionFactor_pos A (by norm_num : (0 : ℝ) < 1 / 100), hsing.2,
      finOne_absMinNonzero_single (by norm_num)]
    norm_num [lam]
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Optimization.hilbertSubdiff (bpObjective lam) 0 :=
    (mem_hilbertSubdiff_bpObjective_iff (by norm_num [lam]) 0 0).mpr
      (EuclideanSpace.softThreshold_zero_right_of_nonneg (by norm_num [lam])).symm
  have hx1_coord : (sskmRowStep .exact A bObs lam (0, 0) 0).1 0 = 102 := by
    simpa [one_mul, bObs] using exactStep_finOne_coord (c := 1) one_ne_zero (by norm_num [lam])
      (r := 102) h0_sub
  have hdist1 : distExpect (sskmStateDist .exact A bObs bObs lam β 1) (fun st ↦ ‖st.1 - xHat‖) =
      100 := by
    rw [finOne_sskmStateDist_one .exact bObs lam, distExpect_single, EuclideanSpace.norm_eq,
      Fin.sum_univ_one]
    have hxHat0 : xHat 0 = 2 := by simp [xHat, EuclideanSpace.single]
    have hdiff : ‖((sskmRowStep .exact A bObs lam (0, 0) 0).1 - xHat) 0‖ = 100 := by
      rw [PiLp.sub_apply, hx1_coord, hxHat0]; norm_num
    change Real.sqrt (‖((sskmRowStep .exact A bObs lam (0, 0) 0).1 - xHat) 0‖ ^ 2) = 100
    rw [hdiff]
    exact Real.sqrt_sq (by norm_num)
  have hl1 : (∑ j : Fin 1, |xHat j|) = 2 := by
    rw [Fin.sum_univ_one]; simp [xHat, EuclideanSpace.single]
  have hl2 : ‖xHat‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [xHat, EuclideanSpace.single]
    norm_num
  refine ⟨hnorm, hb_ne, hsol, hδ_le, ?_⟩
  rw [hdist1, hq, one_finOne_maxRowL1Norm, hl1, hl2]
  have h1 : Real.sqrt (51 / 101 * (2 * lam * 2 + 4)) < 2 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num [lam])
  have h2 : Real.sqrt (51 / 101 * δ ^ 2 * (1 + 4 * lam * 1) / 2) < 98 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num [lam, δ])
  linarith

/-- Counterexample witness for `` proof (`line 599`): under noisy exact updates
with `bObs = ![3] ≠ b = ![2]`, `⟨a_{i_k}, x_{k+1}⟩ = bObs_{i_k} = 3 ≠ 2 = b_{i_k}`. -/
theorem erratum_noiseT_exact_step_hyperplane_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 2
    let bObs : Fin 1 → ℝ := fun _ ↦ 3
    let next := sskmRowStep .exact A bObs 1 (0, 0) 0
    (∀ i : Fin 1, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 1 (EuclideanSpace.single 0 2) ∧
      ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ 1 ∧
      ⟪rowVec A 0, next.1⟫_ℝ = 3 ∧
      ⟪rowVec A 0, next.1⟫_ℝ ≠ b 0 := by
  intro A b bObs next
  obtain ⟨hnorm, hb_ne, hsol⟩ :=
    one_finOne_isBpSolution zero_le_one (by norm_num : (0 : ℝ) < 2)
  have hδ_le : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ 1 :=
    finOne_b_diff_norm_le (by norm_num)
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Optimization.hilbertSubdiff (bpObjective 1) 0 :=
    (mem_hilbertSubdiff_bpObjective_iff zero_le_one 0 0).mpr
      (EuclideanSpace.softThreshold_zero_right_of_nonneg zero_le_one).symm
  have hcoord : next.1 0 = 3 := by
    simpa [next, bObs, one_mul] using exactStep_finOne_coord (c := 1) one_ne_zero zero_le_one
      (r := 3) h0_sub
  have hinner : ⟪rowVec A 0, next.1⟫_ℝ = 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [A, rowVec_apply, hcoord]
  exact ⟨hnorm, hb_ne, hsol, hδ_le, hinner, by rw [hinner]; norm_num [b]⟩

/-- Counterexample witness for `` (`line 584`) when `β_k ≥ 2`: greedy row
selection on `bObs` can select a noisier row (`bObs = ![4, 10]` vs `b = ![4, 0]` on `A = I₂`,
`lam = 1/10`, `β = 2`), refuting `E[D₁] ≤ q₀ D₀ + (1/2)‖bObs - b‖_∞²`. -/
theorem erratum_noiseT_beta_ge_two_mismatch_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 0
    let bObs : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 10
    let lam : ℝ := 1 / 10
    let xHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
    let β : ℕ → ℕ := fun _ ↦ 2
    (∀ i : Fin 2, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b lam xHat ∧
      sskmContractionFactor A lam 2 (gammaRatio A b 2 0) xHat *
          bregmanDist (bpObjective lam) 0 0 xHat +
          (1 / 2) * ‖fun i ↦ bObs i - b i‖ ^ 2 <
        distExpect (sskmStateDist .inexact A bObs bObs lam β 1)
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) := by
  intro A b bObs lam xHat β
  have hnorm : ∀ i : Fin 2, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [one_finN_rowVec, PiLp.norm_single, norm_one]
  have hrow_ne : ∀ i : Fin 2, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b] at this
  have hfeas : A *ᵥ xHat.ofLp = b := by
    rw [show A = 1 from rfl, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [b, xHat, EuclideanSpace.single]
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (41 / 10)
  have hv₀_sub : Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective lam) xHat :=
    by
    rw [mem_hilbertSubdiff_bpObjective_iff (by norm_num [lam])]
    ext j
    have hv0 : (Matrix.toEuclideanLin Aᵀ v₀) j = v₀ j := by
      change (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ v₀) j = v₀ j
      rw [Matrix.transpose_one, Matrix.toLpLin_apply, Matrix.one_mulVec]
    rw [EuclideanSpace.softThreshold_apply, hv0]
    fin_cases j
    · simp only [v₀, xHat, lam, EuclideanSpace.single, PiLp.single_apply]
      rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    · simp [v₀, xHat, lam, EuclideanSpace.single, Real.softThreshold_of_abs_le]
  have hsol : IsBpSolution A b lam xHat :=
    isBpSolution_of_mem_hilbertSubdiff_range_transpose A b lam hfeas hv₀_sub
  have hγ₀ : gammaRatio A b 2 0 = 1 := by
    refine gammaRatio_eq_one_of_unique_nonzero_residual A b (by norm_num) 0 0 fun i hi ↦ ?_
    fin_cases i
    · exact absurd rfl hi
    · simp [inner_zero_right, b]
  have hsub_sing := one_finN_singVal_eq_one (by decide : 0 < 2)
  have hxHat_min : absMinNonzero xHat = 4 := by
    have hne : xHat ≠ 0 := isBpSolution_ne_zero hb_ne hsol
    have hset : {j : Fin 2 | xHat j ≠ 0} = {0} := by
      ext j; fin_cases j <;> simp [xHat, EuclideanSpace.single]
    have himg : ((fun j : Fin 2 ↦ |xHat j|) '' {j : Fin 2 | xHat j ≠ 0}) = {4} := by
      rw [hset]; ext r; simp [xHat, EuclideanSpace.single]
    rw [absMinNonzero_def, dite_eq_left hne, himg, csInf_singleton]
  have hq : sskmContractionFactor A lam 2 (gammaRatio A b 2 0) xHat = 11 / 21 := by
    rw [hγ₀, sskmContractionFactor_pos A (by norm_num [lam]), hsub_sing.2, hxHat_min]
    norm_num [lam]
  have hD0 : bregmanDist (bpObjective lam) 0 0 xHat = 42 / 5 := by
    rw [bregmanDist_zero_subgrad, bpObjective_zero, sub_zero, bpObjective_def,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [xHat, lam, EuclideanSpace.single]; norm_num
  have hlinf : ‖fun i ↦ bObs i - b i‖ = 10 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> norm_num [bObs, b]
    · have h1 := norm_le_pi_norm (fun i ↦ bObs i - b i) 1
      rw [Real.norm_eq_abs] at h1
      have hval : |bObs 1 - b 1| = 10 := by norm_num [bObs, b]
      linarith
  have hgr : greedyRowIndex A bObs (0 : EuclideanSpace ℝ (Fin 2)) Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨0⟩) = 1 := by
    have hm := sq_sub_le_greedyRowIndex A bObs (0 : EuclideanSpace ℝ (Fin 2))
      (Finset.univ_nonempty_iff.mpr ⟨0⟩) 1 (Finset.mem_univ 1)
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
    rcases hcases (greedyRowIndex A bObs (0 : EuclideanSpace ℝ (Fin 2)) Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨0⟩)) with hidx | hidx
    · rw [hidx, inner_zero_right, inner_zero_right] at hm; norm_num [bObs] at hm
    · exact hidx
  have hstep1 : sskmRowStep .inexact A bObs lam (0, 0) 1 =
      (EuclideanSpace.single 1 (99 / 10), EuclideanSpace.single 1 10) := by
    rw [sskmRowStep_inexact_of_norm_eq_one bObs lam (0, 0) (hnorm 1), inner_zero_right]
    have hz : (0 : EuclideanSpace ℝ (Fin 2)) - (0 - bObs 1) • rowVec A 1 =
        EuclideanSpace.single 1 10 := by
      rw [show A = 1 from rfl, one_finN_rowVec]
      ext j; fin_cases j <;> simp [bObs, EuclideanSpace.single]
    rw [hz]; refine Prod.ext ?_ rfl
    ext j; fin_cases j <;> rw [EuclideanSpace.softThreshold_apply]
    · simp [lam, EuclideanSpace.single, Real.softThreshold_of_abs_le]
    · simp only [lam, EuclideanSpace.single, PiLp.single_apply]
      rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
  have hD1 : 11401 / 200 ≤ distExpect (sskmStateDist .inexact A bObs bObs lam β 1)
      (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) := by
    rw [sskmStateDist_succ, sskmStateDist_zero, Finsupp.linearCombination_single, one_smul,
      sskmTransitionDist_self .inexact (by decide : 1 ≤ 2) hrow_ne bObs bObs lam (0, 0),
      hgr, hstep1, distExpect_single]
    have hx_sub : EuclideanSpace.single (1 : Fin 2) (10 : ℝ) ∈
        Optimization.hilbertSubdiff (bpObjective lam) (EuclideanSpace.single 1 (99 / 10)) := by
      rw [mem_hilbertSubdiff_bpObjective_iff (by norm_num [lam])]
      ext j; fin_cases j <;> rw [EuclideanSpace.softThreshold_apply]
      · simp [lam, EuclideanSpace.single, Real.softThreshold_of_abs_le]
      · simp only [lam, EuclideanSpace.single, PiLp.single_apply]
        rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
    have hsc := strongConvexOn_add_inner_add_sq_le (strongConvexOn_bpObjective (by norm_num [lam]))
      hx_sub (y := xHat)
    rw [bregmanDist_apply]
    have hnorm_sq : ‖EuclideanSpace.single (1 : Fin 2) (99 / 10 : ℝ) - xHat‖ ^ 2 = 11401 / 100 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [xHat, EuclideanSpace.single]; norm_num
    linarith
  exact ⟨hnorm, hb_ne, hsol, by rw [hq, hD0, hlinf]; linarith⟩

/-- Counterexample witness for `` (`line 584`) on the Euclidean norm bound when
`β_k ≥ 2`: even with geometric tail (`1`), no `/ 2`, and linear `δ`, greedy row selection on
`bObs = ![4, 10]` vs `b = ![4, 0]` on `A = I₂`, `lam = 0`, `δ = 10`, `β = 2` yields `q₀ = 0` so
the corrected bound gives `0 + 10 = 10 < √116 = E[‖x₁ - xHat‖]`. -/
theorem erratum_noiseT_beta_ge_two_norm_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 0
    let bObs : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 10
    let δ : ℝ := 10
    let xHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
    let β : ℕ → ℕ := fun _ ↦ 2
    (∀ i : Fin 2, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 0 xHat ∧
      ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ ∧
      sskmContractionFactor A 0 2 (gammaRatio A b 2 0) xHat = 0 ∧
      Real.sqrt (sskmContractionFactor A 0 2 (gammaRatio A b 2 0) xHat *
            (2 * 0 * (∑ j : Fin 2, |xHat j|) + ‖xHat‖ ^ 2)) +
          Real.sqrt (1 * δ ^ 2) <
        distExpect (sskmStateDist .inexact A bObs bObs 0 β 1) (fun st ↦ ‖st.1 - xHat‖) := by
  intro A b bObs δ xHat β
  have hnorm : ∀ i : Fin 2, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [one_finN_rowVec, PiLp.norm_single, norm_one]
  have hrow_ne : ∀ i : Fin 2, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b] at this
  have hfeas : A *ᵥ xHat.ofLp = b := by
    rw [show A = 1 from rfl, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [b, xHat, EuclideanSpace.single]
  have hsol : IsBpSolution A b 0 xHat := by
    refine ⟨hfeas, fun z hz ↦ ?_⟩
    rw [show A = 1 from rfl, Matrix.one_mulVec] at hz
    have hzeq : z = xHat := by
      ext i
      fin_cases i
      · simpa [b, xHat, EuclideanSpace.single] using congrFun hz 0
      · simpa [b, xHat, EuclideanSpace.single] using congrFun hz 1
    rw [hzeq]
  have hδ_le : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num [δ], ?_⟩
    change ‖bObs 0 - b 0‖ ^ 2 + ‖bObs 1 - b 1‖ ^ 2 ≤ δ ^ 2
    simp [bObs, b, δ]
  have hγ₀ : gammaRatio A b 2 0 = 1 := by
    refine gammaRatio_eq_one_of_unique_nonzero_residual A b (by norm_num) 0 0 fun i hi ↦ ?_
    fin_cases i
    · exact absurd rfl hi
    · simp [inner_zero_right, b]
  have hsub_sing := one_finN_singVal_eq_one (by decide : 0 < 2)
  have hq : sskmContractionFactor A 0 2 (gammaRatio A b 2 0) xHat = 0 := by
    rw [hγ₀, sskmContractionFactor_zero, hsub_sing.1]
    norm_num
  have hgr : greedyRowIndex A bObs (0 : EuclideanSpace ℝ (Fin 2)) Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨0⟩) = 1 := by
    have hm := sq_sub_le_greedyRowIndex A bObs (0 : EuclideanSpace ℝ (Fin 2))
      (Finset.univ_nonempty_iff.mpr ⟨0⟩) 1 (Finset.mem_univ 1)
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
    rcases hcases (greedyRowIndex A bObs (0 : EuclideanSpace ℝ (Fin 2)) Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨0⟩)) with hidx | hidx
    · rw [hidx, inner_zero_right, inner_zero_right] at hm; norm_num [bObs] at hm
    · exact hidx
  have hstep1 : (sskmRowStep .inexact A bObs 0 (0, 0) 1).1 = EuclideanSpace.single 1 10 := by
    rw [sskmRowStep_inexact_of_norm_eq_one bObs 0 (0, 0) (hnorm 1), inner_zero_right,
      EuclideanSpace.softThreshold_zero_left, show A = 1 from rfl, one_finN_rowVec]
    ext j; fin_cases j <;> simp [bObs, EuclideanSpace.single]
  have hdist1 :
      distExpect (sskmStateDist .inexact A bObs bObs 0 β 1) (fun st ↦ ‖st.1 - xHat‖) =
        Real.sqrt 116 := by
    rw [sskmStateDist_succ, sskmStateDist_zero, Finsupp.linearCombination_single, one_smul,
      sskmTransitionDist_self .inexact (by decide : 1 ≤ 2) hrow_ne bObs bObs 0 (0, 0),
      hgr, distExpect_single, hstep1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change Real.sqrt (‖(EuclideanSpace.single (1 : Fin 2) (10 : ℝ) - xHat) 0‖ ^ 2 +
        ‖(EuclideanSpace.single (1 : Fin 2) (10 : ℝ) - xHat) 1‖ ^ 2) = Real.sqrt 116
    simp [xHat, EuclideanSpace.single]
    norm_num
  refine ⟨hnorm, hb_ne, hsol, hδ_le, hq, ?_⟩
  rw [hq, hdist1]
  have hlhs :
      Real.sqrt (0 * (2 * 0 * (∑ j : Fin 2, |xHat j|) + ‖xHat‖ ^ 2)) +
          Real.sqrt (1 * δ ^ 2) = 10 := by
    rw [zero_mul, Real.sqrt_zero, zero_add, one_mul, Real.sqrt_sq (by norm_num [δ])]
  rw [hlhs]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Counterexample witness for Remark (`line 613`): the exact-to-inexact squared noise ratio
between `` bounds is `1 + 4λ ‖A‖_{1,2}` (or `√(1 + 4λ ‖A‖_{1,2})` for norm
bounds), not `(1 + 4λ ‖A‖_{1,2}) / 2`. -/
theorem erratum_noiseT_remark_ratio_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let lam : ℝ := 1 / 4
    let δ : ℝ := 1
    let cInexact : ℝ := δ ^ 2 / 2
    let cExact : ℝ := δ ^ 2 * (1 + 4 * lam * Matrix.maxRowL1Norm A) / 2
    Matrix.maxRowL1Norm A = 1 ∧
      cExact / cInexact = 1 + 4 * lam * Matrix.maxRowL1Norm A ∧
      cExact / cInexact = 2 ∧
      (1 + 4 * lam * Matrix.maxRowL1Norm A) / 2 = 1 ∧
      Real.sqrt cExact / Real.sqrt cInexact ≠ (1 + 4 * lam * Matrix.maxRowL1Norm A) / 2 := by
  intro A lam δ cInexact cExact
  have hmax : Matrix.maxRowL1Norm A = 1 := one_finOne_maxRowL1Norm
  have hci : cInexact = 1 / 2 := by norm_num [cInexact, δ]
  have hce : cExact = 1 := by simp only [cExact, δ, lam, hmax]; norm_num
  refine ⟨hmax, ?_, by simp [hci, hce], by norm_num [hmax, lam], ?_⟩
  · simp [hmax, hci, hce, lam]; norm_num
  · rw [hmax, hci, hce]
    intro h
    have h2 : Real.sqrt (1 / 2) = 1 := by
      have hlam : (1 + 4 * lam * 1) / 2 = 1 := by norm_num [lam]
      have h' : 1 / Real.sqrt (1 / 2) = 1 := by
        simpa only [Real.sqrt_one, hlam] using h
      exact (div_eq_one_iff_eq (Real.sqrt_ne_zero'.mpr (by norm_num))).mp h' |>.symm
    have hsq := congrArg (· ^ 2) h2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end NoisyTheoremErrata

end Papers.arxiv_2101_04807
