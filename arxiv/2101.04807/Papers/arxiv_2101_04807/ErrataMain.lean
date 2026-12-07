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

/-!
# Lean Counterexamples for Main Convergence Statements in `arXiv:2101.04807v2`

Counterexamples (under standard Lean axioms) establishing that the literal source claims documented
under `## Formalization Notes` in `Papers/arxiv_2101_04807/README.md` for Theorem `` and
its remark (`lines 489, 493, 499–500`) fail as literally written in
`docsiamart.tex` while satisfying every stated hypothesis of the
source claim (alongside `Papers.arxiv_2101_04807.Errata` and
`Papers.arxiv_2101_04807.lemma_inequality_errata_witnesses` in `Preliminaries.lean`).

## Main declarations

- **Theorem `` & Remark (`lines 489, 493, 499–500`)**:
  - `Papers.arxiv_2101_04807.erratum_main_A2_sq_l1_witness`,
  - `Papers.arxiv_2101_04807.erratum_main_A2_const_qk_witness`,
  - `Papers.arxiv_2101_04807.erratum_main_remark_missing_beta_div_m_witness`,
  - `Papers.arxiv_2101_04807.erratum_main_a1_random_qk_witness`.

## Source correspondence

Anchored to `docsiamart.tex` (`arXiv:2101.04807v2`, Theorem
`` and its remark, lines 489–500). Every repaired theorem is established in
`Convergence.lean`.
-/

public section

namespace Papers.arxiv_2101_04807

open Filter Finset Matrix PaperLib Set Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### Local concrete `Fin 1`, `Fin 2`, `Fin 3` helpers -/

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

private lemma greedyRowIndex_pair_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {i j : Fin m}
    (hlt : (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 < (⟪rowVec A j, x⟫_ℝ - b j) ^ 2) :
    greedyRowIndex A b x {i, j} (Finset.insert_nonempty _ _) = j := by
  have hm := sq_sub_le_greedyRowIndex A b x (Finset.insert_nonempty i ({j} : Finset (Fin m)))
    j (by simp)
  rcases Finset.mem_insert.mp (greedyRowIndex_mem A b x _) with hi | hj
  · rw [hi] at hm
    exact absurd hm (not_le_of_gt hlt)
  · exact Finset.mem_singleton.mp hj

private lemma greedyRowIndex_pair_of_gt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {i j : Fin m}
    (hgt : (⟪rowVec A j, x⟫_ℝ - b j) ^ 2 < (⟪rowVec A i, x⟫_ℝ - b i) ^ 2) :
    greedyRowIndex A b x {i, j} (Finset.insert_nonempty _ _) = i := by
  have hm := sq_sub_le_greedyRowIndex A b x (Finset.insert_nonempty i ({j} : Finset (Fin m)))
    i (by simp)
  rcases Finset.mem_insert.mp (greedyRowIndex_mem A b x _) with hi | hj
  · exact hi
  · rw [Finset.mem_singleton.mp hj] at hm
    exact absurd hm (not_le_of_gt hgt)

private lemma eye_finN_exactStep_coords {n : ℕ} {b : Fin n → ℝ}
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hst_eq : st.2 = st.1) (i : Fin n) :
    (sskmRowStep .exact (1 : Matrix (Fin n) (Fin n) ℝ) b 0 st i).2 =
        (sskmRowStep .exact (1 : Matrix (Fin n) (Fin n) ℝ) b 0 st i).1 ∧
      ∀ k : Fin n, (sskmRowStep .exact (1 : Matrix (Fin n) (Fin n) ℝ) b 0 st i).1 k =
        if k = i then b i else st.1 k := by
  let A : Matrix (Fin n) (Fin n) ℝ := 1
  have hrow (r : Fin n) : rowVec A r = EuclideanSpace.single r 1 := one_finN_rowVec r
  have hrow_ne (r : Fin n) : rowVec A r ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u r) h0
    simp [hrow r, EuclideanSpace.single] at h
  have hst_sub : st.2 ∈ Optimization.hilbertSubdiff (bpObjective 0) st.1 := by
    rw [hst_eq]; exact (mem_hilbertSubdiff_bpObjective_iff le_rfl _ _).mpr (by simp)
  have hex := exactStepsize_spec one_pos (strongConvexOn_bpObjective le_rfl)
    (continuous_bpObjective 0) (hrow_ne i) (b i) hst_sub
  have hmem : (sskmRowStep .exact A b 0 st i).1 ∈
      InnerProductSpace.hyperplane (rowVec A i) (b i) := by
    have hgrad : gradient (fenchelConj (bpObjective 0))
        (st.2 - exactStepsize (bpObjective 0) (rowVec A i) (b i) st.2 • rowVec A i) =
        (sskmRowStep .exact A b 0 st i).1 := by
      rw [gradient_fenchelConj_bpObjective le_rfl, sskmRowStep_def]
    rw [← hgrad, hex.2.1]
    exact bregmanProj_mem one_pos (strongConvexOn_bpObjective le_rfl) (continuous_bpObjective 0)
      (InnerProductSpace.hyperplane_nonempty_of_ne_zero (hrow_ne i) (b i))
      (InnerProductSpace.isClosed_hyperplane _ _) (InnerProductSpace.convex_hyperplane _ _)
      hst_sub
  have hi : (sskmRowStep .exact A b 0 st i).1 i = b i := by
    rw [InnerProductSpace.mem_hyperplane_iff, hrow i, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul] at hmem
    exact hmem
  refine ⟨by rw [sskmRowStep_def]; simp, fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simpa using hi
  · rw [sskmRowStep_def]
    dsimp only
    rw [EuclideanSpace.softThreshold_zero_left, hst_eq, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hrow i, EuclideanSpace.single, PiLp.single_apply, ite_eq_right hki,
      mul_zero, sub_zero, ite_eq_right hki]

end Helpers

/-! ### Theorem `` & Remark counterexamples (`lines 489, 493, 499–500`) -/

section MainTheoremErrata

/-- Erratum witness for `\eqref{A2}` (`line 493`): literal `2λ ‖xHat‖₁²` instead of `2λ ‖xHat‖₁`
fails already at `k = 0` on `A = [[1]]`, `b = ![1/20]`, `λ = 1/20`. -/
theorem erratum_main_A2_sq_l1_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1 / 20
    let lam : ℝ := 1 / 20
    let xHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 20)
    let β : ℕ → ℕ := fun _ ↦ 1
    (∀ i : Fin 1, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b lam xHat ∧
      Real.sqrt (sskmContractionFactor A lam 1 1 xHat) *
          Real.sqrt (2 * lam * (∑ j : Fin 1, |xHat j|) ^ 2 + ‖xHat‖ ^ 2) <
        distExpect (sskmStateDist .inexact A b b lam β 1) (fun st ↦ ‖st.1 - xHat‖) := by
  intro A b lam xHat β
  obtain ⟨hnorm, hb_ne, hsol⟩ := one_finOne_isBpSolution (by norm_num : (0 : ℝ) ≤ 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 20)
  have hsing := one_finOne_singVal_eq_one
  have hq : sskmContractionFactor A lam 1 1 xHat = 5 / 6 := by
    rw [sskmContractionFactor_pos A (by norm_num : (0 : ℝ) < 1 / 20), hsing.2,
      finOne_absMinNonzero_single (by norm_num)]
    norm_num [lam]
  have hstep1 : (sskmRowStep .inexact A b lam (0, 0) 0).1 = 0 := by
    rw [sskmRowStep_inexact_of_norm_eq_one b lam (0, 0) (hnorm 0), inner_zero_right]
    ext j; obtain rfl := Subsingleton.elim j 0
    rw [EuclideanSpace.softThreshold_apply]
    exact Real.softThreshold_of_abs_le (by simp [b, lam])
  have hl1 : (∑ j : Fin 1, |xHat j|) = 1 / 20 := by
    rw [Fin.sum_univ_one]; simp [xHat, EuclideanSpace.single]
  have hl2 : ‖xHat‖ ^ 2 = 1 / 400 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [xHat, EuclideanSpace.single]
    norm_num
  have hnorm_diff : ‖(0 : EuclideanSpace ℝ (Fin 1)) - xHat‖ = 1 / 20 := by
    simp [xHat, PiLp.norm_single]
  refine ⟨hnorm, hb_ne, hsol, ?_⟩
  rw [finOne_sskmStateDist_one .inexact b lam, distExpect_single, hstep1, hnorm_diff, hq, hl1, hl2]
  dsimp only [lam]
  rw [← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Erratum witness for `\eqref{A2}` (`line 493`) and Table 1 (`line 229`): replacing the mixed
product `∏_{i=0}^k q_i^{1/2}` by constant-index `∏_{i=0}^k q_k^{1/2}` fails at `k = 1` on
`A = I₃`, `b = ![2, 2, 2]`, `lam = 0`, `β = 3` (where `q₀ = 2/3 > q₁ = 1/2`). -/
theorem erratum_main_A2_const_qk_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : Fin 3 → ℝ := fun _ ↦ 2
    let xHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ ↦ 2
    let β : ℕ → ℕ := fun _ ↦ 3
    (∀ i : Fin 3, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 0 xHat ∧
      sskmContractionFactor A 0 3 (supportGammaSup .exact A b 0 β xHat 1) xHat = 1 / 2 ∧
      Real.sqrt (sskmContractionFactor A 0 3 (supportGammaSup .exact A b 0 β xHat 1) xHat) *
          Real.sqrt (sskmContractionFactor A 0 3 (supportGammaSup .exact A b 0 β xHat 1) xHat) *
          Real.sqrt (2 * 0 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2) <
        distExpect (sskmStateDist .exact A b b 0 β 2) (fun st ↦ ‖st.1 - xHat‖) := by
  intro A b xHat β
  have hnorm : ∀ i : Fin 3, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [one_finN_rowVec, PiLp.norm_single, norm_one]
  have hrow_ne : ∀ i : Fin 3, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b] at this
  have hfeas : A *ᵥ xHat.ofLp = b := Matrix.one_mulVec _
  have hsol : IsBpSolution A b 0 xHat := ⟨hfeas, fun z hz ↦ by
    rw [show A = 1 from rfl, Matrix.one_mulVec] at hz hfeas
    rw [PiLp.ext fun i ↦ (congrFun hz i).trans (congrFun hfeas i).symm]⟩
  have hsing := one_finN_singVal_eq_one (by decide : 0 < 3)
  have huniv_ne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨0⟩
  set i₀ := greedyRowIndex A b (0 : EuclideanSpace ℝ (Fin 3)) Finset.univ huniv_ne
  set st₁ := sskmRowStep .exact A b 0 (0, 0) i₀
  obtain ⟨hst₁_eq, hst₁_coords⟩ := eye_finN_exactStep_coords (b := b) (st := (0, 0)) rfl i₀
  have hdist₁ : sskmStateDist .exact A b b 0 β 1 = Finsupp.single st₁ 1 := by
    rw [sskmStateDist_succ, sskmStateDist_zero, Finsupp.linearCombination_single, one_smul,
      sskmTransitionDist_self .exact (by decide : 1 ≤ 3) hrow_ne b b 0 (0, 0)]
  set i₁ := greedyRowIndex A b st₁.1 Finset.univ huniv_ne
  have hi₁_ne : i₁ ≠ i₀ := fun heq ↦ by
    let j₁ : Fin 3 := if i₀ = 0 then 1 else 0
    have hj₁_ne : j₁ ≠ i₀ := by
      by_cases h : i₀ = 0
      · simp [j₁, h]
      · simpa [j₁, h] using Ne.symm h
    have hmax := sq_sub_le_greedyRowIndex A b st₁.1 huniv_ne j₁ (Finset.mem_univ j₁)
    have hrow_eq (r : Fin 3) : ⟪rowVec A r, st₁.1⟫_ℝ = st₁.1 r := by
      rw [one_finN_rowVec, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [hrow_eq j₁, hrow_eq i₁, heq, hst₁_coords j₁, hst₁_coords i₀, ite_eq_right hj₁_ne,
      ite_eq_left rfl] at hmax
    norm_num [b] at hmax
  set st₂ := sskmRowStep .exact A b 0 st₁ i₁
  have hst₂_coords : ∀ k : Fin 3, st₂.1 k = if k = i₁ ∨ k = i₀ then 2 else 0 := fun k ↦ by
    rw [(eye_finN_exactStep_coords (b := b) hst₁_eq i₁).2 k, hst₁_coords k]
    by_cases hk1 : k = i₁ <;> by_cases hk0 : k = i₀ <;> simp [hk1, hk0, b]
  have hdist₂ : sskmStateDist .exact A b b 0 β 2 = Finsupp.single st₂ 1 := by
    rw [sskmStateDist_succ, hdist₁, Finsupp.linearCombination_single, one_smul,
      sskmTransitionDist_self .exact (by decide : 1 ≤ 3) hrow_ne b b 0 st₁]
  have hγ₁ : gammaRatio A b 3 st₁.1 = 2 := by
    have hpow : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {Finset.univ} := by decide
    have hattach : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 3))).attach =
        {⟨Finset.univ, by rw [hpow, Finset.mem_singleton]⟩} := by
      ext ⟨τ, hτ⟩; simp [show τ = Finset.univ by rw [hpow, Finset.mem_singleton] at hτ; exact hτ]
    have hres_sq (r : Fin 3) : (⟪rowVec A r, st₁.1⟫_ℝ - b r) ^ 2 = if r = i₀ then 0 else 4 := by
      rw [one_finN_rowVec, EuclideanSpace.inner_single_left, conj_trivial, one_mul, hst₁_coords r]
      by_cases hri : r = i₀ <;> simp [hri, b]; norm_num
    have hden_eq : (∑ τ ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 3))).attach,
        if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b st₁.1 τ.1 hτ), st₁.1⟫_ℝ -
          b (greedyRowIndex A b st₁.1 τ.1 hτ)) ^ 2 else 0) = 4 := by
      rw [hattach, Finset.sum_singleton, dite_eq_left huniv_ne, hres_sq i₁, ite_eq_right hi₁_ne]
    have hnum_eq : ∑ τ ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)),
        ∑ i ∈ τ, (⟪rowVec A i, st₁.1⟫_ℝ - b i) ^ 2 = 8 := by
      rw [hpow, Finset.sum_singleton, Finset.sum_congr rfl fun i _ ↦ hres_sq i, Finset.sum_ite,
        Finset.sum_const_zero, zero_add, Finset.sum_const]
      have hfilt : ((Finset.univ : Finset (Fin 3)).filter fun x ↦ x ≠ i₀) =
          Finset.univ.erase i₀ := by ext x; simp [Finset.mem_erase]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [gammaRatio_def]; dsimp only
    rw [hden_eq, hnum_eq, ite_eq_right (by norm_num : (4 : ℝ) ≠ 0)]; norm_num
  have hsup : supportGammaSup .exact A b 0 β xHat 1 = 2 := by
    have hne_st1 : st₁.1 ≠ xHat := fun heq ↦ by
      let j₁ : Fin 3 := if i₀ = 0 then 1 else 0
      have hj₁_ne : j₁ ≠ i₀ := by
        by_cases h : i₀ = 0
        · simp [j₁, h]
        · simpa [j₁, h] using Ne.symm h
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j₁) heq
      rw [hst₁_coords j₁, ite_eq_right hj₁_ne, PiLp.zero_apply] at hc
      have hx : xHat j₁ = 2 := rfl
      linarith
    have hact : (sskmStateDist .exact A b b 0 β 1).support.filter (fun st ↦ st.1 ≠ xHat) =
        {st₁} := by
      rw [hdist₁, Finsupp.support_single _ one_ne_zero]
      exact Finset.filter_eq_self.mpr fun st hst ↦ (Finset.mem_singleton.mp hst) ▸ hne_st1
    rw [supportGammaSup_def]; dsimp only
    have hact_ne : ((sskmStateDist .exact A b b 0 β 1).support.filter
        fun st ↦ st.1 ≠ xHat).Nonempty := by
      rw [hact]; exact ⟨st₁, Finset.mem_singleton_self st₁⟩
    rw [dite_eq_left hact_ne]
    obtain ⟨st₀, hst₀, hmax⟩ := Finset.exists_mem_eq_sup' hact_ne fun st ↦ gammaRatio A b (β 1) st.1
    rw [hact, Finset.mem_singleton] at hst₀
    rw [hmax, hst₀]
    exact hγ₁
  have hq₁ : sskmContractionFactor A 0 3 (supportGammaSup .exact A b 0 β xHat 1) xHat = 1 / 2 := by
    rw [hsup, sskmContractionFactor_zero, hsing.1]; norm_num
  have hnorm2 : distExpect (sskmStateDist .exact A b b 0 β 2) (fun st ↦ ‖st.1 - xHat‖) = 2 := by
    rw [hdist₂, distExpect_single]
    have hsq : ‖st₂.1 - xHat‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]
      have hterm (k : Fin 3) : (st₂.1 k - xHat k) ^ 2 = if k = i₁ ∨ k = i₀ then 0 else 4 := by
        rw [hst₂_coords k, show xHat k = 2 from rfl]; split_ifs <;> norm_num
      have hcard : ∀ a b : Fin 3, a ≠ b →
          #((Finset.univ : Finset (Fin 3)).filter fun k ↦ ¬(k = a ∨ k = b)) = 1 :=
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite, Finset.sum_const_zero, zero_add,
        Finset.sum_const, hcard i₁ i₀ hi₁_ne, nsmul_eq_mul]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hsq]; norm_num)
  have hxHat_sq : ‖xHat‖ ^ 2 = 12 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (2 : ℝ) ^ 2 + 2 ^ 2 + 2 ^ 2 = 12; norm_num
  refine ⟨hnorm, hb_ne, hsol, hq₁, ?_⟩
  rw [hq₁, hxHat_sq, hnorm2, mul_zero, zero_mul, zero_add]
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) * Real.sqrt 12 = Real.sqrt 3 := by
    rw [Real.mul_self_sqrt (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hsq]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

private lemma missing_beta_div_m_lam_zero :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let xHat₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    (∀ i : Fin 2, ‖rowVec A₀ i‖ = 1) ∧ b₀ ≠ 0 ∧ IsBpSolution A₀ b₀ 0 xHat₀ ∧
      gammaRatio A₀ b₀ 1 0 = 1 ∧
      (1 - (Matrix.toEuclideanLin A₀).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) *
          bregmanDist (bpObjective 0) 0 0 xHat₀ <
        distExpect (sskmStateDist .inexact A₀ b₀ b₀ 0 (fun _ ↦ 1) 1)
          (fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat₀) := by
  intro A₀ b₀ xHat₀
  have hnorm : ∀ i : Fin 2, ‖rowVec A₀ i‖ = 1 := fun i ↦ by
    rw [one_finN_rowVec, PiLp.norm_single, norm_one]
  have hb_ne : b₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b₀] at this
  have hfeas : A₀ *ᵥ xHat₀.ofLp = b₀ := by
    rw [show A₀ = 1 from rfl, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [b₀, xHat₀, EuclideanSpace.single]
  have hsol : IsBpSolution A₀ b₀ 0 xHat₀ := ⟨hfeas, fun z hz ↦ by
    have hz_eq : z = xHat₀ := by
      rw [show A₀ = 1 from rfl, Matrix.one_mulVec] at hz hfeas
      ext i
      exact (congrFun hz i).trans (congrFun hfeas i).symm
    rw [hz_eq]⟩
  have hsing := one_finN_singVal_eq_one (by decide : 0 < 2)
  have hstep0 : sskmRowStep .inexact A₀ b₀ 0 (0, 0) 0 = (xHat₀, xHat₀) := by
    rw [sskmRowStep_inexact_of_norm_eq_one b₀ 0 (0, 0) (hnorm 0), inner_zero_right]
    have hz : (0 : EuclideanSpace ℝ (Fin 2)) - (0 - b₀ 0) • rowVec A₀ 0 = xHat₀ := by
      rw [show A₀ = 1 from rfl, one_finN_rowVec]
      ext j; fin_cases j <;> simp [b₀, xHat₀, EuclideanSpace.single]
    rw [hz, EuclideanSpace.softThreshold_zero_left]
  have hstep1 : sskmRowStep .inexact A₀ b₀ 0 (0, 0) 1 = (0, 0) := by
    rw [sskmRowStep_inexact_of_norm_eq_one b₀ 0 (0, 0) (hnorm 1), inner_zero_right]
    have hz : (0 : EuclideanSpace ℝ (Fin 2)) - (0 - b₀ 1) • rowVec A₀ 1 = 0 := by
      rw [show A₀ = 1 from rfl, one_finN_rowVec]
      ext j; fin_cases j <;> simp [b₀]
    rw [hz, EuclideanSpace.softThreshold_zero_left]
  have hsum_norm : (∑ j : Fin 2, ‖rowVec A₀ j‖ ^ 2) = 2 := by
    rw [Fin.sum_univ_two, hnorm 0, hnorm 1]; norm_num
  have hE1 : distExpect (sskmStateDist .inexact A₀ b₀ b₀ 0 (fun _ ↦ 1) 1)
      (fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat₀) = 1 := by
    rw [sskmStateDist_succ, sskmStateDist_zero, Finsupp.linearCombination_single, one_smul,
      distExpect_sskmTransitionDist_one, Fin.sum_univ_two, hsum_norm, hnorm 0, hnorm 1,
      hstep0, hstep1, bregmanDist_self, bregmanDist_zero_subgrad, bpObjective_def, bpObjective_zero,
      zero_mul, zero_add, sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [xHat₀, EuclideanSpace.single]; norm_num
  refine ⟨hnorm, hb_ne, hsol, gammaRatio_one A₀ b₀ 0, ?_⟩
  rw [hsing.1, one_pow, sub_self, zero_mul, hE1]
  exact zero_lt_one

private lemma missing_beta_div_m_lam_pos :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b₁ : Fin 3 → ℝ := fun i ↦ if i = 0 then 9 else 0
    let xHat₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 9
    (∀ i : Fin 3, ‖rowVec A₁ i‖ = 1) ∧ b₁ ≠ 0 ∧ IsBpSolution A₁ b₁ 1 xHat₁ ∧
      gammaRatio A₁ b₁ 1 0 = 1 ∧
      (1 - (submatrixSmallestNonzeroSingularValue A₁ ^ 2 / 2) *
            (absMinNonzero xHat₁ / (absMinNonzero xHat₁ + 2 * 1))) *
          bregmanDist (bpObjective 1) 0 0 xHat₁ <
        distExpect (sskmStateDist .inexact A₁ b₁ b₁ 1 (fun _ ↦ 1) 1)
          (fun st ↦ bregmanDist (bpObjective 1) st.2 st.1 xHat₁) := by
  intro A₁ b₁ xHat₁
  have hnorm : ∀ i : Fin 3, ‖rowVec A₁ i‖ = 1 := fun i ↦ by
    rw [one_finN_rowVec, PiLp.norm_single, norm_one]
  have hb_ne : b₁ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b₁] at this
  have hfeas : A₁ *ᵥ xHat₁.ofLp = b₁ := by
    rw [show A₁ = 1 from rfl, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [b₁, xHat₁, EuclideanSpace.single]
  let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 10
  have hv₀_sub : Matrix.toEuclideanLin A₁ᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective 1) xHat₁ :=
    by
    rw [mem_hilbertSubdiff_bpObjective_iff zero_le_one]
    ext j
    have hv0 : (Matrix.toEuclideanLin A₁ᵀ v₀) j = v₀ j := by
      change (Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ v₀) j = v₀ j
      rw [Matrix.transpose_one, Matrix.toLpLin_apply, Matrix.one_mulVec]
    rw [EuclideanSpace.softThreshold_apply, hv0]
    fin_cases j
    · simp [v₀, xHat₁, EuclideanSpace.single, Real.softThreshold_of_ge zero_le_one]; norm_num
    · simp [v₀, xHat₁, EuclideanSpace.single, Real.softThreshold_of_abs_le]
    · simp [v₀, xHat₁, EuclideanSpace.single, Real.softThreshold_of_abs_le]
  have hsol : IsBpSolution A₁ b₁ 1 xHat₁ :=
    isBpSolution_of_mem_hilbertSubdiff_range_transpose A₁ b₁ 1 hfeas hv₀_sub
  have hsub_sing := one_finN_singVal_eq_one (by decide : 0 < 3)
  have hxHat_min : absMinNonzero xHat₁ = 9 := by
    have hne : xHat₁ ≠ 0 := isBpSolution_ne_zero hb_ne hsol
    have hset : {j : Fin 3 | xHat₁ j ≠ 0} = {0} := by
      ext j; fin_cases j <;> simp [xHat₁, EuclideanSpace.single]
    have himg : ((fun j : Fin 3 ↦ |xHat₁ j|) '' {j : Fin 3 | xHat₁ j ≠ 0}) = {9} := by
      rw [hset]; ext r; simp [xHat₁, EuclideanSpace.single]
    rw [absMinNonzero_def, dite_eq_left hne, himg, csInf_singleton]
  have hD0 : bregmanDist (bpObjective 1) 0 0 xHat₁ = 99 / 2 := by
    rw [bregmanDist_zero_subgrad, bpObjective_zero, sub_zero, bpObjective_def,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [xHat₁, EuclideanSpace.single]; norm_num
  have hstep0 : sskmRowStep .inexact A₁ b₁ 1 (0, 0) 0 =
      (EuclideanSpace.single 0 8, EuclideanSpace.single 0 9) := by
    rw [sskmRowStep_inexact_of_norm_eq_one b₁ 1 (0, 0) (hnorm 0), inner_zero_right]
    have hz : (0 : EuclideanSpace ℝ (Fin 3)) - (0 - b₁ 0) • rowVec A₁ 0 =
        EuclideanSpace.single 0 9 := by
      rw [show A₁ = 1 from rfl, one_finN_rowVec]
      ext j; fin_cases j <;> simp [b₁, EuclideanSpace.single]
    rw [hz]; refine Prod.ext ?_ rfl
    ext j; fin_cases j <;> rw [EuclideanSpace.softThreshold_apply]
    · simp [EuclideanSpace.single, Real.softThreshold_of_ge zero_le_one]; norm_num
    · simp [EuclideanSpace.single, Real.softThreshold_of_abs_le]
    · simp [EuclideanSpace.single, Real.softThreshold_of_abs_le]
  have hstep_zero (i : Fin 3) (hi : b₁ i = 0) :
      sskmRowStep .inexact A₁ b₁ 1 (0, 0) i = (0, 0) := by
    rw [sskmRowStep_inexact_of_norm_eq_one b₁ 1 (0, 0) (hnorm i), inner_zero_right]
    have hz : (0 : EuclideanSpace ℝ (Fin 3)) - (0 - b₁ i) • rowVec A₁ i = 0 := by
      rw [hi, sub_self, zero_smul, sub_zero]
    rw [hz, EuclideanSpace.softThreshold_zero_right_of_nonneg zero_le_one]
  have hD_step0 : bregmanDist (bpObjective 1) (EuclideanSpace.single 0 9)
      (EuclideanSpace.single 0 8) xHat₁ = 1 / 2 := by
    rw [bregmanDist_apply, bpObjective_def, bpObjective_def, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, EuclideanSpace.inner_single_left, conj_trivial]
    simp [xHat₁, EuclideanSpace.single]; norm_num
  have hsum_norm : (∑ j : Fin 3, ‖rowVec A₁ j‖ ^ 2) = 3 := by
    rw [Fin.sum_univ_three, hnorm 0, hnorm 1, hnorm 2]; norm_num
  have hE1 : distExpect (sskmStateDist .inexact A₁ b₁ b₁ 1 (fun _ ↦ 1) 1)
      (fun st ↦ bregmanDist (bpObjective 1) st.2 st.1 xHat₁) = 199 / 6 := by
    rw [sskmStateDist_succ, sskmStateDist_zero, Finsupp.linearCombination_single, one_smul,
      distExpect_sskmTransitionDist_one, Fin.sum_univ_three, hsum_norm, hnorm 0, hnorm 1, hnorm 2,
      hstep0, hstep_zero 1 rfl, hstep_zero 2 rfl, hD_step0, hD0]
    norm_num
  refine ⟨hnorm, hb_ne, hsol, gammaRatio_one A₁ b₁ 0, ?_⟩
  rw [hsub_sing.2, hxHat_min, hD0, hE1]
  norm_num

/-- Erratum witness for Remark (`lines 499–500`): omitting `β_k / m` from the `γ_k = 1` contraction
factors breaks the expected Bregman bound in both `λ = 0` (`I₂`, `b = ![2, 0]`, `β = 1`) and
`λ = 1 > 0` (`I₃`, `b = ![9, 0, 0]`, `β = 1`). -/
theorem erratum_main_remark_missing_beta_div_m_witness :
    (let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
     let b₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
     let xHat₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
     (∀ i : Fin 2, ‖rowVec A₀ i‖ = 1) ∧
       b₀ ≠ 0 ∧
       IsBpSolution A₀ b₀ 0 xHat₀ ∧
       gammaRatio A₀ b₀ 1 0 = 1 ∧
       (1 - (Matrix.toEuclideanLin A₀).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) *
           bregmanDist (bpObjective 0) 0 0 xHat₀ <
         distExpect (sskmStateDist .inexact A₀ b₀ b₀ 0 (fun _ ↦ 1) 1)
           (fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat₀)) ∧
    (let A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
     let b₁ : Fin 3 → ℝ := fun i ↦ if i = 0 then 9 else 0
     let xHat₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 9
     (∀ i : Fin 3, ‖rowVec A₁ i‖ = 1) ∧
       b₁ ≠ 0 ∧
       IsBpSolution A₁ b₁ 1 xHat₁ ∧
       gammaRatio A₁ b₁ 1 0 = 1 ∧
       (1 - (submatrixSmallestNonzeroSingularValue A₁ ^ 2 / 2) *
             (absMinNonzero xHat₁ / (absMinNonzero xHat₁ + 2 * 1))) *
           bregmanDist (bpObjective 1) 0 0 xHat₁ <
         distExpect (sskmStateDist .inexact A₁ b₁ b₁ 1 (fun _ ↦ 1) 1)
           (fun st ↦ bregmanDist (bpObjective 1) st.2 st.1 xHat₁)) :=
  ⟨missing_beta_div_m_lam_zero, missing_beta_div_m_lam_pos⟩

private lemma erratum_main_a1_dist1 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 4
    let st₁ := sskmRowStep .exact A b 0 (0, 0) 1
    let st₂ := sskmRowStep .exact A b 0 (0, 0) 2
    st₁ = (EuclideanSpace.single 1 3, EuclideanSpace.single 1 3) ∧
      st₂ = (EuclideanSpace.single 2 4, EuclideanSpace.single 2 4) ∧
      sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1 =
        (1 / 3 : ℝ) • Finsupp.single st₁ 1 + (2 / 3 : ℝ) • Finsupp.single st₂ 1 := by
  intro A b st₁ st₂
  have hnorm : ∀ i : Fin 3, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [one_finN_rowVec, PiLp.norm_single, norm_one]
  have hstep_exact (i : Fin 3) : (sskmRowStep .exact A b 0 (0, 0) i) =
      (EuclideanSpace.single i (b i), EuclideanSpace.single i (b i)) := by
    obtain ⟨heq, hcoords⟩ := eye_finN_exactStep_coords (b := b) (st := (0, 0)) rfl i
    have h1 : (sskmRowStep .exact A b 0 (0, 0) i).1 = EuclideanSpace.single i (b i) := by
      ext k; rw [hcoords k]; simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
    exact Prod.ext h1 (heq.trans h1)
  have hst₁ : st₁ = (EuclideanSpace.single 1 3, EuclideanSpace.single 1 3) := by
    change sskmRowStep .exact A b 0 (0, 0) 1 = _; rw [hstep_exact 1]; simp [b]
  have hst₂ : st₂ = (EuclideanSpace.single 2 4, EuclideanSpace.single 2 4) := by
    change sskmRowStep .exact A b 0 (0, 0) 2 = _; rw [hstep_exact 2]; simp [b]
  have hgr01 : greedyRowIndex A b (0 : EuclideanSpace ℝ (Fin 3)) {0, 1} (by decide) = 1 :=
    greedyRowIndex_pair_of_lt A b 0 (by simp [inner_zero_right, b]; norm_num)
  have hgr02 : greedyRowIndex A b (0 : EuclideanSpace ℝ (Fin 3)) {0, 2} (by decide) = 2 :=
    greedyRowIndex_pair_of_lt A b 0 (by simp [inner_zero_right, b]; norm_num)
  have hgr12 : greedyRowIndex A b (0 : EuclideanSpace ℝ (Fin 3)) {1, 2} (by decide) = 2 :=
    greedyRowIndex_pair_of_lt A b 0 (by simp [inner_zero_right, b]; norm_num)
  have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have hprob (τ : Finset (Fin 3))
      (hτ : τ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))) :
      sskmSubsetProb A b 2 0 τ = 1 / 3 := by
    rw [sskmSubsetProb_eq_one_div_choose hnorm b (by norm_num) 0 hτ]; norm_num
  have hs1 : (sskmSamplingDist A b 2 0).support = {{0, 1}, {0, 2}, {1, 2}} := by
    ext τ; rw [Finsupp.mem_support_iff, sskmSamplingDist_apply]
    by_cases hτ : τ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))
    · rw [hprob τ hτ]; simp [← hpow, hτ]
    · rw [sskmSubsetProb_of_notMem A b 2 0 fun h ↦ hτ h.2]; simp [← hpow, hτ]
  refine ⟨hst₁, hst₂, ?_⟩
  rw [sskmStateDist_succ, sskmStateDist_zero, Finsupp.linearCombination_single, one_smul,
    sskmTransitionDist_def]
  ext st
  rw [Finsupp.mapDomain_apply_sum_filter, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  change (∑ τ ∈ (sskmSamplingDist A b 2 0).support.filter (fun τ ↦
      (if hτ : τ.Nonempty then sskmRowStep .exact A b 0 (0, 0) (greedyRowIndex A b 0 τ hτ)
        else (0, 0)) = st), sskmSamplingDist A b 2 0 τ) = _
  rw [hs1, Finset.sum_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, sskmSamplingDist_apply, sskmSamplingDist_apply, sskmSamplingDist_apply,
    hprob {0, 1} (by rw [hpow]; simp), hprob {0, 2} (by rw [hpow]; simp),
    hprob {1, 2} (by rw [hpow]; simp), dite_eq_left (by decide), dite_eq_left (by decide),
    dite_eq_left (by decide), hgr01, hgr02, hgr12]
  change (if st₁ = st then (1 / 3 : ℝ) else 0) + ((if st₂ = st then 1 / 3 else 0) +
      (if st₂ = st then 1 / 3 else 0)) = _
  have hne : st₁ ≠ st₂ := fun heq ↦ by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 1) heq
    rw [hst₁, hst₂] at h; simp [EuclideanSpace.single] at h
  by_cases h1 : st₁ = st <;> by_cases h2 : st₂ = st
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]; ring
  · simp [h1, h2]

private lemma sum_attach_powersetCard_two_fin3_greedy {n : ℕ}
    (A : Matrix (Fin 3) (Fin n) ℝ) (b : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ τ ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))).attach,
      if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
        b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0) =
      (⟪rowVec A (greedyRowIndex A b x {0, 1} (by decide)), x⟫_ℝ -
        b (greedyRowIndex A b x {0, 1} (by decide))) ^ 2 +
      (⟪rowVec A (greedyRowIndex A b x {0, 2} (by decide)), x⟫_ℝ -
        b (greedyRowIndex A b x {0, 2} (by decide))) ^ 2 +
      (⟪rowVec A (greedyRowIndex A b x {1, 2} (by decide)), x⟫_ℝ -
        b (greedyRowIndex A b x {1, 2} (by decide))) ^ 2 := by
  let g : Finset (Fin 3) → ℝ := fun τ ↦ if hτ : τ.Nonempty then
    (⟪rowVec A (greedyRowIndex A b x τ hτ), x⟫_ℝ - b (greedyRowIndex A b x τ hτ)) ^ 2 else 0
  have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  change (∑ τ ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))).attach, g τ.1) = _
  rw [Finset.sum_attach _ g, hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [g, dite_eq_left (by decide : ({0, 1} : Finset (Fin 3)).Nonempty),
    dite_eq_left (by decide : ({0, 2} : Finset (Fin 3)).Nonempty),
    dite_eq_left (by decide : ({1, 2} : Finset (Fin 3)).Nonempty)]
  ring

private lemma erratum_main_a1_gammaRatios :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 4
    gammaRatio A b 2 (EuclideanSpace.single 1 3) = 10 / 9 ∧
      gammaRatio A b 2 (EuclideanSpace.single 2 4) = 13 / 11 := by
  intro A b
  have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  constructor
  · have hr (i : Fin 3) : (⟪rowVec A i, EuclideanSpace.single 1 (3 : ℝ)⟫_ℝ - b i) ^ 2 =
        if i = 0 then 4 else if i = 1 then 0 else 16 := by
      rw [one_finN_rowVec, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      fin_cases i <;> simp [b, EuclideanSpace.single] <;> norm_num
    have hg01 := greedyRowIndex_pair_of_gt A b (EuclideanSpace.single 1 3)
      (i := 0) (j := 1) (by rw [hr 0, hr 1]; norm_num)
    have hg02 := greedyRowIndex_pair_of_lt A b (EuclideanSpace.single 1 3)
      (i := 0) (j := 2) (by rw [hr 0, hr 2]; norm_num)
    have hg12 := greedyRowIndex_pair_of_lt A b (EuclideanSpace.single 1 3)
      (i := 1) (j := 2) (by rw [hr 1, hr 2]; norm_num)
    have hden : (∑ τ ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))).attach,
        if hτ : τ.1.Nonempty then
          (⟪rowVec A (greedyRowIndex A b (EuclideanSpace.single 1 3) τ.1 hτ),
            EuclideanSpace.single 1 3⟫_ℝ -
            b (greedyRowIndex A b (EuclideanSpace.single 1 3) τ.1 hτ)) ^ 2 else 0) = 36 := by
      rw [sum_attach_powersetCard_two_fin3_greedy, hg01, hg02, hg12, hr 0, hr 2]
      norm_num
    have hnum : ∑ τ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)),
        ∑ i ∈ τ, (⟪rowVec A i, EuclideanSpace.single 1 (3 : ℝ)⟫_ℝ - b i) ^ 2 = 40 := by
      rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        hr 0, hr 1, hr 2]
      norm_num
    rw [gammaRatio_def]; dsimp only
    rw [hden, hnum, ite_eq_right (by norm_num : (36 : ℝ) ≠ 0)]; norm_num
  · have hr (i : Fin 3) : (⟪rowVec A i, EuclideanSpace.single 2 (4 : ℝ)⟫_ℝ - b i) ^ 2 =
        if i = 0 then 4 else if i = 1 then 9 else 0 := by
      rw [one_finN_rowVec, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      fin_cases i <;> simp [b, EuclideanSpace.single] <;> norm_num
    have hg01 := greedyRowIndex_pair_of_lt A b (EuclideanSpace.single 2 4)
      (i := 0) (j := 1) (by rw [hr 0, hr 1]; norm_num)
    have hg02 := greedyRowIndex_pair_of_gt A b (EuclideanSpace.single 2 4)
      (i := 0) (j := 2) (by rw [hr 0, hr 2]; norm_num)
    have hg12 := greedyRowIndex_pair_of_gt A b (EuclideanSpace.single 2 4)
      (i := 1) (j := 2) (by rw [hr 1, hr 2]; norm_num)
    have hden : (∑ τ ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))).attach,
        if hτ : τ.1.Nonempty then
          (⟪rowVec A (greedyRowIndex A b (EuclideanSpace.single 2 4) τ.1 hτ),
            EuclideanSpace.single 2 4⟫_ℝ -
            b (greedyRowIndex A b (EuclideanSpace.single 2 4) τ.1 hτ)) ^ 2 else 0) = 22 := by
      rw [sum_attach_powersetCard_two_fin3_greedy, hg01, hg02, hg12, hr 0, hr 1]
      norm_num
    have hnum : ∑ τ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)),
        ∑ i ∈ τ, (⟪rowVec A i, EuclideanSpace.single 2 (4 : ℝ)⟫_ℝ - b i) ^ 2 = 26 := by
      rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        hr 0, hr 1, hr 2]
      norm_num
    rw [gammaRatio_def]; dsimp only
    rw [hden, hnum, ite_eq_right (by norm_num : (22 : ℝ) ≠ 0)]; norm_num

private lemma distExpect_dist_add {α : Type*} (η₁ η₂ : α →₀ ℝ) (g : α → ℝ) :
    distExpect (η₁ + η₂) g = distExpect η₁ g + distExpect η₂ g := by
  classical
  rw [distExpect_def, Finsupp.sum_add_index (fun _ _ ↦ zero_mul _)
    (fun _ _ _ _ ↦ add_mul _ _ _), distExpect_def, distExpect_def]

private lemma distExpect_dist_smul {α : Type*} (c : ℝ) (η : α →₀ ℝ) (g : α → ℝ) :
    distExpect (c • η) g = c * distExpect η g := by
  rw [distExpect_def, Finsupp.sum_smul_index (fun _ ↦ zero_mul _), distExpect_def,
    Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ mul_assoc _ _ _

private lemma bregmanDist_bpObjective_zero_self {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    bregmanDist (bpObjective 0) x x y = (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  rw [bregmanDist_apply, bpObjective_def, bpObjective_def, zero_mul, zero_add, zero_mul, zero_add,
    norm_sub_sq_real, inner_sub_right, real_inner_comm x y, real_inner_self_eq_norm_sq]
  ring

private lemma distExpect_sskmTransitionDist_two_fin3 {n : ℕ}
    {A : Matrix (Fin 3) (Fin n) ℝ} (hnorm : ∀ i : Fin 3, ‖rowVec A i‖ = 1)
    (b : Fin 3 → ℝ) (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    distExpect (sskmTransitionDist .exact A b b 0 2 st) g =
      1 / 3 * (g (sskmRowStep .exact A b 0 st (greedyRowIndex A b st.1 {0, 1} (by decide))) +
        g (sskmRowStep .exact A b 0 st (greedyRowIndex A b st.1 {0, 2} (by decide))) +
        g (sskmRowStep .exact A b 0 st (greedyRowIndex A b st.1 {1, 2} (by decide)))) := by
  rw [distExpect_sskmTransitionDist_eq hnorm .exact b b 0 (by decide : 1 ≤ 2) st g]
  let h : Finset (Fin 3) → ℝ := fun τ ↦
    if hτ : τ.Nonempty then g (sskmRowStep .exact A b 0 st (greedyRowIndex A b st.1 τ hτ)) else 0
  have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  trans (1 / ↑(Nat.choose 3 2) *
      ∑ τ ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))).attach, h τ.1)
  · congr 1
  · rw [Finset.sum_attach _ h, hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [h, dite_eq_left (by decide : ({0, 1} : Finset (Fin 3)).Nonempty),
      dite_eq_left (by decide : ({0, 2} : Finset (Fin 3)).Nonempty),
      dite_eq_left (by decide : ({1, 2} : Finset (Fin 3)).Nonempty)]
    norm_num
    ring

private lemma erratum_main_a1_bregman_step_exact {b : Fin 3 → ℝ}
    {x y xHat : EuclideanSpace ℝ (Fin 3)} (hx : x = y) (i : Fin 3) :
    let st := sskmRowStep .exact (1 : Matrix (Fin 3) (Fin 3) ℝ) b 0 (x, y) i
    bregmanDist (bpObjective 0) st.2 st.1 xHat =
      (1 / 2 : ℝ) * ((xHat 0 - (if (0 : Fin 3) = i then b i else x 0)) ^ 2 +
        (xHat 1 - (if (1 : Fin 3) = i then b i else x 1)) ^ 2 +
        (xHat 2 - (if (2 : Fin 3) = i then b i else x 2)) ^ 2) := by
  intro st
  obtain ⟨heq, hcoords⟩ := eye_finN_exactStep_coords (b := b) (st := (x, y)) hx.symm i
  rw [heq, bregmanDist_bpObjective_zero_self, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, hcoords 0, hcoords 1, hcoords 2]

private lemma erratum_main_a1_expect_vals :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 4
    let xHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 b
    distExpect (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1)
        (fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat) = 23 / 3 ∧
      distExpect (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 2)
        (fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat) = 29 / 9 := by
  intro A b xHat
  have hnorm : ∀ i : Fin 3, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [one_finN_rowVec, PiLp.norm_single, norm_one]
  obtain ⟨hst₁, hst₂, hdist1⟩ := erratum_main_a1_dist1
  let g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat
  have hg₁ : g (sskmRowStep .exact A b 0 (0, 0) 1) = 10 := by
    dsimp [g]
    rw [hst₁, bregmanDist_bpObjective_zero_self, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    change (1 / 2 : ℝ) * ((2 - EuclideanSpace.single (1 : Fin 3) (3 : ℝ) 0) ^ 2 +
      (3 - EuclideanSpace.single (1 : Fin 3) (3 : ℝ) 1) ^ 2 +
      (4 - EuclideanSpace.single (1 : Fin 3) (3 : ℝ) 2) ^ 2) = 10
    simp [EuclideanSpace.single]
    norm_num
  have hg₂ : g (sskmRowStep .exact A b 0 (0, 0) 2) = 13 / 2 := by
    dsimp [g]
    rw [hst₂, bregmanDist_bpObjective_zero_self, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    change (1 / 2 : ℝ) * ((2 - EuclideanSpace.single (2 : Fin 3) (4 : ℝ) 0) ^ 2 +
      (3 - EuclideanSpace.single (2 : Fin 3) (4 : ℝ) 1) ^ 2 +
      (4 - EuclideanSpace.single (2 : Fin 3) (4 : ℝ) 2) ^ 2) = 13 / 2
    simp [EuclideanSpace.single]
    norm_num
  have hE1 : distExpect (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1) g = 23 / 3 := by
    rw [hdist1, distExpect_dist_add, distExpect_dist_smul, distExpect_dist_smul,
      distExpect_single, distExpect_single, hg₁, hg₂]
    norm_num
  have hcond₁ : distExpect (sskmTransitionDist .exact A b b 0 2
      (sskmRowStep .exact A b 0 (0, 0) 1)) g = 4 := by
    rw [distExpect_sskmTransitionDist_two_fin3 hnorm b _ g, hst₁]
    have hr (i : Fin 3) : (⟪rowVec A i, EuclideanSpace.single 1 (3 : ℝ)⟫_ℝ - b i) ^ 2 =
        if i = 0 then 4 else if i = 1 then 0 else 16 := by
      rw [one_finN_rowVec, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      fin_cases i <;> simp [b, EuclideanSpace.single] <;> norm_num
    have hg01 := greedyRowIndex_pair_of_gt A b (EuclideanSpace.single 1 3)
      (i := 0) (j := 1) (by rw [hr 0, hr 1]; norm_num)
    have hg02 := greedyRowIndex_pair_of_lt A b (EuclideanSpace.single 1 3)
      (i := 0) (j := 2) (by rw [hr 0, hr 2]; norm_num)
    have hg12 := greedyRowIndex_pair_of_lt A b (EuclideanSpace.single 1 3)
      (i := 1) (j := 2) (by rw [hr 1, hr 2]; norm_num)
    rw [hg01, hg02, hg12]
    have hstep0 : g (sskmRowStep .exact A b 0
        (EuclideanSpace.single 1 3, EuclideanSpace.single 1 3) 0) = 8 := by
      dsimp [g]
      rw [erratum_main_a1_bregman_step_exact (b := b) (xHat := xHat) rfl 0]
      change (1 / 2 : ℝ) * ((2 - b 0) ^ 2 + (3 - EuclideanSpace.single (1 : Fin 3) (3 : ℝ) 1) ^ 2 +
        (4 - EuclideanSpace.single (1 : Fin 3) (3 : ℝ) 2) ^ 2) = 8
      simp [b, EuclideanSpace.single]
      norm_num
    have hstep2 : g (sskmRowStep .exact A b 0
        (EuclideanSpace.single 1 3, EuclideanSpace.single 1 3) 2) = 2 := by
      dsimp [g]
      rw [erratum_main_a1_bregman_step_exact (b := b) (xHat := xHat) rfl 2]
      change (1 / 2 : ℝ) * ((2 - EuclideanSpace.single (1 : Fin 3) (3 : ℝ) 0) ^ 2 +
        (3 - EuclideanSpace.single (1 : Fin 3) (3 : ℝ) 1) ^ 2 + (4 - b 2) ^ 2) = 2
      simp [b, EuclideanSpace.single]
      norm_num
    rw [hstep0, hstep2]
    norm_num
  have hcond₂ : distExpect (sskmTransitionDist .exact A b b 0 2
      (sskmRowStep .exact A b 0 (0, 0) 2)) g = 17 / 6 := by
    rw [distExpect_sskmTransitionDist_two_fin3 hnorm b _ g, hst₂]
    have hr (i : Fin 3) : (⟪rowVec A i, EuclideanSpace.single 2 (4 : ℝ)⟫_ℝ - b i) ^ 2 =
        if i = 0 then 4 else if i = 1 then 9 else 0 := by
      rw [one_finN_rowVec, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      fin_cases i <;> simp [b, EuclideanSpace.single] <;> norm_num
    have hg01 := greedyRowIndex_pair_of_lt A b (EuclideanSpace.single 2 4)
      (i := 0) (j := 1) (by rw [hr 0, hr 1]; norm_num)
    have hg02 := greedyRowIndex_pair_of_gt A b (EuclideanSpace.single 2 4)
      (i := 0) (j := 2) (by rw [hr 0, hr 2]; norm_num)
    have hg12 := greedyRowIndex_pair_of_gt A b (EuclideanSpace.single 2 4)
      (i := 1) (j := 2) (by rw [hr 1, hr 2]; norm_num)
    rw [hg01, hg02, hg12]
    have hstep1 : g (sskmRowStep .exact A b 0
        (EuclideanSpace.single 2 4, EuclideanSpace.single 2 4) 1) = 2 := by
      dsimp [g]
      rw [erratum_main_a1_bregman_step_exact (b := b) (xHat := xHat) rfl 1]
      change (1 / 2 : ℝ) * ((2 - EuclideanSpace.single (2 : Fin 3) (4 : ℝ) 0) ^ 2 +
        (3 - b 1) ^ 2 + (4 - EuclideanSpace.single (2 : Fin 3) (4 : ℝ) 2) ^ 2) = 2
      simp [b, EuclideanSpace.single]
      norm_num
    have hstep0 : g (sskmRowStep .exact A b 0
        (EuclideanSpace.single 2 4, EuclideanSpace.single 2 4) 0) = 9 / 2 := by
      dsimp [g]
      rw [erratum_main_a1_bregman_step_exact (b := b) (xHat := xHat) rfl 0]
      change (1 / 2 : ℝ) * ((2 - b 0) ^ 2 +
        (3 - EuclideanSpace.single (2 : Fin 3) (4 : ℝ) 1) ^ 2 +
        (4 - EuclideanSpace.single (2 : Fin 3) (4 : ℝ) 2) ^ 2) = 9 / 2
      simp [b, EuclideanSpace.single]
      norm_num
    rw [hstep1, hstep0]
    norm_num
  have hE2 : distExpect (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 2) g = 29 / 9 := by
    rw [sskmStateDist_succ, distExpect_linearCombination, hdist1, distExpect_dist_add,
      distExpect_dist_smul, distExpect_dist_smul, distExpect_single, distExpect_single,
      hcond₁, hcond₂]
    norm_num
  exact ⟨hE1, hE2⟩

/-- Erratum witness for `\eqref{a1}` (`line 489`): on `A = I₃`, `b = ![2, 3, 4]`, `lam = 0`,
`β = 2`, all standing hypotheses hold, the dynamic ratio `gammaRatio A b 2 st.1` (and hence
`q_1(gammaRatio)`) is genuinely non-constant on the step-1 support (`10/9 ≠ 13/11`), and evaluating
`q₁` at `st₁` strictly violates `\eqref{a1}` at `k = 1` (`46/15 < 29/9`). -/
theorem erratum_main_a1_random_qk_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 4
    let xHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 b
    let st₁ := sskmRowStep .exact A b 0 (0, 0) 1
    let st₂ := sskmRowStep .exact A b 0 (0, 0) 2
    let q₁ := sskmContractionFactor A 0 2 (gammaRatio A b 2 st₁.1) xHat
    let q₂ := sskmContractionFactor A 0 2 (gammaRatio A b 2 st₂.1) xHat
    (∀ i : Fin 3, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 0 xHat ∧
      st₁ ∈ (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1).support ∧
      st₂ ∈ (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1).support ∧
      gammaRatio A b 2 st₁.1 = 10 / 9 ∧
      gammaRatio A b 2 st₂.1 = 13 / 11 ∧
      q₁ ≠ q₂ ∧
      q₁ * distExpect (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1)
          (fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat) <
        distExpect (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 2)
          (fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat) := by
  intro A b xHat st₁ st₂ q₁ q₂
  have hnorm : ∀ i : Fin 3, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [one_finN_rowVec, PiLp.norm_single, norm_one]
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b] at this
  have hfeas : A *ᵥ xHat.ofLp = b := Matrix.one_mulVec _
  have hsol : IsBpSolution A b 0 xHat := ⟨hfeas, fun z hz ↦ by
    rw [show A = 1 from rfl, Matrix.one_mulVec] at hz hfeas
    rw [PiLp.ext fun i ↦ (congrFun hz i).trans (congrFun hfeas i).symm]⟩
  obtain ⟨hst₁, hst₂, hdist1⟩ := erratum_main_a1_dist1
  obtain ⟨hγ₁0, hγ₂0⟩ := erratum_main_a1_gammaRatios
  obtain ⟨hE1, hE2⟩ := erratum_main_a1_expect_vals
  have hst₁' : st₁ = (EuclideanSpace.single 1 3, EuclideanSpace.single 1 3) := hst₁
  have hst₂' : st₂ = (EuclideanSpace.single 2 4, EuclideanSpace.single 2 4) := hst₂
  have hdist1' : sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1 =
      (1 / 3 : ℝ) • Finsupp.single st₁ 1 + (2 / 3 : ℝ) • Finsupp.single st₂ 1 := hdist1
  have hγ₁ : gammaRatio A b 2 st₁.1 = 10 / 9 := by rw [hst₁']; exact hγ₁0
  have hγ₂ : gammaRatio A b 2 st₂.1 = 13 / 11 := by rw [hst₂']; exact hγ₂0
  have hne : st₁ ≠ st₂ := fun heq ↦ by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 1) heq
    rw [hst₁', hst₂'] at h; simp [EuclideanSpace.single] at h
  have hsupp : st₁ ∈ (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1).support ∧
      st₂ ∈ (sskmStateDist .exact A b b 0 (fun _ ↦ 2) 1).support := by
    rw [hdist1']
    refine ⟨?_, ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl, ite_eq_right hne.symm]
      norm_num
    · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.single_apply, ite_eq_right hne, ite_eq_left rfl]
      norm_num
  have hsing := one_finN_singVal_eq_one (by decide : 0 < 3)
  have h1 : q₁ = 2 / 5 := by dsimp [q₁]; rw [sskmContractionFactor_zero, hγ₁, hsing.1]; norm_num
  have h2 : q₂ = 17 / 39 := by dsimp [q₂]; rw [sskmContractionFactor_zero, hγ₂, hsing.1]; norm_num
  refine ⟨hnorm, hb_ne, hsol, hsupp.1, hsupp.2, hγ₁, hγ₂, fun hq ↦ ?_, ?_⟩
  · rw [h1, h2] at hq
    norm_num at hq
  · rw [h1, hE1, hE2]
    norm_num

end MainTheoremErrata

end Papers.arxiv_2101_04807
