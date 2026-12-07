module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Topology.Covering.ProperHomeomorph
public import Papers.arxiv_2112_11029.LipschitzDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Local and Global Homeomorphism Theorems for `Φ`

This module formalizes Sections 6, 2, and 1 (and the homeomorphism/simple-connectivity remark
after Proposition 4.1) of Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész, *A homeomorphism
theorem for sums of translates* (`arXiv:2112.11029v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_11029.diagDomSet`, `Papers.arxiv_2112_11029.isClosed_diagDomSet`,
  `Papers.arxiv_2112_11029.convex_diagDomSet`,
  `Papers.arxiv_2112_11029.isStrictlyColDiagDominant_of_mem_diagDomSet`,
  `Papers.arxiv_2112_11029.isUnit_of_mem_diagDomSet`,
  `Papers.arxiv_2112_11029.det_ne_zero_of_mem_diagDomSet`: diagonally `c`-dominant matrices
  `𝒟_c(ℝ^{n × n})` and Lemma 6.5 (`lem:cdomconv`).
* `Papers.arxiv_2112_11029.offDiag_nonpos_of_leftDeriv_bounds`,
  `Papers.arxiv_2112_11029.telescoping_diagDom_margin`,
  `Papers.arxiv_2112_11029.matrix_mem_diagDomSet_of_leftDeriv_bounds`,
  `Papers.arxiv_2112_11029.isUnit_matrix_of_leftDeriv_bounds`: Lemma 6.4 (`lem:cdiagdom`).
* `Papers.arxiv_2112_11029.clarke_biLipschitz_nhds`,
  `Papers.arxiv_2112_11029.exists_ball_leftDeriv_bounds_fderiv_diffFun`,
  `Papers.arxiv_2112_11029.exists_leftDeriv_bounds_fderiv_diffFun`,
  `Papers.arxiv_2112_11029.hasMaximalRankClarkeJacobian_of_eventually_diagDomSet`,
  `Papers.arxiv_2112_11029.hasMaximalRankClarkeJacobian_diffFun`,
  `Papers.arxiv_2112_11029.exists_biLipschitz_homeomorph_diffFun_nhds`,
  `Papers.arxiv_2112_11029.isLocalHomeomorph_diffFun`: Clarke generalized Jacobian and Clarke
  inverse function theorem bridges (`def:Clarke`, `thm:clarke`) and Proposition 6.1
  (`prop:homeo2`).
* `Papers.arxiv_2112_11029.ho_global_homeomorph`,
  `Papers.arxiv_2112_11029.diffFunHomeomorphOfMaximalRank`,
  `Papers.arxiv_2112_11029.diffFunHomeomorph`,
  `Papers.arxiv_2112_11029.diffFunHomeomorphOfStrictMono`,
  `Papers.arxiv_2112_11029.regularitySetOfSetHomeomorph`,
  `Papers.arxiv_2112_11029.simplyConnectedSpace_regularitySetOfSet`,
  `Papers.arxiv_2112_11029.zeroField`,
  `Papers.arxiv_2112_11029.pureDiffFunHomeomorph`: Ho's Theorem 6.6 (`thm:ho`), Theorem 2.1
  (`thm:homeo3`), Corollary 2.2 (`cor:homeo3`), the remark after Proposition 4.1 (`prop:Yconn`),
  and Theorem 1.1 (`thm:null`).

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:Jacobi`
  (`prop:homeo2`, `def:Clarke`, `thm:clarke`, `lem:cdiagdom`, `eq:DDc`, `lem:cdomconv`, `thm:ho`),
  `sec:Preliminaries` (`thm:homeo3`, `cor:homeo3`), `sec:topo` (remark after `prop:Yconn`), and
  `sec:newintro` (`thm:null`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology
open scoped NNReal

/-! ### Diagonally `c`-dominant matrices (`eq:DDc`, Lemma 6.5 `lem:cdomconv`) -/

/-- The set `𝒟_c(ℝ^{n × n})` of column diagonally `c`-dominant `n × n` real matrices satisfying
`A r r - ∑_{j ≠ r} |A j r| ≥ c` for every column `r` (`eq:DDc`). -/
def diagDomSet (c : ℝ) (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∀ r : Fin n, c ≤ A r r - ∑ j ∈ Finset.univ.erase r, |A j r|}

/-- Unapplied unfolding equation for `diagDomSet`. -/
theorem diagDomSet_def :
    diagDomSet = fun c n ↦
      {A : Matrix (Fin n) (Fin n) ℝ |
        ∀ r : Fin n, c ≤ A r r - ∑ j ∈ Finset.univ.erase r, |A j r|} := by rfl

@[simp, grind =]
theorem mem_diagDomSet_iff {c : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ diagDomSet c n ↔ ∀ r : Fin n, c ≤ A r r - ∑ j ∈ Finset.univ.erase r, |A j r| := by rfl

private lemma continuous_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Lemma 6.5 (`lem:cdomconv`, closedness): `diagDomSet c n` is closed in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_diagDomSet (c : ℝ) (n : ℕ) : IsClosed (diagDomSet c n) := by
  have heq : diagDomSet c n =
      ⋂ r : Fin n, {A : Matrix (Fin n) (Fin n) ℝ |
        c ≤ A r r - ∑ j ∈ Finset.univ.erase r, |A j r|} := by
    ext A; simp [diagDomSet_def]
  rw [heq]
  refine isClosed_iInter fun r ↦ isClosed_le continuous_const ?_
  have hentry : ∀ i j : Fin n, Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact (hentry r r).sub (continuous_sum_finset _ fun j _ ↦ continuous_abs.comp (hentry j r))

/-- Lemma 6.5 (`lem:cdomconv`, convexity): `diagDomSet c n` is convex in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem convex_diagDomSet (c : ℝ) (n : ℕ) : Convex ℝ (diagDomSet c n) := by
  intro A hA B hB a b ha hb hab r
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : (∑ j ∈ Finset.univ.erase r, |a * A j r + b * B j r|) ≤
      a * (∑ j ∈ Finset.univ.erase r, |A j r|) +
        b * (∑ j ∈ Finset.univ.erase r, |B j r|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (abs_add_le _ _).trans
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hc_comb : a * c + b * c = c := by linear_combination c * hab
  have h1 := mul_le_mul_of_nonneg_left (hA r) ha
  have h2 := mul_le_mul_of_nonneg_left (hB r) hb
  linarith

/-- Every matrix in `diagDomSet c n` with `c > 0` is strictly column diagonally dominant. -/
theorem isStrictlyColDiagDominant_of_mem_diagDomSet {c : ℝ} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hc : 0 < c) (hA : A ∈ diagDomSet c n) :
    A.IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]
  intro r
  rw [Matrix.offDiagColSum_def]
  have hr := mem_diagDomSet_iff.mp hA r
  have hsum_eq : (∑ i ∈ Finset.univ.erase r, ‖A i r‖) =
      ∑ i ∈ Finset.univ.erase r, |A i r| :=
    Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs _
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase r, |A i r| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [hsum_eq, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

/-- Lemma 6.5 (`lem:cdomconv`, invertibility): for `c > 0`, every matrix in `diagDomSet c n` is a
unit in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_of_mem_diagDomSet {c : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hc : 0 < c) (hA : A ∈ diagDomSet c n) : IsUnit A :=
  (isStrictlyColDiagDominant_of_mem_diagDomSet hc hA).isUnit

/-- Lemma 6.5 (`lem:cdomconv`, determinant): for `c > 0`, every matrix in `diagDomSet c n` has
nonzero determinant. -/
theorem det_ne_zero_of_mem_diagDomSet {c : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hc : 0 < c) (hA : A ∈ diagDomSet c n) : A.det ≠ 0 :=
  (isStrictlyColDiagDominant_of_mem_diagDomSet hc hA).det_ne_zero

/-! ### Lemma 6.4 (`lem:cdiagdom`): Diagonal dominance from concave left-derivative bounds -/

private lemma relIntIcc_sub_mem_Ioo {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (j : Fin (n + 1)) (r : Fin n) :
    (r.1 < j.1 → ∀ t ∈ relIntIcc (nodeInterval y j), t - y r ∈ Set.Ioo (0 : ℝ) 1) ∧
      (j.1 ≤ r.1 → ∀ t ∈ relIntIcc (nodeInterval y j), t - y r ∈ Set.Ioo (-1 : ℝ) 0) := by
  obtain ⟨hy_Ioo, hy_sm⟩ := mem_openSimplex_iff.mp hy
  have hyc := openSimplex_subset_closedSimplex n hy
  refine ⟨fun hrj t ht ↦ ?_, fun hjr t ht ↦ ?_⟩
  · have ht01 := nodeInterval_subset_Icc hyc j (relIntIcc_subset _ ht)
    rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq] at ht
    let i₀ : Fin n := ⟨j.1 - 1, by omega⟩; have h1 := ht.2.1
    rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
      extNode_succ_castSucc] at h1
    have hlt_i₀ := h1 (hy_Ioo i₀).1
    have hle_r : y r ≤ y i₀ := hy_sm.monotone (Fin.mk_le_mk.mpr (by omega))
    exact ⟨by linarith, by linarith [(hy_Ioo r).1, ht01.2]⟩
  · have ht01 := nodeInterval_subset_Icc hyc j (relIntIcc_subset _ ht)
    rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq] at ht
    let i₁ : Fin n := ⟨j.1, by omega⟩; have h2 := ht.2.2
    rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]), extNode_succ_castSucc] at h2
    have hlt_i₁ := h2 (hy_Ioo i₁).2
    have hle_r : y i₁ ≤ y r := hy_sm.monotone (Fin.mk_le_mk.mpr hjr)
    exact ⟨by linarith [(hy_Ioo r).2, ht01.1], by linarith⟩

private lemma sum_fin_succ_sub_castSucc :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
      (∑ j : Fin m, (f j.succ - f j.castSucc)) = f (Fin.last m) - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun k : Fin (m + 1) ↦ f k.castSucc)
    have hcongr : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih, Fin.succ_last, Fin.castSucc_zero]
    ring

/-- Off-diagonal inequality `eq:offdiagonal` in Lemma 6.4 (`lem:cdiagdom`): for concave kernels
`K_r`, `y ∈ openSimplex n`, `t_low j, t_high j ∈ relIntIcc (nodeInterval y j)` with
`t_low j ≤ t_high j`, and `μ j r ∈ [D_- K_r(t_high j - y r), D_- K_r(t_low j - y r)]`, we have
`μ j.succ r - μ j.castSucc r ≤ 0` whenever `j ≠ r`. -/
theorem offDiag_nonpos_of_leftDeriv_bounds {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r : Fin n, IsKernelFunction (K r)) {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {t_low t_high : Fin (n + 1) → ℝ}
    (ht : ∀ j : Fin (n + 1), t_low j ∈ relIntIcc (nodeInterval y j) ∧
      t_high j ∈ relIntIcc (nodeInterval y j) ∧ t_low j ≤ t_high j)
    {μ : Fin (n + 1) → Fin n → ℝ}
    (hμ : ∀ (j : Fin (n + 1)) (r : Fin n),
      μ j r ∈ Set.Icc (leftDeriv (K r) (t_high j - y r)) (leftDeriv (K r) (t_low j - y r)))
    {j r : Fin n} (hjr : j ≠ r) :
    μ j.succ r - μ j.castSucc r ≤ 0 := by
  have hyj := (mem_openSimplex_iff.mp hy).1 j
  have hth_lt : t_high j.castSucc < y j := by
    have hmem := (ht j.castSucc).2.1
    rw [relIntIcc_nodeInterval_eq hy j.castSucc, Set.mem_ofPred_eq] at hmem
    have h2 := hmem.2.2; rw [extNode_succ_castSucc] at h2
    exact h2 hyj.2
  have htl_gt : y j < t_low j.succ := by
    have hmem := (ht j.succ).1
    rw [relIntIcc_nodeInterval_eq hy j.succ, Set.mem_ofPred_eq] at hmem
    have h1 := hmem.2.1
    rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext (by simp),
      extNode_succ_castSucc] at h1
    exact h1 hyj.1
  have hord : t_high j.castSucc - y r < t_low j.succ - y r := by linarith
  rcases lt_or_gt_of_ne hjr with hlt | hgt
  · have h1 : (j.castSucc : Fin (n + 1)).1 ≤ r.1 := hlt.le
    have h2 : (j.succ : Fin (n + 1)).1 ≤ r.1 := hlt
    have hm1 := (relIntIcc_sub_mem_Ioo hy j.castSucc r).2 h1 _ (ht j.castSucc).2.1
    have hm2 := (relIntIcc_sub_mem_Ioo hy j.succ r).2 h2 _ (ht j.succ).1
    have hanti := antitoneOn_leftDeriv_of_concaveOn (hK r).concaveOn_Ioo_neg hm1 hm2 hord.le
    linarith [(hμ j.succ r).2, (hμ j.castSucc r).1]
  · have h1 : r.1 < (j.castSucc : Fin (n + 1)).1 := hgt
    have h2 : r.1 < (j.succ : Fin (n + 1)).1 := Nat.lt_succ_of_lt hgt
    have hm1 := (relIntIcc_sub_mem_Ioo hy j.castSucc r).1 h1 _ (ht j.castSucc).2.1
    have hm2 := (relIntIcc_sub_mem_Ioo hy j.succ r).1 h2 _ (ht j.succ).1
    have hanti := antitoneOn_leftDeriv_of_concaveOn (hK r).concaveOn_Ioo_pos hm1 hm2 hord.le
    linarith [(hμ j.succ r).2, (hμ j.castSucc r).1]

/-- Telescoping column diagonal-dominance identity in Lemma 6.4 (`lem:cdiagdom`): when all
off-diagonal differences `μ j.succ r - μ j.castSucc r` (`j ≠ r`) are non-positive, the `r`-th
column margin equals `μ (Fin.last n) r - μ 0 r`. -/
theorem telescoping_diagDom_margin {n : ℕ} (μ : Fin (n + 1) → Fin n → ℝ) (r : Fin n)
    (hoff : ∀ j : Fin n, j ≠ r → μ j.succ r - μ j.castSucc r ≤ 0) :
    (μ r.succ r - μ r.castSucc r) -
        ∑ j ∈ Finset.univ.erase r, |μ j.succ r - μ j.castSucc r| =
      μ (Fin.last n) r - μ 0 r := by
  have habs : (∑ j ∈ Finset.univ.erase r, |μ j.succ r - μ j.castSucc r|) =
      -(∑ j ∈ Finset.univ.erase r, (μ j.succ r - μ j.castSucc r)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ abs_of_nonpos (hoff j (Finset.ne_of_mem_erase hj))
  rw [habs, sub_neg_eq_add,
    Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ μ j.succ r - μ j.castSucc r)
      (Finset.mem_univ r)]
  exact sum_fin_succ_sub_castSucc (fun j ↦ μ j r)

/-- Lemma 6.4 (`lem:cdiagdom`): if `K_1, ..., K_n` satisfy `(PM_c)` and `y ∈ openSimplex n`, then
for any `t_low j, t_high j ∈ relIntIcc (nodeInterval y j)` with `t_low j ≤ t_high j` and any
`μ j r ∈ [D_- K_r(t_high j - y r), D_- K_r(t_low j - y r)]`, the difference matrix
`A_{j, r} = μ j.succ r - μ j.castSucc r` belongs to `diagDomSet c n`. -/
theorem matrix_mem_diagDomSet_of_leftDeriv_bounds {n : ℕ} {c : ℝ} {K : Fin n → ℝ → ℝ}
    (hPM : ∀ r : Fin n, SatisfiesPM c (K r)) {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {t_low t_high : Fin (n + 1) → ℝ}
    (ht : ∀ j : Fin (n + 1), t_low j ∈ relIntIcc (nodeInterval y j) ∧
      t_high j ∈ relIntIcc (nodeInterval y j) ∧ t_low j ≤ t_high j)
    {μ : Fin (n + 1) → Fin n → ℝ}
    (hμ : ∀ (j : Fin (n + 1)) (r : Fin n),
      μ j r ∈ Set.Icc (leftDeriv (K r) (t_high j - y r)) (leftDeriv (K r) (t_low j - y r))) :
    Matrix.of (fun j r : Fin n ↦ μ j.succ r - μ j.castSucc r) ∈ diagDomSet c n := by
  have hK : ∀ r : Fin n, IsKernelFunction (K r) :=
    fun r ↦ (satisfiesPM_iff c (K r)).mp (hPM r) |>.1
  have hyc := openSimplex_subset_closedSimplex n hy
  rw [mem_diagDomSet_iff]
  intro r
  simp only [Matrix.of_apply]
  rw [telescoping_diagDom_margin μ r
    (fun j hjr ↦ offDiag_nonpos_of_leftDeriv_bounds hK hy ht hμ hjr)]
  have ht0_01 : t_low 0 ∈ Set.Icc (0 : ℝ) 1 :=
    nodeInterval_subset_Icc hyc 0 (relIntIcc_subset _ (ht 0).1)
  have htn_01 : t_high (Fin.last n) ∈ Set.Icc (0 : ℝ) 1 :=
    nodeInterval_subset_Icc hyc (Fin.last n) (relIntIcc_subset _ (ht (Fin.last n)).2.1)
  have ht0_neg : t_low 0 - y r ∈ Set.Ioo (-1 : ℝ) 0 :=
    (relIntIcc_sub_mem_Ioo hy 0 r).2 (Nat.zero_le r.1) _ (ht 0).1
  have htn_pos : t_high (Fin.last n) - y r ∈ Set.Ioo (0 : ℝ) 1 :=
    (relIntIcc_sub_mem_Ioo hy (Fin.last n) r).1 r.2 _ (ht (Fin.last n)).2.1
  have htn_m1_neg : t_high (Fin.last n) - y r - 1 ∈ Set.Ioo (-1 : ℝ) 0 :=
    ⟨by linarith [htn_pos.1], by linarith [htn_pos.2]⟩
  have hle_shift : t_high (Fin.last n) - y r - 1 ≤ t_low 0 - y r := by
    linarith [ht0_01.1, htn_01.2]
  have hanti := antitoneOn_leftDeriv_of_concaveOn (hK r).concaveOn_Ioo_neg
    htn_m1_neg ht0_neg hle_shift
  have hpm_r := (satisfiesPM_iff_leftDeriv.mp (hPM r)).2 (t_high (Fin.last n) - y r) htn_pos
  linarith [(hμ (Fin.last n) r).1, (hμ 0 r).2]

/-- Lemma 6.4 (`lem:cdiagdom`, invertibility): when `c > 0` and `y ∈ regularitySet K J`, the
matrix `A_{j, r} = μ j.succ r - μ j.castSucc r` is diagonally `c`-dominant and invertible. -/
theorem isUnit_matrix_of_leftDeriv_bounds {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hPM : ∀ r : Fin n, SatisfiesPM c (K r)) {J : ℝ → EReal} {y : Fin n → ℝ}
    (hy : y ∈ regularitySet K J) {t_low t_high : Fin (n + 1) → ℝ}
    (ht : ∀ j : Fin (n + 1), t_low j ∈ relIntIcc (nodeInterval y j) ∧
      t_high j ∈ relIntIcc (nodeInterval y j) ∧ t_low j ≤ t_high j)
    {μ : Fin (n + 1) → Fin n → ℝ}
    (hμ : ∀ (j : Fin (n + 1)) (r : Fin n),
      μ j r ∈ Set.Icc (leftDeriv (K r) (t_high j - y r)) (leftDeriv (K r) (t_low j - y r))) :
    Matrix.of (fun j r : Fin n ↦ μ j.succ r - μ j.castSucc r) ∈ diagDomSet c n ∧
      IsUnit (Matrix.of (fun j r : Fin n ↦ μ j.succ r - μ j.castSucc r)) := by
  have hmem := matrix_mem_diagDomSet_of_leftDeriv_bounds hPM (mem_regularitySet_iff.mp hy).1 ht hμ
  exact ⟨hmem, isUnit_of_mem_diagDomSet hc hmem⟩

/-! ### Clarke Jacobian, Clarke IFT (`thm:clarke`), and Proposition 6.1 (`prop:homeo2`) -/

/-- Theorem 6.3 (`thm:clarke`, Clarke's Inverse Function Theorem on an open subset `U ⊆ ℝ^n`): if
`f` is locally Lipschitz at `x₀ ∈ U` and `clarkeJacobian f x₀` has maximal rank, then `f` restricts
to a bi-Lipschitz homeomorphism `e : U₀ ≃ₜ V₀` between open neighborhoods `U₀ ⊆ U` of `x₀` and
`V₀` of `f x₀`. -/
theorem clarke_biLipschitz_nhds {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U)
    (hf : VariationalAnalysis.LocallyLipschitzAt f x₀)
    (hmax : VariationalAnalysis.HasMaximalRankClarkeJacobian f x₀) :
    ∃ (U₀ V₀ : Set (Fin n → ℝ)) (e : U₀ ≃ₜ V₀) (L₁ L₂ : ℝ≥0),
      IsOpen U₀ ∧ U₀ ⊆ U ∧ x₀ ∈ U₀ ∧ IsOpen V₀ ∧ f x₀ ∈ V₀ ∧
      (∀ u : U₀, (e u : Fin n → ℝ) = f u.1) ∧
      LipschitzWith L₁ e ∧ LipschitzWith L₂ e.symm ∧ LipschitzOnWith L₁ f U₀ := by
  obtain ⟨L₁, r_lip, hr_lip, hlip₁⟩ := hf.exists_ball_lipschitzOnWith
  obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r, hr, r', hr', H, _, _, hH_right, hH_left, L₂, hlip₂⟩ :=
    hf.clarke_inverse_function rfl hmax
  let r₀ : ℝ := min r (min r_lip r_U)
  have hr₀ : 0 < r₀ := lt_min hr (lt_min hr_lip hr_U)
  have hr₀_r : r₀ ≤ r := min_le_left _ _
  have hr₀_lip : r₀ ≤ r_lip := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_U : r₀ ≤ r_U := (min_le_right _ _).trans (min_le_right _ _)
  let V₀ : Set (Fin n → ℝ) := Metric.ball (f x₀) r' ∩ H ⁻¹' Metric.ball x₀ r₀
  have hV₀_open : IsOpen V₀ :=
    hlip₂.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hfx₀_V₀ : f x₀ ∈ V₀ :=
    ⟨Metric.mem_ball_self hr', by
      rw [Set.mem_preimage, hH_left x₀ (Metric.mem_ball_self hr) (Metric.mem_ball_self hr')]
      exact Metric.mem_ball_self hr₀⟩
  let U₀ : Set (Fin n → ℝ) := Metric.ball x₀ r₀ ∩ f ⁻¹' V₀
  have hf_lip_r₀ : LipschitzOnWith L₁ f (Metric.ball x₀ r₀) :=
    hlip₁.mono (Metric.ball_subset_ball hr₀_lip)
  have hU₀_open : IsOpen U₀ :=
    hf_lip_r₀.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hV₀_open
  have hx₀_U₀ : x₀ ∈ U₀ := ⟨Metric.mem_ball_self hr₀, hfx₀_V₀⟩
  have hU₀_sub : U₀ ⊆ U := fun x hx ↦ hball_U (Metric.ball_subset_ball hr₀_U hx.1)
  have hH_maps : ∀ v ∈ V₀, H v ∈ U₀ ∧ f (H v) = v := fun v hv ↦ by
    have hfv := (hH_right v hv.1).2
    exact ⟨⟨hv.2, by rw [Set.mem_preimage, hfv]; exact hv⟩, hfv⟩
  let toFun : U₀ → V₀ := fun u ↦ ⟨f u.1, u.2.2⟩
  let invFun : V₀ → U₀ := fun v ↦ ⟨H v.1, (hH_maps v.1 v.2).1⟩
  have hl_to : LipschitzWith L₁ toFun := fun u₁ u₂ ↦ by
    change edist (f u₁.1) (f u₂.1) ≤ L₁ * edist u₁.1 u₂.1
    exact hf_lip_r₀ u₁.2.1 u₂.2.1
  have hl_inv : LipschitzWith L₂ invFun := fun v₁ v₂ ↦ by
    change edist (H v₁.1) (H v₂.1) ≤ L₂ * edist v₁.1 v₂.1
    exact hlip₂ v₁.2.1 v₂.2.1
  let e : U₀ ≃ₜ V₀ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦ Subtype.ext
        (hH_left u.1 (Metric.ball_subset_ball hr₀_r u.2.1) u.2.2.1)
      right_inv := fun v ↦ Subtype.ext (hH_maps v.1 v.2).2
      continuous_toFun := hl_to.continuous
      continuous_invFun := hl_inv.continuous }
  exact ⟨U₀, V₀, e, L₁, L₂, hU₀_open, hU₀_sub, hx₀_U₀, hV₀_open, hfx₀_V₀,
    fun _ ↦ rfl, hl_to, hl_inv, hf_lip_r₀.mono Set.inter_subset_left⟩

private lemma exists_pos_margin_Ioo' :
    ∀ {n : ℕ} {y : Fin n → ℝ}, (∀ i : Fin n, y i ∈ Set.Ioo (0 : ℝ) 1) →
      ∃ δ > (0 : ℝ), δ ≤ 1 / 4 ∧ ∀ i : Fin n, 2 * δ ≤ y i ∧ 2 * δ ≤ 1 - y i
  | 0, _, _ => ⟨1 / 4, by norm_num, le_rfl, fun i ↦ Fin.elim0 i⟩
  | n + 1, y, hy => by
    obtain ⟨δ', hδ', hδ'4, hrec⟩ :=
      exists_pos_margin_Ioo' (y := fun i : Fin n ↦ y i.succ) (fun i ↦ hy i.succ)
    have hy0 := hy 0; let δ : ℝ := min δ' (min (y 0 / 3) ((1 - y 0) / 3))
    have h1 : δ ≤ y 0 / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (1 - y 0) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, lt_min hδ' (lt_min (by linarith [hy0.1]) (by linarith [hy0.2])),
      (min_le_left _ _).trans hδ'4, Fin.forall_fin_succ.mpr
        ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩, fun k ↦ ?_⟩⟩
    have hk := hrec k; have hle : δ ≤ δ' := min_le_left _ _
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

private lemma norm_smul_single_le {n : ℕ} (s : ℝ) (r : Fin n) :
    ‖s • Pi.single r (1 : ℝ)‖ ≤ |s| :=
  (pi_norm_le_iff_of_nonneg (abs_nonneg s)).mpr fun i ↦ by
    by_cases hir : i = r
    · subst hir; simp
    · simp [Pi.single_eq_of_ne hir]

/-- Uniform ball Jacobian representation for `diffFun K J` around `y ∈ regularitySet K J` using
`t_low j = sInf (zqSet K J y j q)` and `t_high j = sSup (zqSet K J y j q)`. -/
theorem exists_ball_leftDeriv_bounds_fderiv_diffFun {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) {q : ℝ} (hq : 0 < q) :
    let t_low : Fin (n + 1) → ℝ := fun j ↦ sInf (zqSet K J y j q)
    let t_high : Fin (n + 1) → ℝ := fun j ↦ sSup (zqSet K J y j q)
    ∃ δ₀ > (0 : ℝ), Metric.ball y δ₀ ⊆ regularitySet K J ∧
      ∀ x ∈ Metric.ball y δ₀,
        (∀ j : Fin (n + 1), t_low j ∈ relIntIcc (nodeInterval x j) ∧
          t_high j ∈ relIntIcc (nodeInterval x j) ∧ t_low j ≤ t_high j) ∧
        (DifferentiableAt ℝ (diffFun K J) x →
          ∃ μ : Fin (n + 1) → Fin n → ℝ,
            (∀ (j : Fin (n + 1)) (r : Fin n),
              μ j r ∈ Set.Icc (leftDeriv (K r) (t_high j - x r))
                (leftDeriv (K r) (t_low j - x r))) ∧
            ∀ j r : Fin n,
              (fderiv ℝ (diffFun K J) x (Pi.single r 1)) j =
                -(μ j.succ r - μ j.castSucc r)) := by
  intro t_low t_high
  have hKker : ∀ r, IsKernelFunction (K r) := fun r ↦ (hK r).isKernelFunction
  obtain ⟨hy_os, hy_nb⟩ := mem_regularitySet_iff.mp hy
  have hy_cs := openSimplex_subset_closedSimplex n hy_os
  have hy01 := (mem_openSimplex_iff.mp hy_os).1
  have hzq_all : ∀ j : Fin (n + 1), zqSet K J y j q ⊆ nodeInterval y j ∧
      (zqSet K J y j q).Nonempty ∧
      ∃ η > (0 : ℝ), ∀ z ∈ closedSimplex n, ‖z - y‖ ≤ η →
        zqSet K J y j q ⊆ relIntIcc (nodeInterval z j) ∧
          zqSet K J y j q ⊆ nodeInterval z j ∧
          (∀ i : Fin n, ∀ t ∈ zqSet K J y j q, η ≤ |t - z i|) ∧
          intervalMaxEReal K J z j = sSup (sumTranslates K J z '' zqSet K J y j q) ∧
          intervalMax K J z j =
            sSup ((fun t ↦ (sumTranslates K J z t).toReal) '' zqSet K J y j q) ∧
          intervalMaxEReal K J z j ≠ ⊥ ∧
          ∀ t ∈ zqSet K J y j q,
            ((intervalMax K J z j - q : ℝ) : EReal) ≤ sumTranslates K J z t :=
    fun j ↦ zqSet_spec hK hJ hy_cs (hy_nb j) hq
  have hzq_sub_y : ∀ j, zqSet K J y j q ⊆ nodeInterval y j := fun j ↦ (hzq_all j).1
  have hzq_ne : ∀ j, (zqSet K J y j q).Nonempty := fun j ↦ (hzq_all j).2.1
  choose ηf hηf_pos hηf_spec using fun j ↦ (hzq_all j).2.2
  obtain ⟨r_reg, hr_reg, hball_reg⟩ :=
    Metric.isOpen_iff.mp (isOpen_regularitySet hK J) y hy
  obtain ⟨r_m, hr_m, hr_m4, hmarg⟩ := exists_pos_margin_Ioo' hy01
  let η_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ηf
  have hη_min : 0 < η_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hηf_pos j
  let δ₀ : ℝ := min (min r_reg r_m) η_min
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hr_reg hr_m) hη_min
  have hδ₀_reg : δ₀ ≤ r_reg := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_m : δ₀ ≤ r_m := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀_4 : δ₀ ≤ 1 / 4 := hδ₀_m.trans hr_m4
  have hδ₀_η : ∀ j, δ₀ ≤ ηf j :=
    fun j ↦ (min_le_right _ _).trans (Finset.inf'_le ηf (Finset.mem_univ j))
  have hball_sub_reg : Metric.ball y δ₀ ⊆ regularitySet K J :=
    (Metric.ball_subset_ball hδ₀_reg).trans hball_reg
  have heval_pt : ∀ z ∈ Metric.ball y δ₀, ∀ j : Fin (n + 1),
      intervalMax K J z j =
        sSup ((fun t ↦ (sumTranslates K J z t).toReal) '' zqSet K J y j q) ∧
      (∀ t ∈ zqSet K J y j q, (sumTranslates K J z t).toReal ≤ intervalMax K J z j) ∧
      (∀ t ∈ zqSet K J y j q,
        (sumTranslates K J z t).toReal = (J t).toReal + ∑ i : Fin n, K i (t - z i)) ∧
      ∀ i : Fin n, ∀ t ∈ zqSet K J y j q,
        (i.1 < j.1 → t - z i ∈ Set.Icc δ₀ (1 - δ₀)) ∧
          (j.1 ≤ i.1 → t - z i ∈ Set.Icc (-(1 - δ₀)) (-δ₀)) := fun z hz j ↦ by
    have hz_os := (mem_regularitySet_iff.mp (hball_sub_reg hz)).1
    have hz_cs := openSimplex_subset_closedSimplex n hz_os
    have hzy : ‖z - y‖ ≤ δ₀ := (dist_eq_norm z y ▸ Metric.mem_ball.mp hz).le
    obtain ⟨_, hsub_z, hsep_z, hmax_e, hmax_r, _, hlow_z⟩ :=
      hηf_spec j z hz_cs (hzy.trans (hδ₀_η j))
    have hle_max : ∀ t ∈ zqSet K J y j q,
        (sumTranslates K J z t).toReal ≤ intervalMax K J z j := fun t ht ↦ by
      rw [intervalMax_apply]
      exact EReal.toReal_le_toReal (by rw [hmax_e]; exact le_sSup ⟨t, ht, rfl⟩)
        (ne_of_gt ((EReal.bot_lt_coe _).trans_le (hlow_z t ht)))
        (intervalMaxEReal_ne_top hKker hJ hz_cs j)
    have hsub_mem : ∀ i : Fin n, ∀ t ∈ zqSet K J y j q,
        (i.1 < j.1 → t - z i ∈ Set.Icc δ₀ (1 - δ₀)) ∧
          (j.1 ≤ i.1 → t - z i ∈ Set.Icc (-(1 - δ₀)) (-δ₀)) := fun i t ht ↦ by
      have ht_node := mem_nodeInterval_iff.mp (hsub_z ht)
      have ht01 := nodeInterval_subset_Icc hz_cs j (hsub_z ht)
      have habs_i := abs_le.mp ((norm_le_pi_norm (z - y) i).trans hzy)
      simp only [Pi.sub_apply] at habs_i
      have hsep_it : δ₀ ≤ |t - z i| := (hδ₀_η j).trans (hsep_z i t ht)
      have hm_i := hmarg i
      refine ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩
      · have hzi_le_t : z i ≤ t := (extNode_succ_castSucc z i).symm.trans_le
          ((monotone_extNode hz_cs (Fin.mk_le_mk.mpr (by omega))).trans ht_node.1)
        rw [abs_of_nonneg (sub_nonneg.mpr hzi_le_t)] at hsep_it
        exact ⟨hsep_it, by linarith [ht01.2, habs_i.1, hm_i.1, hδ₀_m]⟩
      · have ht_le_zi : t ≤ z i := ht_node.2.trans ((monotone_extNode hz_cs
          (Fin.mk_le_mk.mpr (by omega))).trans_eq (extNode_succ_castSucc z i))
        rw [abs_of_nonpos (sub_nonpos.mpr ht_le_zi)] at hsep_it
        exact ⟨by linarith [ht01.1, habs_i.2, hm_i.2, hδ₀_m], by linarith⟩
    refine ⟨hmax_r, hle_max, fun t ht ↦ ?_, hsub_mem⟩
    have ht01_y := nodeInterval_subset_Icc hy_cs j (hzq_sub_y j ht)
    have hJt_ne : J t ≠ ⊥ := fun hb ↦ by
      have hge := hlow_z t ht; rw [sumTranslates_apply, hb, EReal.bot_add] at hge
      exact (EReal.bot_lt_coe _).not_ge hge
    set jr : ℝ := (J t).toReal
    have hJt_coe : (jr : EReal) = J t := EReal.coe_toReal (hJ.ne_top_of_mem_Icc ht01_y) hJt_ne
    have hIoo : ∀ i : Fin n, t - z i ∈ Set.Ioo (-1 : ℝ) 1 := fun i ↦ by
      by_cases hij : i.1 < j.1
      · have hm_it := (hsub_mem i t ht).1 hij
        exact ⟨by linarith [hm_it.1], by linarith [hm_it.2]⟩
      · have hm_it := (hsub_mem i t ht).2 (Nat.le_of_not_lt hij)
        exact ⟨by linarith [hm_it.1], by linarith [hm_it.2]⟩
    have hne_zi : ∀ i : Fin n, t ≠ z i := fun i heq ↦ by
      have h := (hδ₀_η j).trans (hsep_z i t ht); rw [heq, sub_self, abs_zero] at h; linarith
    rw [sumTranslates_apply, pureSumTranslates_eq_coe_of_sub_mem_Ioo hIoo hne_zi, ← hJt_coe,
      ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨δ₀, hδ₀, hball_sub_reg, fun x hx ↦ ?_⟩
  have hx_os := (mem_regularitySet_iff.mp (hball_sub_reg hx)).1
  have hx_cs := openSimplex_subset_closedSimplex n hx_os
  have hxy_lt : ‖x - y‖ < δ₀ := dist_eq_norm x y ▸ Metric.mem_ball.mp hx
  have hbdd_lo : ∀ j, BddBelow (zqSet K J y j q) := fun j ↦
    ⟨0, fun t ht ↦ (nodeInterval_subset_Icc hy_cs j (hzq_sub_y j ht)).1⟩
  have hbdd_hi : ∀ j, BddAbove (zqSet K J y j q) := fun j ↦
    ⟨1, fun t ht ↦ (nodeInterval_subset_Icc hy_cs j (hzq_sub_y j ht)).2⟩
  have ht_bds : ∀ j : Fin (n + 1), t_low j ∈ relIntIcc (nodeInterval x j) ∧
      t_high j ∈ relIntIcc (nodeInterval x j) ∧ t_low j ≤ t_high j := fun j ↦ by
    obtain ⟨_, hsub_x, _, _, _, _, _⟩ := hηf_spec j x hx_cs (hxy_lt.le.trans (hδ₀_η j))
    obtain ⟨_, _, _, hx_mem⟩ := heval_pt x hx j
    have hle_lh : t_low j ≤ t_high j :=
      let ⟨t₀, ht₀⟩ := hzq_ne j
      (csInf_le (hbdd_lo j) ht₀).trans (le_csSup (hbdd_hi j) ht₀)
    have hlo_node : t_low j ∈ nodeInterval x j := mem_nodeInterval_iff.mpr
      ⟨le_csInf (hzq_ne j) fun t ht ↦ (mem_nodeInterval_iff.mp (hsub_x ht)).1,
        (csInf_le (hbdd_lo j) (hzq_ne j).some_mem).trans
          (mem_nodeInterval_iff.mp (hsub_x (hzq_ne j).some_mem)).2⟩
    have hhi_node : t_high j ∈ nodeInterval x j := mem_nodeInterval_iff.mpr
      ⟨(mem_nodeInterval_iff.mp (hsub_x (hzq_ne j).some_mem)).1.trans
          (le_csSup (hbdd_hi j) (hzq_ne j).some_mem),
        csSup_le (hzq_ne j) fun t ht ↦ (mem_nodeInterval_iff.mp (hsub_x ht)).2⟩
    have hleft_lt : 0 < extNode x j.castSucc → extNode x j.castSucc < t_low j := fun hpos ↦ by
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [show j.castSucc = 0 from Fin.ext h0, extNode_zero] at hpos; exact lt_irrefl 0 hpos
      let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
      have hi₀_lt : i₀.1 < j.1 := by change j.1 - 1 < j.1; omega
      have hcs : extNode x j.castSucc = x i₀ := by
        rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
          extNode_succ_castSucc]
      rw [hcs]
      have hge : x i₀ + δ₀ ≤ t_low j := le_csInf (hzq_ne j) fun t ht ↦ by
        linarith [((hx_mem i₀ t ht).1 hi₀_lt).1]
      linarith
    have hright_lt : extNode x j.succ < 1 → t_high j < extNode x j.succ := fun hlt1 ↦ by
      have hjn : j.1 < n := by
        by_contra hc; have heq : j.1 = n := by omega
        rw [show j.succ = Fin.last (n + 1) from Fin.ext (by simp [heq]), extNode_last] at hlt1
        exact lt_irrefl 1 hlt1
      let i₁ : Fin n := ⟨j.1, hjn⟩
      have hsc : extNode x j.succ = x i₁ := by
        rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]), extNode_succ_castSucc]
      rw [hsc]
      have hle : t_high j ≤ x i₁ - δ₀ := csSup_le (hzq_ne j) fun t ht ↦ by
        linarith [((hx_mem i₁ t ht).2 (le_refl j.1)).2]
      linarith
    refine ⟨?_, ?_, hle_lh⟩
    · rw [relIntIcc_nodeInterval_eq hx_os j, Set.mem_ofPred_eq]
      exact ⟨hlo_node, hleft_lt, fun h1 ↦ hle_lh.trans_lt (hright_lt h1)⟩
    · rw [relIntIcc_nodeInterval_eq hx_os j, Set.mem_ofPred_eq]
      exact ⟨hhi_node, fun h0 ↦ (hleft_lt h0).trans_le hle_lh, hright_lt⟩
  refine ⟨ht_bds, fun hd ↦ ?_⟩
  have hcol : ∀ r : Fin n, ∃ μ_r : Fin (n + 1) → ℝ,
      (∀ j : Fin (n + 1),
        μ_r j ∈ Set.Icc (leftDeriv (K r) (t_high j - x r)) (leftDeriv (K r) (t_low j - x r))) ∧
      ∀ i : Fin n,
        (fderiv ℝ (diffFun K J) x (Pi.single r 1)) i = -(μ_r i.succ - μ_r i.castSucc) := by
    intro r
    let ρ : ℝ := min ((δ₀ - ‖x - y‖) / 2) (δ₀ / 2)
    have hρ : 0 < ρ := lt_min (by linarith) (half_pos hδ₀)
    have hρ_δ2 : ρ ≤ δ₀ / 2 := min_le_right _ _
    let ab : Fin (n + 1) → ℝ × ℝ := fun j ↦ if r.1 < j.1 then (0, 1) else (-1, 0)
    have hab_spec : ∀ j : Fin (n + 1),
        ConcaveOn ℝ (Set.Ioo (ab j).1 (ab j).2) (K r) ∧
        (ab j).1 + δ₀ ≤ t_low j - x r ∧ t_high j - x r ≤ (ab j).2 - δ₀ ∧
        t_low j ≤ t_high j := fun j ↦ by
      obtain ⟨_, _, _, hx_mem⟩ := heval_pt x hx j
      by_cases hrj : r.1 < j.1
      · simp only [ab, hrj, ↓reduceIte]
        refine ⟨(hKker r).concaveOn_Ioo_pos, ?_, ?_, (ht_bds j).2.2⟩
        · have hge := le_csInf (hzq_ne j) fun t ht ↦
            show x r + δ₀ ≤ t by linarith [((hx_mem r t ht).1 hrj).1]
          linarith
        · have hle := csSup_le (hzq_ne j) fun t ht ↦
            show t ≤ x r + (1 - δ₀) by linarith [((hx_mem r t ht).1 hrj).2]
          linarith
      · simp only [ab, hrj, ↓reduceIte]
        have hrj' := Nat.le_of_not_lt hrj
        refine ⟨(hKker r).concaveOn_Ioo_neg, ?_, ?_, (ht_bds j).2.2⟩
        · have hge := le_csInf (hzq_ne j) fun t ht ↦
            show x r - (1 - δ₀) ≤ t by linarith [((hx_mem r t ht).2 hrj').1]
          linarith
        · have hle := csSup_le (hzq_ne j) fun t ht ↦
            show t ≤ x r - δ₀ by linarith [((hx_mem r t ht).2 hrj').2]
          linarith
    have hquot : ∀ h ∈ Set.Ioo (0 : ℝ) ρ, ∀ j : Fin (n + 1),
        -leftDeriv (K r) (t_low j - x r - h) ≤
          (intervalMax K J (x + h • Pi.single r 1) j - intervalMax K J x j) / h ∧
        (intervalMax K J (x + h • Pi.single r 1) j - intervalMax K J x j) / h ≤
          -leftDeriv (K r) (t_high j - x r) := fun h ⟨hh_pos, hh_lt⟩ j ↦ by
      have hx'_ball : x + h • Pi.single r 1 ∈ Metric.ball y δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, show x + h • Pi.single r 1 - y =
          (x - y) + h • Pi.single r 1 by abel]
        have hn1 := norm_add_le (x - y) (h • Pi.single r 1)
        have hn2 := norm_smul_single_le h r
        rw [abs_of_pos hh_pos] at hn2
        linarith [hh_lt.trans_le (min_le_left _ _)]
      obtain ⟨hx_sup, hx_le, hx_ev, _⟩ := heval_pt x hx j
      obtain ⟨hx'_sup, hx'_le, hx'_ev, _⟩ := heval_pt _ hx'_ball j
      obtain ⟨hconc, hlo_ab, hhi_ab, hle_lh⟩ := hab_spec j
      have hh_δ2 : h < δ₀ / 2 := hh_lt.trans_le hρ_δ2
      have hab_lt : (ab j).1 + δ₀ ≤ (ab j).2 - δ₀ := by linarith
      have hdiff_t : ∀ t ∈ zqSet K J y j q,
          (sumTranslates K J (x + h • Pi.single r 1) t).toReal -
            (sumTranslates K J x t).toReal = K r (t - (x r + h)) - K r (t - x r) := fun t ht ↦ by
        rw [hx'_ev t ht, hx_ev t ht, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [Pi.single_eq_of_ne hkr]
        · intro hr_abs; exact absurd (Finset.mem_univ r) hr_abs
      refine ⟨(le_div_iff₀ hh_pos).mpr ?_, (div_le_iff₀ hh_pos).mpr ?_⟩
      · suffices intervalMax K J x j ≤
            intervalMax K J (x + h • Pi.single r 1) j +
              leftDeriv (K r) (t_low j - x r - h) * h by linarith
        rw [hx_sup]; refine csSup_le ((hzq_ne j).image _) ?_; rintro _ ⟨t, ht, rfl⟩
        have ht_ge : t_low j ≤ t := csInf_le (hbdd_lo j) ht
        have ht_le : t ≤ t_high j := le_csSup (hbdd_hi j) ht
        have ht_sh : t - (x r + h) ∈ Set.Ioo (ab j).1 (ab j).2 := ⟨by linarith, by linarith⟩
        have ht_0 : t - x r ∈ Set.Ioo (ab j).1 (ab j).2 := ⟨by linarith, by linarith⟩
        have hz_sh : t_low j - x r - h ∈ Set.Ioo (ab j).1 (ab j).2 := ⟨by linarith, by linarith⟩
        linarith [hdiff_t t ht, hx'_le t ht,
          ((sub_le_leftDeriv_mul_of_concaveOn hconc ht_sh ht_0).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right
              (antitoneOn_leftDeriv_of_concaveOn hconc hz_sh ht_sh (by linarith)) hh_pos.le)]
      · suffices intervalMax K J (x + h • Pi.single r 1) j ≤
            intervalMax K J x j + (-leftDeriv (K r) (t_high j - x r)) * h by linarith
        rw [hx'_sup]; refine csSup_le ((hzq_ne j).image _) ?_; rintro _ ⟨t, ht, rfl⟩
        have ht_ge : t_low j ≤ t := csInf_le (hbdd_lo j) ht
        have ht_le : t ≤ t_high j := le_csSup (hbdd_hi j) ht
        have ht_0 : t - x r ∈ Set.Ioo (ab j).1 (ab j).2 := ⟨by linarith, by linarith⟩
        have ht_sh : t - (x r + h) ∈ Set.Ioo (ab j).1 (ab j).2 := ⟨by linarith, by linarith⟩
        have hz_hi : t_high j - x r ∈ Set.Ioo (ab j).1 (ab j).2 := ⟨by linarith, by linarith⟩
        linarith [hdiff_t t ht, hx_le t ht,
          ((sub_le_leftDeriv_mul_of_concaveOn hconc ht_0 ht_sh).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right
              (neg_le_neg (antitoneOn_leftDeriv_of_concaveOn hconc ht_0 hz_hi (by linarith)))
              hh_pos.le)]
    let hs : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hhs_pos : ∀ k, 0 < hs k := fun k ↦ by positivity
    have hhs_lim : Filter.Tendsto hs Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hhs_lim.eventually (Iio_mem_nhds hρ))
    let seq : ℕ → Fin (n + 1) → ℝ := fun k j ↦
      (intervalMax K J (x + hs (k + N) • Pi.single r 1) j - intervalMax K J x j) / hs (k + N)
    let box : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun j ↦
      Set.Icc (-leftDeriv (K r) (t_low j - x r - δ₀ / 2)) (-leftDeriv (K r) (t_high j - x r))
    have hseq_mem : ∀ k, seq k ∈ box := fun k j _ ↦ by
      have hk_in : hs (k + N) ∈ Set.Ioo (0 : ℝ) ρ :=
        ⟨hhs_pos _, hN (k + N) (Nat.le_add_left N k)⟩
      have hk_pos : 0 < hs (k + N) := hk_in.1
      obtain ⟨hlo_k, hhi_k⟩ := hquot _ hk_in j
      obtain ⟨hconc, hlo_ab, hhi_ab, hle_lh⟩ := hab_spec j
      have hh_δ2 : hs (k + N) < δ₀ / 2 := hk_in.2.trans_le hρ_δ2
      have h1 : t_low j - x r - δ₀ / 2 ∈ Set.Ioo (ab j).1 (ab j).2 :=
        ⟨by linarith, by linarith⟩
      have h2 : t_low j - x r - hs (k + N) ∈ Set.Ioo (ab j).1 (ab j).2 :=
        ⟨by linarith, by linarith⟩
      have hanti := antitoneOn_leftDeriv_of_concaveOn hconc h1 h2 (by linarith)
      exact ⟨(neg_le_neg hanti).trans hlo_k, hhi_k⟩
    obtain ⟨v, _, φ, hφ, hv_lim⟩ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hseq_mem
    have hs_sub_lim : Filter.Tendsto (fun k ↦ hs (φ k + N)) Filter.atTop (𝓝 0) :=
      (hhs_lim.comp (Filter.tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
    have hv_bounds : ∀ j : Fin (n + 1),
        -leftDeriv (K r) (t_low j - x r) ≤ v j ∧ v j ≤ -leftDeriv (K r) (t_high j - x r) := by
      intro j
      obtain ⟨hconc, hlo_ab, hhi_ab, hle_lh⟩ := hab_spec j
      have hvj_lim : Filter.Tendsto (fun k ↦ seq (φ k) j) Filter.atTop (𝓝 (v j)) :=
        (continuous_apply j).tendsto v |>.comp hv_lim
      have hz_lo_Ioo : t_low j - x r ∈ Set.Ioo (ab j).1 (ab j).2 :=
        ⟨by linarith, by linarith⟩
      have hshift_lim : Filter.Tendsto (fun k ↦ t_low j - x r - hs (φ k + N))
          Filter.atTop (𝓝[<] (t_low j - x r)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using tendsto_const_nhds.sub hs_sub_lim)
          (Filter.Eventually.of_forall fun k ↦ sub_lt_self _ (hhs_pos (φ k + N)))
      have hld_lim : Filter.Tendsto (fun k ↦ -leftDeriv (K r) (t_low j - x r - hs (φ k + N)))
          Filter.atTop (𝓝 (-leftDeriv (K r) (t_low j - x r))) :=
        ((tendsto_leftDeriv_nhdsWithin_Iio hconc hz_lo_Ioo).comp hshift_lim).neg
      refine ⟨le_of_tendsto_of_tendsto hld_lim hvj_lim
          (Filter.Eventually.of_forall fun k ↦ ?_),
        le_of_tendsto hvj_lim (Filter.Eventually.of_forall fun k ↦ ?_)⟩
      · exact (hquot _ ⟨hhs_pos _, hN (φ k + N) (Nat.le_add_left N (φ k))⟩ j).1
      · exact (hquot _ ⟨hhs_pos _, hN (φ k + N) (Nat.le_add_left N (φ k))⟩ j).2
    refine ⟨fun j ↦ -v j, fun j ↦ ⟨by linarith [(hv_bounds j).2], by linarith [(hv_bounds j).1]⟩,
      fun i ↦ ?_⟩
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single r (1 : ℝ)) (Pi.single r 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single r (1 : ℝ))).const_add x
    have hd_at0 : HasFDerivAt (diffFun K J) (fderiv ℝ (diffFun K J) x)
        ((fun t : ℝ ↦ x + t • Pi.single r (1 : ℝ)) 0) := by
      dsimp only; rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    have hcomp_line := hd_at0.comp (0 : ℝ) hline.hasFDerivAt
    have hcomp_i :=
      ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp (0 : ℝ) hcomp_line).hasDerivAt
    have hdf_i : HasDerivAt (fun t : ℝ ↦ diffFun K J (x + t • Pi.single r 1) i)
        ((fderiv ℝ (diffFun K J) x (Pi.single r 1)) i) 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ContinuousLinearMap.proj_apply] using hcomp_i
    have hs_ne : Filter.Tendsto (fun k ↦ hs (φ k + N)) Filter.atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_sub_lim
        (Filter.Eventually.of_forall fun k ↦ (hhs_pos (φ k + N)).ne')
    have hlim_fderiv := (hasDerivAt_iff_tendsto_slope_zero.mp hdf_i).comp hs_ne
    have hlim_seq : Filter.Tendsto (fun k ↦ seq (φ k) i.succ - seq (φ k) i.castSucc)
        Filter.atTop (𝓝 (v i.succ - v i.castSucc)) :=
      ((continuous_apply i.succ).tendsto v |>.comp hv_lim).sub
        ((continuous_apply i.castSucc).tendsto v |>.comp hv_lim)
    have hcongr_lim : Filter.Tendsto (fun k ↦ seq (φ k) i.succ - seq (φ k) i.castSucc)
        Filter.atTop (𝓝 ((fderiv ℝ (diffFun K J) x (Pi.single r 1)) i)) := by
      refine hlim_fderiv.congr fun k ↦ ?_
      dsimp only [Function.comp_def, seq]
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div, diffFun_apply]
      ring
    have heq := tendsto_nhds_unique hcongr_lim hlim_seq
    linarith
  choose μ_col hμ_mem hμ_fderiv using hcol
  exact ⟨fun j r ↦ μ_col r j, fun j r ↦ hμ_mem r j, fun j r ↦ hμ_fderiv r j⟩

/-- Pointwise Jacobian representation for `diffFun K J` at any differentiable point
`x ∈ regularitySet K J` in terms of `zqSet K J x j q`. -/
theorem exists_leftDeriv_bounds_fderiv_diffFun {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {x : Fin n → ℝ} (hx : x ∈ regularitySet K J) (hd : DifferentiableAt ℝ (diffFun K J) x)
    {q : ℝ} (hq : 0 < q) :
    let t_low : Fin (n + 1) → ℝ := fun j ↦ sInf (zqSet K J x j q)
    let t_high : Fin (n + 1) → ℝ := fun j ↦ sSup (zqSet K J x j q)
    (∀ j : Fin (n + 1), t_low j ∈ relIntIcc (nodeInterval x j) ∧
      t_high j ∈ relIntIcc (nodeInterval x j) ∧ t_low j ≤ t_high j) ∧
    ∃ μ : Fin (n + 1) → Fin n → ℝ,
      (∀ (j : Fin (n + 1)) (r : Fin n),
        μ j r ∈ Set.Icc (leftDeriv (K r) (t_high j - x r)) (leftDeriv (K r) (t_low j - x r))) ∧
      ∀ j r : Fin n,
        (fderiv ℝ (diffFun K J) x (Pi.single r 1)) j = -(μ j.succ r - μ j.castSucc r) := by
  intro t_low t_high
  obtain ⟨δ₀, hδ₀, _, hball⟩ := exists_ball_leftDeriv_bounds_fderiv_diffFun hK hJ hx hq
  obtain ⟨ht_bds, hdiff⟩ := hball x (Metric.mem_ball_self hδ₀)
  exact ⟨ht_bds, hdiff hd⟩

/-- If `-LinearMap.toMatrix' (fderiv ℝ G x)` lies in `diagDomSet c n` (`c > 0`) at all
differentiable points near `y`, then `-LinearMap.toMatrix' M` lies in `diagDomSet c n` for every
`M ∈ clarkeJacobian G y`, and `G` has maximal-rank Clarke Jacobian at `y`. -/
theorem hasMaximalRankClarkeJacobian_of_eventually_diagDomSet {n : ℕ} {c : ℝ} (hc : 0 < c)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hev : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ G x →
      -LinearMap.toMatrix' (fderiv ℝ G x).toLinearMap ∈ diagDomSet c n) :
    (∀ M ∈ VariationalAnalysis.clarkeJacobian G y,
      -LinearMap.toMatrix' M.toLinearMap ∈ diagDomSet c n) ∧
    VariationalAnalysis.HasMaximalRankClarkeJacobian G y := by
  let φ : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (-LinearMap.toMatrix'.toLinearMap).comp (ContinuousLinearMap.coeLM ℝ)
  have hφ_cont : Continuous φ :=
    continuous_pi fun j ↦ continuous_pi fun r ↦ continuous_neg.comp
      ((continuous_apply j).comp
        (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single r 1)).continuous)
  have hbouligand : VariationalAnalysis.bouligandJacobian G y ⊆ φ ⁻¹' diagDomSet c n := by
    rintro M ⟨u, hux, hud, huf⟩
    have hev_u := hux.eventually hev
    exact (isClosed_diagDomSet c n).mem_of_tendsto ((hφ_cont.tendsto M).comp huf)
      (hev_u.mono fun k hk ↦ hk (hud k))
  have hclarke : VariationalAnalysis.clarkeJacobian G y ⊆ φ ⁻¹' diagDomSet c n := by
    rw [VariationalAnalysis.clarkeJacobian_def]
    exact convexHull_min hbouligand ((convex_diagDomSet c n).linear_preimage φ)
  refine ⟨fun M hM ↦ hclarke hM,
    VariationalAnalysis.hasMaximalRankClarkeJacobian_iff.mpr fun M hM ↦ ?_⟩
  have hdom := isStrictlyColDiagDominant_of_mem_diagDomSet hc (hclarke hM)
  have hbij_neg := hdom.mulVec_bijective
  have hmul_eq : (φ M).mulVec = fun v ↦ -M v := by
    ext v i
    change (-LinearMap.toMatrix' M.toLinearMap).mulVec v i = -(M v i)
    have hlin : Matrix.toLin' (LinearMap.toMatrix' M.toLinearMap) v = M v := by
      rw [Matrix.toLin'_toMatrix']; rfl
    rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.toLin'_apply, hlin]
  rw [hmul_eq] at hbij_neg
  have hcomp := Equiv.neg (Fin n → ℝ) |>.bijective.comp hbij_neg
  simpa [Function.comp_def] using hcomp

/-- Under `(PM_c)` with `c > 0`, every matrix in the Clarke generalized Jacobian of `diffFun K J`
at `y ∈ regularitySet K J` has negative in `diagDomSet c n`, so `clarkeJacobian (diffFun K J) y`
has maximal rank. -/
theorem hasMaximalRankClarkeJacobian_diffFun {n : ℕ} {c : ℝ} (hc : 0 < c)
    {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    (hPM : ∀ i, SatisfiesPM c (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) :
    (∀ M ∈ VariationalAnalysis.clarkeJacobian (diffFun K J) y,
      -LinearMap.toMatrix' M.toLinearMap ∈ diagDomSet c n) ∧
    VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y := by
  refine hasMaximalRankClarkeJacobian_of_eventually_diagDomSet hc ?_
  filter_upwards [(isOpen_regularitySet hK J).mem_nhds hy] with x hx hd
  obtain ⟨ht_bds, μ, hμ, hfderiv⟩ :=
    exists_leftDeriv_bounds_fderiv_diffFun hK hJ hx hd zero_lt_one
  have hmat_eq : -LinearMap.toMatrix' (fderiv ℝ (diffFun K J) x).toLinearMap =
      Matrix.of (fun j r : Fin n ↦ μ j.succ r - μ j.castSucc r) := by
    ext j r
    simp only [Matrix.neg_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
      Matrix.of_apply, hfderiv j r, neg_neg]
  rw [hmat_eq]
  exact matrix_mem_diagDomSet_of_leftDeriv_bounds hPM (mem_regularitySet_iff.mp hx).1 ht_bds hμ

/-- Local bi-Lipschitz homeomorphism property of `diffFun K J` at any `y ∈ regularitySet K J` where
`HasMaximalRankClarkeJacobian (diffFun K J) y` holds. -/
theorem exists_biLipschitz_homeomorph_diffFun_of_maximalRank {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J)
    (hmax : VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y) :
    ∃ (U V : Set (Fin n → ℝ)) (e : U ≃ₜ V) (L₁ L₂ : ℝ≥0),
      IsOpen U ∧ U ⊆ regularitySet K J ∧ y ∈ U ∧ IsOpen V ∧ diffFun K J y ∈ V ∧
      (∀ u : U, (e u : Fin n → ℝ) = diffFun K J u.1) ∧
      LipschitzWith L₁ e ∧ LipschitzWith L₂ e.symm ∧ LipschitzOnWith L₁ (diffFun K J) U :=
  clarke_biLipschitz_nhds (isOpen_regularitySet hK J) hy (locallyLipschitzAt_diffFun hK hJ hy) hmax

/-- Proposition 6.1 (`prop:homeo2`): for singular kernels `K_1, ..., K_n` satisfying `(PM_c)` with
`c > 0` and any `n`-field function `J`, around each `y ∈ regularitySet K J` there exist open
neighborhoods `U ⊆ regularitySet K J` of `y` and `V` of `diffFun K J y` on which `diffFun K J`
restricts to a bi-Lipschitz homeomorphism `U ≃ₜ V`. -/
theorem exists_biLipschitz_homeomorph_diffFun_nhds {n : ℕ} {c : ℝ} (hc : 0 < c)
    {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    (hPM : ∀ i, SatisfiesPM c (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) :
    ∃ (U V : Set (Fin n → ℝ)) (e : U ≃ₜ V) (L₁ L₂ : ℝ≥0),
      IsOpen U ∧ U ⊆ regularitySet K J ∧ y ∈ U ∧ IsOpen V ∧ diffFun K J y ∈ V ∧
      (∀ u : U, (e u : Fin n → ℝ) = diffFun K J u.1) ∧
      LipschitzWith L₁ e ∧ LipschitzWith L₂ e.symm ∧ LipschitzOnWith L₁ (diffFun K J) U :=
  exists_biLipschitz_homeomorph_diffFun_of_maximalRank hK hJ hy
    (hasMaximalRankClarkeJacobian_diffFun hc hK hPM hJ hy).2

/-- Whenever `clarkeJacobian (diffFun K J)` has maximal rank everywhere on `regularitySet K J`,
`(regularitySet K J).domRestrict (diffFun K J)` is a local homeomorphism. -/
theorem isLocalHomeomorph_diffFun_of_maximalRank {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hmax : ∀ y ∈ regularitySet K J,
      VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y) :
    IsLocalHomeomorph ((regularitySet K J).domRestrict (diffFun K J)) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro y
  obtain ⟨U, V, e, _, _, hU_open, hU_sub, hyU, hV_open, _, he_apply, _, _, _⟩ :=
    exists_biLipschitz_homeomorph_diffFun_of_maximalRank hK hJ y.2 (hmax y.1 y.2)
  let W : Set (regularitySet K J) := Subtype.val ⁻¹' U
  have hW_nhds : W ∈ 𝓝 y := (hU_open.preimage continuous_subtype_val).mem_nhds hyU
  let ψ : W ≃ₜ U :=
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun u ↦ ⟨⟨u.1, hU_sub u.2⟩, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk (fun u : U ↦ hU_sub u.2)).subtype_mk _ }
  refine ⟨W, hW_nhds, ?_⟩
  have heq : W.domRestrict ((regularitySet K J).domRestrict (diffFun K J)) =
      Subtype.val ∘ e ∘ ψ := by
    funext w; exact (he_apply (ψ w)).symm
  rw [heq]
  exact hV_open.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp ψ.isOpenEmbedding)

/-- Proposition 6.1 (`prop:homeo2`, local homeomorphism form): under `(PM_c)` with `c > 0`,
`(regularitySet K J).domRestrict (diffFun K J)` is a local homeomorphism. -/
theorem isLocalHomeomorph_diffFun {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hPM : ∀ i, SatisfiesPM c (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    IsLocalHomeomorph ((regularitySet K J).domRestrict (diffFun K J)) :=
  isLocalHomeomorph_diffFun_of_maximalRank hK hJ
    fun _ hy ↦ (hasMaximalRankClarkeJacobian_diffFun hc hK hPM hJ hy).2

/-! ### Ho's Theorem (`thm:ho`), Theorem 2.1 (`thm:homeo3`), Corollary 2.2, Theorem 1.1 -/

/-- Theorem 6.6 (`thm:ho`, Ho 1975, Theorem 2): a proper local homeomorphism from a Hausdorff
path-connected space to a simply connected space is surjective and upgrades to a global
homeomorphism. -/
theorem ho_global_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [PathConnectedSpace A] [SimplyConnectedSpace B] {f : A → B}
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f) :
    Function.Surjective f ∧ IsHomeomorph f :=
  ⟨(hf.bijective_of_isProperMap hp).2, (hf.toHomeomorphOfIsProperMap hp).isHomeomorph⟩

/-- General global homeomorphism `regularitySet K J ≃ₜ (Fin n → ℝ)` induced by `diffFun K J`
whenever `clarkeJacobian (diffFun K J)` has maximal rank everywhere on `regularitySet K J`. -/
noncomputable def diffFunHomeomorphOfMaximalRank {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hmax : ∀ y ∈ regularitySet K J,
      VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y) :
    regularitySet K J ≃ₜ (Fin n → ℝ) :=
  have : PathConnectedSpace (regularitySet K J) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_regularitySet hK hJ)
  (isLocalHomeomorph_diffFun_of_maximalRank hK hJ hmax).toHomeomorphOfIsProperMap
    (isProperMap_diffFun hK hJ)

/-- Unapplied unfolding equation for `diffFunHomeomorphOfMaximalRank`. -/
theorem diffFunHomeomorphOfMaximalRank_def {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hmax : ∀ y ∈ regularitySet K J,
      VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y) :
    diffFunHomeomorphOfMaximalRank hK hJ hmax =
      (have : PathConnectedSpace (regularitySet K J) :=
        isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_regularitySet hK hJ)
      (isLocalHomeomorph_diffFun_of_maximalRank hK hJ hmax).toHomeomorphOfIsProperMap
        (isProperMap_diffFun hK hJ)) := by rfl

@[simp, grind =]
theorem diffFunHomeomorphOfMaximalRank_apply {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hmax : ∀ y ∈ regularitySet K J,
      VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y)
    (x : regularitySet K J) :
    diffFunHomeomorphOfMaximalRank hK hJ hmax x = diffFun K J x.1 := by rfl

/-- Forward local Lipschitz continuity of `diffFunHomeomorphOfMaximalRank`. -/
theorem locallyLipschitz_diffFunHomeomorphOfMaximalRank {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hmax : ∀ y ∈ regularitySet K J,
      VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y) :
    LocallyLipschitz (diffFunHomeomorphOfMaximalRank hK hJ hmax) := by
  intro x
  obtain ⟨L, U, hU, hlip⟩ := locallyLipschitzAt_diffFun hK hJ x.2
  refine ⟨L, Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, fun a ha b hb ↦ ?_⟩
  exact hlip ha hb

/-- Inverse local Lipschitz continuity of `(diffFunHomeomorphOfMaximalRank hK hJ hmax).symm`. -/
theorem locallyLipschitz_diffFunHomeomorphOfMaximalRank_symm {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hmax : ∀ y ∈ regularitySet K J,
      VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y) :
    LocallyLipschitz (diffFunHomeomorphOfMaximalRank hK hJ hmax).symm := by
  let E := diffFunHomeomorphOfMaximalRank hK hJ hmax
  intro z
  let y : regularitySet K J := E.symm z
  have hy_eq : diffFun K J y.1 = z := by
    change E y = z; exact E.apply_symm_apply z
  obtain ⟨U, V, e, _, L₂, _, hU_sub, _, hV_open, hzV, he_apply, _, hl₂, _⟩ :=
    exists_biLipschitz_homeomorph_diffFun_of_maximalRank hK hJ y.2 (hmax y.1 y.2)
  rw [hy_eq] at hzV
  refine ⟨L₂, V, hV_open.mem_nhds hzV, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hsymm_eq : ∀ w (hw : w ∈ V), (E.symm w).1 = (e.symm ⟨w, hw⟩).1 := fun w hw ↦ by
    let u : regularitySet K J := ⟨(e.symm ⟨w, hw⟩).1, hU_sub (e.symm ⟨w, hw⟩).2⟩
    have hEu : E u = w := by
      change diffFun K J u.1 = w
      have := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
      exact (he_apply (e.symm ⟨w, hw⟩)).symm.trans this
    exact congrArg Subtype.val (E.injective ((E.apply_symm_apply w).trans hEu.symm))
  change edist (E.symm w₁).1 (E.symm w₂).1 ≤ L₂ * edist w₁ w₂
  rw [hsymm_eq w₁ hw₁, hsymm_eq w₂ hw₂]
  exact hl₂ (⟨w₁, hw₁⟩ : V) (⟨w₂, hw₂⟩ : V)

/-- Theorem 2.1 (`thm:homeo3`): for singular kernels `K_1, ..., K_n` satisfying `(PM_c)` with
`c > 0` and any `n`-field function `J`, `diffFun K J` restricts to a global homeomorphism
`regularitySet K J ≃ₜ (Fin n → ℝ)`. -/
noncomputable def diffFunHomeomorph {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hPM : ∀ i, SatisfiesPM c (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    regularitySet K J ≃ₜ (Fin n → ℝ) :=
  diffFunHomeomorphOfMaximalRank hK hJ
    fun _ hy ↦ (hasMaximalRankClarkeJacobian_diffFun hc hK hPM hJ hy).2

/-- Unapplied unfolding equation for `diffFunHomeomorph`. -/
theorem diffFunHomeomorph_def {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hPM : ∀ i, SatisfiesPM c (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    diffFunHomeomorph hc hK hPM hJ =
      diffFunHomeomorphOfMaximalRank hK hJ
        (fun _ hy ↦ (hasMaximalRankClarkeJacobian_diffFun hc hK hPM hJ hy).2) := by rfl

@[simp, grind =]
theorem diffFunHomeomorph_apply {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hPM : ∀ i, SatisfiesPM c (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) (x : regularitySet K J) :
    diffFunHomeomorph hc hK hPM hJ x = diffFun K J x.1 := by rfl

/-- Theorem 2.1 (`thm:homeo3`, forward local Lipschitz continuity): `diffFunHomeomorph` is locally
Lipschitz on `regularitySet K J`. -/
theorem locallyLipschitz_diffFunHomeomorph {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hPM : ∀ i, SatisfiesPM c (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    LocallyLipschitz (diffFunHomeomorph hc hK hPM hJ) :=
  locallyLipschitz_diffFunHomeomorphOfMaximalRank hK hJ _

/-- Theorem 2.1 (`thm:homeo3`, inverse local Lipschitz continuity): `(diffFunHomeomorph ...).symm`
is locally Lipschitz on `Fin n → ℝ`. -/
theorem locallyLipschitz_diffFunHomeomorph_symm {n : ℕ} {c : ℝ} (hc : 0 < c)
    {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    (hPM : ∀ i, SatisfiesPM c (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    LocallyLipschitz (diffFunHomeomorph hc hK hPM hJ).symm :=
  locallyLipschitz_diffFunHomeomorphOfMaximalRank_symm hK hJ _

/-- Uniform `(PM_c)` constant `c > 0` for any finite family of strictly monotone kernels. -/
theorem exists_pos_forall_satisfiesPM_of_strictMono {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hM : ∀ i : Fin n, IsStrictMonotoneKernel (K i)) :
    ∃ c > (0 : ℝ), ∀ i : Fin n, SatisfiesPM c (K i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  · choose cf hcf_pos hcf_pm using fun i ↦ (hM i).exists_pos_satisfiesPM
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let c : ℝ := Finset.univ.inf' hne cf
    refine ⟨c, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hcf_pos i, fun i ↦ ?_⟩
    obtain ⟨hKi, hall⟩ := satisfiesPM_iff_leftDeriv.mp (hcf_pm i)
    exact satisfiesPM_iff_leftDeriv.mpr
      ⟨hKi, fun t ht ↦ (Finset.inf'_le cf (Finset.mem_univ i)).trans (hall t ht)⟩

/-- Corollary 2.2 (`cor:homeo3`): if `K_1, ..., K_n` are singular strictly monotone kernels and
`J` is an arbitrary `n`-field function, then `diffFun K J` restricts to a global locally
bi-Lipschitz homeomorphism `regularitySet K J ≃ₜ (Fin n → ℝ)`. -/
noncomputable def diffFunHomeomorphOfStrictMono {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    regularitySet K J ≃ₜ (Fin n → ℝ) :=
  let h := exists_pos_forall_satisfiesPM_of_strictMono hM
  diffFunHomeomorph (Classical.choose_spec h).1 hK (Classical.choose_spec h).2 hJ

/-- Unapplied unfolding equation for `diffFunHomeomorphOfStrictMono`. -/
theorem diffFunHomeomorphOfStrictMono_def {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    diffFunHomeomorphOfStrictMono hK hM hJ =
      (let h := exists_pos_forall_satisfiesPM_of_strictMono hM
      diffFunHomeomorph (Classical.choose_spec h).1 hK (Classical.choose_spec h).2 hJ) := by rfl

@[simp, grind =]
theorem diffFunHomeomorphOfStrictMono_apply {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) (x : regularitySet K J) :
    diffFunHomeomorphOfStrictMono hK hM hJ x = diffFun K J x.1 := by rfl

/-- Corollary 2.2 (`cor:homeo3`, forward local Lipschitz continuity). -/
theorem locallyLipschitz_diffFunHomeomorphOfStrictMono {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    LocallyLipschitz (diffFunHomeomorphOfStrictMono hK hM hJ) := by
  rw [diffFunHomeomorphOfStrictMono_def]
  exact locallyLipschitz_diffFunHomeomorph _ hK _ hJ

/-- Corollary 2.2 (`cor:homeo3`, inverse local Lipschitz continuity). -/
theorem locallyLipschitz_diffFunHomeomorphOfStrictMono_symm {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    LocallyLipschitz (diffFunHomeomorphOfStrictMono hK hM hJ).symm := by
  rw [diffFunHomeomorphOfStrictMono_def]
  exact locallyLipschitz_diffFunHomeomorph_symm _ hK _ hJ

/-- Zero external field `zeroField : ℝ → EReal` equal to `0` on `[0, 1]` and `⊥` outside `[0, 1]`,
modeling the pure sum of translates setting of Theorem 1.1 (`thm:null`). -/
noncomputable def zeroField (t : ℝ) : EReal :=
  if t ∈ Set.Icc (0 : ℝ) 1 then 0 else ⊥

/-- Unapplied unfolding equation for `zeroField`. -/
theorem zeroField_def :
    zeroField = fun t : ℝ ↦ if t ∈ Set.Icc (0 : ℝ) 1 then (0 : EReal) else ⊥ := by rfl

@[simp, grind =]
theorem zeroField_apply (t : ℝ) :
    zeroField t = if t ∈ Set.Icc (0 : ℝ) 1 then 0 else ⊥ := by rfl

/-- For every `t ∈ [0, 1]`, `zeroField t = 0`. -/
theorem zeroField_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : zeroField t = 0 := by
  rw [zeroField_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- `zeroField` is an external `n`-field function for every `n : ℕ`. -/
theorem isFieldFunction_zeroField (n : ℕ) : IsFieldFunction n zeroField := by
  refine isFieldFunction_iff_weighted.mpr ⟨⟨0, fun t ht ↦ by rw [zeroField_of_mem_Icc ht]; rfl⟩,
    Or.inl ?_⟩
  refine (Set.Ioo_infinite zero_lt_one).mono fun t ht ↦ ⟨ht, ?_⟩
  rw [zeroField_of_mem_Icc (Set.Ioo_subset_Icc_self ht)]
  exact EReal.coe_ne_bot 0

/-- The singularity set of `zeroField` on `[0, 1]` is empty. -/
@[simp]
theorem singularitySet_zeroField : singularitySet zeroField = ∅ := by
  ext t
  simp only [mem_singularitySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro ht
  rw [zeroField_of_mem_Icc ht]
  exact EReal.coe_ne_bot 0

/-- For any tuple `K : Fin n → ℝ → ℝ`, the regularity set for `zeroField` is the full open node
simplex `openSimplex n`. -/
@[simp, grind =]
theorem regularitySet_zeroField {n : ℕ} (K : Fin n → ℝ → ℝ) :
    regularitySet K zeroField = openSimplex n := by
  ext y
  rw [mem_regularitySet_iff]
  refine and_iff_left_of_imp fun hy j hbot ↦ ?_
  have hyc := openSimplex_subset_closedSimplex n hy
  obtain ⟨t, ht⟩ := relIntIcc_nodeInterval_nonempty hy j
  have htI : t ∈ nodeInterval y j := relIntIcc_subset _ ht
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := nodeInterval_subset_Icc hyc j htI
  rw [intervalMaxEReal_apply, sSup_eq_bot] at hbot
  have hsum : sumTranslates K zeroField y t = ⊥ := hbot _ ⟨t, htI, rfl⟩
  have hmem : ∀ i, t - y i ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun i ↦ ⟨by linarith [((mem_openSimplex_iff.mp hy).1 i).2, ht01.1],
      by linarith [((mem_openSimplex_iff.mp hy).1 i).1, ht01.2]⟩
  have hne : ∀ i, t ≠ y i :=
    fun i heq ↦ not_mem_relIntIcc_nodeInterval_node hy j i (heq ▸ ht)
  rw [sumTranslates_apply, zeroField_of_mem_Icc ht01, zero_add,
    pureSumTranslates_eq_coe_of_sub_mem_Ioo hmem hne] at hsum
  exact EReal.coe_ne_bot _ hsum

/-- With `zeroField`, `sumTranslates K zeroField y t` equals `pureSumTranslates K y t` on
`[0, 1]`. -/
theorem sumTranslates_zeroField {n : ℕ} (K : Fin n → ℝ → ℝ) (y : Fin n → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sumTranslates K zeroField y t = pureSumTranslates K y t := by
  rw [sumTranslates_apply, zeroField_of_mem_Icc ht, zero_add]

/-- With `zeroField` and `y ∈ closedSimplex n`, `intervalMaxEReal K zeroField y j` is the supremum
of `pureSumTranslates K y` on `nodeInterval y j`. -/
theorem intervalMaxEReal_zeroField {n : ℕ} (K : Fin n → ℝ → ℝ) {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) :
    intervalMaxEReal K zeroField y j = sSup (pureSumTranslates K y '' nodeInterval y j) := by
  rw [intervalMaxEReal_apply]
  congr 1
  exact Set.image_congr fun t ht ↦ sumTranslates_zeroField K y (nodeInterval_subset_Icc hy j ht)

/-- Theorem 1.1 (`thm:null`): for singular strictly monotone kernels `K_1, ..., K_n`, the pure
sum-of-translates difference map `diffFun K zeroField` restricts to a locally bi-Lipschitz
homeomorphism `openSimplex n ≃ₜ (Fin n → ℝ)`. -/
noncomputable def pureDiffFunHomeomorph {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i)) :
    openSimplex n ≃ₜ (Fin n → ℝ) :=
  (Homeomorph.setCongr (regularitySet_zeroField K).symm).trans
    (diffFunHomeomorphOfStrictMono hK hM (isFieldFunction_zeroField n))

/-- Unapplied unfolding equation for `pureDiffFunHomeomorph`. -/
theorem pureDiffFunHomeomorph_def {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i)) :
    pureDiffFunHomeomorph hK hM =
      (Homeomorph.setCongr (regularitySet_zeroField K).symm).trans
        (diffFunHomeomorphOfStrictMono hK hM (isFieldFunction_zeroField n)) := by rfl

@[simp, grind =]
theorem pureDiffFunHomeomorph_apply {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i))
    (y : openSimplex n) :
    pureDiffFunHomeomorph hK hM y = diffFun K zeroField y.1 := by rfl

/-- Theorem 1.1 (`thm:null`, forward local Lipschitz continuity). -/
theorem locallyLipschitz_pureDiffFunHomeomorph {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i)) :
    LocallyLipschitz (pureDiffFunHomeomorph hK hM) := by
  have hl_congr : LipschitzWith 1 (Homeomorph.setCongr (regularitySet_zeroField K).symm) :=
    fun a b ↦ by change edist a.1 b.1 ≤ (1 : ℝ≥0) * edist a.1 b.1; simp
  exact (locallyLipschitz_diffFunHomeomorphOfStrictMono hK hM
    (isFieldFunction_zeroField n)).comp hl_congr.locallyLipschitz

/-- Theorem 1.1 (`thm:null`, inverse local Lipschitz continuity). -/
theorem locallyLipschitz_pureDiffFunHomeomorph_symm {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hM : ∀ i, IsStrictMonotoneKernel (K i)) :
    LocallyLipschitz (pureDiffFunHomeomorph hK hM).symm := by
  have hl_congr : LipschitzWith 1 (Homeomorph.setCongr (regularitySet_zeroField K).symm).symm :=
    fun a b ↦ by change edist a.1 b.1 ≤ (1 : ℝ≥0) * edist a.1 b.1; simp
  exact hl_congr.locallyLipschitz.comp
    (locallyLipschitz_diffFunHomeomorphOfStrictMono_symm hK hM (isFieldFunction_zeroField n))

/-- Bridge for the half-closed hypotheses of Theorem 1.1 (`thm:null`): any function `K : ℝ → ℝ`
concave and strictly decreasing on `[-1, 0)`, concave and strictly increasing on `(0, 1]`, with
both one-sided limits `-∞` at `0`, satisfies `IsSingularKernel K` and `IsStrictMonotoneKernel K`. -/
theorem isSingular_and_strictMono_of_Ico_Ioc {K : ℝ → ℝ}
    (hconc_neg : ConcaveOn ℝ (Set.Ico (-1) 0) K) (hconc_pos : ConcaveOn ℝ (Set.Ioc 0 1) K)
    (hanti : StrictAntiOn K (Set.Ico (-1) 0)) (hmono : StrictMonoOn K (Set.Ioc 0 1))
    (hlim_pos : Filter.Tendsto K (𝓝[>] 0) Filter.atBot)
    (hlim_neg : Filter.Tendsto K (𝓝[<] 0) Filter.atBot) :
    IsSingularKernel K ∧ IsStrictMonotoneKernel K := by
  have hker : IsKernelFunction K := isKernelFunction_iff K |>.mpr
    ⟨hconc_neg.subset Set.Ioo_subset_Ico_self (convex_Ioo (-1) 0),
      hconc_pos.subset Set.Ioo_subset_Ioc_self (convex_Ioo 0 1),
      ⊥, EReal.tendsto_coe_nhds_bot_iff.mpr hlim_pos,
      EReal.tendsto_coe_nhds_bot_iff.mpr hlim_neg⟩
  exact ⟨isSingularKernel_iff_tendsto_atBot.mpr ⟨hker, hlim_pos, hlim_neg⟩,
    (isStrictMonotoneKernel_iff K).mpr
      ⟨hker, hanti.mono Set.Ioo_subset_Ico_self, hmono.mono Set.Ioo_subset_Ioc_self⟩⟩

/-- The logarithmic kernel `s ↦ Real.log |s|` is singular and strictly monotone. -/
theorem isSingular_and_strictMono_logAbs :
    IsSingularKernel (fun s : ℝ ↦ Real.log |s|) ∧
      IsStrictMonotoneKernel (fun s : ℝ ↦ Real.log |s|) := by
  have hlog : (fun s : ℝ ↦ Real.log |s|) = Real.log := funext Real.log_abs
  have hker : IsKernelFunction Real.log := (isKernelFunction_iff Real.log).mpr
    ⟨(strictConcaveOn_log_Iio.subset (fun (_ : ℝ) (hs : _ ∈ Set.Ioo (-1 : ℝ) 0) ↦ hs.2)
        (convex_Ioo (-1) 0)).concaveOn,
      (strictConcaveOn_log_Ioi.subset (fun (_ : ℝ) (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hs.1)
        (convex_Ioo 0 1)).concaveOn,
      ⊥, EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsGT_zero,
      EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsLT_zero⟩
  rw [hlog]
  exact ⟨isSingularKernel_iff_tendsto_atBot.mpr
      ⟨hker, Real.tendsto_log_nhdsGT_zero, Real.tendsto_log_nhdsLT_zero⟩,
    (isStrictMonotoneKernel_iff Real.log).mpr ⟨hker,
      fun x hx y hy hxy ↦ by
        rw [← Real.log_abs x, ← Real.log_abs y]
        exact Real.log_lt_log (abs_pos.mpr hy.2.ne)
          (by rw [abs_of_neg hx.2, abs_of_neg hy.2]; linarith),
      fun x hx y hy hxy ↦ Real.log_lt_log hx.1 hxy⟩⟩

/-- Remark following Proposition 4.1 (`prop:Yconn`, `homeo-arxiv-revision-final.tex:551`):
as a byproduct of Corollary 2.2 (`cor:homeo3`), the regularity set `regularitySetOfSet n
(singularitySet J)` of any external `n`-field function `J` is homeomorphic to `ℝ^n` via the
difference map associated to the singular strictly monotone kernel `K(t) = log |t|`. -/
noncomputable def regularitySetOfSetHomeomorph {n : ℕ} {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    regularitySetOfSet n (singularitySet J) ≃ₜ (Fin n → ℝ) :=
  (Homeomorph.setCongr (regularitySet_eq_regularitySetOfSet
      (fun _ ↦ isSingular_and_strictMono_logAbs.1) J).symm).trans
    (diffFunHomeomorphOfStrictMono (fun _ ↦ isSingular_and_strictMono_logAbs.1)
      (fun _ ↦ isSingular_and_strictMono_logAbs.2) hJ)

/-- Unapplied unfolding equation for `regularitySetOfSetHomeomorph`. -/
theorem regularitySetOfSetHomeomorph_def {n : ℕ} {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    regularitySetOfSetHomeomorph hJ =
      (Homeomorph.setCongr (regularitySet_eq_regularitySetOfSet
          (fun _ ↦ isSingular_and_strictMono_logAbs.1) J).symm).trans
        (diffFunHomeomorphOfStrictMono (fun _ ↦ isSingular_and_strictMono_logAbs.1)
          (fun _ ↦ isSingular_and_strictMono_logAbs.2) hJ) := by rfl

@[simp, grind =]
theorem regularitySetOfSetHomeomorph_apply {n : ℕ} {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (y : regularitySetOfSet n (singularitySet J)) :
    regularitySetOfSetHomeomorph hJ y = diffFun (fun _ s ↦ Real.log |s|) J y.1 := by rfl

/-- Remark following Proposition 4.1 (`prop:Yconn`, `homeo-arxiv-revision-final.tex:551`):
the regularity set `regularitySetOfSet n (singularitySet J)` of any external `n`-field function
`J` is simply connected. -/
theorem simplyConnectedSpace_regularitySetOfSet {n : ℕ} {J : ℝ → EReal}
    (hJ : IsFieldFunction n J) :
    SimplyConnectedSpace (regularitySetOfSet n (singularitySet J)) :=
  (regularitySetOfSetHomeomorph hJ).toHomotopyEquiv.simplyConnectedSpace

end Papers.arxiv_2112_11029
