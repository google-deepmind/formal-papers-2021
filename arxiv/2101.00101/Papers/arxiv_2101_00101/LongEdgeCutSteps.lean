module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Levin, "Climbing LP Algorithms",
   arXiv:2101.00101 (v2), https://arxiv.org/abs/2101.00101, DOI:
   https://doi.org/10.1145/3406325.3457137. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00101.LongEdgeCutGain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_00101.LogProgress

/-!
# Large-Edge Step Bounds and Witnesses for Long-Edge Cuts

This module completes the iteration-count analysis and concrete non-vacuity witnesses for
long-edge simplex cuts from Section 3 (`Digits.`) of Leonid A. Levin's Dual Matrix Algorithm
(DMA):

1. Every point $z \in \triangleleft^o$ lies inside the Euclidean ball of radius $4^L$
   (`norm_le_four_pow_of_mem_initialSimplex`).
2. When some vertex satisfies $\|v_{k_0}\|_2 \ge \exp(4 L)$ (while a unit-level point in
   $\triangleleft^B$ has norm $\le 4^L$), any longest edge satisfies $\|w\|_2 \ge \exp(4 L) - 4^L$
   (`longEdgeCut_norm_ge_of_vertex_norm_ge`), yielding gain $> \frac{1}{2} L$
   (`longEdgeCut_large_step_gain`) and at most $2(2n + 3) = O(n)$ such steps
   (`longEdgeCut_large_step_count_le`).
3. Concrete non-vacuity witnesses instantiate both active cuts (`longEdgeCut_nonvacuity_example`)
   and large-vertex cuts (`longEdgeCut_large_step_nonvacuity_example`).

## Main declarations

- `Papers.«arxiv-2101.00101».norm_le_four_pow_of_mem_initialSimplex`: $4^L$ Euclidean norm bound
  on all points of the initial simplex $\triangleleft^o$.
- `Papers.«arxiv-2101.00101».longEdgeCut_norm_ge_of_vertex_norm_ge`: longest-edge lower bound
  $\|w\|_2 \ge \exp(4 L) - 4^L$.
- `Papers.«arxiv-2101.00101».longEdgeCut_large_step_gain`,
  `Papers.«arxiv-2101.00101».longEdgeCut_large_step_count_le`: $> \frac{1}{2} L$ potential gain and
  $O(n)$ bound on large-edge steps.
- `Papers.«arxiv-2101.00101».longEdgeCut_nonvacuity_example`,
  `Papers.«arxiv-2101.00101».longEdgeCut_large_step_nonvacuity_example`: concrete witnesses.

## Source correspondence

- `main.tex`, Section 3 (`Some Improvements`, paragraph `Digits.`,
  lines 169–184).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Large-Vertex Long-Edge Norm Bound, Large Gain, and $O(n)$ Count -/

private theorem four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have he2 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 2 ≠ 0)
  rw [← Real.exp_nat_mul] at he2
  norm_num at he2
  linarith

/-- Every point $z \in \triangleleft^o$ lies within Euclidean norm $4^L$ ($L = n l$). -/
theorem norm_le_four_pow_of_mem_initialSimplex {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l) (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    {z : Fin n → ℝ} (hz : z ∈ dmaSimplex (initialSelector n m) (intToRealMatrix A)) :
    ‖WithLp.toLp 2 z‖ ≤ (4 : ℝ) ^ (n * l) := by
  set AR := intToRealMatrix A
  rw [mem_dmaSimplex_iff] at hz
  have hd0 : ∀ k : Fin n, dualWeights (initialSelector n m) AR k = 1 := fun k ↦ by
    rw [dualWeights_initialSelector AR hC0]
  let β : Fin n → ℝ := fun k ↦
    dualWeights (initialSelector n m) AR k * (dualMatrix (initialSelector n m) AR *ᵥ z) k
  have hβ_nonneg : ∀ k : Fin n, 0 ≤ β k := fun k ↦ by
    dsimp [β]
    rw [hd0 k, one_mul]
    exact hz.1 k
  have hβ_sum := dotProduct_dualMatrix_mulVec_eq_leadingRowSum hC0 z
  have hd0_ne : ∀ k : Fin n, dualWeights (initialSelector n m) AR k ≠ 0 := fun k ↦ by
    rw [hd0 k]
    exact one_ne_zero
  have hz_eq := vector_eq_sum_simplexVertex hC0 hd0_ne z
  have hlp_eq : WithLp.toLp 2 z =
      ∑ k : Fin n, β k • WithLp.toLp 2 (simplexVertex (initialSelector n m) AR k) := by
    rw [← WithLp.toLp_sum]
    congr 1
  rw [hlp_eq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ‖β k • WithLp.toLp 2 (simplexVertex (initialSelector n m) AR k)‖ ≤
        β k * (4 : ℝ) ^ (n * l) := fun k _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hβ_nonneg k)]
    exact mul_le_mul_of_nonneg_left (initial_simplexVertex_norm_le A hA hn hnl hnm hC0 k)
      (hβ_nonneg k)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, hβ_sum]
  calc (leadingRowSum AR ⬝ᵥ z) * (4 : ℝ) ^ (n * l) ≤ 1 * (4 : ℝ) ^ (n * l) :=
        mul_le_mul_of_nonneg_right hz.2 (by positivity)
    _ = (4 : ℝ) ^ (n * l) := one_mul _

/-- If some point $z \in \triangleleft^B$ with $u \cdot z = 1$ satisfies $\|z\|_2 \le 4^L$ and
some vertex satisfies $\|v_{k_0}\|_2 \ge \exp(4 L)$, then any longest edge $(v_i, v_j)$ of
$\triangleleft^B$ has length $\|w\|_2 \ge \exp(4 L) - 4^L$. -/
theorem longEdgeCut_norm_ge_of_vertex_norm_ge {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l : ℕ) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) {i j : Fin n}
    (hlong : ∀ r s : Fin n,
      ‖WithLp.toLp 2 (edgeDiffVec B A r s)‖ ≤ ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖)
    (hz : ∃ z ∈ dmaSimplex B A, leadingRowSum A ⬝ᵥ z = 1 ∧ ‖WithLp.toLp 2 z‖ ≤ (4 : ℝ) ^ (n * l))
    (hk₀ : ∃ k₀ : Fin n, Real.exp (4 * ((n * l : ℕ) : ℝ)) ≤
      ‖WithLp.toLp 2 (simplexVertex B A k₀)‖) :
    Real.exp (4 * ((n * l : ℕ) : ℝ)) - (4 : ℝ) ^ (n * l) ≤
      ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ := by
  rcases hz with ⟨z, hzB, hsz, hz_norm⟩
  rcases hk₀ with ⟨k₀, hk₀_norm⟩
  rw [mem_dmaSimplex_iff] at hzB
  let α : Fin n → ℝ := fun k ↦ dualWeights B A k * (dualMatrix B A *ᵥ z) k
  have hα_nonneg : ∀ k : Fin n, 0 ≤ α k := fun k ↦ mul_nonneg (hd k).le (hzB.1 k)
  have hα_sum : ∑ k : Fin n, α k = 1 := by
    rw [dotProduct_dualMatrix_mulVec_eq_leadingRowSum hC z, hsz]
  have hz_eq := vector_eq_sum_simplexVertex hC (fun k ↦ (hd k).ne') z
  have hdiff_eq : WithLp.toLp 2 (simplexVertex B A k₀) - WithLp.toLp 2 z =
      ∑ k : Fin n, α k • WithLp.toLp 2 (edgeDiffVec B A k k₀) := by
    have hv_sum : WithLp.toLp 2 (simplexVertex B A k₀) =
        ∑ k : Fin n, α k • WithLp.toLp 2 (simplexVertex B A k₀) := by
      rw [← Finset.sum_smul, hα_sum, one_smul]
    have hz_lp : WithLp.toLp 2 z =
        ∑ k : Fin n, α k • WithLp.toLp 2 (simplexVertex B A k) := by
      rw [← WithLp.toLp_sum]
      congr 1
    rw [hv_sum, hz_lp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, ← WithLp.toLp_sub, ← edgeDiffVec_def]
  have hdiff_norm : ‖WithLp.toLp 2 (simplexVertex B A k₀) - WithLp.toLp 2 z‖ ≤
      ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ := by
    rw [hdiff_eq]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        ‖α k • WithLp.toLp 2 (edgeDiffVec B A k k₀)‖ ≤
          α k * ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ := fun k _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hα_nonneg k)]
      exact mul_le_mul_of_nonneg_left (hlong k k₀) (hα_nonneg k)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, hα_sum, one_mul]
  have htri : ‖WithLp.toLp 2 (simplexVertex B A k₀)‖ ≤
      ‖WithLp.toLp 2 (simplexVertex B A k₀) - WithLp.toLp 2 z‖ + ‖WithLp.toLp 2 z‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (WithLp.toLp 2 (simplexVertex B A k₀) - WithLp.toLp 2 z) (WithLp.toLp 2 z)
  linarith

/-- For $n \ge 2, l \ge 2$, a long-edge cut taken when some vertex has norm $\ge \exp(4 L)$ (while
a unit-level point in $\triangleleft^B$ has norm $\le 4^L$) increases $\log |\det(D C)|$ by
strictly more than $\frac{1}{2} L$. -/
theorem longEdgeCut_large_step_gain {m n l : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    (hn : 2 ≤ n) (hl : 2 ≤ l) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k) {i j : Fin n}
    (hlong : ∀ r s : Fin n,
      ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) r s)‖ ≤
        ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) i j)‖)
    (hm : 0 < initWidth B (intToRealMatrix A) i j)
    (ht1 : -1 ≤ cutExcess B (intToRealMatrix A) i j)
    (ht2 : -1 ≤ cutExcess B (intToRealMatrix A) j i)
    (hz : ∃ z ∈ dmaSimplex B (intToRealMatrix A),
      leadingRowSum (intToRealMatrix A) ⬝ᵥ z = 1 ∧ ‖WithLp.toLp 2 z‖ ≤ (4 : ℝ) ^ (n * l))
    (hk₀ : ∃ k₀ : Fin n, Real.exp (4 * ((n * l : ℕ) : ℝ)) ≤
      ‖WithLp.toLp 2 (simplexVertex B (intToRealMatrix A) k₀)‖) :
    (1 / 2 : ℝ) * ((n * l : ℕ) : ℝ) <
      Real.log |scaledDualDet (cutDualMatrix B (intToRealMatrix A) i j) (intToRealMatrix A)| -
        Real.log |scaledDualDet B (intToRealMatrix A)| := by
  set AR := intToRealMatrix A
  have hgain := cutDualMatrix_scaledDet_gain B A hA (by omega) hnl hnm hC0 hC hd
    (le_edgeDiffVec_dotProduct_of_longest_edge hlong)
    (edgeDiffVec_dotProduct_le_of_longest_edge hlong) hm ht1 ht2
  have hnorm_ge := longEdgeCut_norm_ge_of_vertex_norm_ge B AR l hC hd hlong hz hk₀
  have hL_ge : (4 : ℝ) ≤ ((n * l : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ n * l)
  have h4L_lt : (4 : ℝ) ^ (n * l) < Real.exp ((7 / 2 : ℝ) * ((n * l : ℕ) : ℝ)) := by
    have hL_pos : 1 ≤ n * l := by nlinarith
    have hpow := pow_lt_pow_left₀ four_lt_exp_two (by norm_num) (by omega : n * l ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    exact lt_of_lt_of_le hpow (Real.exp_le_exp.mpr (by linarith))
  have h2_lt_e2 : (2 : ℝ) < Real.exp 2 := by linarith [four_lt_exp_two]
  have h2_lt_halfL : (2 : ℝ) < Real.exp ((1 / 2 : ℝ) * ((n * l : ℕ) : ℝ)) :=
    lt_of_lt_of_le h2_lt_e2 (Real.exp_le_exp.mpr (by linarith))
  have h2mul : 2 * Real.exp ((7 / 2 : ℝ) * ((n * l : ℕ) : ℝ)) <
      Real.exp (4 * ((n * l : ℕ) : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right h2_lt_halfL
      (Real.exp_pos ((7 / 2 : ℝ) * ((n * l : ℕ) : ℝ)))
    rw [← Real.exp_add] at hmul
    have harg : (1 / 2 : ℝ) * ((n * l : ℕ) : ℝ) + (7 / 2 : ℝ) * ((n * l : ℕ) : ℝ) =
        4 * ((n * l : ℕ) : ℝ) := by ring
    rwa [harg] at hmul
  have hexp_lt_norm : Real.exp ((7 / 2 : ℝ) * ((n * l : ℕ) : ℝ)) <
      ‖WithLp.toLp 2 (edgeDiffVec B AR i j)‖ := by linarith
  have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt_norm
  rw [Real.log_exp] at hlog_lt
  linarith

/-- Along any monotone-potential trajectory starting at $B_0 = B^o$ with
$0 < b_T \cdot \mathbf{1} \le 4^L$, there can be at most $2 (2 n + 3) = O(n)$ large-vertex
long-edge cut steps. -/
theorem longEdgeCut_large_step_count_le {m n l T : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l) (hn : 2 ≤ n) (hl : 2 ≤ l)
    (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    {Bseq : ℕ → Matrix (Fin n) (Fin m) ℝ} (hB0 : Bseq 0 = initialSelector n m)
    (hBT : ∀ r c, 0 ≤ Bseq T r c) (hCT : IsUnit (dualMatrix (Bseq T) (intToRealMatrix A)))
    (hdT : ∀ k : Fin n, 0 < dualWeights (Bseq T) (intToRealMatrix A) k)
    (hb_pos : 0 < ∑ r : Fin m, primalMultiplier (Bseq T) (intToRealMatrix A) r)
    (hb_le : ∑ r : Fin m, primalMultiplier (Bseq T) (intToRealMatrix A) r ≤ (4 : ℝ) ^ (n * l))
    (hmono : ∀ t < T, Real.log |scaledDualDet (Bseq t) (intToRealMatrix A)| ≤
      Real.log |scaledDualDet (Bseq (t + 1)) (intToRealMatrix A)|)
    {S : Finset ℕ}
    (hcut : ∀ t ∈ S, t < T ∧ ∃ i j : Fin n,
      IsUnit (dualMatrix (Bseq t) (intToRealMatrix A)) ∧
      (∀ k : Fin n, 0 < dualWeights (Bseq t) (intToRealMatrix A) k) ∧
      (∀ r s : Fin n,
        ‖WithLp.toLp 2 (edgeDiffVec (Bseq t) (intToRealMatrix A) r s)‖ ≤
          ‖WithLp.toLp 2 (edgeDiffVec (Bseq t) (intToRealMatrix A) i j)‖) ∧
      0 < initWidth (Bseq t) (intToRealMatrix A) i j ∧
      -1 ≤ cutExcess (Bseq t) (intToRealMatrix A) i j ∧
      -1 ≤ cutExcess (Bseq t) (intToRealMatrix A) j i ∧
      (∃ z ∈ dmaSimplex (Bseq t) (intToRealMatrix A),
        leadingRowSum (intToRealMatrix A) ⬝ᵥ z = 1 ∧ ‖WithLp.toLp 2 z‖ ≤ (4 : ℝ) ^ (n * l)) ∧
      (∃ k₀ : Fin n, Real.exp (4 * ((n * l : ℕ) : ℝ)) ≤
        ‖WithLp.toLp 2 (simplexVertex (Bseq t) (intToRealMatrix A) k₀)‖) ∧
      Bseq (t + 1) = cutDualMatrix (Bseq t) (intToRealMatrix A) i j) :
    S.card ≤ 2 * (2 * n + 3) := by
  by_cases hSne : S.Nonempty
  · set AR := intToRealMatrix A
    have hA_int : ∀ r c, |A r c| < (2 : ℤ) ^ l := fun r c ↦ by
      have hlt : ((|A r c| : ℤ) : ℝ) < (((2 : ℤ) ^ l : ℤ) : ℝ) := by
        simpa [Int.cast_abs] using hA r c
      exact_mod_cast hlt
    have hup := log_factorial_mul_abs_scaledDualDet_lt (by omega) (by omega) hnl hA_int
      hBT hCT hdT hb_pos
    have hlog_b_lt :
        Real.log (∑ r : Fin m, primalMultiplier (Bseq T) AR r) < 2 * ((n * l : ℕ) : ℝ) := by
      have hL_pos : 1 ≤ n * l := by nlinarith
      have hpow := pow_lt_pow_left₀ four_lt_exp_two (by norm_num) (by omega : n * l ≠ 0)
      rw [← Real.exp_nat_mul] at hpow
      have hcast : ((n * l : ℕ) : ℝ) * 2 = 2 * ((n * l : ℕ) : ℝ) := by ring
      rw [hcast] at hpow
      exact (Real.log_lt_iff_lt_exp hb_pos).mpr (lt_of_le_of_lt hb_le hpow)
    have hdet0_ne : scaledDualDet (initialSelector n m) AR ≠ 0 := by
      rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
        ((Matrix.isUnit_iff_isUnit_det _).mp hC0).ne_zero
      rw [dualWeights_initialSelector AR hC0]
      norm_num
    have hdetT_ne : scaledDualDet (Bseq T) AR ≠ 0 := by
      rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hdT k).ne')
        ((Matrix.isUnit_iff_isUnit_det _).mp hCT).ne_zero
    have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hinit_nonneg :
        0 ≤ Real.log ((Nat.factorial n : ℝ) * |scaledDualDet (initialSelector n m) AR|) := by
      let B0Z : Matrix (Fin n) (Fin m) ℤ :=
        Matrix.of fun (k : Fin n) (r : Fin m) ↦ if (k : ℕ) = (r : ℕ) then (1 : ℤ) else 0
      have hC_cast : dualMatrix (initialSelector n m) AR = ((B0Z * A).map Int.cast) := by
        ext r c
        simp only [dualMatrix_apply, Matrix.mul_apply, initialSelector_apply, AR,
          intToRealMatrix_apply, Matrix.map_apply, B0Z, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · simp
        · simp
      have hd_prod : ∏ k : Fin n, dualWeights (initialSelector n m) AR k = 1 :=
        Finset.prod_eq_one fun k _ ↦ by rw [dualWeights_initialSelector AR hC0]
      have hdet_eq : scaledDualDet (initialSelector n m) AR = ((B0Z * A).det : ℝ) := by
        rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal, hd_prod, one_mul, hC_cast,
          ← Int.cast_det]
      have hz0 : (B0Z * A).det ≠ 0 := fun h0 ↦ hdet0_ne (by rw [hdet_eq, h0, Int.cast_zero])
      have habs1 : (1 : ℝ) ≤ |scaledDualDet (initialSelector n m) AR| := by
        rw [hdet_eq, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hz0
      have hfact1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      exact Real.log_nonneg (by nlinarith)
    have htotal_lt : Real.log |scaledDualDet (Bseq T) AR| - Real.log |scaledDualDet (Bseq 0) AR| <
        (2 * (n : ℝ) + 3) * ((n * l : ℕ) : ℝ) := by
      have hmul_b := mul_lt_mul_of_pos_left hlog_b_lt (by positivity : (0 : ℝ) < n)
      have hsplitT := Real.log_mul hfact_pos.ne' (abs_pos.mpr hdetT_ne).ne'
      have hsplit0 := Real.log_mul hfact_pos.ne' (abs_pos.mpr hdet0_ne).ne'
      rw [hB0]
      change Real.log ((Nat.factorial n : ℝ) * |scaledDualDet (Bseq T) AR|) <
        (n : ℝ) * Real.log (∑ r : Fin m, primalMultiplier (Bseq T) AR r) +
          3 * ((n * l : ℕ) : ℝ) at hup
      linarith
    let Φ : ℕ → ℝ := fun t ↦ Real.log |scaledDualDet (Bseq t) AR|
    have hstep_gt : ∀ t ∈ S, (1 / 2 : ℝ) * ((n * l : ℕ) : ℝ) < Φ (t + 1) - Φ t := fun t ht ↦ by
      rcases hcut t ht with ⟨_, i, j, hCt, hdt, hlong, hm, ht1, ht2, hz, hk₀, hnext⟩
      dsimp [Φ]
      rw [hnext]
      exact longEdgeCut_large_step_gain (Bseq t) A hA hn hl hnl hnm hC0 hCt hdt hlong
        hm ht1 ht2 hz hk₀
    have hsum_S_lt : (S.card : ℝ) * ((1 / 2 : ℝ) * ((n * l : ℕ) : ℝ)) <
        ∑ t ∈ S, (Φ (t + 1) - Φ t) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hSne hstep_gt
    have hsum_range_le : ∑ t ∈ S, (Φ (t + 1) - Φ t) ≤ ∑ t ∈ Finset.range T, (Φ (t + 1) - Φ t) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ Finset.mem_range.mpr (hcut t ht).1)
        fun t ht _ ↦ sub_nonneg.mpr (hmono t (Finset.mem_range.mp ht))
    have htele := Finset.sum_range_sub Φ T
    have hL_pos : (0 : ℝ) < ((n * l : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < n * l)
    have hcard_lt : (S.card : ℝ) < (2 * (2 * (n : ℝ) + 3)) := by
      have h1 : ((S.card : ℝ) * (1 / 2 : ℝ)) * ((n * l : ℕ) : ℝ) <
          (2 * (n : ℝ) + 3) * ((n * l : ℕ) : ℝ) := by linarith
      linarith [lt_of_mul_lt_mul_right h1 hL_pos.le]
    have hcard_nat : (S.card : ℝ) < ((2 * (2 * n + 3) : ℕ) : ℝ) := by
      push_cast
      exact hcard_lt
    exact Nat.le_of_lt (Nat.cast_lt.mp hcard_nat)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
    omega

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Explicit non-vacuity witness for $n = 3, m = 4, l = 2$: exhibits integer matrix $A$ and
nonnegative selector matrix $B$ with longest edge $(v_0, v_1)$ and active cut excesses
$t'_{0,1} = t'_{1,0} = 10 > 1$, instantiating `cutSimplex_slab_bounds`,
`cutSlice_slab_bounds`, `cutDualMatrix_scaledDet_ratio_ge`, `cutDualMatrix_scaledDet_gain`,
and `cutDualMatrix_volume_real_le_proj`. -/
theorem longEdgeCut_nonvacuity_example :
    ∃ (A : Matrix (Fin 4) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 4) ℝ) (i j : Fin 3),
      (∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ 2) ∧ (∀ r c, 0 ≤ B r c) ∧
      IsUnit (dualMatrix (initialSelector 3 4) (intToRealMatrix A)) ∧
      IsUnit (dualMatrix B (intToRealMatrix A)) ∧
      (∀ k : Fin 3, 0 < dualWeights B (intToRealMatrix A) k) ∧
      (∀ k : Fin 3,
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) i ≤
          edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k) ∧
      (∀ k : Fin 3,
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k ≤
          edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) j) ∧
      0 < initWidth B (intToRealMatrix A) i j ∧
      1 < cutExcess B (intToRealMatrix A) i j ∧ 1 < cutExcess B (intToRealMatrix A) j i ∧
      (∀ x ∈ dmaSimplex (cutDualMatrix B (intToRealMatrix A) i j) (intToRealMatrix A),
        (initSupportMax B (intToRealMatrix A) i j - 2 * initWidth B (intToRealMatrix A) i j) *
            (leadingRowSum (intToRealMatrix A) ⬝ᵥ x) ≤
          edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ x ∧
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ x ≤
          (initSupportMax B (intToRealMatrix A) i j + initWidth B (intToRealMatrix A) i j) *
            (leadingRowSum (intToRealMatrix A) ⬝ᵥ x)) ∧
      (∀ x : Fin 3 → ℝ,
        0 ≤ cutNormal B (intToRealMatrix A) i j ⬝ᵥ x →
        0 ≤ cutNormal B (intToRealMatrix A) j i ⬝ᵥ x →
        (initSupportMax B (intToRealMatrix A) i j - initWidth B (intToRealMatrix A) i j) *
            (leadingRowSum (intToRealMatrix A) ⬝ᵥ x) ≤
          edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ x ∧
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ x ≤
          initSupportMax B (intToRealMatrix A) i j * (leadingRowSum (intToRealMatrix A) ⬝ᵥ x)) ∧
      ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) i j)‖ ^ 2 /
          ((3 : ℝ) ^ (3 - 1) * initWidth B (intToRealMatrix A) i j) ≤
        |scaledDualDet (cutDualMatrix B (intToRealMatrix A) i j) (intToRealMatrix A)| /
          |scaledDualDet B (intToRealMatrix A)| ∧
      Real.log ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) i j)‖ -
          3 * ((3 * 2 : ℕ) : ℝ) <
        Real.log |scaledDualDet (cutDualMatrix B (intToRealMatrix A) i j) (intToRealMatrix A)| -
          Real.log |scaledDualDet B (intToRealMatrix A)| := by
  let A : Matrix (Fin 4) (Fin 3) ℤ := Matrix.of fun r c ↦
    if r = 3 then 1 else if (r : ℕ) = (c : ℕ) then 1 else 0
  let B : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => 10 / 21
    | 0, 1 => 11 / 21
    | 1, 0 => 11 / 21
    | 1, 1 => 10 / 21
    | 2, 2 => 1
    | _, _ => 0
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => -10
    | 0, 1 => 11
    | 1, 0 => 11
    | 1, 1 => -10
    | 2, 2 => 1
    | _, _ => 0
  set AR := intToRealMatrix A
  have hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ 2 := fun r c ↦ by
    fin_cases r
    all_goals
      fin_cases c
      all_goals simp [A]
  have hB : ∀ r c, 0 ≤ B r c := fun r c ↦ by
    fin_cases r
    all_goals fin_cases c
    all_goals simp [B]
    all_goals norm_num
  have hC0_eq : dualMatrix (initialSelector 3 4) AR = 1 := by
    ext r c
    fin_cases r
    all_goals fin_cases c
    all_goals
      simp [dualMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four, AR, intToRealMatrix_apply, A]
  have hC0 : IsUnit (dualMatrix (initialSelector 3 4) AR) := by
    rw [hC0_eq]
    exact isUnit_one
  have hV0 : invDualMatrix (initialSelector 3 4) AR = 1 := by
    rw [invDualMatrix_def, hC0_eq]
    exact Matrix.inv_eq_right_inv (mul_one 1)
  have hu : leadingRowSum AR = fun _ ↦ 1 := by
    ext c
    fin_cases c
    all_goals
      simp [leadingRowSum_eq_sum (by decide : 3 ≤ 4), Fin.sum_univ_three,
        AR, intToRealMatrix_apply, A]
  have hCV : dualMatrix B AR * V = 1 := by
    ext r c
    fin_cases r
    all_goals fin_cases c
    all_goals
      simp [dualMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, AR,
        intToRealMatrix_apply, A, B, V]
    all_goals norm_num
  have hVC : V * dualMatrix B AR = 1 := by
    ext r c
    fin_cases r
    all_goals fin_cases c
    all_goals
      simp [dualMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, AR,
        intToRealMatrix_apply, A, B, V]
    all_goals norm_num
  have hC : IsUnit (dualMatrix B AR) := ⟨⟨dualMatrix B AR, V, hCV, hVC⟩, rfl⟩
  have hV_eq : invDualMatrix B AR = V := by
    rw [invDualMatrix_def]
    exact Matrix.inv_eq_right_inv hCV
  have hd_eq : ∀ k : Fin 3, dualWeights B AR k = 1 := fun k ↦ by
    fin_cases k
    all_goals
      simp [dualWeights_def, hV_eq, hu, Matrix.vecMul, dotProduct, Fin.sum_univ_three, V]
    all_goals norm_num
  have hd : ∀ k : Fin 3, 0 < dualWeights B AR k := fun k ↦ by
    rw [hd_eq k]
    norm_num
  have hv_val : ∀ k r : Fin 3, simplexVertex B AR k r = V r k := fun k r ↦ by
    rw [simplexVertex_apply, hd_eq k, inv_one, one_mul, hV_eq]
  have hv0_val : ∀ k r : Fin 3,
      simplexVertex (initialSelector 3 4) AR k r = if r = k then 1 else 0 := fun k r ↦ by
    have hd0 : dualWeights (initialSelector 3 4) AR k = 1 := by
      rw [dualWeights_initialSelector AR hC0]
    rw [simplexVertex_apply, hd0, inv_one, one_mul, hV0]
    simp [Matrix.one_apply]
  have hw_eq : edgeDiffVec B AR 0 1 = fun r ↦
      if r = 0 then (21 : ℝ) else if r = 1 then -21 else 0 := by
    ext r
    rw [edgeDiffVec_apply, hv_val, hv_val]
    fin_cases r
    all_goals simp [V]
    all_goals norm_num
  have hwv : ∀ k : Fin 3, edgeDiffVec B AR 0 1 ⬝ᵥ simplexVertex B AR k =
      if k = 0 then (-441 : ℝ) else if k = 1 then 441 else 0 := fun k ↦ by
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hw_eq, hv_val, hv_val, hv_val]
    fin_cases k
    all_goals simp [V]
    all_goals norm_num
  have h_min : ∀ k : Fin 3, edgeDiffVec B AR 0 1 ⬝ᵥ simplexVertex B AR 0 ≤
      edgeDiffVec B AR 0 1 ⬝ᵥ simplexVertex B AR k := fun k ↦ by
    fin_cases k
    all_goals simp [hwv]
  have h_max : ∀ k : Fin 3, edgeDiffVec B AR 0 1 ⬝ᵥ simplexVertex B AR k ≤
      edgeDiffVec B AR 0 1 ⬝ᵥ simplexVertex B AR 1 := fun k ↦ by
    fin_cases k
    all_goals simp [hwv]
  have hwv0 : ∀ k : Fin 3, edgeDiffVec B AR 0 1 ⬝ᵥ simplexVertex (initialSelector 3 4) AR k =
      if k = 0 then (21 : ℝ) else if k = 1 then -21 else 0 := fun k ↦ by
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hw_eq, hv0_val, hv0_val, hv0_val]
    fin_cases k
    all_goals simp
  have hM01 : initSupportMax B AR 0 1 = 21 := by
    refine le_antisymm ?_ ?_
    · rw [initSupportMax_def]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k
      all_goals simp [hwv0]
    · rw [initSupportMax_def]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ 0) (by simp [hwv0])
  have hM10 : initSupportMax B AR 1 0 = 21 := by
    refine le_antisymm ?_ ?_
    · rw [initSupportMax_def]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rw [edgeDiffVec_swap, neg_dotProduct]
      fin_cases k
      all_goals simp [hwv0]
    · rw [initSupportMax_def]
      refine Finset.le_sup'_of_le _ (Finset.mem_univ 1) ?_
      rw [edgeDiffVec_swap, neg_dotProduct]
      simp [hwv0]
  have hm_eq : initWidth B AR 0 1 = 42 := by
    refine le_antisymm ?_ ?_
    · rw [initWidth_def]
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      rcases p with ⟨p1, p2⟩
      rw [dotProduct_sub]
      fin_cases p1
      all_goals fin_cases p2
      all_goals simp [hwv0]
      all_goals norm_num
    · rw [initWidth_def]
      refine Finset.le_sup'_of_le _ (Finset.mem_univ (0, 1)) ?_
      rw [dotProduct_sub]
      simp [hwv0]
      norm_num
  have hm : 0 < initWidth B AR 0 1 := by
    rw [hm_eq]
    norm_num
  have ht1 : 1 < cutExcess B AR 0 1 := by
    rw [cutExcess_def, hwv 1, hM01, hm_eq]
    norm_num
  have ht2 : 1 < cutExcess B AR 1 0 := by
    rw [cutExcess_def, initWidth_swap, edgeDiffVec_swap, neg_dotProduct, hwv 0, hM10, hm_eq]
    norm_num
  refine ⟨A, B, 0, 1, hA, hB, hC0, hC, hd, h_min, h_max, hm, ht1, ht2, ?_, ?_, ?_, ?_⟩
  · exact fun x hx ↦ cutSimplex_slab_bounds hC0 hC hd h_min h_max hm (by linarith) (by linarith) hx
  · exact fun x hx1 hx2 ↦ cutSlice_slab_bounds hm (hd 0) (hd 1) ht1 ht2 hx1 hx2
  · exact cutDualMatrix_scaledDet_ratio_ge B AR hC0 hC hd h_min h_max hm (by linarith) (by linarith)
  · exact cutDualMatrix_scaledDet_gain B A hA (by norm_num) (by norm_num) (by norm_num)
      hC0 hC hd h_min h_max hm (by linarith) (by linarith)

/-- Concrete $n = 2, m = 3, l = 2$ non-vacuity witness for `longEdgeCut_large_step_gain` and
`longEdgeCut_large_step_count_le`: exhibits a feasible integer matrix $A$ and nonnegative $B$
whose vertices exceed $\exp(4 L) = \exp(16)$ while $(1/2, 1/2) \in \triangleleft^B$ has norm
$\le 4^L$, proving all hypotheses of `longEdgeCut_large_step_gain` hold jointly. -/
theorem longEdgeCut_large_step_nonvacuity_example :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin 3) ℝ) (i j : Fin 2),
      (∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ 2) ∧ (∀ r c, 0 ≤ B r c) ∧
      IsUnit (dualMatrix (initialSelector 2 3) (intToRealMatrix A)) ∧
      IsUnit (dualMatrix B (intToRealMatrix A)) ∧
      (∀ k : Fin 2, 0 < dualWeights B (intToRealMatrix A) k) ∧
      (∀ r s : Fin 2,
        ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) r s)‖ ≤
          ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) i j)‖) ∧
      0 < initWidth B (intToRealMatrix A) i j ∧
      -1 ≤ cutExcess B (intToRealMatrix A) i j ∧
      -1 ≤ cutExcess B (intToRealMatrix A) j i ∧
      (∃ z ∈ dmaSimplex B (intToRealMatrix A),
        leadingRowSum (intToRealMatrix A) ⬝ᵥ z = 1 ∧ ‖WithLp.toLp 2 z‖ ≤ (4 : ℝ) ^ (2 * 2)) ∧
      (∃ k₀ : Fin 2, Real.exp (4 * ((2 * 2 : ℕ) : ℝ)) ≤
        ‖WithLp.toLp 2 (simplexVertex B (intToRealMatrix A) k₀)‖) ∧
      (1 / 2 : ℝ) * ((2 * 2 : ℕ) : ℝ) <
        Real.log |scaledDualDet (cutDualMatrix B (intToRealMatrix A) i j) (intToRealMatrix A)| -
          Real.log |scaledDualDet B (intToRealMatrix A)| := by
  let N : ℝ := 10000000
  let A : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun r c ↦
    if r = 2 then 1 else if (r : ℕ) = (c : ℕ) then 1 else 0
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => N + 1
    | 0, 1 => N
    | 1, 0 => N
    | 1, 1 => N + 1
    | _, _ => 0
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => (N + 1) / (2 * N + 1)
    | 0, 1 => -N / (2 * N + 1)
    | 1, 0 => -N / (2 * N + 1)
    | 1, 1 => (N + 1) / (2 * N + 1)
    | _, _ => 0
  set AR := intToRealMatrix A
  have hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ 2 := fun r c ↦ by
    fin_cases r
    all_goals
      fin_cases c
      all_goals simp [A]
  have hB : ∀ r c, 0 ≤ B r c := fun r c ↦ by
    fin_cases r
    all_goals fin_cases c
    all_goals simp [B, N]
    all_goals norm_num
  have hC0_eq : dualMatrix (initialSelector 2 3) AR = 1 := by
    ext r c
    fin_cases r
    all_goals fin_cases c
    all_goals
      simp [dualMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, AR, intToRealMatrix_apply, A]
  have hC0 : IsUnit (dualMatrix (initialSelector 2 3) AR) := by
    rw [hC0_eq]
    exact isUnit_one
  have hu : leadingRowSum AR = fun _ ↦ 1 := by
    ext c
    fin_cases c
    all_goals
      simp [leadingRowSum_eq_sum (by decide : 2 ≤ 3), Fin.sum_univ_two,
        AR, intToRealMatrix_apply, A]
  have hCV : dualMatrix B AR * V = 1 := by
    ext r c
    fin_cases r
    all_goals fin_cases c
    all_goals
      simp [dualMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, AR,
        intToRealMatrix_apply, A, B, V, N]
    all_goals norm_num
  have hVC : V * dualMatrix B AR = 1 := by
    ext r c
    fin_cases r
    all_goals fin_cases c
    all_goals
      simp [dualMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, AR,
        intToRealMatrix_apply, A, B, V, N]
    all_goals norm_num
  have hC : IsUnit (dualMatrix B AR) := ⟨⟨dualMatrix B AR, V, hCV, hVC⟩, rfl⟩
  have hV_eq : invDualMatrix B AR = V := by
    rw [invDualMatrix_def]
    exact Matrix.inv_eq_right_inv hCV
  have hd_eq : ∀ k : Fin 2, dualWeights B AR k = 1 / (2 * N + 1) := fun k ↦ by
    fin_cases k
    all_goals
      simp [dualWeights_def, hV_eq, hu, Matrix.vecMul, dotProduct, Fin.sum_univ_two, V, N]
    all_goals norm_num
  have hd : ∀ k : Fin 2, 0 < dualWeights B AR k := fun k ↦ by
    rw [hd_eq k]
    norm_num [N]
  have hlong : ∀ r s : Fin 2,
      ‖WithLp.toLp 2 (edgeDiffVec B AR r s)‖ ≤ ‖WithLp.toLp 2 (edgeDiffVec B AR 0 1)‖ := by
    intro r s
    fin_cases r
    · fin_cases s
      · rw [edgeDiffVec_self, WithLp.toLp_zero, norm_zero]
        exact norm_nonneg _
      · exact le_rfl
    · fin_cases s
      · rw [edgeDiffVec_swap, WithLp.toLp_neg, norm_neg]
        rfl
      · rw [edgeDiffVec_self, WithLp.toLp_zero, norm_zero]
        exact norm_nonneg _
  have hw_ne : edgeDiffVec B AR 0 1 ≠ 0 := by
    intro h0
    have hc := congrFun h0 0
    have hv0 : simplexVertex B AR 0 0 = N + 1 := by
      rw [simplexVertex_apply, hd_eq 0, hV_eq]
      simp [V, N]
      norm_num
    have hv1 : simplexVertex B AR 1 0 = -N := by
      rw [simplexVertex_apply, hd_eq 1, hV_eq]
      simp [V, N]
      norm_num
    rw [edgeDiffVec_apply, hv1, hv0] at hc
    norm_num [N] at hc
  have hm : 0 < initWidth B AR 0 1 :=
    initWidth_pos_of_edgeDiffVec_ne_zero hC0 (hd 0).ne' (hd 1).ne' hw_ne
  have hfeas : ∃ x : Fin 2 → ℝ, ∀ r : Fin 3, 0 < (AR *ᵥ x) r := by
    refine ⟨fun _ ↦ 1, fun r ↦ ?_⟩
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases r
    all_goals simp [AR, intToRealMatrix_apply, A]
  have hcut := neg_one_le_cutExcess_of_feasible hC0 hB hC hd
    (le_edgeDiffVec_dotProduct_of_longest_edge hlong)
    (edgeDiffVec_dotProduct_le_of_longest_edge hlong) hm hfeas
  have hz : ∃ z ∈ dmaSimplex B AR,
      leadingRowSum AR ⬝ᵥ z = 1 ∧ ‖WithLp.toLp 2 z‖ ≤ (4 : ℝ) ^ (2 * 2) := by
    let z : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hzx : ∀ r : Fin 3, 0 < (AR *ᵥ z) r := fun r ↦ by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases r
      all_goals simp [z, AR, intToRealMatrix_apply, A]
    have hsz : leadingRowSum AR ⬝ᵥ z = 1 := by
      simp [hu, z, dotProduct]
    have hzB : z ∈ dmaSimplex B AR := by
      rw [mem_dmaSimplex_iff]
      refine ⟨fun k ↦ ?_, hsz.le⟩
      rw [dualMatrix_def, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hB k r) (hzx r).le
    have hz0 : z ∈ dmaSimplex (initialSelector 2 3) AR := by
      rw [mem_dmaSimplex_iff]
      refine ⟨fun k ↦ ?_, hsz.le⟩
      rw [dualMatrix_def, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (initialSelector_nonneg 2 3 k r) (hzx r).le
    exact ⟨z, hzB, hsz, norm_le_four_pow_of_mem_initialSimplex A hA (by norm_num) (by norm_num)
      (by norm_num) hC0 hz0⟩
  have hk₀ : ∃ k₀ : Fin 2, Real.exp (4 * ((2 * 2 : ℕ) : ℝ)) ≤
      ‖WithLp.toLp 2 (simplexVertex B AR k₀)‖ := by
    refine ⟨0, ?_⟩
    have hv00 : simplexVertex B AR 0 0 = N + 1 := by
      rw [simplexVertex_apply, hd_eq 0, hV_eq]
      simp [V, N]
      norm_num
    have hnorm_ge : N + 1 ≤ ‖WithLp.toLp 2 (simplexVertex B AR 0)‖ := by
      have hcoord : |simplexVertex B AR 0 0| ≤ ‖WithLp.toLp 2 (simplexVertex B AR 0)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (simplexVertex B AR 0)) 0
      rw [hv00, abs_of_pos (by norm_num [N])] at hcoord
      exact hcoord
    have hexp16 : Real.exp (4 * ((2 * 2 : ℕ) : ℝ)) < N + 1 := by
      have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have he16 : Real.exp (4 * ((2 * 2 : ℕ) : ℝ)) < (2.7182818286 : ℝ) ^ 16 := by
        have hexp_eq : Real.exp (4 * ((2 * 2 : ℕ) : ℝ)) = (Real.exp 1) ^ 16 := by
          rw [← Real.exp_nat_mul]
          congr 1
          norm_num
        rw [hexp_eq]
        exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      have hnum : (2.7182818286 : ℝ) ^ 16 < N + 1 := by norm_num [N]
      exact lt_trans he16 hnum
    exact le_trans hexp16.le hnorm_ge
  exact ⟨A, B, 0, 1, hA, hB, hC0, hC, hd, hlong, hm, hcut.1, hcut.2, hz, hk₀,
    longEdgeCut_large_step_gain B A hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hC0 hC hd hlong hm hcut.1 hcut.2 hz hk₀⟩

end Papers.arxiv_2101_00101
