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

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_2101_00101.LongEdgeCutSlab

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Determinant Gain and Projection Volume for Long-Edge Cuts

This module establishes the determinant-gain and Lebesgue projection-volume bounds for long-edge
simplex cuts from Section 3 (`Digits.`) of Leonid A. Levin's Dual Matrix Algorithm (DMA):

1. Across all regimes $t'_{i,j}, t'_{j,i} \ge -1$, the scaled dual determinant improves by
   $|\det(D' C')| / |\det(D C)| \ge \|w\|_2^2 / (3^{n-1} m)$
   (`cutDualMatrix_scaledDet_ratio_ge`) and $\log|\det(D' C')| - \log|\det(D C)| >
   \log\|w\|_2 - 3 L$ (`cutDualMatrix_scaledDet_gain`).
2. Writing $p$ for the $(n-1)$-dimensional volume of the orthogonal projection of $\triangleleft^B$
   along $w = v_j - v_i$, $\mathrm{vol}(\triangleleft^B) = p \|w\|_2 / n$
   (`projSimplexArea_eq_volume_real`, `dmaSimplex_volume_real_eq_proj_mul_edge_div`) and the
   post-cut volume satisfies $\mathrm{vol}(\triangleleft^{B'}) \le \frac{3^{n-1} m}{\|w\|_2^2}
   \mathrm{vol}(\triangleleft^B) \le \frac{2 \cdot 3^{n-1}}{n} 4^L p$
   (`cutDualMatrix_volume_real_le`, `cutDualMatrix_volume_real_le_proj`,
   `cutDualMatrix_volume_real_lt`).

Large-vertex step counts and concrete non-vacuity witnesses are proved in
`Papers.«arxiv-2101.00101».LongEdgeCutSteps`.

## Main declarations

- `Papers.«arxiv-2101.00101».cutDualMatrix_scaledDet_ratio_ge`,
  `Papers.«arxiv-2101.00101».cutDualMatrix_scaledDet_gain`: determinant ratio and $> \log \|w\|_2
  - 3 L$ gain bounds.
- `Papers.«arxiv-2101.00101».projOrthW`, `Papers.«arxiv-2101.00101».projSimplexArea`,
  `Papers.«arxiv-2101.00101».projSimplexArea_eq_volume_real`,
  `Papers.«arxiv-2101.00101».dmaSimplex_volume_real_eq_proj_mul_edge_div`,
  `Papers.«arxiv-2101.00101».cutDualMatrix_volume_real_le_proj`: projection area $p$, identity
  $\mathrm{vol}(\triangleleft^B) = p \|w\|_2 / n$, and $O(4^L 3^n p)$ post-cut volume bound.
- `Papers.«arxiv-2101.00101».cutDualMatrix_volume_real_le`,
  `Papers.«arxiv-2101.00101».cutDualMatrix_volume_real_lt`: post-cut Lebesgue volume bounds.

## Source correspondence

- `main.tex`, Section 3 (`Some Improvements`, paragraph `Digits.`,
  lines 169–184).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Determinant Ratio and Logarithmic Gain -/

private theorem norm_edgeDiffVec_pos_of_initWidth_pos {m n : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (hm : 0 < initWidth B A i j) :
    0 < ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ edgeDiffVec_ne_zero_of_initWidth_pos hm ?_
  ext r
  exact congrFun (congrArg WithLp.ofLp h0) r

private theorem cutTransition_poly_bounds {t1 t2 : ℝ} (ht1 : -1 ≤ t1) (ht2 : -1 ≤ t2)
    (h1t : 0 ≤ 1 + t1 + t2) :
    let s1 := max 0 (t1 - 1)
    let s2 := max 0 (t2 - 1)
    let P := 1 + t1 + t2 + s1 * (1 + t2) + s2 * (1 + t1) + s1 * s2
    P ≤ 3 * (1 + s1) * (1 + s2) ∧ P ≤ 3 * (1 + s1) * (1 + t1 + t2) ∧
      P ≤ 3 * (1 + s2) * (1 + t1 + t2) := by
  dsimp only
  by_cases h1 : 1 < t1
  · by_cases h2 : 1 < t2
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      exact ⟨by linarith, by nlinarith, by nlinarith⟩
    · push Not at h2
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · push Not at h1
    by_cases h2 : 1 < t2
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · push Not at h2
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Exact determinant improvement ratio for a long-edge cut along a longest edge $(v_i, v_j)$
across all regimes $t'_{i,j}, t'_{j,i} \ge -1$:
$|\det(D' C')| / |\det(D C)| \ge \|w\|_2^2 / (3^{n - 1} m)$. -/
theorem cutDualMatrix_scaledDet_ratio_ge {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (h_min : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j)
    (hm : 0 < initWidth B A i j)
    (ht1 : -1 ≤ cutExcess B A i j) (ht2 : -1 ≤ cutExcess B A j i) :
    ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ ^ 2 / ((3 : ℝ) ^ (n - 1) * initWidth B A i j) ≤
      |scaledDualDet (cutDualMatrix B A i j) A| / |scaledDualDet B A| := by
  have hij := ne_of_initWidth_pos hm
  have hn2 : 2 ≤ n := by
    have hcard : 2 ≤ Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    simpa using hcard
  have hw2_pos : 0 < edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j := by
    rw [edgeDiffVec_dotProduct_self_eq_sum_sq]
    exact sum_sq_edgeDiffVec_pos_of_initWidth_pos hm
  have hw2_ne := hw2_pos.ne'
  set t1' := cutExcess B A i j
  set t2' := cutExcess B A j i
  set σ1 := max 0 (t1' - 1)
  set σ2 := max 0 (t2' - 1)
  set w2 := edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j
  set width := initWidth B A i j
  set τ1 := σ1 / w2
  set τ2 := σ2 / w2
  have hτ1_nonneg : 0 ≤ τ1 := div_nonneg (le_max_left 0 _) hw2_pos.le
  have hτ2_nonneg : 0 ≤ τ2 := div_nonneg (le_max_left 0 _) hw2_pos.le
  have hdetTrans_pos : 0 < (cutTransitionMatrix B A i j).det := by
    linarith [cutTransitionMatrix_det_one_le B A (hd i).ne' (hd j).ne' hm ht1 ht2]
  have hdetTrans_ne := hdetTrans_pos.ne'
  let α : Fin n → ℝ := fun k ↦
    1 + τ1 * (edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k -
        edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i) +
      τ2 * (edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j -
        edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)
  have hα_ge_one : ∀ k : Fin n, 1 ≤ α k := fun k ↦ by
    have h1 := h_min k
    have h2 := h_max k
    dsimp [α]
    nlinarith
  have hd'_eq := dualWeights_cutDualMatrix_eq B A hC0 hC hd hm ht1 ht2
  have hdet_C' : (dualMatrix (cutDualMatrix B A i j) A).det =
      (cutTransitionMatrix B A i j).det * (dualMatrix B A).det := by
    rw [← cutTransitionMatrix_mul_dualMatrix B A hC0 hC i j, Matrix.det_mul]
  have hprod_d' : (∏ k : Fin n, dualWeights (cutDualMatrix B A i j) A k) =
      (∏ k : Fin n, dualWeights B A k) * (∏ k : Fin n, α k) /
        (cutTransitionMatrix B A i j).det ^ n := by
    dsimp [α, τ1, τ2, σ1, σ2, w2, t1', t2']
    simp_rw [hd'_eq, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hratio_exact : |scaledDualDet (cutDualMatrix B A i j) A| / |scaledDualDet B A| =
      (∏ k : Fin n, α k) / (cutTransitionMatrix B A i j).det ^ (n - 1) := by
    rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal, scaledDualDet_def, Matrix.det_mul,
      Matrix.det_diagonal, hprod_d', hdet_C']
    have hdetC_ne := ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
    have hprod_d_pos : 0 < ∏ k : Fin n, dualWeights B A k := Finset.prod_pos fun k _ ↦ hd k
    have hpow_split : (cutTransitionMatrix B A i j).det ^ n =
        (cutTransitionMatrix B A i j).det * (cutTransitionMatrix B A i j).det ^ (n - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
      simp [pow_succ']
    rw [hpow_split]
    have hnum_eq : (∏ k : Fin n, dualWeights B A k) * (∏ k : Fin n, α k) /
          ((cutTransitionMatrix B A i j).det * (cutTransitionMatrix B A i j).det ^ (n - 1)) *
          ((cutTransitionMatrix B A i j).det * (dualMatrix B A).det) =
        ((∏ k : Fin n, dualWeights B A k) * (dualMatrix B A).det) *
          ((∏ k : Fin n, α k) / (cutTransitionMatrix B A i j).det ^ (n - 1)) := by field_simp
    rw [hnum_eq, abs_mul,
      mul_div_cancel_left₀ _ (abs_ne_zero.mpr (mul_ne_zero hprod_d_pos.ne' hdetC_ne))]
    exact abs_of_pos (div_pos (Finset.prod_pos fun k _ ↦ by linarith [hα_ge_one k])
      (pow_pos hdetTrans_pos _))
  rw [hratio_exact]
  have hw2_def : w2 = edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j -
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i := by
    dsimp [w2]
    rw [edgeDiffVec_def, dotProduct_sub]
  have hαi : α i = 1 + σ2 := by
    simp only [α, sub_self, mul_zero, add_zero, ← hw2_def]
    dsimp [τ2]
    field_simp [hw2_ne]
  have hαj : α j = 1 + σ1 := by
    simp only [α, sub_self, mul_zero, add_zero, ← hw2_def]
    dsimp [τ1]
    field_simp [hw2_ne]
  have h1t_pos := one_add_cutExcess_add_swap_pos B A hm
  have hw2_rel : w2 = width * (1 + t1' + t2') :=
    edgeDiffVec_dotProduct_self_eq_initWidth_mul B A hm.ne'
  have hdetTrans_eq := cutTransitionMatrix_det_uniform B A (hd i).ne' (hd j).ne' hm
  obtain ⟨hnum_bound, hd1_coeff, hd2_coeff⟩ := cutTransition_poly_bounds ht1 ht2 h1t_pos.le
  have hpair : w2 / (3 * width) ≤ α i * α j / (cutTransitionMatrix B A i j).det := by
    rw [hαi, hαj, hw2_rel, hdetTrans_eq]
    have hden2 : 0 < (1 + t1' + t2' + σ1 * (1 + t2') + σ2 * (1 + t1') + σ1 * σ2) /
        (1 + t1' + t2') := by
      rw [← hdetTrans_eq]
      exact hdetTrans_pos
    rw [div_le_div_iff₀ (by positivity) hden2]
    have hlhs_eq : width * (1 + t1' + t2') *
        ((1 + t1' + t2' + σ1 * (1 + t2') + σ2 * (1 + t1') + σ1 * σ2) / (1 + t1' + t2')) =
        width * (1 + t1' + t2' + σ1 * (1 + t2') + σ2 * (1 + t1') + σ1 * σ2) := by
      rw [mul_assoc, mul_div_cancel₀ _ h1t_pos.ne']
    change width * (1 + t1' + t2') * _ ≤ _
    rw [hlhs_eq]
    nlinarith [hm]
  have hdetTrans_le_three_mul_α : ∀ k : Fin n, (cutTransitionMatrix B A i j).det ≤ 3 * α k := by
    intro k
    set d1 := edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k -
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i
    set d2 := edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j -
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k
    have hd1_nonneg : 0 ≤ d1 := sub_nonneg.mpr (h_min k)
    have hd2_nonneg : 0 ≤ d2 := sub_nonneg.mpr (h_max k)
    have hd_sum : d1 + d2 = w2 := by
      dsimp [d1, d2, w2]
      rw [edgeDiffVec_def, dotProduct_sub]
      ring
    have hα_form : α k = ((1 + σ1) * d1 + (1 + σ2) * d2) / w2 := by
      change 1 + τ1 * d1 + τ2 * d2 = _
      dsimp [τ1, τ2]
      field_simp [hw2_ne]
      rw [← hd_sum]
      ring
    rw [hdetTrans_eq, hα_form, hw2_rel, ← mul_div_assoc]
    change (1 + t1' + t2' + σ1 * (1 + t2') + σ2 * (1 + t1') + σ1 * σ2) / (1 + t1' + t2') ≤
      3 * ((1 + σ1) * d1 + (1 + σ2) * d2) / (width * (1 + t1' + t2'))
    rw [div_le_div_iff₀ h1t_pos (by positivity)]
    have hcomb : (1 + t1' + t2' + σ1 * (1 + t2') + σ2 * (1 + t1') + σ1 * σ2) * (d1 + d2) ≤
        3 * ((1 + σ1) * d1 + (1 + σ2) * d2) * (1 + t1' + t2') :=
      by linarith [mul_le_mul_of_nonneg_right hd1_coeff hd1_nonneg,
        mul_le_mul_of_nonneg_right hd2_coeff hd2_nonneg]
    calc (1 + t1' + t2' + σ1 * (1 + t2') + σ2 * (1 + t1') + σ1 * σ2) *
          (width * (1 + t1' + t2'))
        = (1 + t1' + t2' + σ1 * (1 + t2') + σ2 * (1 + t1') + σ1 * σ2) * (d1 + d2) := by
          rw [← hw2_rel, hd_sum]
      _ ≤ 3 * ((1 + σ1) * d1 + (1 + σ2) * d2) * (1 + t1' + t2') := hcomb
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hScard : S.card = n - 2 := by
    simp only [S, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsplit : (∏ k : Fin n, α k) = α i * α j * ∏ k ∈ S, α k := by
    rw [← Finset.mul_prod_erase Finset.univ α (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) α hj_mem]
    ring
  have hrest_ge : ((cutTransitionMatrix B A i j).det / 3) ^ (n - 2) ≤ ∏ k ∈ S, α k := by
    calc ((cutTransitionMatrix B A i j).det / 3) ^ (n - 2)
        = ∏ _k ∈ S, (cutTransitionMatrix B A i j).det / 3 := by rw [Finset.prod_const, hScard]
      _ ≤ ∏ k ∈ S, α k := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun k _ ↦ by linarith [hdetTrans_le_three_mul_α k]
  have hpow_split : (cutTransitionMatrix B A i j).det ^ (n - 1) =
      (cutTransitionMatrix B A i j).det * (cutTransitionMatrix B A i j).det ^ (n - 2) := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ']
  have hpow3_split : (3 : ℝ) ^ (n - 1) = 3 * (3 : ℝ) ^ (n - 2) := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ']
  rw [hsplit, hpow_split, ← edgeDiffVec_dotProduct_self_eq_norm_sq]
  have hpow_div : ((cutTransitionMatrix B A i j).det / 3) ^ (n - 2) /
      (cutTransitionMatrix B A i j).det ^ (n - 2) = (1 / 3 : ℝ) ^ (n - 2) := by
    rw [div_pow, div_div,
      mul_comm ((3 : ℝ) ^ (n - 2)) ((cutTransitionMatrix B A i j).det ^ (n - 2)),
      ← div_div, div_self (pow_ne_zero _ hdetTrans_ne), _root_.one_div_pow]
  have hpair_nn : 0 ≤ α i * α j / (cutTransitionMatrix B A i j).det :=
    div_nonneg (mul_nonneg (by linarith [hα_ge_one i]) (by linarith [hα_ge_one j]))
      hdetTrans_pos.le
  calc w2 / ((3 : ℝ) ^ (n - 1) * width)
      = (w2 / (3 * width)) * ((1 / 3 : ℝ) ^ (n - 2)) := by
          rw [hpow3_split, one_div, inv_pow]
          field_simp [hm.ne']
    _ = (w2 / (3 * width)) * (((cutTransitionMatrix B A i j).det / 3) ^ (n - 2) /
          (cutTransitionMatrix B A i j).det ^ (n - 2)) := by rw [hpow_div]
    _ ≤ (α i * α j / (cutTransitionMatrix B A i j).det) *
          (((cutTransitionMatrix B A i j).det / 3) ^ (n - 2) /
            (cutTransitionMatrix B A i j).det ^ (n - 2)) :=
          mul_le_mul_of_nonneg_right hpair (by positivity)
    _ ≤ (α i * α j / (cutTransitionMatrix B A i j).det) *
          ((∏ k ∈ S, α k) / (cutTransitionMatrix B A i j).det ^ (n - 2)) := by gcongr
    _ = α i * α j * (∏ k ∈ S, α k) /
          ((cutTransitionMatrix B A i j).det * (cutTransitionMatrix B A i j).det ^ (n - 2)) := by
          ring

private theorem cutDualMatrix_scaledDet_ratio_lt_exp {m n l : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k) {i j : Fin n}
    (h_min : ∀ k : Fin n,
      edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) i ≤
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k ≤
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) j)
    (hm : 0 < initWidth B (intToRealMatrix A) i j)
    (ht1 : -1 ≤ cutExcess B (intToRealMatrix A) i j)
    (ht2 : -1 ≤ cutExcess B (intToRealMatrix A) j i) :
    ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) i j)‖ /
        Real.exp (3 * ((n * l : ℕ) : ℝ)) <
      |scaledDualDet (cutDualMatrix B (intToRealMatrix A) i j) (intToRealMatrix A)| /
        |scaledDualDet B (intToRealMatrix A)| := by
  set AR := intToRealMatrix A
  set normw := ‖WithLp.toLp 2 (edgeDiffVec B AR i j)‖
  have hnormw_pos : 0 < normw := norm_edgeDiffVec_pos_of_initWidth_pos hm
  have hm_le := initWidth_le_two_mul_four_pow B A hA hn hnl hnm hC0 i j
  have hratio_ge := cutDualMatrix_scaledDet_ratio_ge B AR hC0 hC hd h_min h_max hm ht1 ht2
  have hlower_ratio : normw / (2 * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ (n * l)) ≤
      |scaledDualDet (cutDualMatrix B AR i j) AR| / |scaledDualDet B AR| := by
    refine le_trans ?_ hratio_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc normw * ((3 : ℝ) ^ (n - 1) * initWidth B AR i j)
        ≤ normw * ((3 : ℝ) ^ (n - 1) * (2 * (4 : ℝ) ^ (n * l) * normw)) := by gcongr
      _ = normw ^ 2 * (2 * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ (n * l)) := by ring
  have hl1 : 1 ≤ l := by
    by_contra hl0
    have : l = 0 := by omega
    subst this
    omega
  have h23 : 2 * (3 : ℝ) ^ (n - 1) ≤ (4 : ℝ) ^ (n * l) := by
    have h3_le : (3 : ℝ) ^ (n - 1) ≤ (4 : ℝ) ^ (n - 1) := by
      gcongr
      norm_num
    have h4_le : 2 * (4 : ℝ) ^ (n - 1) ≤ (4 : ℝ) ^ n := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
      simp only [Nat.succ_sub_one, pow_succ']
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n']
    have h4_nl : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n * l) := by
      gcongr
      · norm_num
      · exact Nat.le_mul_of_pos_right n hl1
    linarith
  have h16_lt_exp3 : (16 : ℝ) < Real.exp 3 := by
    have he3 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at he3
    norm_num at he3
    linarith
  have hconst_lt :
      2 * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ (n * l) < Real.exp (3 * ((n * l : ℕ) : ℝ)) := by
    have hL_pos : 1 ≤ n * l := Nat.mul_pos hn hl1
    calc 2 * (3 : ℝ) ^ (n - 1) * (4 : ℝ) ^ (n * l) ≤ (4 : ℝ) ^ (n * l) * (4 : ℝ) ^ (n * l) := by
          gcongr
      _ = ((4 : ℝ) ^ 2) ^ (n * l) := by
          rw [← pow_add, ← pow_mul]
          ring_nf
      _ < (Real.exp 3) ^ (n * l) := by
          norm_num
          exact pow_lt_pow_left₀ h16_lt_exp3 (by norm_num) (by omega)
      _ = Real.exp (3 * ((n * l : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  exact lt_of_lt_of_le (div_lt_div_of_pos_left hnormw_pos (by positivity) hconst_lt) hlower_ratio

/-- A long-edge cut along a longest edge $(v_i, v_j)$ across all regimes $t'_{i,j}, t'_{j,i} \ge -1$
increases $\log |\det(D C)|$ by more than $\log \|w\|_2 - 3 L$, where $L = n l$. -/
theorem cutDualMatrix_scaledDet_gain {m n l : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k) {i j : Fin n}
    (h_min : ∀ k : Fin n,
      edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) i ≤
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k ≤
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) j)
    (hm : 0 < initWidth B (intToRealMatrix A) i j)
    (ht1 : -1 ≤ cutExcess B (intToRealMatrix A) i j)
    (ht2 : -1 ≤ cutExcess B (intToRealMatrix A) j i) :
    Real.log ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) i j)‖ -
        3 * ((n * l : ℕ) : ℝ) <
      Real.log |scaledDualDet (cutDualMatrix B (intToRealMatrix A) i j) (intToRealMatrix A)| -
        Real.log |scaledDualDet B (intToRealMatrix A)| := by
  set AR := intToRealMatrix A
  set normw := ‖WithLp.toLp 2 (edgeDiffVec B AR i j)‖
  have hnormw_pos : 0 < normw := norm_edgeDiffVec_pos_of_initWidth_pos hm
  have hstrict :=
    cutDualMatrix_scaledDet_ratio_lt_exp B A hA hn hnl hnm hC0 hC hd h_min h_max hm ht1 ht2
  have hdetB_ne : |scaledDualDet B AR| ≠ 0 := by
    rw [abs_ne_zero, scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd k).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have hdetB'_pos : 0 < |scaledDualDet (cutDualMatrix B AR i j) AR| :=
    (div_pos_iff_of_pos_right (abs_pos.mpr (abs_ne_zero.mp hdetB_ne))).mp
      (lt_trans (div_pos hnormw_pos (Real.exp_pos _)) hstrict)
  have hlog_lt := Real.log_lt_log (div_pos hnormw_pos (Real.exp_pos _)) hstrict
  rwa [Real.log_div hnormw_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div hdetB'_pos.ne' hdetB_ne] at hlog_lt

/-! ### Projection Volume Formula and Lebesgue Volume Drop -/

/-- Orthogonal projection of vertex `v_k` onto the hyperplane `(ℝ ∙ w)ᗮ` orthogonal to
`w = v_j - v_i`. -/
noncomputable def projOrthW {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ WithLp.toLp 2 (edgeDiffVec B A i j))ᗮ.starProjection
    (WithLp.toLp 2 (simplexVertex B A k))

theorem projOrthW_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j k : Fin n) :
    projOrthW B A i j k =
      (ℝ ∙ WithLp.toLp 2 (edgeDiffVec B A i j))ᗮ.starProjection
        (WithLp.toLp 2 (simplexVertex B A k)) := by rfl

/-- The `(n - 1)`-dimensional area `p` of the projection of `dmaSimplex B A` along `w = v_j - v_i`,
expressed via the Gram determinant of the projected vertices `{k ≠ j}`. -/
noncomputable def projSimplexArea {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  (Nat.factorial (n - 1) : ℝ)⁻¹ *
    Real.sqrt (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)).det

theorem projSimplexArea_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    projSimplexArea B A i j =
      (Nat.factorial (n - 1) : ℝ)⁻¹ *
        Real.sqrt (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)).det := by
  rfl

/-- `projSimplexArea B A i j` equals the `(n - 1)`-dimensional real Lebesgue volume in any
orthonormal coordinates on `(ℝ ∙ w)ᗮ` of the orthogonal projection of `dmaSimplex B A` along
`w = v_j - v_i`. -/
theorem projSimplexArea_eq_volume_real {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) {i j : Fin n} (hij : i ≠ j)
    (e_orth : OrthonormalBasis (Fin (n - 1)) ℝ
      (ℝ ∙ WithLp.toLp 2 (edgeDiffVec B A i j))ᗮ) :
    let wLp := WithLp.toLp 2 (edgeDiffVec B A i j)
    let π : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin (n - 1) → ℝ)).toLinearMap ∘ₗ
        e_orth.repr.toLinearMap ∘ₗ
        ((ℝ ∙ wLp)ᗮ.orthogonalProjectionOnto).toLinearMap ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
    MeasureTheory.volume.real (π '' dmaSimplex B A) = projSimplexArea B A i j := by
  intro wLp π
  have hn1 : 1 ≤ n := Fin.pos j
  have hcard : Fintype.card {k : Fin n // k ≠ j} = n - 1 := by
    simp [Fintype.card_subtype_compl]
  let e' : Fin (n - 1) ≃ {k : Fin n // k ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
  let Mp : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun r a ↦
    π (simplexVertex B A (e' a).1) r
  have hw_proj0 : (ℝ ∙ wLp)ᗮ.starProjection wLp = 0 := by
    have hmem : wLp ∈ ℝ ∙ wLp := Submodule.mem_span_singleton_self wLp
    rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
      Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hpi_eq : π (simplexVertex B A j) = π (simplexVertex B A i) := by
    have hsub : π (simplexVertex B A j) - π (simplexVertex B A i) = 0 := by
      have hw_orth0 : (ℝ ∙ wLp)ᗮ.orthogonalProjectionOnto wLp = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_orthogonalProjectionOnto_apply, hw_proj0]
        rfl
      rw [← map_sub, ← edgeDiffVec_def]
      change (WithLp.linearEquiv 2 ℝ (Fin (n - 1) → ℝ))
        (e_orth.repr ((ℝ ∙ wLp)ᗮ.orthogonalProjectionOnto wLp)) = 0
      rw [hw_orth0, map_zero, map_zero]
    exact sub_eq_zero.mp hsub
  have himg : π '' dmaSimplex B A = Mp.toLin' '' TauCeti.coordinateSimplex (Fin (n - 1)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_dmaSimplex_iff] at hx
      let α : Fin n → ℝ := fun k ↦ dualWeights B A k * (dualMatrix B A *ᵥ x) k
      have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ mul_nonneg (hd k).le (hx.1 k)
      have hα_sum : ∑ k : Fin n, α k ≤ 1 := by
        simpa [α, dotProduct_dualMatrix_mulVec_eq_leadingRowSum hC x] using hx.2
      have hx_eq := vector_eq_sum_simplexVertex hC (fun k ↦ (hd k).ne') x
      let y' : Fin (n - 1) → ℝ := fun a ↦
        if (e' a).1 = i then α i + α j else α (e' a).1
      refine ⟨y', ?_, ?_⟩
      · rw [TauCeti.mem_coordinateSimplex]
        refine ⟨fun a ↦ ?_, ?_⟩
        · dsimp [y']
          split_ifs
          · exact add_nonneg (hα_nn i) (hα_nn j)
          · exact hα_nn _
        · have hsum_sub : ∑ r : {k : Fin n // k ≠ j},
              (if r.1 = i then α i + α j else α r.1) = ∑ k : Fin n, α k := by
            let i_sub : {k : Fin n // k ≠ j} := ⟨i, hij⟩
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_sub),
              ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j),
              ← Finset.add_sum_erase (Finset.univ.erase j) α
                (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
            have hrest : ∑ r ∈ Finset.univ.erase i_sub,
                (if r.1 = i then α i + α j else α r.1) =
                ∑ k ∈ (Finset.univ.erase j).erase i, α k := by
              refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
              · intro r hr
                rw [Finset.mem_erase] at hr ⊢
                exact ⟨fun hri ↦ hr.1 (Subtype.ext hri),
                  Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩⟩
              · intro r₁ _ r₂ _ h
                exact Subtype.ext h
              · intro k hk
                rw [Finset.mem_erase, Finset.mem_erase] at hk
                refine ⟨⟨k, hk.2.1⟩, Finset.mem_erase.mpr ⟨fun h ↦ hk.1 (congrArg Subtype.val h),
                  Finset.mem_univ _⟩, rfl⟩
              · intro r hr
                have hne : r.1 ≠ i := fun h ↦ (Finset.mem_erase.mp hr).1 (Subtype.ext h)
                simp [hne]
            simp only [i_sub, ↓reduceIte, hrest]
            ring
          rw [Fintype.sum_equiv e' _ (fun r ↦ if r.1 = i then α i + α j else α r.1)
            (fun _ ↦ rfl), hsum_sub]
          exact hα_sum
      · have hMp : Mp *ᵥ y' = ∑ a : Fin (n - 1), y' a • π (simplexVertex B A (e' a).1) := by
          ext r
          simp [Mp, Matrix.mulVec, dotProduct, mul_comm]
        rw [Matrix.toLin'_apply, hMp,
          Fintype.sum_equiv e' _ (fun r ↦ (if r.1 = i then α i + α j else α r.1) •
            π (simplexVertex B A r.1)) (fun _ ↦ rfl)]
        let i_sub : {k : Fin n // k ≠ j} := ⟨i, hij⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_sub)]
        have hrest : ∑ r ∈ Finset.univ.erase i_sub,
            (if r.1 = i then α i + α j else α r.1) • π (simplexVertex B A r.1) =
            ∑ k ∈ (Finset.univ.erase j).erase i, α k • π (simplexVertex B A k) := by
          refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_erase] at hr ⊢
            exact ⟨fun hri ↦ hr.1 (Subtype.ext hri),
              Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩⟩
          · intro r₁ _ r₂ _ h
            exact Subtype.ext h
          · intro k hk
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            refine ⟨⟨k, hk.2.1⟩, Finset.mem_erase.mpr ⟨fun h ↦ hk.1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩
          · intro r hr
            have hne : r.1 ≠ i := fun h ↦ (Finset.mem_erase.mp hr).1 (Subtype.ext h)
            simp [hne]
        simp only [i_sub, ↓reduceIte, hrest]
        conv_rhs => rw [hx_eq, map_sum]
        simp_rw [map_smul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase (Finset.univ.erase j) _
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), hpi_eq, add_smul]
        abel
    · rintro ⟨y', hy', rfl⟩
      rw [TauCeti.mem_coordinateSimplex] at hy'
      let x : Fin n → ℝ := ∑ a : Fin (n - 1), y' a • simplexVertex B A (e' a).1
      refine ⟨x, ?_, ?_⟩
      · rw [mem_dmaSimplex_iff]
        refine ⟨fun r ↦ ?_, ?_⟩
        · rw [Matrix.mulVec_sum, Finset.sum_apply]
          refine Finset.sum_nonneg fun a _ ↦ ?_
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
            dualMatrix_mulVec_simplexVertex hC (e' a).1 r]
          refine mul_nonneg (hy'.1 a) ?_
          split_ifs
          · exact inv_nonneg.mpr (hd _).le
          · exact le_rfl
        · rw [dotProduct_sum]
          have hsum1 : ∑ a : Fin (n - 1),
              leadingRowSum A ⬝ᵥ (y' a • simplexVertex B A (e' a).1) = ∑ a, y' a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul,
              leadingRowSum_dotProduct_simplexVertex (hd _).ne', mul_one]
          rw [hsum1]
          exact hy'.2
      · rw [Matrix.toLin'_apply]
        ext r
        simp [x, map_sum, map_smul, Mp, Matrix.mulVec, dotProduct, mul_comm]
  have hgram : Mpᵀ * Mp =
      (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)).submatrix e' e' := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Mp, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.gram_apply]
    have hinner :
        inner ℝ
          (e_orth.repr ((ℝ ∙ wLp)ᗮ.orthogonalProjectionOnto
            (WithLp.toLp 2 (simplexVertex B A (e' a).1))))
          (e_orth.repr ((ℝ ∙ wLp)ᗮ.orthogonalProjectionOnto
            (WithLp.toLp 2 (simplexVertex B A (e' b).1)))) =
        ∑ r : Fin (n - 1),
          π (simplexVertex B A (e' a).1) r * π (simplexVertex B A (e' b).1) r := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rfl
    rw [← hinner, e_orth.repr.inner_map_map]
    change inner ℝ ((ℝ ∙ wLp)ᗮ.orthogonalProjectionOnto
          (WithLp.toLp 2 (simplexVertex B A (e' a).1)) : EuclideanSpace ℝ (Fin n))
        ((ℝ ∙ wLp)ᗮ.orthogonalProjectionOnto
          (WithLp.toLp 2 (simplexVertex B A (e' b).1)) : EuclideanSpace ℝ (Fin n)) = _
    simp only [Submodule.coe_orthogonalProjectionOnto_apply]
    rw [← projOrthW_def, ← projOrthW_def]
  have hdet_sq : Mp.det ^ 2 =
      (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)).det := by
    calc Mp.det ^ 2 = Mpᵀ.det * Mp.det := by rw [Matrix.det_transpose, sq]
      _ = (Mpᵀ * Mp).det := (Matrix.det_mul Mpᵀ Mp).symm
      _ = _ := by rw [hgram, Matrix.det_submatrix_equiv_self e']
  have hdet_abs : |Mp.det| =
      Real.sqrt (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)).det := by
    rw [← Real.sqrt_sq_eq_abs, hdet_sq]
  have hhaar := MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume Mp.toLin'
    (TauCeti.coordinateSimplex (Fin (n - 1)))
  have hvol_coord : MeasureTheory.volume (TauCeti.coordinateSimplex (Fin (n - 1))) =
      ENNReal.ofReal (((n - 1).factorial : ℝ)⁻¹) := by
    let I : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := 1
    have hB₀_eq : initialSelector (n - 1) (n - 1) = I := by
      ext r c
      simp [I, initialSelector_apply, Matrix.one_apply, Fin.ext_iff]
    have hCI : IsUnit (dualMatrix I I) := by
      rw [dualMatrix_def, Matrix.mul_one]
      exact isUnit_one
    have hdI : dualWeights I I = fun _ ↦ 1 := by
      simpa [hB₀_eq] using dualWeights_initialSelector I (by rwa [hB₀_eq])
    have hsimp_eq : dmaSimplex I I = TauCeti.coordinateSimplex (Fin (n - 1)) := by
      ext x
      rw [mem_dmaSimplex_iff, TauCeti.mem_coordinateSimplex, dualMatrix_def, Matrix.mul_one,
        Matrix.one_mulVec, leadingRowSum_def, hB₀_eq]
      simp [I, Matrix.vecMul, dotProduct, Matrix.one_apply]
    have hdetI : scaledDualDet I I = 1 := by
      rw [scaledDualDet_def, hdI, dualMatrix_def]
      simp [I]
    have hv := dmaSimplex_volume_eq (B := I) (A := I) hCI (fun k ↦ by rw [hdI]; norm_num)
    rw [hsimp_eq, hdetI, abs_one, mul_one] at hv
    exact hv
  rw [LinearMap.det_toLin', hvol_coord,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← himg] at hhaar
  rw [MeasureTheory.Measure.real, hhaar,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (by positivity)), hdet_abs,
    projSimplexArea_def, mul_comm]

/-- Volume identity $\mathrm{vol}(\triangleleft^B) = p \|w\|_2 / n$ expressing the Lebesgue volume
of $\triangleleft^B$ via its projection area $p$ along $w = v_j - v_i$. -/
theorem dmaSimplex_volume_real_eq_proj_mul_edge_div {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k) {i j : Fin n} (hij : i ≠ j) :
    MeasureTheory.volume.real (dmaSimplex B A) =
      projSimplexArea B A i j * ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ / (n : ℝ) := by
  have hn1 : 1 ≤ n := Fin.pos j
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let wLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (edgeDiffVec B A i j)
  let vLp : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (simplexVertex B A k)
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ if k = j then wLp else projOrthW B A i j k
  have hc_ex : ∀ k : Fin n, ∃ c : ℝ, projOrthW B A i j k = vLp k - c • wLp := fun k ↦ by
    have hmem : (ℝ ∙ wLp).starProjection (vLp k) ∈ ℝ ∙ wLp := Submodule.coe_mem _
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ wLp) (vLp k)
    change (ℝ ∙ wLp).starProjection (vLp k) + projOrthW B A i j k = vLp k at hsum
    rw [← hc] at hsum
    exact eq_sub_of_add_eq' hsum
  choose c hc using hc_ex
  let v' : Fin n → EuclideanSpace ℝ (Fin n) := Function.update vLp j wLp
  have hdet_v' : b.toBasis.det v' = b.toBasis.det vLp := by
    have hw_sub : wLp = vLp j - vLp i := by
      ext r
      exact edgeDiffVec_apply B A i j r
    dsimp [v']
    rw [hw_sub, AlternatingMap.map_update_sub]
    have h1 : Function.update vLp j (vLp j) = vLp := Function.update_eq_self j vLp
    have h2 : b.toBasis.det (Function.update vLp j (vLp i)) = 0 :=
      b.toBasis.det.map_eq_zero_of_eq (Function.update vLp j (vLp i)) (i := i) (j := j)
        (by simp [hij]) hij
    rw [h1, h2, sub_zero]
  let E : Matrix (Fin n) (Fin n) ℝ :=
    1 - Matrix.vecMulVec (Pi.single j (1 : ℝ)) (fun q ↦ if q = j then 0 else c q)
  have hE_det : E.det = 1 := by
    let U : Matrix (Fin n) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ (Pi.single j (1 : ℝ) : Fin n → ℝ) r
    let V : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ q ↦ -(if q = j then 0 else c q)
    have hE' : E = 1 + U * V := by
      ext r q
      simp [E, U, V, Matrix.vecMulVec_apply, Matrix.mul_apply, sub_eq_add_neg]
    rw [hE', Matrix.det_one_add_mul_comm]
    simp [U, V, Matrix.mul_apply, Pi.single_apply]
  have hmat_u : b.toBasis.toMatrix v' * E = b.toBasis.toMatrix u := by
    ext r q
    simp only [Module.Basis.toMatrix_apply, Matrix.mul_apply, E, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, b,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    have hs1 : ∑ x : Fin n, (v' x) r * (if x = q then 1 else 0) = (v' q) r := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro x _ hxq
        simp [hxq]
      · intro hq
        exact False.elim (hq (Finset.mem_univ q))
    have hs2 : ∑ x : Fin n, (v' x) r * ((if x = j then 1 else 0) * if q = j then 0 else c q) =
        if q = j then 0 else c q * wLp r := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul, v', Function.update_self]
        split_ifs
        · simp
        · simp [mul_comm]
      · intro x _ hxj
        simp [hxj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hs1, hs2]
    by_cases hqj : q = j
    · subst hqj
      simp [u, v']
    · simp only [u, v', hqj, ↓reduceIte, Function.update_of_ne hqj, hc q]
      rfl
  have hdet_u : b.toBasis.det u = b.toBasis.det vLp := by
    rw [Module.Basis.det_apply, ← hmat_u, Matrix.det_mul, hE_det, mul_one,
      ← Module.Basis.det_apply, hdet_v']
  have hdet_vLp : |b.toBasis.det vLp| = |scaledDualDet B A|⁻¹ := by
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (dualWeights B A) * dualMatrix B A
    have hM_det : M.det = scaledDualDet B A := (scaledDualDet_def B A).symm
    have hVC : invDualMatrix B A * dualMatrix B A = 1 := by
      rw [invDualMatrix_def]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
    have hprod : M * b.toBasis.toMatrix vLp = 1 := by
      ext r q
      simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Module.Basis.toMatrix_apply, b, vLp,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, simplexVertex_apply]
      have hCV : (dualMatrix B A * invDualMatrix B A) r q = (1 : Matrix (Fin n) (Fin n) ℝ) r q := by
        rw [invDualMatrix_def, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)]
      have hsum : ∑ x : Fin n, dualWeights B A r * dualMatrix B A r x *
          ((dualWeights B A q)⁻¹ * invDualMatrix B A x q) =
          (dualWeights B A r * (dualWeights B A q)⁻¹) *
            (dualMatrix B A * invDualMatrix B A) r q := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, hCV, Matrix.one_apply]
      split_ifs with hrq
      · subst hrq
        rw [mul_inv_cancel₀ (hd r).ne', mul_one]
      · rw [mul_zero]
    have hdet_mul : M.det * (b.toBasis.toMatrix vLp).det = 1 := by
      rw [← Matrix.det_mul, hprod, Matrix.det_one]
    rw [hM_det, ← Module.Basis.det_apply] at hdet_mul
    have hdet_abs_mul : |scaledDualDet B A| * |b.toBasis.det vLp| = 1 := by
      rw [← abs_mul, hdet_mul, abs_one]
    exact eq_inv_of_mul_eq_one_right hdet_abs_mul
  let e : Sum Unit {k : Fin n // k ≠ j} ≃ Fin n :=
    { toFun := Sum.elim (fun _ ↦ j) Subtype.val
      invFun := fun k ↦ if h : k = j then Sum.inl () else Sum.inr ⟨k, h⟩
      left_inv := by
        rintro (⟨⟩ | ⟨k, hk⟩)
        · simp
        · simp [hk]
      right_inv := fun k ↦ by
        by_cases hk : k = j
        · simp [hk]
        · simp [hk] }
  have horth : ∀ k : {k : Fin n // k ≠ j}, inner ℝ wLp (projOrthW B A i j k.1) = 0 := fun k ↦ by
    have hmem : projOrthW B A i j k.1 ∈ (ℝ ∙ wLp)ᗮ := Submodule.coe_mem _
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
  have hgram_block :
      (Matrix.gram ℝ u).submatrix e e =
        Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ ‖wLp‖ ^ 2) 0 0
          (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)) := by
    ext a b'
    rcases a with ⟨⟩ | a
    · rcases b' with ⟨⟩ | b'
      · simp [e, u, Matrix.gram_apply]
      · simp [e, u, b'.2, Matrix.gram_apply, horth b']
    · rcases b' with ⟨⟩ | b'
      · simpa [e, u, a.2, Matrix.gram_apply] using (real_inner_comm _ _).trans (horth a)
      · simp [e, u, a.2, b'.2, Matrix.gram_apply]
  have hgram_det : (Matrix.gram ℝ u).det =
      ‖wLp‖ ^ 2 * (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)).det := by
    rw [← Matrix.det_submatrix_equiv_self e (Matrix.gram ℝ u), hgram_block,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    rfl
  have hnorm_sq : (|scaledDualDet B A|⁻¹) ^ 2 =
      ‖wLp‖ ^ 2 * (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)).det := by
    have hg := OrthonormalBasis.det_gram_eq_norm_det_sq b u
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hg
    rw [hdet_u, Real.norm_eq_abs, hdet_vLp] at hg
    rw [← hgram_det, hg]
  have hdet_inv : |scaledDualDet B A|⁻¹ =
      ‖wLp‖ * Real.sqrt
        (Matrix.gram ℝ (fun r : {k : Fin n // k ≠ j} ↦ projOrthW B A i j r.1)).det := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr (abs_nonneg _)), hnorm_sq,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hfac : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
    rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  rw [dmaSimplex_volume_real_eq hC hd, mul_inv, hdet_inv, hfac, mul_inv, projSimplexArea_def]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  ring

/-- Real Lebesgue volume reduction under a long-edge cut:
$\mathrm{vol}(\triangleleft^{B'}) \le
  \frac{3^{n - 1} m}{\|w\|_2^2} \mathrm{vol}(\triangleleft^B)$. -/
theorem cutDualMatrix_volume_real_le {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (h_min : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j)
    (hm : 0 < initWidth B A i j) (ht1 : -1 ≤ cutExcess B A i j) (ht2 : -1 ≤ cutExcess B A j i) :
    MeasureTheory.volume.real (dmaSimplex (cutDualMatrix B A i j) A) ≤
      ((3 : ℝ) ^ (n - 1) * initWidth B A i j /
          ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ ^ 2) *
        MeasureTheory.volume.real (dmaSimplex B A) := by
  have hC' := isUnit_dualMatrix_cutDualMatrix B A hC0 hC hd hm ht1 ht2
  have hd' := dualWeights_cutDualMatrix_pos B A hC0 hC hd h_min h_max hm ht1 ht2
  have hdetB_pos : 0 < |scaledDualDet B A| := by
    rw [abs_pos, scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd k).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have hdetB'_pos : 0 < |scaledDualDet (cutDualMatrix B A i j) A| := by
    rw [abs_pos, scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd' k).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp hC').ne_zero
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hvol_pos : 0 < MeasureTheory.volume.real (dmaSimplex B A) := by
    rw [dmaSimplex_volume_real_eq hC hd]
    exact inv_pos.mpr (mul_pos hfac_pos hdetB_pos)
  have hvol_eq : MeasureTheory.volume.real (dmaSimplex (cutDualMatrix B A i j) A) =
      (|scaledDualDet B A| / |scaledDualDet (cutDualMatrix B A i j) A|) *
        MeasureTheory.volume.real (dmaSimplex B A) := by
    rw [dmaSimplex_volume_real_eq hC' hd', dmaSimplex_volume_real_eq hC hd]
    field_simp [hfac_pos.ne', hdetB_pos.ne', hdetB'_pos.ne']
  have hw2_pos : 0 < ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ ^ 2 := by
    rw [← edgeDiffVec_dotProduct_self_eq_norm_sq, edgeDiffVec_dotProduct_self_eq_sum_sq]
    exact sum_sq_edgeDiffVec_pos_of_initWidth_pos hm
  have hinv := inv_anti₀ (div_pos hw2_pos (by positivity))
    (cutDualMatrix_scaledDet_ratio_ge B A hC0 hC hd h_min h_max hm ht1 ht2)
  rw [inv_div, inv_div] at hinv
  rw [hvol_eq]
  exact mul_le_mul_of_nonneg_right hinv hvol_pos.le

/-- Projection-area bound on post-cut Lebesgue volume:
$\mathrm{vol}(\triangleleft^{B'}) \le \frac{2 \cdot 3^{n - 1}}{n} 4^L p = O(4^L 3^n p)$. -/
theorem cutDualMatrix_volume_real_le_proj {m n l : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k) {i j : Fin n}
    (h_min : ∀ k : Fin n,
      edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) i ≤
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k ≤
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) j)
    (hm : 0 < initWidth B (intToRealMatrix A) i j)
    (ht1 : -1 ≤ cutExcess B (intToRealMatrix A) i j)
    (ht2 : -1 ≤ cutExcess B (intToRealMatrix A) j i) :
    MeasureTheory.volume.real (dmaSimplex (cutDualMatrix B (intToRealMatrix A) i j)
        (intToRealMatrix A)) ≤
      ((2 * (3 : ℝ) ^ (n - 1) / (n : ℝ)) * (4 : ℝ) ^ (n * l)) *
        projSimplexArea B (intToRealMatrix A) i j := by
  set AR := intToRealMatrix A
  set normw := ‖WithLp.toLp 2 (edgeDiffVec B AR i j)‖
  have hij := ne_of_initWidth_pos hm
  have hnormw_pos : 0 < normw := norm_edgeDiffVec_pos_of_initWidth_pos hm
  have hle := cutDualMatrix_volume_real_le B AR hC0 hC hd h_min h_max hm ht1 ht2
  rw [dmaSimplex_volume_real_eq_proj_mul_edge_div B AR hC hd hij] at hle
  have hm_le := initWidth_le_two_mul_four_pow B A hA hn hnl hnm hC0 i j
  have hp_nn : 0 ≤ projSimplexArea B AR i j := by
    rw [projSimplexArea_def]
    positivity
  have hcoeff : ((3 : ℝ) ^ (n - 1) * initWidth B AR i j / normw ^ 2) *
      (projSimplexArea B AR i j * normw / (n : ℝ)) =
      ((3 : ℝ) ^ (n - 1) / (n : ℝ)) * (initWidth B AR i j / normw) * projSimplexArea B AR i j := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hnormw_pos.ne', hn0]
  rw [hcoeff] at hle
  have hm_div : initWidth B AR i j / normw ≤ 2 * (4 : ℝ) ^ (n * l) := by
    rw [div_le_iff₀ hnormw_pos]
    exact hm_le
  have hbound : ((3 : ℝ) ^ (n - 1) / (n : ℝ)) * (initWidth B AR i j / normw) *
      projSimplexArea B AR i j ≤
      ((2 * (3 : ℝ) ^ (n - 1) / (n : ℝ)) * (4 : ℝ) ^ (n * l)) * projSimplexArea B AR i j := by
    have hmul := mul_le_mul_of_nonneg_left hm_div (by positivity : 0 ≤ (3 : ℝ) ^ (n - 1) / (n : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_right hmul hp_nn
    have hid : ((3 : ℝ) ^ (n - 1) / (n : ℝ)) * (2 * (4 : ℝ) ^ (n * l)) =
        (2 * (3 : ℝ) ^ (n - 1) / (n : ℝ)) * (4 : ℝ) ^ (n * l) := by ring
    rwa [hid] at hmul2
  exact le_trans hle hbound

/-- Real Lebesgue volume reduction in terms of bit-length $L = n l$:
$\mathrm{vol}(\triangleleft^{B'}) < (\exp(3 L) / \|w\|_2) \mathrm{vol}(\triangleleft^B)$. -/
theorem cutDualMatrix_volume_real_lt {m n l : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ r c, |(A r c : ℝ)| < (2 : ℝ) ^ l)
    (hn : 1 ≤ n) (hnl : n < 2 ^ l) (hnm : n ≤ m)
    (hC0 : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k) {i j : Fin n}
    (h_min : ∀ k : Fin n,
      edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) i ≤
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) k ≤
        edgeDiffVec B (intToRealMatrix A) i j ⬝ᵥ simplexVertex B (intToRealMatrix A) j)
    (hm : 0 < initWidth B (intToRealMatrix A) i j)
    (ht1 : -1 ≤ cutExcess B (intToRealMatrix A) i j)
    (ht2 : -1 ≤ cutExcess B (intToRealMatrix A) j i) :
    MeasureTheory.volume.real (dmaSimplex (cutDualMatrix B (intToRealMatrix A) i j)
        (intToRealMatrix A)) <
      (Real.exp (3 * ((n * l : ℕ) : ℝ)) /
          ‖WithLp.toLp 2 (edgeDiffVec B (intToRealMatrix A) i j)‖) *
        MeasureTheory.volume.real (dmaSimplex B (intToRealMatrix A)) := by
  set AR := intToRealMatrix A
  have hC' := isUnit_dualMatrix_cutDualMatrix B AR hC0 hC hd hm ht1 ht2
  have hd' := dualWeights_cutDualMatrix_pos B AR hC0 hC hd h_min h_max hm ht1 ht2
  have hdetB_pos : 0 < |scaledDualDet B AR| := by
    rw [abs_pos, scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd k).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have hdetB'_pos : 0 < |scaledDualDet (cutDualMatrix B AR i j) AR| := by
    rw [abs_pos, scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd' k).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp hC').ne_zero
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hvol_pos : 0 < MeasureTheory.volume.real (dmaSimplex B AR) := by
    rw [dmaSimplex_volume_real_eq hC hd]
    exact inv_pos.mpr (mul_pos hfac_pos hdetB_pos)
  have hvol_eq : MeasureTheory.volume.real (dmaSimplex (cutDualMatrix B AR i j) AR) =
      (|scaledDualDet B AR| / |scaledDualDet (cutDualMatrix B AR i j) AR|) *
        MeasureTheory.volume.real (dmaSimplex B AR) := by
    rw [dmaSimplex_volume_real_eq hC' hd', dmaSimplex_volume_real_eq hC hd]
    field_simp [hfac_pos.ne', hdetB_pos.ne', hdetB'_pos.ne']
  have hnormw_pos : 0 < ‖WithLp.toLp 2 (edgeDiffVec B AR i j)‖ :=
    norm_edgeDiffVec_pos_of_initWidth_pos hm
  have hinv := inv_strictAnti₀ (div_pos hnormw_pos (Real.exp_pos _))
    (cutDualMatrix_scaledDet_ratio_lt_exp B A hA hn hnl hnm hC0 hC hd h_min h_max hm ht1 ht2)
  rw [inv_div, inv_div] at hinv
  rw [hvol_eq]
  exact mul_lt_mul_of_pos_right hinv hvol_pos

end Papers.arxiv_2101_00101
