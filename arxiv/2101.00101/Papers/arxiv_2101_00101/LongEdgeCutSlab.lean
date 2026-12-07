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

public import Papers.arxiv_2101_00101.Inconsistency
public import Papers.arxiv_2101_00101.LongEdgeCut

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transition Matrix, Excess Bounds, and Slab Thickness for Long-Edge Cuts

This module proves the uniform transition factorization, updated dual-weight positivity, automatic
excess bounds $-1 \le t'$, and slab-width estimates for the long-edge simplex cut from Section 3
(`Digits.`) of Leonid A. Levin's Dual Matrix Algorithm (DMA):

1. Whenever $\triangleleft^B \cap \triangleleft^o$ contains a point $z$ with $u \cdot z > 0$
   (in particular whenever $A x > \mathbf{0}$ is feasible and $B \ge \mathbf{0}$), the cut
   excesses satisfy $t'_{i,j}, t'_{j,i} \ge -1$ (`neg_one_le_cutExcess_of_mem_inter`,
   `neg_one_le_cutExcess_of_feasible`).
2. The cut transition matrix $T$ satisfying $C' = T C$ has determinant $\det T \ge 1$ and keeps
   all updated dual weights strictly positive (`isUnit_dualMatrix_cutDualMatrix`,
   `dualWeights_cutDualMatrix_pos`).
3. The cut halfspaces confine $w \cdot x$ to a slab of $w$-width $m$ (`cutSlice_slab_bounds`),
   and replacing $c_i, c_j$ by $c_i + h_{i,j}, c_j + h_{j,i}$ confines $\triangleleft^{B'}$ to a
   slab of $w$-width $3 m$ whenever $t'_{i,j}, t'_{j,i} \ge -1$ (`cutSimplex_slab_bounds`).

## Main declarations

- `Papers.«arxiv-2101.00101».initWidth_pos_of_edgeDiffVec_ne_zero`: positivity of $m$ when
  $v_j \ne v_i$.
- `Papers.«arxiv-2101.00101».cutTransitionMatrix`,
  `Papers.«arxiv-2101.00101».cutTransitionMatrix_mul_dualMatrix`,
  `Papers.«arxiv-2101.00101».cutTransitionMatrix_det_one_le`,
  `Papers.«arxiv-2101.00101».cutTransitionMatrix_det_uniform`: rank-two cut transition factor
  $C' = T C$ and its determinant.
- `Papers.«arxiv-2101.00101».isUnit_dualMatrix_cutDualMatrix`,
  `Papers.«arxiv-2101.00101».dualWeights_cutDualMatrix_pos`: invertibility of $C'$ and
  positivity of updated weights $d'$.
- `Papers.«arxiv-2101.00101».neg_one_le_cutExcess_of_mem_inter`,
  `Papers.«arxiv-2101.00101».neg_one_le_cutExcess_of_feasible`: automatic $-1 \le t'$ bounds.
- `Papers.«arxiv-2101.00101».cutSlice_slab_bounds`,
  `Papers.«arxiv-2101.00101».cutSimplex_slab_bounds`: slab thickness $m$ and $3 m$.

## Source correspondence

- `main.tex`, Section 3 (`Some Improvements`, paragraph `Digits.`,
  lines 173–183).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Basic Edge, Weight, and Excess Identities -/

/-- If `0 < initWidth B A i j`, then the edge vector `w = v_j - v_i` is nonzero. -/
theorem edgeDiffVec_ne_zero_of_initWidth_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n} (hm : 0 < initWidth B A i j) :
    edgeDiffVec B A i j ≠ 0 := by
  intro hw
  have h0 : initWidth B A i j = 0 := by
    have hnn := initWidth_nonneg B A i j
    rw [initWidth_def] at hnn ⊢
    exact le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by simp [hw]) hnn
  linarith

/-- If `0 < initWidth B A i j`, then the vertex indices `i` and `j` are distinct. -/
theorem ne_of_initWidth_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n} (hm : 0 < initWidth B A i j) : i ≠ j := by
  intro hij
  subst hij
  exact edgeDiffVec_ne_zero_of_initWidth_pos hm (edgeDiffVec_self B A i)

/-- Positivity of `‖w‖₂²` when `0 < initWidth B A i j`. -/
theorem sum_sq_edgeDiffVec_pos_of_initWidth_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n} (hm : 0 < initWidth B A i j) :
    0 < ∑ r : Fin n, edgeDiffVec B A i j r ^ 2 := by
  have hw := edgeDiffVec_ne_zero_of_initWidth_pos hm
  have hne : WithLp.toLp 2 (edgeDiffVec B A i j) ≠ 0 := fun h0 ↦ hw <| by
    ext r
    exact congrFun (congrArg WithLp.ofLp h0) r
  have hpos : 0 < ‖WithLp.toLp 2 (edgeDiffVec B A i j)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  rwa [← edgeDiffVec_dotProduct_self_eq_norm_sq, edgeDiffVec_dotProduct_self_eq_sum_sq] at hpos

private theorem isUnit_dualMatrix_initialSelector_of_initWidth_pos {m n : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (hm : 0 < initWidth B A i j) : IsUnit (dualMatrix (initialSelector n m) A) := by
  by_contra hnot
  have hdet0 : (dualMatrix (initialSelector n m) A).det = 0 := by
    by_contra hne
    exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hne))
  have hinv0 : invDualMatrix (initialSelector n m) A = 0 := by
    rw [invDualMatrix_def, Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
  have hv0 : ∀ k : Fin n, simplexVertex (initialSelector n m) A k = 0 := fun k ↦ by
    ext r
    simp [simplexVertex_apply, hinv0]
  have hw0 : initWidth B A i j = 0 := by
    refine le_antisymm ?_ (initWidth_nonneg B A i j)
    rw [initWidth_def]
    exact Finset.sup'_le _ _ fun p _ ↦ by simp [hv0]
  linarith

private theorem le_of_isUnit_dualMatrix_initialSelector {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) :
    n ≤ m := by
  by_contra hlt
  let k : Fin n := ⟨m, Nat.lt_of_not_ge hlt⟩
  have hrow : ∀ c : Fin n, dualMatrix (initialSelector n m) A k c = 0 := fun c ↦ by
    simp only [dualMatrix_apply, Matrix.mul_apply, initialSelector_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (k : ℕ) ≠ (r : ℕ) := Nat.ne_of_gt r.isLt
    simp [hne]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hC0).ne_zero
    (Matrix.det_eq_zero_of_row_eq_zero k hrow)

/-- Barycentric weight sum identity `∑ r, d_r * (C x)_r = u ⋅ x` when `C` is invertible. -/
theorem dotProduct_dualMatrix_mulVec_eq_leadingRowSum {m n : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hC : IsUnit (dualMatrix B A)) (x : Fin n → ℝ) :
    ∑ r : Fin n, dualWeights B A r * (dualMatrix B A *ᵥ x) r = leadingRowSum A ⬝ᵥ x := by
  have hdC : dualWeights B A ᵥ* dualMatrix B A = leadingRowSum A := by
    rw [dualWeights_def, Matrix.vecMul_vecMul, invDualMatrix_def,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC), Matrix.vecMul_one]
  calc
    ∑ r : Fin n, dualWeights B A r * (dualMatrix B A *ᵥ x) r
      = dualWeights B A ⬝ᵥ (dualMatrix B A *ᵥ x) := rfl
    _ = (dualWeights B A ᵥ* dualMatrix B A) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = leadingRowSum A ⬝ᵥ x := by rw [hdC]

/-- Vertex expansion `x = ∑ k, (d_k * (C x)_k) • v_k` when `C` is invertible and all
`d_k ≠ 0`. -/
theorem vector_eq_sum_simplexVertex {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) (x : Fin n → ℝ) :
    x = ∑ k : Fin n, (dualWeights B A k * (dualMatrix B A *ᵥ x) k) • simplexVertex B A k := by
  have hVC : invDualMatrix B A * dualMatrix B A = 1 := by
    rw [invDualMatrix_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, simplexVertex_apply, smul_eq_mul]
  have hterm : ∀ k : Fin n, (dualWeights B A k * (dualMatrix B A *ᵥ x) k) *
      ((dualWeights B A k)⁻¹ * invDualMatrix B A j k) =
      invDualMatrix B A j k * (dualMatrix B A *ᵥ x) k := fun k ↦ by
    have hdk := hd k
    calc (dualWeights B A k * (dualMatrix B A *ᵥ x) k) *
          ((dualWeights B A k)⁻¹ * invDualMatrix B A j k)
        = (dualWeights B A k * (dualWeights B A k)⁻¹) *
            (invDualMatrix B A j k * (dualMatrix B A *ᵥ x) k) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hdk, one_mul]
  simp_rw [hterm]
  have hmul : (invDualMatrix B A *ᵥ (dualMatrix B A *ᵥ x)) j = x j := by
    rw [Matrix.mulVec_mulVec, hVC, Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct] using hmul.symm

/-- Whenever `C^o` is invertible, `d_i ≠ 0`, `d_j ≠ 0`, and `w = v_j - v_i ≠ 0`, the initial
width `initWidth B A i j` is strictly positive. -/
theorem initWidth_pos_of_edgeDiffVec_ne_zero {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    {i j : Fin n} (hdi : dualWeights B A i ≠ 0) (hdj : dualWeights B A j ≠ 0)
    (hw : edgeDiffVec B A i j ≠ 0) :
    0 < initWidth B A i j := by
  set w := edgeDiffVec B A i j
  have hd0 : ∀ k : Fin n, dualWeights (initialSelector n m) A k = 1 := fun k ↦ by
    rw [dualWeights_initialSelector A hC0]
  have huw : leadingRowSum A ⬝ᵥ w = 0 := by
    dsimp [w]
    rw [edgeDiffVec_def, dotProduct_sub, leadingRowSum_dotProduct_simplexVertex hdj,
      leadingRowSum_dotProduct_simplexVertex hdi, sub_self]
  let c : Fin n → ℝ := fun k ↦
    dualWeights (initialSelector n m) A k * (dualMatrix (initialSelector n m) A *ᵥ w) k
  have hcsum : ∑ k : Fin n, c k = 0 := by
    dsimp [c]
    rw [dotProduct_dualMatrix_mulVec_eq_leadingRowSum hC0 w, huw]
  have hw_exp : w = ∑ k : Fin n, c k •
      (simplexVertex (initialSelector n m) A k - simplexVertex (initialSelector n m) A i) := by
    have hd0_ne : ∀ k : Fin n, dualWeights (initialSelector n m) A k ≠ 0 := fun k ↦ by
      rw [hd0 k]
      exact one_ne_zero
    have h1 := vector_eq_sum_simplexVertex hC0 hd0_ne w
    have h2 : ∑ k : Fin n, c k • simplexVertex (initialSelector n m) A i = 0 := by
      rw [← Finset.sum_smul, hcsum, zero_smul]
    calc
      w = ∑ k : Fin n, c k • simplexVertex (initialSelector n m) A k := h1
      _ = (∑ k : Fin n, c k • simplexVertex (initialSelector n m) A k) -
            ∑ k : Fin n, c k • simplexVertex (initialSelector n m) A i := by rw [h2, sub_zero]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  have hw2_pos : 0 < w ⬝ᵥ w := by
    have hne : WithLp.toLp 2 w ≠ 0 := fun h0 ↦ hw <| by
      ext r
      exact congrFun (congrArg WithLp.ofLp h0) r
    have hpos : 0 < ‖WithLp.toLp 2 w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rwa [← edgeDiffVec_dotProduct_self_eq_norm_sq] at hpos
  refine lt_of_le_of_ne (initWidth_nonneg B A i j) (fun hm0 ↦ ?_)
  have hdot0 : ∀ k : Fin n,
      w ⬝ᵥ (simplexVertex (initialSelector n m) A k -
        simplexVertex (initialSelector n m) A i) = 0 := fun k ↦ by
    have hle1 : w ⬝ᵥ (simplexVertex (initialSelector n m) A k -
        simplexVertex (initialSelector n m) A i) ≤ initWidth B A i j := by
      rw [initWidth_def]
      exact Finset.le_sup' (f := fun p : Fin n × Fin n ↦
        w ⬝ᵥ (simplexVertex (initialSelector n m) A p.1 -
          simplexVertex (initialSelector n m) A p.2)) (Finset.mem_univ (k, i))
    have hle2 : -(w ⬝ᵥ (simplexVertex (initialSelector n m) A k -
        simplexVertex (initialSelector n m) A i)) ≤ initWidth B A i j := by
      have hneg : -(w ⬝ᵥ (simplexVertex (initialSelector n m) A k -
          simplexVertex (initialSelector n m) A i)) =
          w ⬝ᵥ (simplexVertex (initialSelector n m) A i -
            simplexVertex (initialSelector n m) A k) := by
        rw [dotProduct_sub, dotProduct_sub]
        ring
      rw [hneg, initWidth_def]
      exact Finset.le_sup' (f := fun p : Fin n × Fin n ↦
        w ⬝ᵥ (simplexVertex (initialSelector n m) A p.1 -
          simplexVertex (initialSelector n m) A p.2)) (Finset.mem_univ (i, k))
    linarith [hm0]
  have hw2_zero : w ⬝ᵥ w = 0 := by
    conv_lhs =>
      rhs
      rw [hw_exp]
    rw [dotProduct_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [dotProduct_smul, smul_eq_mul, hdot0 k, mul_zero]
  linarith

private theorem dotProduct_eq_sum_dualWeights_mul {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) (w x : Fin n → ℝ) :
    w ⬝ᵥ x =
      ∑ k : Fin n, (dualWeights B A k * (dualMatrix B A *ᵥ x) k) * (w ⬝ᵥ simplexVertex B A k) := by
  conv_lhs => rw [vector_eq_sum_simplexVertex hC hd x, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [dotProduct_smul, smul_eq_mul]

private theorem vecMul_invDualMatrix_eq_dualWeights_mul_dotProduct {m n : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (w : Fin n → ℝ) {k : Fin n} (hdk : dualWeights B A k ≠ 0) :
    (w ᵥ* invDualMatrix B A) k = dualWeights B A k * (w ⬝ᵥ simplexVertex B A k) := by
  simp only [Matrix.vecMul, dotProduct, simplexVertex_apply]
  calc (∑ r : Fin n, w r * invDualMatrix B A r k)
      = ∑ r : Fin n, dualWeights B A k *
          (w r * ((dualWeights B A k)⁻¹ * invDualMatrix B A r k)) :=
        Finset.sum_congr rfl fun r _ ↦ by field_simp [hdk]
    _ = dualWeights B A k * ∑ r : Fin n, w r * ((dualWeights B A k)⁻¹ * invDualMatrix B A r k) :=
        (Finset.mul_sum _ _ _).symm

private theorem cutNormal_vecMul_invDualMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) {k : Fin n} (hdk : dualWeights B A k ≠ 0) :
    (cutNormal B A i j ᵥ* invDualMatrix B A) k = cutScale B A i j * dualWeights B A k *
        (initSupportMax B A i j - edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k) := by
  rw [cutNormal_def, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.sub_vecMul,
    Pi.sub_apply, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, ← dualWeights_def,
    vecMul_invDualMatrix_eq_dualWeights_mul_dotProduct _ hdk]
  ring

private theorem edgeDiffVec_dotProduct_simplexVertex_j {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n} (hm : initWidth B A i j ≠ 0) :
    edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j =
      initSupportMax B A i j + initWidth B A i j * cutExcess B A i j := by
  have h := cutExcess_def B A i j
  field_simp [hm] at h
  linarith

private theorem neg_edgeDiffVec_dotProduct_simplexVertex_i {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hm : initWidth B A i j ≠ 0) :
    -(edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i) =
      initSupportMax B A j i + initWidth B A i j * cutExcess B A j i := by
  have h := cutExcess_def B A j i
  rw [initWidth_swap, edgeDiffVec_swap, neg_dotProduct] at h
  field_simp [hm] at h
  linarith

/-- Expresses `w ⋅ w` in terms of the initial width `m` and cut excesses `t'_{i,j}, t'_{j,i}`:
`w ⋅ w = m * (1 + t'_{i,j} + t'_{j,i})`. -/
theorem edgeDiffVec_dotProduct_self_eq_initWidth_mul {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hm : initWidth B A i j ≠ 0) :
    edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j =
      initWidth B A i j * (1 + cutExcess B A i j + cutExcess B A j i) := by
  have hM := initSupportMax_add_swap_eq_initWidth B A i j
  have hvj := edgeDiffVec_dotProduct_simplexVertex_j B A hm
  have hvi := neg_edgeDiffVec_dotProduct_simplexVertex_i B A hm
  have hdot : edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j =
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j -
        edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i := by
    rw [edgeDiffVec_def, dotProduct_sub]
  linarith

private theorem initSupportMax_sub_edgeDiffVec_dotProduct_i {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hm : initWidth B A i j ≠ 0) :
    initSupportMax B A i j - edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i =
      initWidth B A i j * (1 + cutExcess B A j i) := by
  linarith [initSupportMax_add_swap_eq_initWidth B A i j,
    neg_edgeDiffVec_dotProduct_simplexVertex_i B A hm]

private theorem initSupportMax_swap_add_edgeDiffVec_dotProduct_j {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hm : initWidth B A i j ≠ 0) :
    initSupportMax B A j i + edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j =
      initWidth B A i j * (1 + cutExcess B A i j) := by
  linarith [initSupportMax_add_swap_eq_initWidth B A i j,
    edgeDiffVec_dotProduct_simplexVertex_j B A hm]

/-- Strict positivity `0 < 1 + t'_{i,j} + t'_{j,i}` whenever `0 < initWidth B A i j`. -/
theorem one_add_cutExcess_add_swap_pos {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n} (hm : 0 < initWidth B A i j) :
    0 < 1 + cutExcess B A i j + cutExcess B A j i := by
  have hw2_pos : 0 < edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j := by
    rw [edgeDiffVec_dotProduct_self_eq_sum_sq]
    exact sum_sq_edgeDiffVec_pos_of_initWidth_pos hm
  rw [edgeDiffVec_dotProduct_self_eq_initWidth_mul B A hm.ne'] at hw2_pos
  exact (mul_pos_iff_of_pos_left hm).mp hw2_pos

private theorem cutScale_mul_dualWeights_eq_general {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hdi : dualWeights B A i ≠ 0) (hm : 0 < initWidth B A i j) :
    cutScale B A i j * dualWeights B A i =
      max 0 (cutExcess B A i j - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) := by
  have hw2_ne := (sum_sq_edgeDiffVec_pos_of_initWidth_pos hm).ne'
  rw [cutScale_def, edgeDiffVec_dotProduct_self_eq_sum_sq]
  field_simp

private theorem cutScale_swap_mul_dualWeights_eq_general {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hdj : dualWeights B A j ≠ 0) (hm : 0 < initWidth B A i j) :
    cutScale B A j i * dualWeights B A j =
      max 0 (cutExcess B A j i - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) := by
  have hw2_ne := (sum_sq_edgeDiffVec_pos_of_initWidth_pos hm).ne'
  rw [cutScale_def, sum_sq_edgeDiffVec_swap, edgeDiffVec_dotProduct_self_eq_sum_sq]
  field_simp

/-! ### Uniform Transition Determinant and Updated Dual Weights -/

/-- Rank-two transition matrix `T` satisfying `C' = T C` for the long-edge cut on `(i, j)`. -/
noncomputable def cutTransitionMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.of fun r c ↦
    (if r = i then (cutNormal B A i j ᵥ* invDualMatrix B A) c else 0) +
    (if r = j then (cutNormal B A j i ᵥ* invDualMatrix B A) c else 0)

/-- Factorization `T * C = C'` for the long-edge cut transition matrix. -/
theorem cutTransitionMatrix_mul_dualMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    (hC : IsUnit (dualMatrix B A)) (i j : Fin n) :
    cutTransitionMatrix B A i j * dualMatrix B A = dualMatrix (cutDualMatrix B A i j) A := by
  have hVC : invDualMatrix B A * dualMatrix B A = 1 := by
    rw [invDualMatrix_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  ext r c
  rw [cutTransitionMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
    dualMatrix_cutDualMatrix_apply B A hC0 i j r c, add_assoc]
  congr 1
  simp only [Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases hri : r = i
    · subst hri
      simp only [ite_true]
      change ((cutNormal B A r j ᵥ* invDualMatrix B A) ᵥ* dualMatrix B A) c = cutNormal B A r j c
      rw [Matrix.vecMul_vecMul, hVC, Matrix.vecMul_one]
    · simp [hri]
  · by_cases hrj : r = j
    · subst hrj
      simp only [ite_true]
      change ((cutNormal B A r i ᵥ* invDualMatrix B A) ᵥ* dualMatrix B A) c = cutNormal B A r i c
      rw [Matrix.vecMul_vecMul, hVC, Matrix.vecMul_one]
    · simp [hrj]

private theorem cutTransitionMatrix_det_eq {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    (cutTransitionMatrix B A i j).det =
      (1 + (cutNormal B A i j ᵥ* invDualMatrix B A) i) *
        (1 + (cutNormal B A j i ᵥ* invDualMatrix B A) j) -
        (cutNormal B A i j ᵥ* invDualMatrix B A) j *
          (cutNormal B A j i ᵥ* invDualMatrix B A) i := by
  let P : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun r a ↦
    if a = 0 then (if r = i then 1 else 0) else (if r = j then 1 else 0)
  let Q : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun a c ↦
    if a = 0 then (cutNormal B A i j ᵥ* invDualMatrix B A) c
    else (cutNormal B A j i ᵥ* invDualMatrix B A) c
  have hPQ : cutTransitionMatrix B A i j = 1 + P * Q := by
    ext r c
    simp [cutTransitionMatrix, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hPQ, Matrix.det_one_add_mul_comm P Q, Matrix.det_fin_two]
  simp [P, Q, Matrix.mul_apply]

private theorem cutTransitionMatrix_det_expanded {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hdi : dualWeights B A i ≠ 0) (hdj : dualWeights B A j ≠ 0)
    (hm : 0 < initWidth B A i j) :
    (cutTransitionMatrix B A i j).det =
      1 +
        (max 0 (cutExcess B A i j - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j)) *
          (initSupportMax B A i j - edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i) +
        (max 0 (cutExcess B A j i - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j)) *
          (initSupportMax B A j i + edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j) +
        (max 0 (cutExcess B A i j - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j)) *
          (max 0 (cutExcess B A j i - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j)) *
          (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) * initWidth B A i j := by
  set w := edgeDiffVec B A i j
  set w2 := w ⬝ᵥ w
  set v := simplexVertex B A
  set m_w := initWidth B A i j
  set M1 := initSupportMax B A i j
  set M2 := initSupportMax B A j i
  set t1 := cutExcess B A i j
  set t2 := cutExcess B A j i
  set τ1 := max 0 (t1 - 1) / w2
  set τ2 := max 0 (t2 - 1) / w2
  have ht1_mul := cutScale_mul_dualWeights_eq_general B A hdi hm
  have ht2_mul := cutScale_swap_mul_dualWeights_eq_general B A hdj hm
  have h1 : (cutNormal B A i j ᵥ* invDualMatrix B A) i = τ1 * (M1 - w ⬝ᵥ v i) := by
    rw [cutNormal_vecMul_invDualMatrix B A i j hdi, ht1_mul]
  have h4 : (cutNormal B A j i ᵥ* invDualMatrix B A) j = τ2 * (M2 + w ⬝ᵥ v j) := by
    have hsw : edgeDiffVec B A j i ⬝ᵥ v j = -(w ⬝ᵥ v j) := by
      dsimp [w]
      rw [edgeDiffVec_swap, neg_dotProduct]
    rw [cutNormal_vecMul_invDualMatrix B A j i hdj, hsw, sub_neg_eq_add, ht2_mul]
  have h2 : (cutNormal B A i j ᵥ* invDualMatrix B A) j =
      τ1 * (dualWeights B A j / dualWeights B A i) * (-(m_w * t1)) := by
    rw [cutNormal_vecMul_invDualMatrix B A i j hdj]
    have hdiff : M1 - w ⬝ᵥ v j = -(m_w * t1) := by
      linarith [edgeDiffVec_dotProduct_simplexVertex_j B A hm.ne']
    rw [hdiff]
    dsimp [τ1, w2, w, m_w, t1]
    rw [← ht1_mul]
    field_simp
  have h3 : (cutNormal B A j i ᵥ* invDualMatrix B A) i =
      τ2 * (dualWeights B A i / dualWeights B A j) * (-(m_w * t2)) := by
    rw [cutNormal_vecMul_invDualMatrix B A j i hdi, edgeDiffVec_swap, neg_dotProduct]
    have hdiff : M2 - -(w ⬝ᵥ v i) = -(m_w * t2) := by
      linarith [neg_edgeDiffVec_dotProduct_simplexVertex_i B A hm.ne']
    rw [hdiff]
    dsimp [τ2, w2, w, m_w, t2]
    rw [← ht2_mul]
    field_simp
  rw [cutTransitionMatrix_det_eq B A i j, h1, h2, h3, h4]
  have hcross : (τ1 * (dualWeights B A j / dualWeights B A i) * (-(m_w * t1))) *
      (τ2 * (dualWeights B A i / dualWeights B A j) * (-(m_w * t2))) =
      τ1 * τ2 * m_w ^ 2 * t1 * t2 := by field_simp
  have hprod : (M1 - w ⬝ᵥ v i) * (M2 + w ⬝ᵥ v j) - m_w ^ 2 * t1 * t2 = w2 * m_w := by
    dsimp [M1, M2, w, v, m_w, t1, t2, w2]
    rw [initSupportMax_sub_edgeDiffVec_dotProduct_i B A hm.ne',
      initSupportMax_swap_add_edgeDiffVec_dotProduct_j B A hm.ne',
      edgeDiffVec_dotProduct_self_eq_initWidth_mul B A hm.ne']
    ring
  rw [hcross]
  linear_combination τ1 * τ2 * hprod

/-- Lower bound `1 ≤ det T` for the long-edge cut transition matrix when
`t'_{i,j}, t'_{j,i} ≥ -1`. -/
theorem cutTransitionMatrix_det_one_le {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hdi : dualWeights B A i ≠ 0) (hdj : dualWeights B A j ≠ 0) (hm : 0 < initWidth B A i j)
    (ht1 : -1 ≤ cutExcess B A i j) (ht2 : -1 ≤ cutExcess B A j i) :
    1 ≤ (cutTransitionMatrix B A i j).det := by
  rw [cutTransitionMatrix_det_expanded B A hdi hdj hm,
    initSupportMax_sub_edgeDiffVec_dotProduct_i B A hm.ne',
    initSupportMax_swap_add_edgeDiffVec_dotProduct_j B A hm.ne']
  have hw2 := edgeDiffVec_dotProduct_self_nonneg B A i j
  have h1p : 0 ≤ 1 + cutExcess B A i j := by linarith
  have h2p : 0 ≤ 1 + cutExcess B A j i := by linarith
  have ha : 0 ≤ (max 0 (cutExcess B A i j - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j)) *
      (initWidth B A i j * (1 + cutExcess B A j i)) := by positivity
  have hb : 0 ≤ (max 0 (cutExcess B A j i - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j)) *
      (initWidth B A i j * (1 + cutExcess B A i j)) := by positivity
  have hc : 0 ≤ (max 0 (cutExcess B A i j - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j)) *
      (max 0 (cutExcess B A j i - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j)) *
      (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) * initWidth B A i j := by positivity
  linarith

/-- Closed-form expression for `det T` in terms of `t'_{i,j}` and `t'_{j,i}`. -/
theorem cutTransitionMatrix_det_uniform {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n}
    (hdi : dualWeights B A i ≠ 0) (hdj : dualWeights B A j ≠ 0) (hm : 0 < initWidth B A i j) :
    (cutTransitionMatrix B A i j).det =
      (1 + cutExcess B A i j + cutExcess B A j i +
          max 0 (cutExcess B A i j - 1) * (1 + cutExcess B A j i) +
          max 0 (cutExcess B A j i - 1) * (1 + cutExcess B A i j) +
          max 0 (cutExcess B A i j - 1) * max 0 (cutExcess B A j i - 1)) /
        (1 + cutExcess B A i j + cutExcess B A j i) := by
  have h1t := (one_add_cutExcess_add_swap_pos B A hm).ne'
  rw [cutTransitionMatrix_det_expanded B A hdi hdj hm,
    initSupportMax_sub_edgeDiffVec_dotProduct_i B A hm.ne',
    initSupportMax_swap_add_edgeDiffVec_dotProduct_j B A hm.ne',
    edgeDiffVec_dotProduct_self_eq_initWidth_mul B A hm.ne']
  field_simp [hm.ne', h1t]

/-- Exact formula for updated dual weights `d'_k` after a long-edge cut. -/
theorem dualWeights_cutDualMatrix_eq {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    (hC : IsUnit (dualMatrix B A)) {i j : Fin n} (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (hm : 0 < initWidth B A i j) (ht1 : -1 ≤ cutExcess B A i j) (ht2 : -1 ≤ cutExcess B A j i)
    (k : Fin n) :
    dualWeights (cutDualMatrix B A i j) A k =
      dualWeights B A k *
        (1 + max 0 (cutExcess B A i j - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) *
            (edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k -
              edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i) +
          max 0 (cutExcess B A j i - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) *
            (edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j -
              edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)) /
        (cutTransitionMatrix B A i j).det := by
  set w := edgeDiffVec B A i j
  set w2 := w ⬝ᵥ w
  set v := simplexVertex B A
  set τ1 := max 0 (cutExcess B A i j - 1) / w2
  set τ2 := max 0 (cutExcess B A j i - 1) / w2
  set detT := (cutTransitionMatrix B A i j).det
  have hdetTrans_pos : 0 < detT := by
    linarith [cutTransitionMatrix_det_one_le B A (hd i).ne' (hd j).ne' hm ht1 ht2]
  have hdetTrans_ne : detT ≠ 0 := hdetTrans_pos.ne'
  set dTilde : Fin n → ℝ := fun r ↦
    dualWeights B A r * (1 + τ1 * (w ⬝ᵥ v r - w ⬝ᵥ v i) + τ2 * (w ⬝ᵥ v j - w ⬝ᵥ v r)) / detT
  have hdTilde_trans : dTilde ᵥ* cutTransitionMatrix B A i j = dualWeights B A := by
    ext r
    have hsplit : (dTilde ᵥ* cutTransitionMatrix B A i j) r =
        dTilde r + dTilde i * (cutNormal B A i j ᵥ* invDualMatrix B A) r +
          dTilde j * (cutNormal B A j i ᵥ* invDualMatrix B A) r := by
      rw [cutTransitionMatrix, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
      change dTilde r + (∑ c : Fin n, dTilde c *
        ((if c = i then (cutNormal B A i j ᵥ* invDualMatrix B A) r else 0) +
          (if c = j then (cutNormal B A j i ᵥ* invDualMatrix B A) r else 0))) = _
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsplit, cutNormal_vecMul_invDualMatrix B A i j (hd r).ne',
      cutNormal_vecMul_invDualMatrix B A j i (hd r).ne']
    have ht1_mul := cutScale_mul_dualWeights_eq_general B A (hd i).ne' hm
    have ht2_mul := cutScale_swap_mul_dualWeights_eq_general B A (hd j).ne' hm
    have hw2_def : w2 = w ⬝ᵥ v j - w ⬝ᵥ v i := by
      dsimp [w2, w]
      rw [edgeDiffVec_def, dotProduct_sub]
    have hdi_val : dTilde i = dualWeights B A i * (1 + τ2 * w2) / detT := by
      simp only [dTilde, sub_self, mul_zero, add_zero, ← hw2_def]
    have hdj_val : dTilde j = dualWeights B A j * (1 + τ1 * w2) / detT := by
      simp only [dTilde, sub_self, mul_zero, add_zero, ← hw2_def]
    rw [hdi_val, hdj_val]
    have hM_sum := initSupportMax_add_swap_eq_initWidth B A i j
    have hdetT := cutTransitionMatrix_det_expanded B A (hd i).ne' (hd j).ne' hm
    have hterm_i : dualWeights B A i * (1 + τ2 * w2) / detT *
        (cutScale B A i j * dualWeights B A r * (initSupportMax B A i j - w ⬝ᵥ v r)) =
        dualWeights B A r * τ1 * (1 + τ2 * w2) * (initSupportMax B A i j - w ⬝ᵥ v r) / detT := by
      calc _ = dualWeights B A r * (cutScale B A i j * dualWeights B A i) * (1 + τ2 * w2) *
              (initSupportMax B A i j - w ⬝ᵥ v r) / detT := by ring
        _ = _ := by rw [ht1_mul]
    have hterm_j : dualWeights B A j * (1 + τ1 * w2) / detT *
        (cutScale B A j i * dualWeights B A r *
          (initSupportMax B A j i - edgeDiffVec B A j i ⬝ᵥ v r)) =
        dualWeights B A r * τ2 * (1 + τ1 * w2) * (initSupportMax B A j i + w ⬝ᵥ v r) / detT := by
      have hsw : edgeDiffVec B A j i ⬝ᵥ v r = -(w ⬝ᵥ v r) := by
        dsimp [w]
        rw [edgeDiffVec_swap, neg_dotProduct]
      rw [hsw]
      calc _ = dualWeights B A r * (cutScale B A j i * dualWeights B A j) * (1 + τ1 * w2) *
              (initSupportMax B A j i + w ⬝ᵥ v r) / detT := by ring
        _ = _ := by rw [ht2_mul]
    rw [hterm_i, hterm_j]
    dsimp [dTilde]
    rw [← add_div, ← add_div, div_eq_iff hdetTrans_ne]
    dsimp [detT]
    rw [hdetT, ← hM_sum]
    dsimp [w, w2, v, τ1, τ2]
    ring
  have hTrans_unit : IsUnit (cutTransitionMatrix B A i j) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdetTrans_ne)
  have hC'_unit : IsUnit (dualMatrix (cutDualMatrix B A i j) A) := by
    rw [← cutTransitionMatrix_mul_dualMatrix B A hC0 hC i j]
    exact hTrans_unit.mul hC
  have hdetC'_ne := ((Matrix.isUnit_iff_isUnit_det _).mp hC'_unit).ne_zero
  have hd_eq : dualWeights (cutDualMatrix B A i j) A = dTilde := by
    have h1 : dTilde ᵥ* dualMatrix (cutDualMatrix B A i j) A = leadingRowSum A := by
      rw [← cutTransitionMatrix_mul_dualMatrix B A hC0 hC i j, ← Matrix.vecMul_vecMul,
        hdTilde_trans, dualWeights_def, Matrix.vecMul_vecMul, invDualMatrix_def,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC), Matrix.vecMul_one]
    rw [dualWeights_def, ← h1, Matrix.vecMul_vecMul, invDualMatrix_def,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdetC'_ne), Matrix.vecMul_one]
  exact congrFun hd_eq k

/-- The updated dual matrix $C' = B' A$ remains invertible whenever $C^o$, $C$ are invertible,
$d > \mathbf{0}$, $m > 0$, and $t'_{i,j}, t'_{j,i} \ge -1$. -/
theorem isUnit_dualMatrix_cutDualMatrix {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    (hC : IsUnit (dualMatrix B A)) {i j : Fin n} (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (hm : 0 < initWidth B A i j) (ht1 : -1 ≤ cutExcess B A i j) (ht2 : -1 ≤ cutExcess B A j i) :
    IsUnit (dualMatrix (cutDualMatrix B A i j) A) := by
  have hdet_ge1 := cutTransitionMatrix_det_one_le B A (hd i).ne' (hd j).ne' hm ht1 ht2
  have hTrans_unit : IsUnit (cutTransitionMatrix B A i j) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ (by linarith))
  rw [← cutTransitionMatrix_mul_dualMatrix B A hC0 hC i j]
  exact hTrans_unit.mul hC

/-- Every dual weight $d'_k$ after a long-edge cut remains strictly positive across all regimes
$t'_{i,j}, t'_{j,i} \ge -1$. -/
theorem dualWeights_cutDualMatrix_pos {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hC0 : IsUnit (dualMatrix (initialSelector n m) A))
    (hC : IsUnit (dualMatrix B A)) {i j : Fin n} (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (h_min : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j)
    (hm : 0 < initWidth B A i j) (ht1 : -1 ≤ cutExcess B A i j) (ht2 : -1 ≤ cutExcess B A j i)
    (k : Fin n) : 0 < dualWeights (cutDualMatrix B A i j) A k := by
  rw [dualWeights_cutDualMatrix_eq B A hC0 hC hd hm ht1 ht2 k]
  have hdet_pos : 0 < (cutTransitionMatrix B A i j).det := by
    linarith [cutTransitionMatrix_det_one_le B A (hd i).ne' (hd j).ne' hm ht1 ht2]
  have hw2 := edgeDiffVec_dotProduct_self_nonneg B A i j
  have hτ1 : 0 ≤ max 0 (cutExcess B A i j - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) :=
    div_nonneg (le_max_left 0 _) hw2
  have hτ2 : 0 ≤ max 0 (cutExcess B A j i - 1) / (edgeDiffVec B A i j ⬝ᵥ edgeDiffVec B A i j) :=
    div_nonneg (le_max_left 0 _) hw2
  have h1 := h_min k
  have h2 := h_max k
  exact div_pos (mul_pos (hd k) (by nlinarith)) hdet_pos

/-! ### Automatic $-1 \le t'$ Bounds and Slab Width Theorems -/

private theorem neg_one_le_cutExcess_left {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j)
    (hm : 0 < initWidth B A i j)
    (hz : ∃ z ∈ dmaSimplex B A ∩ dmaSimplex (initialSelector n m) A, 0 < leadingRowSum A ⬝ᵥ z) :
    -1 ≤ cutExcess B A i j := by
  have hC0 := isUnit_dualMatrix_initialSelector_of_initWidth_pos hm
  rcases hz with ⟨z, ⟨hzB, hz0⟩, hsz⟩
  rw [mem_dmaSimplex_iff] at hzB hz0
  have hd0 : ∀ k : Fin n, dualWeights (initialSelector n m) A k = 1 := fun k ↦ by
    rw [dualWeights_initialSelector A hC0]
  let β : Fin n → ℝ := fun k ↦
    dualWeights (initialSelector n m) A k * (dualMatrix (initialSelector n m) A *ᵥ z) k
  have hβ_nonneg : ∀ k : Fin n, 0 ≤ β k := fun k ↦ by
    dsimp [β]
    rw [hd0 k, one_mul]
    exact hz0.1 k
  have hβ_sum := dotProduct_dualMatrix_mulVec_eq_leadingRowSum hC0 z
  have hM' : initSupportMax B A j i = initWidth B A i j - initSupportMax B A i j := by
    linarith [initSupportMax_add_swap_eq_initWidth B A i j]
  have hlower_z : (initSupportMax B A i j - initWidth B A i j) * (leadingRowSum A ⬝ᵥ z) ≤
      edgeDiffVec B A i j ⬝ᵥ z := by
    have hd0_ne : ∀ k : Fin n, dualWeights (initialSelector n m) A k ≠ 0 := fun k ↦ by
      rw [hd0 k]
      exact one_ne_zero
    have hdot := dotProduct_eq_sum_dualWeights_mul hC0 hd0_ne (edgeDiffVec B A j i) z
    have hle : edgeDiffVec B A j i ⬝ᵥ z ≤ initSupportMax B A j i * (leadingRowSum A ⬝ᵥ z) := by
      rw [hdot, ← hβ_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm (initSupportMax B A j i) (β k)]
      exact mul_le_mul_of_nonneg_left
        (dotProduct_initial_simplexVertex_le_initSupportMax B A j i k) (hβ_nonneg k)
    rw [edgeDiffVec_swap, neg_dotProduct, hM'] at hle
    linarith
  let α : Fin n → ℝ := fun k ↦ dualWeights B A k * (dualMatrix B A *ᵥ z) k
  have hα_nonneg : ∀ k : Fin n, 0 ≤ α k := fun k ↦ mul_nonneg (hd k).le (hzB.1 k)
  have hα_sum := dotProduct_dualMatrix_mulVec_eq_leadingRowSum hC z
  have hupper_z : edgeDiffVec B A i j ⬝ᵥ z ≤
      (edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j) * (leadingRowSum A ⬝ᵥ z) := by
    have hdot := dotProduct_eq_sum_dualWeights_mul hC (fun k ↦ (hd k).ne') (edgeDiffVec B A i j) z
    rw [hdot, ← hα_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm (edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j) (α k)]
    exact mul_le_mul_of_nonneg_left (h_max k) (hα_nonneg k)
  have hpt_le := le_of_mul_le_mul_right (hlower_z.trans hupper_z) hsz
  rw [cutExcess_def, le_div_iff₀ hm]
  linarith

/-- Whenever $\triangleleft^B \cap \triangleleft^o$ contains a point $z$ with $u \cdot z > 0$,
the cut excesses along $(v_i, v_j)$ and $(v_j, v_i)$ automatically satisfy
$-1 \le t'_{i,j}$ and $-1 \le t'_{j,i}$. -/
theorem neg_one_le_cutExcess_of_mem_inter {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n} (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (h_min : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j)
    (hm : 0 < initWidth B A i j)
    (hz : ∃ z ∈ dmaSimplex B A ∩ dmaSimplex (initialSelector n m) A,
      0 < leadingRowSum A ⬝ᵥ z) :
    -1 ≤ cutExcess B A i j ∧ -1 ≤ cutExcess B A j i := by
  refine ⟨neg_one_le_cutExcess_left hC hd h_max hm hz, ?_⟩
  have h_max_swap : ∀ k : Fin n,
      edgeDiffVec B A j i ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A j i ⬝ᵥ simplexVertex B A i :=
    fun k ↦ by
      rw [edgeDiffVec_swap, neg_dotProduct, neg_dotProduct]
      exact neg_le_neg (h_min k)
  exact neg_one_le_cutExcess_left hC hd h_max_swap (by rwa [initWidth_swap]) hz

/-- When $A x > \mathbf{0}$ is feasible, $B \ge \mathbf{0}$ entrywise, $C^o$ and $C$ are
invertible, and $d > \mathbf{0}$, scaling a feasible solution to $u \cdot z = 1$ puts
$z \in \triangleleft^B \cap \triangleleft^o$, so $-1 \le t'_{i,j}$ and $-1 \le t'_{j,i}$
hold automatically. -/
theorem neg_one_le_cutExcess_of_feasible {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (hB : ∀ r c, 0 ≤ B r c)
    (hC : IsUnit (dualMatrix B A)) (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (h_min : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j)
    (hm : 0 < initWidth B A i j)
    (hfeas : ∃ x : Fin n → ℝ, ∀ r : Fin m, 0 < (A *ᵥ x) r) :
    -1 ≤ cutExcess B A i j ∧ -1 ≤ cutExcess B A j i := by
  rcases hfeas with ⟨x, hx⟩
  have hnm : n ≤ m := le_of_isUnit_dualMatrix_initialSelector hC0
  have hux_pos : 0 < leadingRowSum A ⬝ᵥ x := by
    rw [leadingRowSum_eq_sum hnm, sum_dotProduct]
    exact Finset.sum_pos (fun k _ ↦ hx (Fin.castLE hnm k)) ⟨i, Finset.mem_univ i⟩
  let s : ℝ := leadingRowSum A ⬝ᵥ x
  let z : Fin n → ℝ := s⁻¹ • x
  have hsz : leadingRowSum A ⬝ᵥ z = 1 := by
    rw [dotProduct_smul, smul_eq_mul]
    change s⁻¹ * s = 1
    exact inv_mul_cancel₀ hux_pos.ne'
  have hAz : ∀ r : Fin m, 0 < (A *ᵥ z) r := fun r ↦ by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hux_pos) (hx r)
  have hzB : z ∈ dmaSimplex B A := by
    rw [mem_dmaSimplex_iff]
    refine ⟨fun k ↦ ?_, le_of_eq hsz⟩
    rw [dualMatrix_def, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hB k r) (hAz r).le
  have hz0 : z ∈ dmaSimplex (initialSelector n m) A := by
    rw [mem_dmaSimplex_iff]
    refine ⟨fun k ↦ ?_, le_of_eq hsz⟩
    rw [dualMatrix_def, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (initialSelector_nonneg n m k r) (hAz r).le
  have hsz_pos : 0 < leadingRowSum A ⬝ᵥ z := by
    rw [hsz]
    norm_num
  exact neg_one_le_cutExcess_of_mem_inter hC hd h_min h_max hm ⟨z, ⟨hzB, hz0⟩, hsz_pos⟩

/-- The cut halfspaces $h_{i,j} \cdot x \ge 0$ and $h_{j,i} \cdot x \ge 0$ carve out a slab of
$w$-width $m$ (geometric thickness $m / \|w\|_2$) enclosing $\triangleleft^o$. -/
theorem cutSlice_slab_bounds {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (hm : 0 < initWidth B A i j) (hdi : 0 < dualWeights B A i) (hdj : 0 < dualWeights B A j)
    (ht1 : 1 < cutExcess B A i j) (ht2 : 1 < cutExcess B A j i)
    {x : Fin n → ℝ} (hx1 : 0 ≤ cutNormal B A i j ⬝ᵥ x) (hx2 : 0 ≤ cutNormal B A j i ⬝ᵥ x) :
    (initSupportMax B A i j - initWidth B A i j) * (leadingRowSum A ⬝ᵥ x) ≤
        edgeDiffVec B A i j ⬝ᵥ x ∧
      edgeDiffVec B A i j ⬝ᵥ x ≤ initSupportMax B A i j * (leadingRowSum A ⬝ᵥ x) := by
  have hw2_pos := sum_sq_edgeDiffVec_pos_of_initWidth_pos hm
  have ht1_pos : 0 < cutScale B A i j := by
    rw [cutScale_def, max_eq_right (by linarith)]
    exact div_pos (by linarith) (mul_pos hw2_pos hdi)
  have ht2_pos : 0 < cutScale B A j i := by
    rw [cutScale_def, max_eq_right (by linarith), sum_sq_edgeDiffVec_swap,
      edgeDiffVec_dotProduct_self_eq_sum_sq]
    exact div_pos (by linarith) (mul_pos hw2_pos hdj)
  have hupper : edgeDiffVec B A i j ⬝ᵥ x ≤ initSupportMax B A i j * (leadingRowSum A ⬝ᵥ x) := by
    rw [cutNormal_def, smul_dotProduct, smul_eq_mul, sub_dotProduct, smul_dotProduct,
      smul_eq_mul] at hx1
    linarith [nonneg_of_mul_nonneg_right hx1 ht1_pos]
  have hlower : (initSupportMax B A i j - initWidth B A i j) * (leadingRowSum A ⬝ᵥ x) ≤
      edgeDiffVec B A i j ⬝ᵥ x := by
    rw [cutNormal_def, smul_dotProduct, smul_eq_mul, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, edgeDiffVec_swap, neg_dotProduct, sub_neg_eq_add] at hx2
    have hnonneg := nonneg_of_mul_nonneg_right hx2 ht2_pos
    have hM' : initSupportMax B A j i = -(initSupportMax B A i j - initWidth B A i j) := by
      linarith [initSupportMax_add_swap_eq_initWidth B A i j]
    rw [hM'] at hnonneg
    linarith
  exact ⟨hlower, hupper⟩

private theorem cutDualMatrix_swap {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    cutDualMatrix B A j i = cutDualMatrix B A i j := by
  ext r c
  simp only [cutDualMatrix_apply]
  ring

private theorem cutSimplex_slab_upper {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (h_min : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j)
    (hm : 0 < initWidth B A i j)
    (ht1 : -1 ≤ cutExcess B A i j) (ht2 : -1 ≤ cutExcess B A j i)
    {x : Fin n → ℝ} (hx : x ∈ dmaSimplex (cutDualMatrix B A i j) A) :
    edgeDiffVec B A i j ⬝ᵥ x ≤
      (initSupportMax B A i j + initWidth B A i j) * (leadingRowSum A ⬝ᵥ x) := by
  rw [mem_dmaSimplex_iff] at hx
  have hij := ne_of_initWidth_pos hm
  set w := edgeDiffVec B A i j
  set v := simplexVertex B A
  set m_w := initWidth B A i j
  set M := initSupportMax B A i j
  have hw2_pos : 0 < w ⬝ᵥ w := by
    rw [edgeDiffVec_dotProduct_self_eq_sum_sq]
    exact sum_sq_edgeDiffVec_pos_of_initWidth_pos hm
  have hC'_unit := isUnit_dualMatrix_cutDualMatrix B A hC0 hC hd hm ht1 ht2
  have hd'_pos := dualWeights_cutDualMatrix_pos B A hC0 hC hd h_min h_max hm ht1 ht2
  set s : ℝ := leadingRowSum A ⬝ᵥ x
  have hs_nonneg : 0 ≤ s := by
    change 0 ≤ leadingRowSum A ⬝ᵥ x
    rw [← dotProduct_dualMatrix_mulVec_eq_leadingRowSum hC'_unit x]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hd'_pos r).le (hx.1 r)
  let α : Fin n → ℝ := fun r ↦ dualWeights B A r * (dualMatrix B A *ᵥ x) r
  have hα_sum := dotProduct_dualMatrix_mulVec_eq_leadingRowSum hC x
  have hwx := dotProduct_eq_sum_dualWeights_mul hC (fun r ↦ (hd r).ne') w x
  have hrow_eq : ∀ r : Fin n, (dualMatrix (cutDualMatrix B A i j) A *ᵥ x) r =
      (dualMatrix B A *ᵥ x) r + (if r = i then cutNormal B A i j ⬝ᵥ x else 0) +
        (if r = j then cutNormal B A j i ⬝ᵥ x else 0) := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, dualMatrix_cutDualMatrix_apply B A hC0 i j r,
      add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      split_ifs
      · simp
      · simp
    · split_ifs
      · simp
      · simp
  have hα_nonneg : ∀ r : Fin n, r ≠ i → r ≠ j → 0 ≤ α r := fun r hri hrj ↦ by
    have hr := hx.1 r
    rw [hrow_eq r, ite_eq_right_iff.mpr (fun h ↦ False.elim (hri h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hrj h)), add_zero, add_zero] at hr
    exact mul_nonneg (hd r).le hr
  have hdiff_le : w ⬝ᵥ x - (w ⬝ᵥ v j) * s ≤ -(α i * (w ⬝ᵥ w)) := by
    have hdiff_sum : w ⬝ᵥ x - (w ⬝ᵥ v j) * s = ∑ r : Fin n, α r * (w ⬝ᵥ v r - w ⬝ᵥ v j) := by
      dsimp [s, α, v]
      rw [hwx, ← hα_sum, mul_comm _ (∑ r : Fin n, _), Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hdiff_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∑ r ∈ Finset.univ.erase i, α r * (w ⬝ᵥ v r - w ⬝ᵥ v j) ≤ 0 := by
      refine Finset.sum_nonpos fun r hr ↦ ?_
      have hri := (Finset.mem_erase.mp hr).1
      by_cases hrj : r = j
      · subst hrj
        simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hα_nonneg r hri hrj) (sub_nonpos.mpr (h_max r))
    have hwi : w ⬝ᵥ v i - w ⬝ᵥ v j = -(w ⬝ᵥ w) := by
      dsimp [w]
      rw [edgeDiffVec_def, dotProduct_sub]
      ring
    rw [hwi, mul_neg]
    linarith
  have hvj := edgeDiffVec_dotProduct_simplexVertex_j B A hm.ne'
  by_cases ht1_le : cutExcess B A i j ≤ 1
  · have hcut0 : cutScale B A i j = 0 := by
      rw [cutScale_def, max_eq_left (by linarith), zero_div]
    have hnorm0 : cutNormal B A i j ⬝ᵥ x = 0 := by
      rw [cutNormal_def, hcut0, zero_smul, zero_dotProduct]
    have hCi : 0 ≤ (dualMatrix B A *ᵥ x) i := by
      have hi := hx.1 i
      rw [hrow_eq i, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), hnorm0, add_zero, add_zero] at hi
      exact hi
    have hvj_le : w ⬝ᵥ v j ≤ M + m_w := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hvj_le hs_nonneg,
      mul_nonneg (mul_nonneg (hd i).le hCi) hw2_pos.le]
  · push Not at ht1_le
    have hi_cut : 0 ≤ (dualMatrix B A *ᵥ x) i + cutNormal B A i j ⬝ᵥ x := by
      have hi := hx.1 i
      rw [hrow_eq i, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), add_zero] at hi
      exact hi
    have hscale_eq :
        cutScale B A i j * dualWeights B A i = (cutExcess B A i j - 1) / (w ⬝ᵥ w) := by
      rw [cutScale_mul_dualWeights_eq_general B A (hd i).ne' hm, max_eq_right (by linarith)]
    have hmul_i : dualWeights B A i * (cutNormal B A i j ⬝ᵥ x) =
        ((cutExcess B A i j - 1) / (w ⬝ᵥ w)) * (M * s - w ⬝ᵥ x) := by
      rw [cutNormal_def, smul_dotProduct, smul_eq_mul, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, ← mul_assoc, mul_comm (dualWeights B A i), hscale_eq]
    have hdi_mul : 0 ≤ α i + dualWeights B A i * (cutNormal B A i j ⬝ᵥ x) := by
      have hprod := mul_nonneg (hd i).le hi_cut
      dsimp [α]
      linarith
    rw [hmul_i] at hdi_mul
    have hw2_mul : 0 ≤ α i * (w ⬝ᵥ w) + (cutExcess B A i j - 1) * (M * s - w ⬝ᵥ x) := by
      have h := mul_nonneg hdi_mul hw2_pos.le
      have hsimp : ((cutExcess B A i j - 1) / (w ⬝ᵥ w)) * (M * s - w ⬝ᵥ x) * (w ⬝ᵥ w) =
          (cutExcess B A i j - 1) * (M * s - w ⬝ᵥ x) := by field_simp [hw2_pos.ne']
      linarith
    exact le_of_mul_le_mul_left (by nlinarith : cutExcess B A i j * (w ⬝ᵥ x) ≤
      cutExcess B A i j * ((M + m_w) * s)) (by linarith)

/-- Whenever $t'_{i,j}, t'_{j,i} \ge -1$ (for instance whenever $\triangleleft^B \cap
\triangleleft^o$ has a point with $u \cdot z > 0$), every point $x \in \triangleleft^{B'}$
lies in a slab of $w$-width $3 m$ (geometric thickness $3 m / \|w\|_2$) around
$\triangleleft^o$. -/
theorem cutSimplex_slab_bounds {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (hC0 : IsUnit (dualMatrix (initialSelector n m) A)) (hC : IsUnit (dualMatrix B A))
    (hd : ∀ k : Fin n, 0 < dualWeights B A k)
    (h_min : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A i ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k)
    (h_max : ∀ k : Fin n,
      edgeDiffVec B A i j ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A i j ⬝ᵥ simplexVertex B A j)
    (hm : 0 < initWidth B A i j)
    (ht1 : -1 ≤ cutExcess B A i j) (ht2 : -1 ≤ cutExcess B A j i)
    {x : Fin n → ℝ} (hx : x ∈ dmaSimplex (cutDualMatrix B A i j) A) :
    (initSupportMax B A i j - 2 * initWidth B A i j) * (leadingRowSum A ⬝ᵥ x) ≤
        edgeDiffVec B A i j ⬝ᵥ x ∧
      edgeDiffVec B A i j ⬝ᵥ x ≤
        (initSupportMax B A i j + initWidth B A i j) * (leadingRowSum A ⬝ᵥ x) := by
  have hupper := cutSimplex_slab_upper hC0 hC hd h_min h_max hm ht1 ht2 hx
  have h_min' : ∀ k : Fin n,
      edgeDiffVec B A j i ⬝ᵥ simplexVertex B A j ≤ edgeDiffVec B A j i ⬝ᵥ simplexVertex B A k :=
    fun k ↦ by
      rw [edgeDiffVec_swap, neg_dotProduct, neg_dotProduct]
      exact neg_le_neg (h_max k)
  have h_max' : ∀ k : Fin n,
      edgeDiffVec B A j i ⬝ᵥ simplexVertex B A k ≤ edgeDiffVec B A j i ⬝ᵥ simplexVertex B A i :=
    fun k ↦ by
      rw [edgeDiffVec_swap, neg_dotProduct, neg_dotProduct]
      exact neg_le_neg (h_min k)
  have hupper' := cutSimplex_slab_upper hC0 hC hd h_min' h_max' (by rwa [initWidth_swap])
    ht2 ht1 (by rwa [cutDualMatrix_swap])
  rw [edgeDiffVec_swap, neg_dotProduct, initWidth_swap] at hupper'
  have hM' : initSupportMax B A j i + initWidth B A i j =
      -(initSupportMax B A i j - 2 * initWidth B A i j) := by
    linarith [initSupportMax_add_swap_eq_initWidth B A i j]
  rw [hM'] at hupper'
  exact ⟨by linarith, hupper⟩

end Papers.arxiv_2101_00101
