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

public import Papers.arxiv_2101_04807.SubmatrixSingularValue

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Error Bound for Augmented Basis Pursuit via Submatrix Singular Values

Formalization of Section 4.1 (``, `\eqref{error}`, and Remark `\eqref{eq}`) of
Ziyang Yuan, Hui Zhang, and Hongxia Wang,
*Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence* (`arXiv:2101.04807v2`,
`docsiamart.tex`), proving the Schöpfer–Lorenz global linear Bregman
error bound using only standard Lean axioms via polyhedral normal-cone Farkas duality and
Carathéodory active-column reduction.

## Main declarations

- **KKT optimality & Bregman error bounds (``, `\eqref{eq}`)**:
  - `Papers.arxiv_2101_04807.inner_toEuclideanLin_transpose_eq`,
    `Papers.arxiv_2101_04807.isBpSolution_of_mem_hilbertSubdiff_range_transpose`,
    `Papers.arxiv_2101_04807.exists_transpose_mem_hilbertSubdiff_of_isBpSolution`,
    `Papers.arxiv_2101_04807.bregmanDist_bpObjective_le_errorBound_of_xHat`,
    `Papers.arxiv_2101_04807.bregmanDist_bpObjective_le_errorBound`,
    `Papers.arxiv_2101_04807.bregmanDist_bpObjective_zero_le_of_injective`,
    `Papers.arxiv_2101_04807.bregmanDist_bpObjective_zero_le_of_mem_range_transpose`,
    `Papers.arxiv_2101_04807.errorbound_finTwo_witness`.

## Source correspondence

Anchored to `docsiamart.tex` (`arXiv:2101.04807v2`, Section 4.1,
lines 441–474):
- `` / `\eqref{error}` (lines 442–447):
  `Papers.arxiv_2101_04807.bregmanDist_bpObjective_le_errorBound_of_xHat`, and
  `Papers.arxiv_2101_04807.bregmanDist_bpObjective_le_errorBound`.
- Remark `\eqref{eq}` (lines 471–474):
  `Papers.arxiv_2101_04807.bregmanDist_bpObjective_zero_le_of_injective` (full column rank)
  and `Papers.arxiv_2101_04807.bregmanDist_bpObjective_zero_le_of_mem_range_transpose`
  (general matrix with `xStar ∈ range Aᵀ`).

## Formalization notes

Table 1 (`line 216`) defines $\tilde{\sigma}_{\min}(\mathbf{A})$ inaccurately as "the
non-zero smallest singular value", and Lemma `` (`line 443`) omits its
definition ("defined as before"). On underdetermined systems, using the full-matrix smallest
nonzero singular value makes `\eqref{error}` false; the valid Schöpfer–Lorenz `[2016Linear]`
constant is `submatrixSmallestNonzeroSingularValue` (with Section 3 standing hypothesis
$\mathbf{b} \ne \mathbf{0}$ from `line 328` carried explicitly into Lemma ``).
-/

public section

namespace Papers.arxiv_2101_04807

open Filter Finset Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### Dual KKT existence and polyhedral representation of the normal subdifferential -/

section DualKKT

/-- Adjoint identity `⟪Matrix.toEuclideanLin Aᵀ z, u⟫_ℝ = ⟪z, Matrix.toEuclideanLin A u⟫_ℝ`. -/
theorem inner_toEuclideanLin_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Aᵀ z, u⟫_ℝ = ⟪z, Matrix.toEuclideanLin A u⟫_ℝ := by
  have hadj : Matrix.toEuclideanLin Aᵀ = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [hadj, real_inner_comm, ← LinearMap.adjoint_inner_left (Matrix.toEuclideanLin A) u z,
    real_inner_comm]

/-- KKT sufficiency for `IsBpSolution`: if `A *ᵥ xHat.ofLp = b` and
`Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective lam) xHat`, then
`IsBpSolution A b lam xHat`. -/
theorem isBpSolution_of_mem_hilbertSubdiff_range_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ)
    {xHat : EuclideanSpace ℝ (Fin n)} {v₀ : EuclideanSpace ℝ (Fin m)}
    (hfeas : A *ᵥ xHat.ofLp = b)
    (hsub : Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective lam) xHat) :
    IsBpSolution A b lam xHat := by
  refine ⟨hfeas, fun z hz ↦ ?_⟩
  have hineq := Optimization.mem_hilbertSubdiff_iff.mp hsub z
  have hzero : ⟪Matrix.toEuclideanLin Aᵀ v₀, z - xHat⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_transpose_eq, map_sub]
    have hdiff : Matrix.toEuclideanLin A z - Matrix.toEuclideanLin A xHat = 0 := by
      ext i; simp only [Matrix.toLpLin_apply, hfeas, hz, sub_self]
    rw [hdiff, inner_zero_right]
  linarith

private noncomputable def bpSignGrad {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ x j + if 0 < x j then lam else if x j < 0 then -lam else 0

private lemma bpSignGrad_apply {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bpSignGrad lam x j = x j + if 0 < x j then lam else if x j < 0 then -lam else 0 :=
  rfl

private def pairSumVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim x y)

private lemma inner_pairSumVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪pairSumVec x y, z⟫_ℝ =
      (∑ j : Fin n, x j * z (Sum.inl j)) + ∑ j : Fin n, y j * z (Sum.inr j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · simp [pairSumVec, star_trivial, mul_comm]
  · simp [pairSumVec, star_trivial, mul_comm]

private lemma inner_pairSumVec_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪pairSumVec x 0, z⟫_ℝ = ⟪x, WithLp.toLp 2 (fun j ↦ z (Sum.inl j))⟫_ℝ := by
  rw [inner_pairSumVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h0 : ∑ j : Fin n, (0 : EuclideanSpace ℝ (Fin n)) j * z (Sum.inr j) = 0 := by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [star_trivial, mul_comm]

private lemma bpObjective_add_smul_sub_le {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (xHat d s : EuclideanSpace ℝ (Fin n))
    (hs : ∀ j : Fin n, xHat j = 0 → |d j| ≤ s j)
    (hmin : ∀ t : ℝ, bpObjective lam xHat ≤ bpObjective lam (xHat + t • d)) :
    0 ≤ ⟪bpSignGrad lam xHat, d⟫_ℝ + ∑ j : Fin n, if xHat j = 0 then lam * s j else 0 := by
  classical
  have ht_exists : ∃ t₀ > 0, ∀ j : Fin n, xHat j ≠ 0 → t₀ * |d j| ≤ |xHat j| := by
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ xHat j ≠ 0 ∧ d j ≠ 0
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS (fun j ↦ |xHat j| / |d j|),
        (Finset.lt_inf'_iff hS).mpr fun j hj ↦
          div_pos (abs_pos.mpr (Finset.mem_filter.mp hj).2.1)
            (abs_pos.mpr (Finset.mem_filter.mp hj).2.2), fun j hj ↦ ?_⟩
      by_cases hdj : d j = 0
      · simp [hdj, abs_nonneg]
      · exact (le_div_iff₀ (abs_pos.mpr hdj)).mp (Finset.inf'_le (fun k : Fin n ↦ |xHat k| / |d k|)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hdj⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, zero_lt_one, fun j hj ↦ ?_⟩
      have hdj : d j = 0 := by
        by_contra hne
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hne⟩
        rw [hS] at hmem; exact Finset.notMem_empty j hmem
      simp [hdj, abs_nonneg]
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := ht_exists
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hden_pos : 0 < 1 + ‖d‖ ^ 2 := by positivity
  let t : ℝ := min t₀ (ε / (1 + ‖d‖ ^ 2))
  have ht_pos : 0 < t := lt_min ht₀_pos (div_pos hε hden_pos)
  have ht_eps : t * (1 + ‖d‖ ^ 2) ≤ ε := (le_div_iff₀ hden_pos).mp (min_le_right _ _)
  have ht_bound : ∀ j : Fin n, xHat j ≠ 0 → t * |d j| ≤ |xHat j| := fun j hj ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (ht₀ j hj)
  have hnorm_diff : (1 / 2 : ℝ) * ‖xHat + t • d‖ ^ 2 - (1 / 2 : ℝ) * ‖xHat‖ ^ 2 =
      t * ⟪xHat, d⟫_ℝ + (t ^ 2 / 2) * ‖d‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    ring
  have habs_diff (j : Fin n) : |xHat j + t * d j| - |xHat j| ≤
      t * (if 0 < xHat j then d j else if xHat j < 0 then -d j else s j) := by
    rcases lt_trichotomy (xHat j) 0 with hj_neg | hj_zero | hj_pos
    · have hbd : t * |d j| ≤ -xHat j := by
        simpa [abs_of_neg hj_neg] using ht_bound j hj_neg.ne
      have hle0 : xHat j + t * d j ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (d j)) ht_pos.le]
      simp only [abs_of_nonpos hle0, abs_of_neg hj_neg, not_lt.mpr hj_neg.le, hj_neg, ↓reduceIte]
      linarith
    · simp only [hj_zero, zero_add, abs_zero, sub_zero, abs_mul, abs_of_nonneg ht_pos.le,
        lt_irrefl, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hs j hj_zero) ht_pos.le
    · have hbd : t * |d j| ≤ xHat j := by
        simpa [abs_of_pos hj_pos] using ht_bound j hj_pos.ne'
      have hge0 : 0 ≤ xHat j + t * d j := by
        nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (d j)) ht_pos.le]
      simp only [abs_of_nonneg hge0, abs_of_pos hj_pos, hj_pos, ↓reduceIte]
      linarith
  have hobj := hmin t
  rw [bpObjective_def, bpObjective_def] at hobj
  have hcoord_sum : ∑ j : Fin n, |(xHat + t • d) j| = ∑ j : Fin n, |xHat j + t * d j| :=
    Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hcoord_sum] at hobj
  have hl1_diff : lam * ∑ j : Fin n, (|xHat j + t * d j| - |xHat j|) ≤
      t * (lam * ∑ j : Fin n, (if 0 < xHat j then d j else if xHat j < 0 then -d j else 0) +
        ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) := by
    have hterm : ∑ j : Fin n, (|xHat j + t * d j| - |xHat j|) ≤
        t * ∑ j : Fin n, (if 0 < xHat j then d j else if xHat j < 0 then -d j else s j) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ habs_diff j
    have hsplit : lam * (t * ∑ j : Fin n,
          (if 0 < xHat j then d j else if xHat j < 0 then -d j else s j)) =
        t * (lam * ∑ j : Fin n, (if 0 < xHat j then d j else if xHat j < 0 then -d j else 0) +
          ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (xHat j) 0 with hj | hj | hj
      · simp [hj, hj.ne, not_lt.mpr hj.le]; ring
      · simp [hj]; ring
      · simp [hj, hj.ne']; ring
    exact (mul_le_mul_of_nonneg_left hterm hlam).trans_eq hsplit
  have hsub_l1 : ∑ j : Fin n, |xHat j + t * d j| - ∑ j : Fin n, |xHat j| =
      ∑ j : Fin n, (|xHat j + t * d j| - |xHat j|) := (Finset.sum_sub_distrib _ _).symm
  have hsign_inner : ⟪bpSignGrad lam xHat, d⟫_ℝ =
      ⟪xHat, d⟫_ℝ +
        lam * ∑ j : Fin n, (if 0 < xHat j then d j else if xHat j < 0 then -d j else 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [bpSignGrad_apply, star_trivial]
    rcases lt_trichotomy (xHat j) 0 with hj | hj | hj
    · simp [hj, not_lt.mpr hj.le]; ring
    · simp [hj]
    · simp [hj]; ring
  have hcombine : 0 ≤ t * (⟪bpSignGrad lam xHat, d⟫_ℝ +
        ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) + (t ^ 2 / 2) * ‖d‖ ^ 2 := by
    have hdiff_nn : 0 ≤ lam * (∑ j : Fin n, |xHat j + t * d j| - ∑ j : Fin n, |xHat j|) +
        ((1 / 2 : ℝ) * ‖xHat + t • d‖ ^ 2 - (1 / 2 : ℝ) * ‖xHat‖ ^ 2) := by linarith
    rw [hsub_l1, hnorm_diff] at hdiff_nn
    have hexp : t * (⟪bpSignGrad lam xHat, d⟫_ℝ +
          ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) =
        t * ⟪xHat, d⟫_ℝ +
          t * (lam * ∑ j : Fin n, (if 0 < xHat j then d j else if xHat j < 0 then -d j else 0) +
            ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) := by
      rw [hsign_inner]; ring
    linarith
  have hdiv : 0 ≤ (⟪bpSignGrad lam xHat, d⟫_ℝ +
        ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) + (t / 2) * ‖d‖ ^ 2 := by
    refine nonneg_of_mul_nonneg_right ?_ ht_pos
    have hid : t * ((⟪bpSignGrad lam xHat, d⟫_ℝ +
          ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) + (t / 2) * ‖d‖ ^ 2) =
        t * (⟪bpSignGrad lam xHat, d⟫_ℝ +
          ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) + (t ^ 2 / 2) * ‖d‖ ^ 2 := by ring
    linarith
  have ht_small : (t / 2) * ‖d‖ ^ 2 < ε := by
    have h1 : (t / 2) * ‖d‖ ^ 2 ≤ t * (1 + ‖d‖ ^ 2) := by nlinarith [ht_pos.le, sq_nonneg ‖d‖]
    have h2 : 0 < t * 1 := by positivity
    nlinarith [ht_eps]
  linarith

/-- Dual KKT subgradient existence for Basis Pursuit (`\eqref{basispursuit1}`): for `0 ≤ lam`, if
`xHat` solves `IsBpSolution A b lam xHat`, then there exists `v₀ : EuclideanSpace ℝ (Fin m)` such
that `Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective lam) xHat`. -/
theorem exists_transpose_mem_hilbertSubdiff_of_isBpSolution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) :
    ∃ v₀ : EuclideanSpace ℝ (Fin m),
      Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective lam) xHat := by
  classical
  let ι := (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)
  let pairVec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) := fun r ↦
    pairSumVec r 0
  let a : ι → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    Sum.elim
      (Sum.elim (fun i ↦ pairVec (rowVec A i)) (fun i ↦ pairVec (-rowVec A i)))
      (Sum.elim
        (fun j ↦ if xHat j = 0 then
          pairSumVec (EuclideanSpace.single j 1) (-EuclideanSpace.single j 1) else 0)
        (fun j ↦ if xHat j = 0 then
          pairSumVec (-EuclideanSpace.single j 1) (-EuclideanSpace.single j 1) else 0))
  let b₀ : ι → ℝ := fun _ ↦ 0
  let v : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    pairSumVec (-bpSignGrad lam xHat) (WithLp.toLp 2 fun j ↦ if xHat j = 0 then -lam else 0)
  have hp : ∀ idx : ι, ⟪a idx, (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))⟫_ℝ ≤ b₀ idx := fun idx ↦ by
    simp [b₀]
  have hv_le : ∀ z : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      (∀ idx : ι, ⟪a idx, z⟫_ℝ ≤ b₀ idx) →
        ⟪v, z - (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))⟫_ℝ ≤ 0 := fun z hz ↦ by
    rw [sub_zero]
    let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ z (Sum.inl j)
    let s : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ z (Sum.inr j)
    have hAd : A *ᵥ d.ofLp = 0 := by
      ext i
      have h1 : ⟪rowVec A i, d⟫_ℝ ≤ 0 := by
        simpa [a, pairVec, inner_pairSumVec_zero, d, b₀] using hz (Sum.inl (Sum.inl i))
      have h2 : -⟪rowVec A i, d⟫_ℝ ≤ 0 := by
        simpa [a, pairVec, inner_pairSumVec_zero, d, b₀, inner_neg_left] using
          hz (Sum.inl (Sum.inr i))
      change (A *ᵥ d.ofLp) i = (0 : ℝ)
      rw [← inner_rowVec]
      exact le_antisymm h1 (by linarith)
    have hs_abs : ∀ j : Fin n, xHat j = 0 → |d j| ≤ s j := fun j hj ↦ by
      have hsum_d : ∑ k : Fin n, (EuclideanSpace.single j (1 : ℝ)) k * z (Sum.inl k) = d j :=
        (Finset.sum_eq_single j (fun k _ hkj ↦ by simp [EuclideanSpace.single, hkj])
          (fun hk ↦ absurd (Finset.mem_univ j) hk)).trans (by simp [EuclideanSpace.single, d])
      have hsum_negd : ∑ k : Fin n, (-EuclideanSpace.single j (1 : ℝ)) k * z (Sum.inl k) = -d j :=
        (Finset.sum_eq_single j (fun k _ hkj ↦ by simp [EuclideanSpace.single, hkj])
          (fun hk ↦ absurd (Finset.mem_univ j) hk)).trans (by simp [EuclideanSpace.single, d])
      have hsum_negs : ∑ k : Fin n, (-EuclideanSpace.single j (1 : ℝ)) k * z (Sum.inr k) = -s j :=
        (Finset.sum_eq_single j (fun k _ hkj ↦ by simp [EuclideanSpace.single, hkj])
          (fun hk ↦ absurd (Finset.mem_univ j) hk)).trans (by simp [EuclideanSpace.single, s])
      have hz1 := hz (Sum.inr (Sum.inl j))
      have hz2 := hz (Sum.inr (Sum.inr j))
      simp only [a, Sum.elim_inr, Sum.elim_inl, hj, ↓reduceIte, inner_pairSumVec, b₀] at hz1 hz2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hopt : ∀ t : ℝ, bpObjective lam xHat ≤ bpObjective lam (xHat + t • d) := fun t ↦ by
      refine hxHat.2 (xHat + t • d) ?_
      change A *ᵥ (xHat.ofLp + t • d.ofLp) = b
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxHat.1, hAd, smul_zero, add_zero]
    have hnn := bpObjective_add_smul_sub_le hlam xHat d s hs_abs hopt
    have hvz : ⟪v, z⟫_ℝ = -(⟪bpSignGrad lam xHat, d⟫_ℝ +
        ∑ j : Fin n, if xHat j = 0 then lam * s j else 0) := by
      simp only [v, inner_pairSumVec, PiLp.neg_apply]
      have h1 : ∑ j : Fin n, -bpSignGrad lam xHat j * z (Sum.inl j) =
          -⟪bpSignGrad lam xHat, d⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [d, star_trivial, mul_comm]
      have h2 : ∑ j : Fin n, (if xHat j = 0 then -lam else 0) * z (Sum.inr j) =
          -∑ j : Fin n, if xHat j = 0 then lam * s j else 0 := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : xHat j = 0 <;> simp [hj, s]
      linarith
    linarith
  obtain ⟨c, hc_nn, _, hv_eq⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero a b₀ hp hv_le
  let v₀ : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ c (Sum.inl (Sum.inr i)) - c (Sum.inl (Sum.inl i))
  refine ⟨v₀, (mem_hilbertSubdiff_bpObjective_iff hlam xHat (Matrix.toEuclideanLin Aᵀ v₀)).mpr ?_⟩
  ext j
  rw [EuclideanSpace.softThreshold_apply]
  have hsum_inl : (∑ idx : ι, c idx • a idx) (Sum.inl j) =
      (∑ i : Fin m, (c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))) * A i j) +
        if xHat j = 0 then c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j)) else 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have h1 : (∑ i : Fin m, c (Sum.inl (Sum.inl i)) * a (Sum.inl (Sum.inl i)) (Sum.inl j)) +
          ∑ i : Fin m, c (Sum.inl (Sum.inr i)) * a (Sum.inl (Sum.inr i)) (Sum.inl j) =
        ∑ i : Fin m, (c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))) * A i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [a, pairVec, pairSumVec, rowVec_apply]; ring
    have h2 : (∑ k : Fin n, c (Sum.inr (Sum.inl k)) * a (Sum.inr (Sum.inl k)) (Sum.inl j)) +
          ∑ k : Fin n, c (Sum.inr (Sum.inr k)) * a (Sum.inr (Sum.inr k)) (Sum.inl j) =
        if xHat j = 0 then c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j)) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_eq_single j (fun k _ hkj ↦ by
        by_cases hk : xHat k = 0 <;> simp [a, pairSumVec, hk, EuclideanSpace.single, hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
      by_cases hj : xHat j = 0 <;>
        simp [a, pairSumVec, hj, EuclideanSpace.single]; ring
    change _ = _
    simpa only [PiLp.smul_apply, smul_eq_mul] using congrArg₂ (· + ·) h1 h2
  have hv_inl := congrArg (fun u : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ u (Sum.inl j)) hv_eq
  rw [hsum_inl] at hv_inl
  have hAtv0 : (Matrix.toEuclideanLin Aᵀ v₀) j =
      bpSignGrad lam xHat j +
        if xHat j = 0 then c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j)) else 0 := by
    rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hinner : (∑ i : Fin m, v₀.ofLp i * star ((colVec A j).ofLp i)) =
        ∑ i : Fin m, (c (Sum.inl (Sum.inr i)) - c (Sum.inl (Sum.inl i))) * A i j :=
      Finset.sum_congr rfl fun i _ ↦ by simp [v₀, star_trivial, colVec_apply]
    have hneg_sum : ∑ i : Fin m, (c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))) * A i j =
        -∑ i : Fin m, (c (Sum.inl (Sum.inr i)) - c (Sum.inl (Sum.inl i))) * A i j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hvj : v (Sum.inl j) = -bpSignGrad lam xHat j := rfl
    change ∑ i : Fin m, v₀.ofLp i * star ((colVec A j).ofLp i) = _
    rw [hinner]
    linarith [hv_inl, hneg_sum, hvj]
  have hlam_sum : xHat j = 0 → c (Sum.inr (Sum.inl j)) + c (Sum.inr (Sum.inr j)) = lam :=
    fun hj ↦ by
    have hv_inr := congrArg (fun u : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ u (Sum.inr j)) hv_eq
    have hvj : v (Sum.inr j) = -lam := by simp [v, pairSumVec, hj]
    have hsum_inr : (∑ idx : ι, c idx • a idx) (Sum.inr j) =
        -(c (Sum.inr (Sum.inl j)) + c (Sum.inr (Sum.inr j))) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      have h1 : (∑ i : Fin m, c (Sum.inl (Sum.inl i)) * a (Sum.inl (Sum.inl i)) (Sum.inr j)) +
            ∑ i : Fin m, c (Sum.inl (Sum.inr i)) * a (Sum.inl (Sum.inr i)) (Sum.inr j) = 0 := by
        simp [a, pairVec, pairSumVec]
      have h2 : (∑ k : Fin n, c (Sum.inr (Sum.inl k)) * a (Sum.inr (Sum.inl k)) (Sum.inr j)) +
            ∑ k : Fin n, c (Sum.inr (Sum.inr k)) * a (Sum.inr (Sum.inr k)) (Sum.inr j) =
          -(c (Sum.inr (Sum.inl j)) + c (Sum.inr (Sum.inr j))) := by
        rw [← Finset.sum_add_distrib]
        refine (Finset.sum_eq_single j (fun k _ hkj ↦ by
          by_cases hk : xHat k = 0 <;> simp [a, pairSumVec, hk, EuclideanSpace.single, hkj])
          (fun hnot ↦ absurd (Finset.mem_univ j) hnot)).trans ?_
        simp [a, pairSumVec, hj, EuclideanSpace.single]; ring
      change _ = _
      simpa only [PiLp.smul_apply, smul_eq_mul] using by rw [h1, zero_add, h2]
    linarith
  rw [hAtv0]
  rcases lt_trichotomy (xHat j) 0 with hj_neg | hj_zero | hj_pos
  · have hcoord : bpSignGrad lam xHat j +
        (if xHat j = 0 then c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j)) else 0) =
        xHat j - lam := by
      simp [bpSignGrad_apply, hj_neg, hj_neg.ne, not_lt.mpr hj_neg.le]; ring
    rw [hcoord, Real.softThreshold_of_le_neg hlam (by linarith)]; ring
  · have hsum_eq := hlam_sum hj_zero
    have habs : |c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j))| ≤ lam :=
      abs_le.mpr ⟨by linarith [hc_nn (Sum.inr (Sum.inl j))],
        by linarith [hc_nn (Sum.inr (Sum.inr j))]⟩
    have hcoord : bpSignGrad lam xHat j +
        (if xHat j = 0 then c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j)) else 0) =
        c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j)) := by
      simp [bpSignGrad_apply, hj_zero]
    rw [hcoord, hj_zero, Real.softThreshold_of_abs_le habs]
  · have hcoord : bpSignGrad lam xHat j +
        (if xHat j = 0 then c (Sum.inr (Sum.inl j)) - c (Sum.inr (Sum.inr j)) else 0) =
        xHat j + lam := by
      simp [bpSignGrad_apply, hj_pos, hj_pos.ne']
    rw [hcoord, Real.softThreshold_of_ge hlam (by linarith)]; ring

private noncomputable def dualSubgradUpper {n : ℕ} (lam : ℝ) (xHat : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : ℝ :=
  if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else lam

private noncomputable def dualSubgradLower {n : ℕ} (lam : ℝ) (xHat : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : ℝ :=
  if 0 < xHat j then xHat j + lam else if xHat j < 0 then xHat j - lam else -lam

private lemma softThreshold_eq_iff_bounds {lam t x : ℝ} (hlam : 0 ≤ lam) :
    x = Real.softThreshold lam t ↔
      t ≤ (if 0 < x then x + lam else if x < 0 then x - lam else lam) ∧
        -t ≤ if 0 < x then -(x + lam) else if x < 0 then -(x - lam) else lam := by
  rcases lt_trichotomy x 0 with hx_neg | hx_zero | hx_pos
  · simp only [not_lt.mpr hx_neg.le, ↓reduceIte, hx_neg]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have ht_lt : t < -lam := (Real.softThreshold_neg_iff hlam).mp (h ▸ hx_neg)
      rw [Real.softThreshold_of_le_neg hlam ht_lt.le] at h
      constructor <;> linarith
    · rw [le_antisymm h1 (by linarith : x - lam ≤ t),
        Real.softThreshold_of_le_neg hlam (by linarith)]
      ring
  · subst hx_zero
    simp only [lt_irrefl, ↓reduceIte]
    rw [eq_comm, Real.softThreshold_eq_zero_iff hlam, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
  · simp only [hx_pos, ↓reduceIte]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have ht_gt : lam < t := (Real.softThreshold_pos_iff hlam).mp (h ▸ hx_pos)
      rw [Real.softThreshold_of_ge hlam ht_gt.le] at h
      constructor <;> linarith
    · rw [le_antisymm h1 (by linarith : x + lam ≤ t), Real.softThreshold_of_ge hlam (by linarith)]
      ring

private lemma errorBound_coord_ineq_pos {lam c xHatj xj wj wHatj : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) (hxHat : xHatj ≠ 0 → c ≤ |xHatj|) (hx : xj = Real.softThreshold lam wj)
    (hwHat_eq : wHatj = if 0 < xHatj then xHatj + lam else if xHatj < 0 then xHatj - lam else lam)
    (hdiff : wHatj < wj) :
    (wj - wHatj) ^ 2 ≤ ((c + 2 * lam) / c) * ((wj - wHatj) * (xj - xHatj)) := by
  have hdw : 0 < wj - wHatj := sub_pos.mpr hdiff
  have hlin_bound : c * (wj - wHatj) ≤ (c + 2 * lam) * (xj - xHatj) := by
    rcases lt_trichotomy xHatj 0 with hj_neg | hj_zero | hj_pos
    · have hwHat_val : wHatj = xHatj - lam := by
        simpa [not_lt.mpr hj_neg.le, hj_neg] using hwHat_eq
      have hxHat_c : c ≤ -xHatj := by simpa [abs_of_neg hj_neg] using hxHat hj_neg.ne
      rcases le_or_gt wj (-lam) with hw_low | hw_mid
      · have hx_val : xj = wj + lam := hx.trans (Real.softThreshold_of_le_neg hlam.le hw_low)
        have hdx : xj - xHatj = wj - wHatj := by linarith
        rw [hdx]; nlinarith [hlam, hdw]
      · rcases le_or_gt wj lam with hw_dead | hw_high
        · have hx_val : xj = 0 :=
            hx.trans (Real.softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, hw_dead⟩))
          have hdx : xj - xHatj = -xHatj := by linarith
          have hgap : wj - wHatj ≤ (-xHatj) + 2 * lam := by linarith
          rw [hdx]; nlinarith [hlam, hc, hxHat_c, hgap]
        · have hx_val : xj = wj - lam := hx.trans (Real.softThreshold_of_ge hlam.le hw_high.le)
          have hdx : xj - xHatj = wj - wHatj - 2 * lam := by linarith
          have hdx_ge : c ≤ xj - xHatj := by linarith
          nlinarith [hlam, hc, hdx_ge]
    · have hwHat_val : wHatj = lam := by simpa [hj_zero] using hwHat_eq
      have hx_val : xj = wj - lam := hx.trans (Real.softThreshold_of_ge hlam.le (by linarith))
      have hdx : xj - xHatj = wj - wHatj := by linarith
      rw [hdx]; nlinarith [hlam, hdw]
    · have hwHat_val : wHatj = xHatj + lam := by simpa [hj_pos] using hwHat_eq
      have hx_val : xj = wj - lam := hx.trans (Real.softThreshold_of_ge hlam.le (by linarith))
      have hdx : xj - xHatj = wj - wHatj := by linarith
      rw [hdx]; nlinarith [hlam, hdw]
  have hmul : c * (wj - wHatj) ^ 2 ≤ (c + 2 * lam) * ((wj - wHatj) * (xj - xHatj)) := by
    have := mul_le_mul_of_nonneg_right hlin_bound hdw.le
    nlinarith [this]
  rw [← le_div_iff₀' hc] at hmul
  calc (wj - wHatj) ^ 2 ≤ ((c + 2 * lam) * ((wj - wHatj) * (xj - xHatj))) / c := hmul
    _ = ((c + 2 * lam) / c) * ((wj - wHatj) * (xj - xHatj)) := by ring

private lemma errorBound_coord_ineq {lam c xHatj xj wj wHatj : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) (hxHat : xHatj ≠ 0 → c ≤ |xHatj|) (hx : xj = Real.softThreshold lam wj)
    (hcase : (wHatj = (if 0 < xHatj then xHatj + lam else if xHatj < 0 then xHatj - lam else lam)
        ∧ wHatj < wj) ∨
      (wHatj = (if 0 < xHatj then xHatj + lam else if xHatj < 0 then xHatj - lam else -lam)
        ∧ wj < wHatj)) :
    (wj - wHatj) ^ 2 ≤ ((c + 2 * lam) / c) * ((wj - wHatj) * (xj - xHatj)) := by
  rcases hcase with ⟨hwHat_eq, hlt⟩ | ⟨hwHat_eq, hlt⟩
  · exact errorBound_coord_ineq_pos hlam hc hxHat hx hwHat_eq hlt
  · have hxHat' : -xHatj ≠ 0 → c ≤ |-xHatj| := fun h0 ↦ by
      rw [abs_neg]; exact hxHat (neg_ne_zero.mp h0)
    have hx' : -xj = Real.softThreshold lam (-wj) := by rw [Real.softThreshold_neg, hx]
    have hwHat_eq' : -wHatj =
        if 0 < -xHatj then -xHatj + lam else if -xHatj < 0 then -xHatj - lam else lam := by
      rcases lt_trichotomy xHatj 0 with h | h | h
      · have heq : wHatj = xHatj - lam := by simpa [not_lt.mpr h.le, h] using hwHat_eq
        simp [neg_pos.mpr h, heq]; ring
      · simp [h] at hwHat_eq ⊢; linarith
      · have heq : wHatj = xHatj + lam := by simpa [h] using hwHat_eq
        have hneg : -xHatj < 0 := neg_lt_zero.mpr h
        simp [not_lt.mpr hneg.le, hneg, heq]; ring
    have hneg_ineq := errorBound_coord_ineq_pos hlam hc hxHat' hx' hwHat_eq' (neg_lt_neg hlt)
    have hsq : (-wj - -wHatj) ^ 2 = (wj - wHatj) ^ 2 := by ring
    have hprod : (-wj - -wHatj) * (-xj - -xHatj) = (wj - wHatj) * (xj - xHatj) := by ring
    rwa [hsq, hprod] at hneg_ineq

end DualKKT

/-! ### Repaired Lemma `` and Remark `\eqref{eq}` -/

section ErrorBound

private lemma linearIndependent_colVec_of_active {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (a₀ : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin m))
    (ha_inl : ∀ j : Fin n, a₀ (Sum.inl j) = colVec A j)
    (ha_inr : ∀ j : Fin n, a₀ (Sum.inr j) = -colVec A j)
    {K : Finset (Fin n ⊕ Fin n)} (hK : LinearIndependent ℝ (fun k : K ↦ a₀ k.1)) :
    (∀ j : Fin n, ¬ (Sum.inl j ∈ K ∧ Sum.inr j ∈ K)) ∧
      LinearIndependent ℝ (fun j : K.image (Sum.elim id id) ↦ colVec A j.1) := by
  classical
  have hno_both : ∀ j : Fin n, ¬ (Sum.inl j ∈ K ∧ Sum.inr j ∈ K) := by
    intro j ⟨h1, h2⟩
    let g : K → ℝ := fun k ↦ if k.1 = Sum.inl j ∨ k.1 = Sum.inr j then 1 else 0
    have hsum : ∑ k : K, g k • a₀ k.1 = 0 := by
      have hk1 : (⟨Sum.inl j, h1⟩ : K) ≠ ⟨Sum.inr j, h2⟩ := by simp
      have hsub : ∑ k : K, g k • a₀ k.1 =
          ∑ k ∈ ({⟨Sum.inl j, h1⟩, ⟨Sum.inr j, h2⟩} : Finset K), g k • a₀ k.1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hnot : ¬ (k.1 = Sum.inl j ∨ k.1 = Sum.inr j) := by
          intro h; apply hk
          rcases h with h | h
          · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
        simp [g, hnot]
      rw [hsub, Finset.sum_pair hk1]
      simp [g, ha_inl, ha_inr]
    have hg0 := (Fintype.linearIndependent_iff.mp hK) g hsum ⟨Sum.inl j, h1⟩
    simp [g] at hg0
  refine ⟨hno_both, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  let J := K.image (Sum.elim id id)
  let h : Fin n ⊕ Fin n → ℝ := fun idx ↦ match idx with
    | Sum.inl j => if hj : j ∈ J then g ⟨j, hj⟩ else 0
    | Sum.inr j => if hj : j ∈ J then -g ⟨j, hj⟩ else 0
  let term : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin m) := fun idx ↦
    if idx ∈ K then h idx • a₀ idx else 0
  have hh_sum : ∑ k : K, h k.1 • a₀ k.1 = 0 := by
    have hleft : ∑ k : K, h k.1 • a₀ k.1 = ∑ idx ∈ K, term idx := by
      rw [Finset.sum_coe_sort K (fun idx ↦ h idx • a₀ idx)]
      exact Finset.sum_congr rfl fun idx hidx ↦ by simp [term, hidx]
    have hK_sub : ∑ idx ∈ K, term idx = ∑ idx : Fin n ⊕ Fin n, term idx :=
      Finset.sum_subset (Finset.subset_univ K) fun idx _ hnot ↦ by simp [term, hnot]
    have heq_zero : ∑ j : J, g j • colVec A j.1 = 0 := by simpa using hg
    rw [hleft, hK_sub, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hpair : ∑ j : Fin n, (term (Sum.inl j) + term (Sum.inr j)) =
        ∑ j : Fin n, (if hj : j ∈ J then g ⟨j, hj⟩ • colVec A j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj1 : Sum.inl j ∈ K <;> by_cases hj2 : Sum.inr j ∈ K
      · exact absurd ⟨hj1, hj2⟩ (hno_both j)
      · have hj : j ∈ J := Finset.mem_image.mpr ⟨Sum.inl j, hj1, rfl⟩
        simp [term, h, hj1, hj2, hj, ha_inl]
      · have hj : j ∈ J := Finset.mem_image.mpr ⟨Sum.inr j, hj2, rfl⟩
        simp [term, h, hj1, hj2, hj, ha_inr]
      · have hj : j ∉ J := fun hmem ↦ by
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hmem
          cases k with
          | inl k' => simp only [Sum.elim_inl] at hkeq; subst hkeq; exact hj1 hk
          | inr k' => simp only [Sum.elim_inr] at hkeq; subst hkeq; exact hj2 hk
        simp [term, hj1, hj2, hj]
    rw [hpair, ← Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [hj],
      ← Finset.sum_coe_sort J]
    have hcon : ∑ x : J, (if hj : x.1 ∈ J then g ⟨x.1, hj⟩ • colVec A x.1 else 0) =
        ∑ j : J, g j • colVec A j.1 := Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    rw [hcon, heq_zero]
  have hh0 := (Fintype.linearIndependent_iff.mp hK) (fun k : K ↦ h k.1) hh_sum
  intro j
  obtain ⟨k, hkK, hkeq⟩ := Finset.mem_image.mp j.2
  cases k with
  | inl j' =>
    have hj' : j' = j.1 := hkeq; subst hj'
    simpa [h, j.2] using hh0 ⟨Sum.inl j.1, hkK⟩
  | inr j' =>
    have hj' : j' = j.1 := hkeq; subst hj'
    have hneg := hh0 ⟨Sum.inr j.1, hkK⟩
    dsimp only [h] at hneg
    rw [dite_eq_left j.2, neg_eq_zero] at hneg
    exact hneg

private lemma mem_dualPolyhedron_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (xHat : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    (∀ idx : Fin n ⊕ Fin n,
        ⟪(Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)) idx, v⟫_ℝ ≤
          (Sum.elim (dualSubgradUpper lam xHat) (fun j ↦ -dualSubgradLower lam xHat j)) idx) ↔
      Matrix.toEuclideanLin Aᵀ v ∈ Optimization.hilbertSubdiff (bpObjective lam) xHat := by
  rw [mem_hilbertSubdiff_bpObjective_iff hlam, PiLp.ext_iff, Sum.forall]
  refine ⟨fun ⟨h1, h2⟩ j ↦ ?_, fun hv ↦ ?_⟩
  · rw [EuclideanSpace.softThreshold_apply, ← inner_colVec]
    refine (softThreshold_eq_iff_bounds hlam).mpr ⟨by simpa [dualSubgradUpper] using h1 j, ?_⟩
    have h2j := h2 j
    simp only [dualSubgradLower] at h2j
    rcases lt_trichotomy (xHat j) 0 with hj | hj | hj <;>
      simpa [hj, not_lt.mpr hj.le] using h2j
  · have hv_eq (j : Fin n) : xHat j = Real.softThreshold lam ⟪colVec A j, v⟫_ℝ := by
      have hvj := hv j
      rw [EuclideanSpace.softThreshold_apply, ← inner_colVec] at hvj
      exact hvj
    have hbounds (j : Fin n) := (softThreshold_eq_iff_bounds hlam).mp (hv_eq j)
    refine ⟨fun j ↦ by simpa [dualSubgradUpper] using (hbounds j).1, fun j ↦ ?_⟩
    simp only [dualSubgradLower]
    rcases lt_trichotomy (xHat j) 0 with h | h | h <;>
      simpa [h, not_lt.mpr h.le] using (hbounds j).2

private lemma errorBound_active_coord_ineq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) {xHat x : EuclideanSpace ℝ (Fin n)} (hxHat_ne : xHat ≠ 0)
    (y vHat : EuclideanSpace ℝ (Fin m))
    (hx : x = EuclideanSpace.softThreshold lam (Matrix.toEuclideanLin Aᵀ y))
    (hvHat_mem : ∀ idx : Fin n ⊕ Fin n,
      ⟪(Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)) idx, vHat⟫_ℝ ≤
        (Sum.elim (dualSubgradUpper lam xHat) (fun j ↦ -dualSubgradLower lam xHat j)) idx)
    {c₀ μ₀ : Fin n ⊕ Fin n → ℝ}
    (hc₀_inact : ∀ i, ⟪(Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)) i, vHat⟫_ℝ <
      (Sum.elim (dualSubgradUpper lam xHat) (fun j ↦ -dualSubgradLower lam xHat j)) i → c₀ i = 0)
    {K : Finset (Fin n ⊕ Fin n)}
    (hno_both : ∀ j : Fin n, ¬ (Sum.inl j ∈ K ∧ Sum.inr j ∈ K))
    (hμ₀_nn : ∀ i, 0 ≤ μ₀ i) (hμ₀_K : ∀ i ∉ K, μ₀ i = 0)
    (hμ₀_inact : ∀ i, c₀ i = 0 → μ₀ i = 0)
    {j : Fin n}
    (hj_pos : 0 < ((if Sum.inl j ∈ K then (1 : ℝ) else -1) *
        (μ₀ (Sum.inl j) + μ₀ (Sum.inr j))) *
      ((Matrix.toEuclideanLin Aᵀ y) j - (Matrix.toEuclideanLin Aᵀ vHat) j)) :
    ((Matrix.toEuclideanLin Aᵀ y) j - (Matrix.toEuclideanLin Aᵀ vHat) j) ^ 2 ≤
      ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
        (((Matrix.toEuclideanLin Aᵀ y) j - (Matrix.toEuclideanLin Aᵀ vHat) j) *
          (x j - xHat j)) := by
  have hc_pos : 0 < absMinNonzero xHat := (absMinNonzero_pos_iff xHat).mpr hxHat_ne
  have hμj_pos : 0 < μ₀ (Sum.inl j) + μ₀ (Sum.inr j) := by
    rcases (add_nonneg (hμ₀_nn (Sum.inl j)) (hμ₀_nn (Sum.inr j))).eq_or_lt with h0 | hlt
    · simp [← h0] at hj_pos
    · exact hlt
  have hx_j : x j = Real.softThreshold lam ((Matrix.toEuclideanLin Aᵀ y) j) := by
    simpa [EuclideanSpace.softThreshold_apply] using
      congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hx
  refine errorBound_coord_ineq hlam hc_pos (fun hne ↦ absMinNonzero_le_abs hne) hx_j ?_
  by_cases h1 : Sum.inl j ∈ K
  · left
    have h2 : Sum.inr j ∉ K := fun hmem ↦ hno_both j ⟨h1, hmem⟩
    have hμ₀_pos : 0 < μ₀ (Sum.inl j) := by simpa [hμ₀_K _ h2] using hμj_pos
    have hact : ⟪colVec A j, vHat⟫_ℝ = dualSubgradUpper lam xHat j := by
      refine le_antisymm (hvHat_mem (Sum.inl j)) ?_
      by_contra hlt
      exact hμ₀_pos.ne' (hμ₀_inact _ (hc₀_inact _ (not_le.mp hlt)))
    have hdiff : (Matrix.toEuclideanLin Aᵀ vHat) j < (Matrix.toEuclideanLin Aᵀ y) j := by
      have : 0 < (μ₀ (Sum.inl j) + μ₀ (Sum.inr j)) *
          ((Matrix.toEuclideanLin Aᵀ y) j - (Matrix.toEuclideanLin Aᵀ vHat) j) := by
        simpa [h1] using hj_pos
      linarith [pos_of_mul_pos_right this hμj_pos.le]
    exact ⟨by simpa [inner_colVec, dualSubgradUpper] using hact, hdiff⟩
  · right
    have hμ₀_pos : 0 < μ₀ (Sum.inr j) := by simpa [hμ₀_K _ h1] using hμj_pos
    have hact : ⟪-colVec A j, vHat⟫_ℝ = -dualSubgradLower lam xHat j := by
      refine le_antisymm (hvHat_mem (Sum.inr j)) ?_
      by_contra hlt
      exact hμ₀_pos.ne' (hμ₀_inact _ (hc₀_inact _ (not_le.mp hlt)))
    have hdiff : (Matrix.toEuclideanLin Aᵀ y) j < (Matrix.toEuclideanLin Aᵀ vHat) j := by
      have : 0 < (-(μ₀ (Sum.inl j) + μ₀ (Sum.inr j))) *
          ((Matrix.toEuclideanLin Aᵀ y) j - (Matrix.toEuclideanLin Aᵀ vHat) j) := by
        simpa [h1, neg_mul] using hj_pos
      nlinarith [hμj_pos]
    rw [inner_neg_left, dualSubgradLower] at hact
    exact ⟨by rw [← inner_colVec]; linarith, hdiff⟩

private lemma errorBound_scalar_cancel {σ yNorm uNorm sJ M P rNorm : ℝ}
    (hσ_pos : 0 < σ) (hy_pos : 0 < yNorm) (hM_nn : 0 ≤ M) (hsJ_nn : 0 ≤ sJ)
    (hσ_coerc : σ * uNorm ≤ yNorm) (hcs : yNorm ^ 2 ≤ uNorm * Real.sqrt sJ)
    (hsum : sJ ≤ M * P) (hcs_P : P ≤ yNorm * rNorm) :
    yNorm ≤ (1 / σ ^ 2) * M * rNorm := by
  have hP_nn : 0 ≤ P := by
    have h0 : 0 ≤ M * P := hsJ_nn.trans hsum
    rcases hM_nn.eq_or_lt with rfl | hM_pos
    · have h0' : 0 ≤ yNorm ^ 2 := sq_nonneg yNorm
      rw [zero_mul] at hsum
      have hs0 : sJ = 0 := le_antisymm hsum hsJ_nn
      rw [hs0, Real.sqrt_zero, mul_zero] at hcs
      nlinarith [sq_pos_of_pos hy_pos]
    · exact nonneg_of_mul_nonneg_right h0 hM_pos
  have hσ_mul : σ * yNorm ^ 2 ≤ yNorm * Real.sqrt (M * P) := by
    calc σ * yNorm ^ 2
        ≤ σ * (uNorm * Real.sqrt sJ) := mul_le_mul_of_nonneg_left hcs hσ_pos.le
      _ = (σ * uNorm) * Real.sqrt sJ := by ring
      _ ≤ yNorm * Real.sqrt sJ := mul_le_mul_of_nonneg_right hσ_coerc (Real.sqrt_nonneg _)
      _ ≤ yNorm * Real.sqrt (M * P) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hy_pos.le
  have hcancel1 : σ * yNorm ≤ Real.sqrt (M * P) :=
    le_of_mul_le_mul_left (by nlinarith [hσ_mul]) hy_pos
  have hsq : σ ^ 2 * yNorm ^ 2 ≤ M * P := by
    have hsq0 := pow_le_pow_left₀ (mul_nonneg hσ_pos.le hy_pos.le) hcancel1 2
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg hM_nn hP_nn)] at hsq0
  have hcancel2 : σ ^ 2 * yNorm ≤ M * rNorm := by
    refine le_of_mul_le_mul_left ?_ hy_pos
    have hmul := mul_le_mul_of_nonneg_left hcs_P hM_nn
    nlinarith [hsq, hmul]
  have hσsq_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
  calc yNorm = (1 / σ ^ 2) * (σ ^ 2 * yNorm) := by field_simp [hσsq_pos.ne']
    _ ≤ (1 / σ ^ 2) * (M * rNorm) := mul_le_mul_of_nonneg_left hcancel2 (by positivity)
    _ = (1 / σ ^ 2) * M * rNorm := by ring

private lemma errorBound_dualDiff_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) {xHat x : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) (hxHat_ne : xHat ≠ 0)
    (y vHat : EuclideanSpace ℝ (Fin m))
    (hx_st : x = EuclideanSpace.softThreshold lam (Matrix.toEuclideanLin Aᵀ y))
    (hvHat_mem : ∀ idx : Fin n ⊕ Fin n,
      ⟪(Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)) idx, vHat⟫_ℝ ≤
        (Sum.elim (dualSubgradUpper lam xHat) (fun j ↦ -dualSubgradLower lam xHat j)) idx)
    (hxHat_st : xHat = EuclideanSpace.softThreshold lam (Matrix.toEuclideanLin Aᵀ vHat))
    {c₀ μ₀ : Fin n ⊕ Fin n → ℝ}
    (hc₀ : ∀ i, ⟪(Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)) i, vHat⟫_ℝ <
      (Sum.elim (dualSubgradUpper lam xHat) (fun j ↦ -dualSubgradLower lam xHat j)) i → c₀ i = 0)
    {K : Finset (Fin n ⊕ Fin n)}
    (hK_li : LinearIndependent ℝ
      (fun k : K ↦ (Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)) k.1))
    (hμ₀_nn : ∀ i, 0 ≤ μ₀ i) (hμ₀_K : ∀ i ∉ K, μ₀ i = 0)
    (hμ₀_inact : ∀ i, c₀ i = 0 → μ₀ i = 0)
    (hyvHat_eq : y - vHat =
      ∑ k ∈ K, μ₀ k • (Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)) k) :
    ‖y - vHat‖ ≤ (1 / submatrixSmallestNonzeroSingularValue A ^ 2) *
      ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
      ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ := by
  classical
  let w : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Aᵀ y
  let wHat : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Aᵀ vHat
  let a₀ : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin m) :=
    Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)
  have hM_nn : 0 ≤ (absMinNonzero xHat + 2 * lam) / absMinNonzero xHat := by
    have := absMinNonzero_nonneg xHat; positivity
  by_cases hy0 : y - vHat = 0
  · rw [hy0, norm_zero]; positivity
  have hy_pos : 0 < ‖y - vHat‖ := norm_pos_iff.mpr hy0
  obtain ⟨hno_both, hJ_li⟩ :=
    linearIndependent_colVec_of_active A a₀ (fun _ ↦ rfl) (fun _ ↦ rfl) hK_li
  let J : Finset (Fin n) := K.image (Sum.elim id id)
  let σ : Fin n → ℝ := fun j ↦ if Sum.inl j ∈ K then 1 else -1
  let μ : Fin n → ℝ := fun j ↦ μ₀ (Sum.inl j) + μ₀ (Sum.inr j)
  have hdiff_sum : y - vHat = ∑ j ∈ J, (σ j * μ j) • colVec A j := by
    have hK_univ : ∑ k ∈ K, μ₀ k • a₀ k = ∑ k : Fin n ⊕ Fin n, μ₀ k • a₀ k :=
      Finset.sum_subset (Finset.subset_univ K) fun k _ hk ↦ by simp [hμ₀_K k hk]
    rw [hyvHat_eq, hK_univ, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hcoeff (j : Fin n) : μ₀ (Sum.inl j) • a₀ (Sum.inl j) + μ₀ (Sum.inr j) • a₀ (Sum.inr j) =
        (σ j * μ j) • colVec A j := by
      by_cases h1 : Sum.inl j ∈ K <;> by_cases h2 : Sum.inr j ∈ K
      · exact absurd ⟨h1, h2⟩ (hno_both j)
      · simp [σ, μ, h1, hμ₀_K _ h2, a₀]
      · simp [σ, μ, h1, hμ₀_K _ h1, a₀, smul_neg]
      · simp [μ, hμ₀_K _ h1, hμ₀_K _ h2]
    rw [Finset.sum_congr rfl fun j _ ↦ hcoeff j]
    symm
    refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
    have h1 : Sum.inl j ∉ K := fun hm ↦ hj (Finset.mem_image.mpr ⟨Sum.inl j, hm, rfl⟩)
    have h2 : Sum.inr j ∉ K := fun hm ↦ hj (Finset.mem_image.mpr ⟨Sum.inr j, hm, rfl⟩)
    simp [μ, hμ₀_K _ h1, hμ₀_K _ h2]
  have hnorm_sq_sum : ‖y - vHat‖ ^ 2 = ∑ j ∈ J, (σ j * μ j) * (w j - wHat j) := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hdiff_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, inner_colVec, inner_colVec]
  let J₁ : Finset (Fin n) := J.filter fun j ↦ 0 < (σ j * μ j) * (w j - wHat j)
  have hJ₁_sub : J₁ ⊆ J := Finset.filter_subset _ J
  have hnorm_sq_le_J₁ : ‖y - vHat‖ ^ 2 ≤ ∑ j ∈ J₁, (σ j * μ j) * (w j - wHat j) := by
    rw [hnorm_sq_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not J
      (fun j ↦ 0 < (σ j * μ j) * (w j - wHat j)) (fun j ↦ (σ j * μ j) * (w j - wHat j))
    have hnp : ∑ j ∈ J.filter (fun j ↦ ¬ 0 < (σ j * μ j) * (w j - wHat j)),
        (σ j * μ j) * (w j - wHat j) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ not_lt.mp (Finset.mem_filter.mp hj).2
    linarith
  have hJ₁_ne : J₁.Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    rw [hnone, Finset.sum_empty] at hnorm_sq_le_J₁
    nlinarith [sq_pos_of_pos hy_pos]
  let u : EuclideanSpace ℝ J := WithLp.toLp 2 fun j : J ↦ σ j.1 * μ j.1
  have hu_apply : colSubmatrixOp A J u = y - vHat := by
    rw [colSubmatrixOp_apply_eq_sum_colVec, hdiff_sum,
      ← Finset.sum_coe_sort J (fun j : Fin n ↦ (σ j * μ j) • colVec A j)]
  have hu_norm_sq : ‖u‖ ^ 2 = ∑ j ∈ J, (σ j * μ j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_coe_sort J (fun j : Fin n ↦ (σ j * μ j) ^ 2)
  have hJ_ne_zero : colSubmatrixOp A J ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hJ₁_ne
    exact colSubmatrixOp_ne_zero_of_exists_colVec_ne_zero A
      ⟨j₀, hJ₁_sub hj₀, hJ_li.ne_zero (⟨j₀, hJ₁_sub hj₀⟩ : J)⟩
  have hσ_pos : 0 < submatrixSmallestNonzeroSingularValue A :=
    (submatrixSmallestNonzeroSingularValue_pos_iff A).mpr
      ((colSubmatrixOp_exists_ne_zero_iff A).mp ⟨J, hJ_ne_zero⟩)
  have hu_mem : u ∈ (LinearMap.ker (colSubmatrixOp A J).toLinearMap)ᗮ := by
    rw [colSubmatrixOp_ker_eq_bot_of_linearIndependent A hJ_li, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  have hσ_coerc : submatrixSmallestNonzeroSingularValue A * ‖u‖ ≤ ‖y - vHat‖ :=
    calc submatrixSmallestNonzeroSingularValue A * ‖u‖
        ≤ (colSubmatrixOp A J).smallestNonzeroSingularValue * ‖u‖ :=
            mul_le_mul_of_nonneg_right (submatrixSmallestNonzeroSingularValue_le A hJ_ne_zero)
              (norm_nonneg u)
      _ ≤ ‖colSubmatrixOp A J u‖ :=
            ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
              hu_mem
      _ = ‖y - vHat‖ := by rw [hu_apply]
  have hcs : ‖y - vHat‖ ^ 2 ≤ ‖u‖ * Real.sqrt (∑ j ∈ J₁, (w j - wHat j) ^ 2) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt J₁ (fun j ↦ σ j * μ j) (fun j ↦ w j - wHat j)
    have h2 : Real.sqrt (∑ j ∈ J₁, (σ j * μ j) ^ 2) ≤ ‖u‖ := by
      have hsub : ∑ j ∈ J₁, (σ j * μ j) ^ 2 ≤ ∑ j ∈ J, (σ j * μ j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ₁_sub (fun _ _ _ ↦ sq_nonneg _)
      rw [← hu_norm_sq] at hsub
      simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsub
    exact hnorm_sq_le_J₁.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)))
  have hcoord_J₁ : ∀ j ∈ J₁, (w j - wHat j) ^ 2 ≤
      ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
        ((w j - wHat j) * (x j - xHat j)) := fun j hj ↦
    errorBound_active_coord_ineq A hlam hxHat_ne y vHat hx_st hvHat_mem hc₀ hno_both hμ₀_nn
      hμ₀_K hμ₀_inact (Finset.mem_filter.mp hj).2
  have hmono (j : Fin n) : 0 ≤ (w j - wHat j) * (x j - xHat j) := by
    have hxj : x j = Real.softThreshold lam (w j) :=
      (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hx_st).trans
        (EuclideanSpace.softThreshold_apply lam w j)
    have hxHatj : xHat j = Real.softThreshold lam (wHat j) :=
      (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hxHat_st).trans
        (EuclideanSpace.softThreshold_apply lam wHat j)
    rw [hxj, hxHatj]
    rcases le_total (wHat j) (w j) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.monotone_softThreshold lam h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.monotone_softThreshold lam h))
  have hres_eq : Matrix.toEuclideanLin A (x - xHat) =
      Matrix.toEuclideanLin A x - WithLp.toLp 2 b := by
    rw [map_sub]; congr 1; ext i; simp [Matrix.toLpLin_apply, hxHat.1]
  have hsum_J₁ : ∑ j ∈ J₁, (w j - wHat j) ^ 2 ≤
      ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
        ⟪y - vHat, Matrix.toEuclideanLin A x - WithLp.toLp 2 b⟫_ℝ := by
    have hstep1 : ∑ j ∈ J₁, (w j - wHat j) ^ 2 ≤
        ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
          ∑ j ∈ J₁, (w j - wHat j) * (x j - xHat j) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hcoord_J₁
    have hstep2 : ∑ j ∈ J₁, (w j - wHat j) * (x j - xHat j) ≤
        ∑ j : Fin n, (w j - wHat j) * (x j - xHat j) := Finset.sum_le_univ_sum_of_nonneg hmono
    have hstep3 : ∑ j : Fin n, (w j - wHat j) * (x j - xHat j) =
        ⟪y - vHat, Matrix.toEuclideanLin A x - WithLp.toLp 2 b⟫_ℝ := by
      have hin : ∑ j : Fin n, (w j - wHat j) * (x j - xHat j) = ⟪w - wHat, x - xHat⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.sub_apply, star_trivial, mul_comm]
      rw [hin]; dsimp only [w, wHat]
      rw [← map_sub (Matrix.toEuclideanLin Aᵀ) y vHat, inner_toEuclideanLin_transpose_eq, hres_eq]
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 hM_nn).trans_eq (congrArg _ hstep3))
  exact errorBound_scalar_cancel hσ_pos hy_pos hM_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hσ_coerc hcs hsum_J₁ (real_inner_le_norm _ _)

/-- Repaired Lemma `` (`\eqref{error}`, parameterized by dual variable `y` and
nonzero Basis Pursuit solution `xHat`): for `0 < lam`, if `xHat ≠ 0` solves
`IsBpSolution A b lam xHat`, and `xStar = Matrix.toEuclideanLin Aᵀ y` lies in
`Optimization.hilbertSubdiff (bpObjective lam) x`, then
`D_f^{x*}(x, xHat) ≤ (1 / σ̃_min(A)^2) * ((|xHat|_min + 2λ) / |xHat|_min) * ‖A x - b‖^2`. -/
theorem bregmanDist_bpObjective_le_errorBound_of_xHat {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat)
    (hxHat_ne : xHat ≠ 0) {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hx : Matrix.toEuclideanLin Aᵀ y ∈ Optimization.hilbertSubdiff (bpObjective lam) x) :
    bregmanDist (bpObjective lam) (Matrix.toEuclideanLin Aᵀ y) x xHat ≤
      (1 / submatrixSmallestNonzeroSingularValue A ^ 2) *
        ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
        ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by
  classical
  let w : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Aᵀ y
  have hx_st : x = EuclideanSpace.softThreshold lam w :=
    (mem_hilbertSubdiff_bpObjective_iff hlam.le x w).mp hx
  let a₀ : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin m) :=
    Sum.elim (fun j ↦ colVec A j) (fun j ↦ -colVec A j)
  let b₀ : Fin n ⊕ Fin n → ℝ :=
    Sum.elim (dualSubgradUpper lam xHat) (fun j ↦ -dualSubgradLower lam xHat j)
  let V : Set (EuclideanSpace ℝ (Fin m)) :=
    {v : EuclideanSpace ℝ (Fin m) | ∀ idx, ⟪a₀ idx, v⟫_ℝ ≤ b₀ idx}
  have hV_ne : V.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := exists_transpose_mem_hilbertSubdiff_of_isBpSolution A b hlam.le hxHat
    exact ⟨v₀, (mem_dualPolyhedron_iff A hlam.le xHat v₀).mpr hv₀⟩
  have hV_poly : TauCeti.IsConvexPolyhedron V := TauCeti.isConvexPolyhedron_halfspaceInter a₀ b₀
  have hV_comp : IsComplete V := hV_poly.isClosed.isComplete
  have hV_conv : Convex ℝ V := hV_poly.convex
  let vHat : EuclideanSpace ℝ (Fin m) := GameTheory.hilbertProjection V hV_ne hV_comp hV_conv y
  have hvHat_mem : vHat ∈ V := GameTheory.hilbertProjection_mem V hV_ne hV_comp hV_conv y
  let wHat : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Aᵀ vHat
  have hwHat_sub : wHat ∈ Optimization.hilbertSubdiff (bpObjective lam) xHat :=
    (mem_dualPolyhedron_iff A hlam.le xHat vHat).mp hvHat_mem
  have hxHat_st : xHat = EuclideanSpace.softThreshold lam wHat :=
    (mem_hilbertSubdiff_bpObjective_iff hlam.le xHat wHat).mp hwHat_sub
  have hres_eq : Matrix.toEuclideanLin A (x - xHat) =
      Matrix.toEuclideanLin A x - WithLp.toLp 2 b := by
    rw [map_sub]; congr 1; ext i; simp [Matrix.toLpLin_apply, hxHat.1]
  have hbreg_le_inner : bregmanDist (bpObjective lam) w x xHat ≤
      ⟪y - vHat, Matrix.toEuclideanLin A x - WithLp.toLp 2 b⟫_ℝ := by
    have hsym := bregmanDist_symmetrized (bpObjective lam) w wHat x xHat
    have hnn := bregmanDist_nonneg hwHat_sub x
    have h2 : ⟪w - wHat, x - xHat⟫_ℝ =
        ⟪y - vHat, Matrix.toEuclideanLin A x - WithLp.toLp 2 b⟫_ℝ := by
      dsimp only [w, wHat]
      rw [← map_sub (Matrix.toEuclideanLin Aᵀ) y vHat, inner_toEuclideanLin_transpose_eq, hres_eq]
    linarith
  obtain ⟨c₀, hc₀_nn, hc₀_inact, hv_sum⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero a₀ b₀
    (v := y - vHat) (fun idx ↦ hvHat_mem idx)
    (fun v' hv' ↦ GameTheory.inner_hilbertProjection_le_zero hV_ne hV_comp hV_conv y hv')
  obtain ⟨K, μ₀, hK_li, hμ₀_nn, hμ₀_K, hμ₀_inact, hyvHat_eq⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nn hv_sum
  have hnorm_bound := errorBound_dualDiff_norm_le A b hlam hxHat hxHat_ne y vHat hx_st hvHat_mem
    hxHat_st hc₀_inact hK_li hμ₀_nn hμ₀_K hμ₀_inact hyvHat_eq
  have hcs_P : ⟪y - vHat, Matrix.toEuclideanLin A x - WithLp.toLp 2 b⟫_ℝ ≤
      ‖y - vHat‖ * ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ := real_inner_le_norm _ _
  calc bregmanDist (bpObjective lam) w x xHat
      ≤ ⟪y - vHat, Matrix.toEuclideanLin A x - WithLp.toLp 2 b⟫_ℝ := hbreg_le_inner
    _ ≤ ‖y - vHat‖ * ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ := hcs_P
    _ ≤ ((1 / submatrixSmallestNonzeroSingularValue A ^ 2) *
          ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
          ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖) *
          ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ :=
          mul_le_mul_of_nonneg_right hnorm_bound (norm_nonneg _)
    _ = (1 / submatrixSmallestNonzeroSingularValue A ^ 2) *
          ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
          ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by ring

/-- Repaired Lemma `` (`\eqref{error}`) in exact range-intersection form: for
`lam > 0`, `b ≠ 0`, Basis Pursuit solution `IsBpSolution A b lam xHat`, and
`xStar ∈ Optimization.hilbertSubdiff (bpObjective lam) x ∩ LinearMap.range (Aᵀ)`,
`D_f^{x*}(x, xHat) ≤ (1 / σ̃_min(A)^2) * ((|xHat|_min + 2λ) / |xHat|_min) * ‖A x - b‖^2`. -/
theorem bregmanDist_bpObjective_le_errorBound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hb : b ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat)
    {x xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ Optimization.hilbertSubdiff (bpObjective lam) x)
    (hx_range : xStar ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ)) :
    bregmanDist (bpObjective lam) xStar x xHat ≤
      (1 / submatrixSmallestNonzeroSingularValue A ^ 2) *
        ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
        ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by
  obtain ⟨y, rfl⟩ := hx_range
  exact bregmanDist_bpObjective_le_errorBound_of_xHat hlam hxHat (isBpSolution_ne_zero hb hxHat) hx

private lemma bregmanDist_bpObjective_zero_le_of_mem_ker_orth {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hAne : A ≠ 0) {b : Fin m → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A *ᵥ xHat.ofLp = b)
    {x xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ Optimization.hilbertSubdiff (bpObjective 0) x)
    (hmem : x - xHat ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ) :
    bregmanDist (bpObjective 0) xStar x xHat ≤
      (1 / (2 * (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2)) *
        ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by
  have hx_eq : xStar = x := by
    have hst := (mem_hilbertSubdiff_bpObjective_iff le_rfl x xStar).mp hx
    rw [EuclideanSpace.softThreshold_zero_left] at hst
    exact hst.symm
  have hf : bpObjective (n := n) 0 = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; simp [bpObjective_def]
  have hbreg : bregmanDist (bpObjective 0) xStar x xHat = (1 / 2 : ℝ) * ‖x - xHat‖ ^ 2 := by
    rw [hx_eq, hf]
    exact bregmanDist_half_norm_sq x xHat
  rw [hbreg]
  have hT_ne : (Matrix.toEuclideanLin A).toContinuousLinearMap ≠ 0 := fun h0 ↦ hAne (by
    ext i j
    have h0' : (Matrix.toEuclideanLin A).toContinuousLinearMap (EuclideanSpace.single j 1) = 0 := by
      rw [h0, zero_apply]
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) h0'
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single] using hi)
  have hσ_pos : 0 < (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue :=
    (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff _).mpr hT_ne
  have hmem' : x - xHat ∈
      (LinearMap.ker (Matrix.toEuclideanLin A).toContinuousLinearMap.toLinearMap)ᗮ := hmem
  have hcoerc :=
    ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hmem'
  have hApply : (Matrix.toEuclideanLin A).toContinuousLinearMap (x - xHat) =
      Matrix.toEuclideanLin A x - WithLp.toLp 2 b := by
    change Matrix.toEuclideanLin A (x - xHat) = _
    rw [map_sub]; congr 1; ext i; simp [Matrix.toLpLin_apply, hxHat]
  rw [hApply] at hcoerc
  have hsq : (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 *
      ‖x - xHat‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hσ_pos.le (norm_nonneg _)) hcoerc 2
    rwa [mul_pow] at this
  have hle : ‖x - xHat‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 /
      (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hσ_pos)).mpr hsq
  calc (1 / 2 : ℝ) * ‖x - xHat‖ ^ 2
      ≤ (1 / 2 : ℝ) * (‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 /
          (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = (1 / (2 *
          (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2)) *
          ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by ring

/-- Remark `\eqref{eq}` (`lines 471–474`): when `λ = 0`, `A ≠ 0`, and `A` has full column rank
(`Function.Injective (Matrix.toEuclideanLin A)`), any feasible `xHat` (`A *ᵥ xHat.ofLp = b`) and
`xStar ∈ Optimization.hilbertSubdiff (bpObjective 0) x` satisfy
`D_f^{x*}(x, xHat) ≤ (1 / (2 * σ_min(A)^2)) * ‖A x - b‖^2`. -/
theorem bregmanDist_bpObjective_zero_le_of_injective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hAne : A ≠ 0) (hA : Function.Injective (Matrix.toEuclideanLin A)) {b : Fin m → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A *ᵥ xHat.ofLp = b)
    {x xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ Optimization.hilbertSubdiff (bpObjective 0) x) :
    bregmanDist (bpObjective 0) xStar x xHat ≤
      (1 / (2 * (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2)) *
        ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by
  have hmem : x - xHat ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hA, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  exact bregmanDist_bpObjective_zero_le_of_mem_ker_orth hAne hxHat hx hmem

/-- Range-subspace `λ = 0` error bound (valid even without full column rank): for `A ≠ 0`,
`IsBpSolution A b 0 xHat`, `xStar ∈ Optimization.hilbertSubdiff (bpObjective 0) x`, and
`xStar ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ)`,
`D_f^{x*}(x, xHat) ≤ (1 / (2 * σ_min^+(A)^2)) * ‖A x - b‖^2`. -/
theorem bregmanDist_bpObjective_zero_le_of_mem_range_transpose {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hAne : A ≠ 0) {b : Fin m → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b 0 xHat)
    {x xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ Optimization.hilbertSubdiff (bpObjective 0) x)
    (hx_range : xStar ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ)) :
    bregmanDist (bpObjective 0) xStar x xHat ≤
      (1 / (2 * (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2)) *
        ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by
  have hx_eq : xStar = x := by
    have hst := (mem_hilbertSubdiff_bpObjective_iff le_rfl x xStar).mp hx
    rw [EuclideanSpace.softThreshold_zero_left] at hst
    exact hst.symm
  obtain ⟨v₀, hv₀⟩ := exists_transpose_mem_hilbertSubdiff_of_isBpSolution A b le_rfl hxHat
  have hxHat_eq : xHat = Matrix.toEuclideanLin Aᵀ v₀ := by
    have hst := (mem_hilbertSubdiff_bpObjective_iff le_rfl xHat _).mp hv₀
    rwa [EuclideanSpace.softThreshold_zero_left] at hst
  have hsub_range : x - xHat ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ) :=
    (LinearMap.range (Matrix.toEuclideanLin Aᵀ)).sub_mem (hx_eq ▸ hx_range) ⟨v₀, hxHat_eq.symm⟩
  have hrange_eq : LinearMap.range (Matrix.toEuclideanLin Aᵀ) =
      (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ := by
    have hadj : Matrix.toEuclideanLin Aᵀ = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
      exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    rw [hadj, ← LinearMap.orthogonal_ker (Matrix.toEuclideanLin A)]
  exact bregmanDist_bpObjective_zero_le_of_mem_ker_orth hAne hxHat.1 hx (hrange_eq ▸ hsub_range)

/-- Non-vacuity witness on a non-diagonal underdetermined `1 × 2` system `A = [[3/5, 4/5]]`,
`b = ![4/15]`, `lam = 1`, sparse Basis Pursuit solution `xHat = (0, 1/3)`, and dual point
`y = ![3]`, verifying every hypothesis and conclusion of `bregmanDist_bpObjective_le_errorBound`
with `0 < bregmanDist`, `absMinNonzero xHat = 1/3`, and
`submatrixSmallestNonzeroSingularValue A ≤ 3/5 < 1`. -/
theorem errorbound_finTwo_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 3 / 5 else 4 / 5
    let b : Fin 1 → ℝ := fun _ ↦ 4 / 15
    let xHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 / 3)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanLin Aᵀ y
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.softThreshold 1 xStar
    b ≠ 0 ∧
      IsBpSolution A b 1 xHat ∧
      xHat ≠ 0 ∧
      absMinNonzero xHat = 1 / 3 ∧
      0 < submatrixSmallestNonzeroSingularValue A ∧
      submatrixSmallestNonzeroSingularValue A ≤ 3 / 5 ∧
      xStar ∈ Optimization.hilbertSubdiff (bpObjective 1) x ∧
      xStar ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ) ∧
      0 < bregmanDist (bpObjective 1) xStar x xHat ∧
      bregmanDist (bpObjective 1) xStar x xHat ≤
        (1 / submatrixSmallestNonzeroSingularValue A ^ 2) *
          ((absMinNonzero xHat + 2 * 1) / absMinNonzero xHat) *
          ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by
  intro A b xHat y xStar x
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [b] at this
  have hxHat_feas : A *ᵥ xHat.ofLp = b := by
    ext i; fin_cases i
    simp [A, b, xHat, Matrix.mulVec, dotProduct, EuclideanSpace.single]; norm_num
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (5 / 3 : ℝ)
  have hxHat_sub : Matrix.toEuclideanLin Aᵀ v₀ ∈
      Optimization.hilbertSubdiff (bpObjective 1) xHat := by
    rw [mem_hilbertSubdiff_bpObjective_iff zero_le_one]
    ext j; fin_cases j
    · have hidx : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      have h0 : (Matrix.toEuclideanLin Aᵀ v₀) 0 = 1 := by
        rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [A, v₀, colVec_apply]
      rw [hidx, EuclideanSpace.softThreshold_apply, h0,
        Real.softThreshold_of_abs_le (by norm_num)]
      simp [xHat, EuclideanSpace.single]
    · have hidx : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      have h1 : (Matrix.toEuclideanLin Aᵀ v₀) 1 = 4 / 3 := by
        rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [A, v₀, colVec_apply]
      rw [hidx, EuclideanSpace.softThreshold_apply, h1,
        Real.softThreshold_of_ge zero_le_one (by norm_num)]
      simp [xHat, EuclideanSpace.single]; norm_num
  have hsol : IsBpSolution A b 1 xHat :=
    isBpSolution_of_mem_hilbertSubdiff_range_transpose A b 1 hxHat_feas hxHat_sub
  have hxHat_ne : xHat ≠ 0 := isBpSolution_ne_zero hb_ne hsol
  have habs_min : absMinNonzero xHat = 1 / 3 := by
    have hset : {j : Fin 2 | xHat j ≠ 0} = {1} := by
      ext j; fin_cases j <;> simp [xHat, EuclideanSpace.single]
    have himg : ((fun j : Fin 2 ↦ |xHat j|) '' {j : Fin 2 | xHat j ≠ 0}) = {1 / 3} := by
      rw [hset]; ext r; simp [xHat, EuclideanSpace.single]
    rw [absMinNonzero_def, dite_eq_left hxHat_ne, himg, csInf_singleton]
  have hA_ne : A ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; norm_num [A] at this
  have hσ_pos : 0 < submatrixSmallestNonzeroSingularValue A :=
    (submatrixSmallestNonzeroSingularValue_pos_iff A).mpr hA_ne
  have hσ_le : submatrixSmallestNonzeroSingularValue A ≤ 3 / 5 := by
    have hJ : colSubmatrixOp A {0} ≠ 0 :=
      colSubmatrixOp_ne_zero_of_exists_colVec_ne_zero A ⟨0, Finset.mem_singleton_self 0, fun hc ↦
        by have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hc; norm_num [A] at h0⟩
    have hnorm : ‖colSubmatrixOp A {0}‖ ≤ 3 / 5 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
      let idx₀ : ({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩
      have hidx : idx₀.1 = 0 := rfl
      have hcoord : colSubmatrixOp A {0} u 0 = (3 / 5 : ℝ) * u idx₀ := by
        rw [colSubmatrixOp_apply, Fintype.sum_unique]
        have heq : (default : ({0} : Finset (Fin 2))) = idx₀ := Subsingleton.elim _ _
        simp [A, heq, hidx]
      have hu_coord : |u idx₀| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u idx₀
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, hcoord, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left hu_coord (by norm_num)
    exact (submatrixSmallestNonzeroSingularValue_le A hJ).trans
      ((ContinuousLinearMap.smallestNonzeroSingularValue_le_opNorm _).trans hnorm)
  have hx_sub : xStar ∈ Optimization.hilbertSubdiff (bpObjective 1) x :=
    (mem_hilbertSubdiff_bpObjective_iff zero_le_one x xStar).mpr rfl
  have hx_range : xStar ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ) := ⟨y, rfl⟩
  have hne_x : x ≠ xHat := fun h0 ↦ by
    have hc0 : x 0 = xHat 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    have hw0 : xStar 0 = 9 / 5 := by
      rw [show xStar = Matrix.toEuclideanLin Aᵀ y from rfl, ← inner_colVec,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [A, y, colVec_apply]; norm_num
    have hx0 : x 0 = 4 / 5 := by
      rw [show x = EuclideanSpace.softThreshold 1 xStar from rfl,
        EuclideanSpace.softThreshold_apply, hw0, Real.softThreshold_of_ge zero_le_one (by norm_num)]
      norm_num
    have hxHat0 : xHat 0 = 0 := by simp [xHat, EuclideanSpace.single]
    linarith
  have hbreg_pos : 0 < bregmanDist (bpObjective 1) xStar x xHat :=
    lt_of_le_of_ne (bregmanDist_nonneg hx_sub xHat) fun hz ↦ hne_x
      ((bregmanDist_eq_zero_iff one_pos (strongConvexOn_bpObjective zero_le_one) hx_sub).mp
        hz.symm)
  exact ⟨hb_ne, hsol, hxHat_ne, habs_min, hσ_pos, hσ_le, hx_sub, hx_range, hbreg_pos,
    bregmanDist_bpObjective_le_errorBound hb_ne one_pos hsol hx_sub hx_range⟩

end ErrorBound

end Papers.arxiv_2101_04807
