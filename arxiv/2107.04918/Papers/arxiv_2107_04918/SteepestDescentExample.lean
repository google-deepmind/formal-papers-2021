module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: James V. Burke, Qiuying Lin
- Title: Convergence of the Gradient Sampling Algorithm on Directionally Lipschitz Functions
- Identifier: arXiv:2107.04918 (v1, submitted 2021-07-10)
- Source URL: https://arxiv.org/abs/2107.04918
- Copyright: Copyright (c) 2021 James V. Burke, Qiuying Lin (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties or conditions of any kind
  (CC BY 4.0 Section 5).
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; statements and proofs have been formalized and restructured for Lean 4.
- Non-endorsement: Neither the original authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2107_04918.SteepestDescentDuality

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 1: Non-Degeneracy of Steepest Descent Direction

This module formalizes Example 1 of Burke and Lin (`arXiv:2107.04918`, Section 2.4,
lines 1250–1266): for `h(x) = ⟪(-1, β), x⟫ + dist(x | ℝ²_+)^{1/2}` on `ℝ²`, we prove:

- `example1Fun_innerErealClarkeSubdiff_zero`: `∂̄ h(0) = (-1, β) + ℝ²_-`.
- `example1Fun_innerErealClarkeHorizonSubdiff_zero` and `example1Fun_polarSet_horizonSubdiff_zero`:
  `∂̄^∞ h(0) = ℝ²_-` and `(∂̄^∞ h(0))^* = ℝ²_+`.
- `example1Fun_neg_proj_dichotomy`: `-proj_{∂̄ h(0)}(0) = (1, 0) ∉ interior (∂̄^∞ h(0))^*` when
  `β ≥ 0`, whereas `-proj_{∂̄ h(0)}(0) = (1, -β) ∈ interior (∂̄^∞ h(0))^*` when `β < 0`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2107_04918

section Example1

/-- Non-negative quadrant `ℝ²_+ = {x ∈ ℝ² | 0 ≤ x₀ ∧ 0 ≤ x₁}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def nonnegQuadrant2D : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Non-positive quadrant `ℝ²_- = {x ∈ ℝ² | x₀ ≤ 0 ∧ x₁ ≤ 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def nonposQuadrant2D : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 0 ∧ x 1 ≤ 0}

/-- The objective function `h(x) = ⟪(-1, β), x⟫ + dist(x | ℝ²_+)^{1/2}` of Example 1. -/
@[expose]
noncomputable def example1Fun (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -x 0 + β * x 1 + Real.sqrt (Metric.infDist x nonnegQuadrant2D)

/-- Shifted Clarke subdifferential set `C_β = (-1, β) + ℝ²_- = {v | v₀ ≤ -1 ∧ v₁ ≤ β}` in
Example 1. -/
@[expose]
def example1SubdiffSet (β : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 ≤ -1 ∧ v 1 ≤ β}

/-- `example1SubdiffSet β` is nonempty, closed, and convex. -/
theorem example1SubdiffSet_props (β : ℝ) :
    (example1SubdiffSet β).Nonempty ∧ IsClosed (example1SubdiffSet β) ∧
      Convex ℝ (example1SubdiffSet β) := by
  refine ⟨⟨!₂[-1, β], by simp [example1SubdiffSet]⟩,
    (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const), ?_⟩
  rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b ha hb hab
  change (a • u + b • v).ofLp 0 ≤ -1 ∧ (a • u + b • v).ofLp 1 ≤ β
  change u.ofLp 0 ≤ -1 at hu0; change u.ofLp 1 ≤ β at hu1
  change v.ofLp 0 ≤ -1 at hv0; change v.ofLp 1 ≤ β at hv1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hβ_eq : a * β + b * β = β := by linear_combination β * hab
  exact ⟨by nlinarith,
    by nlinarith [mul_nonneg ha (sub_nonneg.2 hu1), mul_nonneg hb (sub_nonneg.2 hv1)]⟩

/-- The horizon cone of `example1SubdiffSet β` is `nonposQuadrant2D`. -/
theorem horizonCone_example1SubdiffSet (β : ℝ) :
    horizonCone (example1SubdiffSet β) = nonposQuadrant2D := by
  obtain ⟨hne, hclosed, hconv⟩ := example1SubdiffSet_props β
  rw [horizonCone_eq_recessionCone hconv hclosed hne]
  ext w
  simp only [SetLike.mem_coe, Set.mem_recessionCone, example1SubdiffSet, nonposQuadrant2D,
    Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨fun hw ↦ ?_, fun ⟨hw0, hw1⟩ x ⟨hx0, hx1⟩ t ht ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have h0 := hw !₂[-1, β] (by simp) 1 zero_le_one
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0
  exact ⟨by linarith [h0.1], by linarith [h0.2]⟩

/-- The polar of `horizonCone (example1SubdiffSet β)` is `nonnegQuadrant2D`. -/
theorem polarSet_horizonCone_example1SubdiffSet (β : ℝ) :
    polarSet (horizonCone (example1SubdiffSet β)) = nonnegQuadrant2D := by
  have hcone : IsCone nonposQuadrant2D :=
    ⟨by simp [nonposQuadrant2D], fun x ⟨hx0, hx1⟩ t ht ↦
      ⟨mul_nonpos_of_nonneg_of_nonpos ht hx0, mul_nonpos_of_nonneg_of_nonpos ht hx1⟩⟩
  rw [horizonCone_example1SubdiffSet, polarSet_eq_polarCone_of_isCone hcone]
  ext v
  simp only [Optimization.mem_polarCone_iff, nonposQuadrant2D, nonnegQuadrant2D, Set.mem_ofPred_eq,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  refine ⟨fun hv ↦ ?_, fun ⟨hv0, hv1⟩ w ⟨hw0, hw1⟩ ↦ by nlinarith⟩
  have h0 := hv !₂[-1, 0] (by simp)
  have h1 := hv !₂[0, -1] (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨by linarith, by linarith⟩

private lemma example1Fun_continuous (β : ℝ) : Continuous (example1Fun β) := by
  unfold example1Fun
  exact ((PiLp.continuous_apply 2 _ 0).neg.add
    (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).add
    (Metric.continuous_infDist_pt nonnegQuadrant2D).sqrt

private lemma example1Fun_isLocallyLowerSemicontinuousAt (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.IsLocallyLowerSemicontinuousAt
      (fun z ↦ (example1Fun β z : EReal)) x := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1, zero_lt_one, fun α _ ↦ ?_⟩
  have heq : {v : EuclideanSpace ℝ (Fin 2) | ‖v - x‖ ≤ 1 ∧ ((example1Fun β v : EReal) ≤ α)} =
      Metric.closedBall x 1 ∩ {v | example1Fun β v ≤ α} := by
    ext v; simp [Metric.mem_closedBall, dist_eq_norm, EReal.coe_le_coe_iff]
  rw [heq]
  exact Metric.isClosed_closedBall.inter
    (isClosed_le (example1Fun_continuous β) continuous_const)

private lemma hasGradientAt_mem_innerFrechetSubdiff
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasGradientAt f g x) :
    g ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have ho := (hasGradientAt_iff_hasFDerivAt.1 hf).isLittleO.def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ho
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  have h1 := hball (by simpa [dist_eq_norm] using hy)
  simp only [Real.norm_eq_abs] at h1
  have hle := neg_le_of_abs_le h1
  change -(ε * ‖y - x‖) ≤ f y - f x - ⟪g, y - x⟫_ℝ at hle
  linarith

private lemma tendsto_vec2 {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun k : ℕ ↦ (!₂[a k, b k] : EuclideanSpace ℝ (Fin 2))) atTop (𝓝 !₂[a₀, b₀]) := by
  rw [Metric.tendsto_atTop] at ha hb ⊢
  intro ε hε
  obtain ⟨Na, hNa⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨Nb, hNb⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨max Na Nb, fun k hk ↦ ?_⟩
  have hka := hNa k (le_of_max_le_left hk)
  have hkb := hNb k (le_of_max_le_right hk)
  rw [Real.dist_eq] at hka hkb
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  have hsq : |a k - a₀| ^ 2 + |b k - b₀| ^ 2 ≤ (|a k - a₀| + |b k - b₀|) ^ 2 := by
    nlinarith [abs_nonneg (a k - a₀), abs_nonneg (b k - b₀)]
  calc Real.sqrt (|a k - a₀| ^ 2 + |b k - b₀| ^ 2)
      ≤ Real.sqrt ((|a k - a₀| + |b k - b₀|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |a k - a₀| + |b k - b₀| := Real.sqrt_sq (by positivity)
    _ < ε := by linarith

private lemma vec2_zero_eq :
    (!₂[(0 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i; fin_cases i <;> simp

private lemma infDist_nonnegQuadrant2D_of_neg_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 < 0) (hx1 : 0 < x 1) :
    Metric.infDist x nonnegQuadrant2D = -x 0 := by
  refine le_antisymm ?_ ?_
  · have hmem : (!₂[0, x.ofLp 1] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegQuadrant2D := by
      simp [nonnegQuadrant2D, hx1.le]
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Real.dist_eq, abs_zero]
    have hsq : |x.ofLp 0 - 0| ^ 2 + 0 ^ 2 = (-x.ofLp 0) ^ 2 := by
      rw [sub_zero, sq_abs]; ring
    rw [hsq]
    exact Real.sqrt_sq (neg_pos.2 hx0).le
  · refine (Metric.le_infDist ⟨0, by simp [nonnegQuadrant2D]⟩).2 fun y hy ↦ ?_
    have hy0 : 0 ≤ y.ofLp 0 := hy.1
    have hcomp : |x.ofLp 0 - y.ofLp 0| ≤ dist x y := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (x - y) 0
    have habs : -x.ofLp 0 ≤ |x.ofLp 0 - y.ofLp 0| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    exact habs.trans hcomp

private lemma infDist_nonnegQuadrant2D_of_pos_neg {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : x 1 < 0) :
    Metric.infDist x nonnegQuadrant2D = -x 1 := by
  refine le_antisymm ?_ ?_
  · have hmem : (!₂[x.ofLp 0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegQuadrant2D := by
      simp [nonnegQuadrant2D, hx0.le]
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Real.dist_eq, abs_zero]
    have hsq : 0 ^ 2 + |x.ofLp 1 - 0| ^ 2 = (-x.ofLp 1) ^ 2 := by
      rw [sub_zero, sq_abs]; ring
    rw [hsq]
    exact Real.sqrt_sq (neg_pos.2 hx1).le
  · refine (Metric.le_infDist ⟨0, by simp [nonnegQuadrant2D]⟩).2 fun y hy ↦ ?_
    have hy1 : 0 ≤ y.ofLp 1 := hy.2
    have hcomp : |x.ofLp 1 - y.ofLp 1| ≤ dist x y := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (x - y) 1
    have habs : -x.ofLp 1 ≤ |x.ofLp 1 - y.ofLp 1| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    exact habs.trans hcomp

private lemma infDist_nonnegQuadrant2D_add_smul_le {x e : EuclideanSpace ℝ (Fin 2)}
    (he : e ∈ nonnegQuadrant2D) {s : ℝ} (hs : 0 ≤ s) :
    Metric.infDist (x + s • e) nonnegQuadrant2D ≤ Metric.infDist x nonnegQuadrant2D := by
  refine (Metric.le_infDist ⟨0, by simp [nonnegQuadrant2D]⟩).2 fun y hy ↦ ?_
  have hmem : y + s • e ∈ nonnegQuadrant2D := by
    change 0 ≤ (y + s • e).ofLp 0 ∧ 0 ≤ (y + s • e).ofLp 1
    have hy0 : 0 ≤ y.ofLp 0 := hy.1
    have hy1 : 0 ≤ y.ofLp 1 := hy.2
    have he0 : 0 ≤ e.ofLp 0 := he.1
    have he1 : 0 ≤ e.ofLp 1 := he.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
  simp [dist_eq_norm, add_sub_add_right_eq_sub]

private lemma mem_innerFrechetSubdiff_example1Fun_bounds {β : ℝ}
    {x w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun z ↦ (example1Fun β z : EReal)) x) :
    w ∈ example1SubdiffSet β := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hw
  obtain ⟨_, _, hlim⟩ := hw
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    let s : ℝ := min (δ / 2) 1
    have hs_pos : 0 < s := lt_min (half_pos hδ) zero_lt_one
    let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have he0_norm : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [e0, Fin.sum_univ_two]
    have hdist : ‖(x + s • e0) - x‖ < δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, he0_norm, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hsub := hball (x + s • e0) hdist
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hsub
    have hinf_le : Metric.infDist (x + s • e0) nonnegQuadrant2D ≤
        Metric.infDist x nonnegQuadrant2D :=
      infDist_nonnegQuadrant2D_add_smul_le (by simp [e0, nonnegQuadrant2D]) hs_pos.le
    have hf_le : example1Fun β (x + s • e0) ≤ example1Fun β x - s := by
      unfold example1Fun
      have hsq : Real.sqrt (Metric.infDist (x + s • e0) nonnegQuadrant2D) ≤
          Real.sqrt (Metric.infDist x nonnegQuadrant2D) := Real.sqrt_le_sqrt hinf_le
      change -(x + s • e0).ofLp 0 + β * (x + s • e0).ofLp 1 +
          Real.sqrt (Metric.infDist (x + s • e0) nonnegQuadrant2D) ≤
        -x.ofLp 0 + β * x.ofLp 1 + Real.sqrt (Metric.infDist x nonnegQuadrant2D) - s
      simp only [e0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      linarith
    have hinner : ⟪w, (x + s • e0) - x⟫_ℝ = s * w.ofLp 0 := by
      rw [add_sub_cancel_left, real_inner_smul_right]
      simp [e0, PiLp.inner_apply, Fin.sum_univ_two]
    have hnorm : ‖(x + s • e0) - x‖ = s := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, he0_norm, mul_one]
    rw [hinner, hnorm] at hsub
    have hmul : s * w.ofLp 0 ≤ s * (-1 + ε) := by linarith
    exact (mul_le_mul_iff_of_pos_left hs_pos).1 hmul
  · obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    let s : ℝ := min (δ / 2) 1
    have hs_pos : 0 < s := lt_min (half_pos hδ) zero_lt_one
    let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have he1_norm : ‖e1‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [e1, Fin.sum_univ_two]
    have hdist : ‖(x + s • e1) - x‖ < δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, he1_norm, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hsub := hball (x + s • e1) hdist
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hsub
    have hinf_le : Metric.infDist (x + s • e1) nonnegQuadrant2D ≤
        Metric.infDist x nonnegQuadrant2D :=
      infDist_nonnegQuadrant2D_add_smul_le (by simp [e1, nonnegQuadrant2D]) hs_pos.le
    have hf_le : example1Fun β (x + s • e1) ≤ example1Fun β x + s * β := by
      unfold example1Fun
      have hsq : Real.sqrt (Metric.infDist (x + s • e1) nonnegQuadrant2D) ≤
          Real.sqrt (Metric.infDist x nonnegQuadrant2D) := Real.sqrt_le_sqrt hinf_le
      change -(x + s • e1).ofLp 0 + β * (x + s • e1).ofLp 1 +
          Real.sqrt (Metric.infDist (x + s • e1) nonnegQuadrant2D) ≤
        -x.ofLp 0 + β * x.ofLp 1 + Real.sqrt (Metric.infDist x nonnegQuadrant2D) + s * β
      simp only [e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      linarith
    have hinner : ⟪w, (x + s • e1) - x⟫_ℝ = s * w.ofLp 1 := by
      rw [add_sub_cancel_left, real_inner_smul_right]
      simp [e1, PiLp.inner_apply, Fin.sum_univ_two]
    have hnorm : ‖(x + s • e1) - x‖ = s := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, he1_norm, mul_one]
    rw [hinner, hnorm] at hsub
    have hmul : s * w.ofLp 1 ≤ s * (β + ε) := by linarith
    exact (mul_le_mul_iff_of_pos_left hs_pos).1 hmul

private lemma innerErealClarkeSubdiff_example1Fun_zero_subset (β : ℝ) :
    VariationalAnalysis.innerErealClarkeSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 ⊆
      example1SubdiffSet β := by
  obtain ⟨_, hclosed, hconv⟩ := example1SubdiffSet_props β
  rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add
    (example1Fun_isLocallyLowerSemicontinuousAt β 0)]
  refine closure_minimal ?_ hclosed
  have hlim_sub : VariationalAnalysis.innerLimitingSubdiff
      (fun x ↦ (example1Fun β x : EReal)) 0 ⊆ example1SubdiffSet β := by
    intro v hv_lim
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hv_lim
    obtain ⟨_, _, xseq, φseq, hφ_mem, _, _, hφ_lim⟩ := hv_lim
    have hw_lim : Tendsto (fun k ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (φseq k)) atTop (𝓝 v) := by
      have hmap :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.tendsto
          (innerSL ℝ v)
      have hsymm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (innerSL ℝ v) = v :=
        LinearIsometryEquiv.symm_apply_apply _ _
      rw [hsymm] at hmap
      exact hmap.comp hφ_lim
    refine hclosed.mem_of_tendsto hw_lim (Eventually.of_forall fun k ↦ ?_)
    apply mem_innerFrechetSubdiff_example1Fun_bounds
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
    simpa using hφ_mem k
  have hhzn_sub : VariationalAnalysis.innerHorizonSubdiff
      (fun x ↦ (example1Fun β x : EReal)) 0 ⊆ nonposQuadrant2D := by
    intro d hd_hzn
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq] at hd_hzn
    obtain ⟨_, _, _, dseq, tseq, ht_pos, ht_lim, hd_mem, _, _, htd_lim⟩ := hd_hzn
    have hd_bd : ∀ k, dseq k ∈ example1SubdiffSet β :=
      fun k ↦ mem_innerFrechetSubdiff_example1Fun_bounds (hd_mem k)
    refine ⟨le_of_tendsto_of_tendsto'
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp htd_lim)
        tendsto_const_nhds fun k ↦ ?_,
      le_of_tendsto_of_tendsto'
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp htd_lim)
        (by simpa using ht_lim.mul_const β) fun k ↦ ?_⟩
    · change tseq k * (dseq k).ofLp 0 ≤ 0
      have h0 : (dseq k).ofLp 0 ≤ -1 := (hd_bd k).1
      nlinarith [ht_pos k]
    · change tseq k * (dseq k).ofLp 1 ≤ tseq k * β
      have h1 : (dseq k).ofLp 1 ≤ β := (hd_bd k).2
      exact mul_le_mul_of_nonneg_left h1 (ht_pos k).le
  have hconv_hzn : Convex ℝ nonposQuadrant2D := by
    rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b ha hb _
    change (a • u + b • v).ofLp 0 ≤ 0 ∧ (a • u + b • v).ofLp 1 ≤ 0
    change u.ofLp 0 ≤ 0 at hu0; change u.ofLp 1 ≤ 0 at hu1
    change v.ofLp 0 ≤ 0 at hv0; change v.ofLp 1 ≤ 0 at hv1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  rintro _ ⟨v, hv, d, hd, rfl⟩
  have hv' := convexHull_min hlim_sub hconv hv
  have hd' := convexHull_min hhzn_sub hconv_hzn hd
  change (v + d).ofLp 0 ≤ -1 ∧ (v + d).ofLp 1 ≤ β
  have hv0 : v.ofLp 0 ≤ -1 := hv'.1
  have hv1 : v.ofLp 1 ≤ β := hv'.2
  have hd0 : d.ofLp 0 ≤ 0 := hd'.1
  have hd1 : d.ofLp 1 ≤ 0 := hd'.2
  simp only [PiLp.add_apply]
  exact ⟨by linarith, by linarith⟩

private lemma hasFDerivAt_neg_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0)
      (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.neg

private lemma hasFDerivAt_neg_coord1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 1)
      (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.neg

private lemma hasGradientAt_example1Linear (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0 + β * z 1) !₂[-1, β] x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ β * z 1)
      (β • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.const_mul β
  convert (hasFDerivAt_neg_coord0 x).add h1 using 1
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma example1Fun_hasGradientAt_pos_pos {β : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    HasGradientAt (example1Fun β) !₂[-1, β] x := by
  have heq : example1Fun β =ᶠ[𝓝 x] fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0 + β * z 1 := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 0 < z 1} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
    filter_upwards [hopen.mem_nhds ⟨hx0, hx1⟩] with z ⟨hz0, hz1⟩
    have hinf : Metric.infDist z nonnegQuadrant2D = 0 :=
      Metric.infDist_zero_of_mem ⟨hz0.le, hz1.le⟩
    simp [example1Fun, hinf]
  exact (hasGradientAt_example1Linear β x).congr_of_eventuallyEq heq

private lemma hasDerivAt_sqrt_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
  have h1 : Real.sqrt = fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  rw [h1]
  have hd := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hu.ne')
  refine hd.congr_deriv ?_
  have hneg : u ^ (1 / 2 - 1 : ℝ) = (u ^ (1 / 2 : ℝ))⁻¹ := by
    have heq : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [heq, Real.rpow_neg hu.le]
  rw [hneg]
  ring

private lemma example1Fun_hasGradientAt_neg_pos {β : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 < 0) (hx1 : 0 < x 1) :
    HasGradientAt (example1Fun β) !₂[-1 - 1 / (2 * Real.sqrt (-x 0)), β] x := by
  have heq : example1Fun β =ᶠ[𝓝 x]
      fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0 + β * z 1 + Real.sqrt (-z 0) := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 < 0 ∧ 0 < z 1} :=
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
    filter_upwards [hopen.mem_nhds ⟨hx0, hx1⟩] with z ⟨hz0, hz1⟩
    simp [example1Fun, infDist_nonnegQuadrant2D_of_neg_pos hz0 hz1]
  have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-z 0))
      ((1 / (2 * Real.sqrt (-x 0))) •
        (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_sqrt_of_pos (neg_pos.2 hx0)).comp_hasFDerivAt x (hasFDerivAt_neg_coord0 x)
  have hsum : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0 + β * z 1 + Real.sqrt (-z 0))
      !₂[-1 - 1 / (2 * Real.sqrt (-x 0)), β] x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_example1Linear β x)).add hsqrt using 1
    ext v
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  exact hsum.congr_of_eventuallyEq heq

private lemma example1Fun_hasGradientAt_pos_neg {β : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : x 1 < 0) :
    HasGradientAt (example1Fun β) !₂[-1, β - 1 / (2 * Real.sqrt (-x 1))] x := by
  have heq : example1Fun β =ᶠ[𝓝 x]
      fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0 + β * z 1 + Real.sqrt (-z 1) := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ z 1 < 0} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hx0, hx1⟩] with z ⟨hz0, hz1⟩
    simp [example1Fun, infDist_nonnegQuadrant2D_of_pos_neg hz0 hz1]
  have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (-z 1))
      ((1 / (2 * Real.sqrt (-x 1))) •
        (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toContinuousLinearMap)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_sqrt_of_pos (neg_pos.2 hx1)).comp_hasFDerivAt x (hasFDerivAt_neg_coord1 x)
  have hsum : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0 + β * z 1 + Real.sqrt (-z 1))
      !₂[-1, β - 1 / (2 * Real.sqrt (-x 1))] x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_example1Linear β x)).add hsqrt using 1
    ext v
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  exact hsum.congr_of_eventuallyEq heq

private lemma subset_innerErealClarkeSubdiff_example1Fun_zero (β : ℝ) :
    example1SubdiffSet β ⊆
      VariationalAnalysis.innerErealClarkeSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
  have hlsc := example1Fun_isLocallyLowerSemicontinuousAt β 0
  have hbase_lim : (!₂[-1, β] : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    let xseq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ !₂[(1 : ℝ) / ((k : ℝ) + 1), (1 : ℝ) / ((k : ℝ) + 1)]
    have hx_lim : Tendsto xseq atTop (𝓝 0) := by
      rw [← vec2_zero_eq]
      exact tendsto_vec2 tendsto_one_div_add_atTop_nhds_zero_nat
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, xseq, fun _ ↦ innerSL ℝ !₂[-1, β],
      fun k ↦ ?_, hx_lim, ?_, tendsto_const_nhds⟩
    · rw [← VariationalAnalysis.mem_innerFrechetSubdiff_iff]
      exact hasGradientAt_mem_innerFrechetSubdiff
        (example1Fun_hasGradientAt_pos_pos (x := xseq k) (by dsimp [xseq]; positivity)
          (by dsimp [xseq]; positivity))
    · have hcont := ((example1Fun_continuous β).continuousAt.tendsto.comp hx_lim)
      simpa [Function.comp_def] using hcont
  have hzn_e0 : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerHorizonSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
    let xseq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ !₂[-((1 : ℝ) / ((k : ℝ) + 1) ^ 2), (1 : ℝ) / ((k : ℝ) + 1)]
    let dseq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ !₂[-1 - ((k : ℝ) + 1) / 2, β]
    let tseq : ℕ → ℝ := fun k ↦ (2 : ℝ) / ((k : ℝ) + 1)
    have hx_lim : Tendsto xseq atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
        have hp : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
        simpa [one_div] using hp.neg
      rw [← vec2_zero_eq]
      exact tendsto_vec2 h0 tendsto_one_div_add_atTop_nhds_zero_nat
    have ht_lim : Tendsto tseq atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      simpa [tseq, div_eq_mul_inv] using h1
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, xseq, dseq, tseq,
      fun _ ↦ by dsimp [tseq]; positivity, ht_lim, fun k ↦ ?_, hx_lim, ?_, ?_⟩
    · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsq : Real.sqrt (-xseq k 0) = (1 : ℝ) / ((k : ℝ) + 1) := by
        rw [show -xseq k 0 = ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2 by simp [xseq],
          Real.sqrt_sq (by positivity)]
      have hgrad_eq : (!₂[-1 - 1 / (2 * Real.sqrt (-xseq k 0)), β] :
          EuclideanSpace ℝ (Fin 2)) = dseq k := by
        rw [hsq]
        ext i; fin_cases i <;> simp [dseq]; field_simp
      rw [← hgrad_eq]
      exact hasGradientAt_mem_innerFrechetSubdiff
        (example1Fun_hasGradientAt_neg_pos (x := xseq k)
          (by dsimp [xseq]; rw [neg_lt_zero]; positivity)
          (by dsimp [xseq]; positivity))
    · have hcont := ((example1Fun_continuous β).continuousAt.tendsto.comp hx_lim)
      simpa [Function.comp_def] using hcont
    · have h0 : Tendsto (fun k : ℕ ↦ tseq k * (dseq k).ofLp 0) atTop (𝓝 (-1 : ℝ)) := by
        have hlim0 : Tendsto (fun k : ℕ ↦ -((2 : ℝ) / ((k : ℝ) + 1)) - 1) atTop (𝓝 (-1 : ℝ)) := by
          simpa using ht_lim.neg.sub_const (1 : ℝ)
        refine hlim0.congr fun k ↦ ?_
        have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
        dsimp [tseq, dseq]
        field_simp
      have h1 : Tendsto (fun k : ℕ ↦ tseq k * (dseq k).ofLp 1) atTop (𝓝 0) := by
        have h := ht_lim.mul_const β
        rw [zero_mul] at h
        exact h
      refine (tendsto_vec2 h0 h1).congr fun k ↦ ?_
      ext i; fin_cases i <;> simp [tseq, dseq]
  have hzn_e1 : (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerHorizonSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
    let xseq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ !₂[(1 : ℝ) / ((k : ℝ) + 1), -((1 : ℝ) / ((k : ℝ) + 1) ^ 2)]
    let dseq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ !₂[-1, β - ((k : ℝ) + 1) / 2]
    let tseq : ℕ → ℝ := fun k ↦ (2 : ℝ) / ((k : ℝ) + 1)
    have hx_lim : Tendsto xseq atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
        have hp : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
        simpa [one_div] using hp.neg
      rw [← vec2_zero_eq]
      exact tendsto_vec2 tendsto_one_div_add_atTop_nhds_zero_nat h1
    have ht_lim : Tendsto tseq atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      simpa [tseq, div_eq_mul_inv] using h1
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, xseq, dseq, tseq,
      fun _ ↦ by dsimp [tseq]; positivity, ht_lim, fun k ↦ ?_, hx_lim, ?_, ?_⟩
    · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsq : Real.sqrt (-xseq k 1) = (1 : ℝ) / ((k : ℝ) + 1) := by
        rw [show -xseq k 1 = ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2 by simp [xseq],
          Real.sqrt_sq (by positivity)]
      have hgrad_eq : (!₂[-1, β - 1 / (2 * Real.sqrt (-xseq k 1))] :
          EuclideanSpace ℝ (Fin 2)) = dseq k := by
        rw [hsq]
        ext i; fin_cases i <;> simp [dseq]; field_simp
      rw [← hgrad_eq]
      exact hasGradientAt_mem_innerFrechetSubdiff
        (example1Fun_hasGradientAt_pos_neg (x := xseq k) (by dsimp [xseq]; positivity)
          (by dsimp [xseq]; rw [neg_lt_zero]; positivity))
    · have hcont := ((example1Fun_continuous β).continuousAt.tendsto.comp hx_lim)
      simpa [Function.comp_def] using hcont
    · have h0 : Tendsto (fun k : ℕ ↦ tseq k * (dseq k).ofLp 0) atTop (𝓝 0) := by
        have h := ht_lim.mul_const (-1 : ℝ)
        rw [zero_mul] at h
        exact h
      have h1 : Tendsto (fun k : ℕ ↦ tseq k * (dseq k).ofLp 1) atTop (𝓝 (-1 : ℝ)) := by
        have hlim1 :
            Tendsto (fun k : ℕ ↦ ((2 : ℝ) / ((k : ℝ) + 1)) * β - 1) atTop (𝓝 (-1 : ℝ)) := by
          simpa using (ht_lim.mul_const β).sub_const (1 : ℝ)
        refine hlim1.congr fun k ↦ ?_
        have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
        dsimp [tseq, dseq]
        field_simp
      refine (tendsto_vec2 h0 h1).congr fun k ↦ ?_
      ext i; fin_cases i <;> simp [tseq, dseq]
  have hzn_zero : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerHorizonSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
    let xseq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ !₂[(1 : ℝ) / ((k : ℝ) + 1), (1 : ℝ) / ((k : ℝ) + 1)]
    let tseq : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
    have hx_lim : Tendsto xseq atTop (𝓝 0) := by
      rw [← vec2_zero_eq]
      exact tendsto_vec2 tendsto_one_div_add_atTop_nhds_zero_nat
        tendsto_one_div_add_atTop_nhds_zero_nat
    have ht_lim : Tendsto tseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, xseq, fun _ ↦ !₂[-1, β], tseq,
      fun _ ↦ by dsimp [tseq]; positivity, ht_lim, fun k ↦ ?_, hx_lim, ?_, ?_⟩
    · exact hasGradientAt_mem_innerFrechetSubdiff
        (example1Fun_hasGradientAt_pos_pos (x := xseq k) (by dsimp [xseq]; positivity)
          (by dsimp [xseq]; positivity))
    · have hcont := ((example1Fun_continuous β).continuousAt.tendsto.comp hx_lim)
      simpa [Function.comp_def] using hcont
    · simpa using ht_lim.smul_const (!₂[-1, β] : EuclideanSpace ℝ (Fin 2))
  have hray0 : ∀ c : ℝ, 0 ≤ c → (!₂[-1 - c, β] : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerErealClarkeSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
    intro c hc
    rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hlsc]
    refine subset_closure ?_
    have hsmul : c • (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        VariationalAnalysis.innerHorizonSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · simpa using hzn_zero
      · exact VariationalAnalysis.smul_mem_innerHorizonSubdiff hc_pos hzn_e0
    have hvec : (!₂[-1, β] : EuclideanSpace ℝ (Fin 2)) + c • !₂[-1, 0] = !₂[-1 - c, β] := by
      ext i; fin_cases i <;> simp; ring
    rw [← hvec]
    exact Set.add_mem_add (subset_convexHull ℝ _ hbase_lim) (subset_convexHull ℝ _ hsmul)
  have hray1 : ∀ c : ℝ, 0 ≤ c → (!₂[-1, β - c] : EuclideanSpace ℝ (Fin 2)) ∈
      VariationalAnalysis.innerErealClarkeSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
    intro c hc
    rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hlsc]
    refine subset_closure ?_
    have hsmul : c • (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) ∈
        VariationalAnalysis.innerHorizonSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 := by
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · simpa using hzn_zero
      · exact VariationalAnalysis.smul_mem_innerHorizonSubdiff hc_pos hzn_e1
    have hvec : (!₂[-1, β] : EuclideanSpace ℝ (Fin 2)) + c • !₂[0, -1] = !₂[-1, β - c] := by
      ext i; fin_cases i <;> simp; ring
    rw [← hvec]
    exact Set.add_mem_add (subset_convexHull ℝ _ hbase_lim) (subset_convexHull ℝ _ hsmul)
  intro v hv
  let a : ℝ := -1 - v.ofLp 0
  let b : ℝ := β - v.ofLp 1
  have ha : 0 ≤ a := sub_nonneg.2 hv.1
  have hb : 0 ≤ b := sub_nonneg.2 hv.2
  have hcomb : v = (1 / 2 : ℝ) • (!₂[-1 - 2 * a, β] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ) • (!₂[-1, β - 2 * b] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · change v.ofLp 0 = (1 / 2 : ℝ) * (-1 - 2 * a) + (1 / 2 : ℝ) * (-1)
      dsimp [a]; ring
    · change v.ofLp 1 = (1 / 2 : ℝ) * β + (1 / 2 : ℝ) * (β - 2 * b)
      dsimp [b]; ring
  rw [hcomb]
  exact (VariationalAnalysis.convex_innerErealClarkeSubdiff
    (fun x ↦ (example1Fun β x : EReal)) 0)
    (hray0 (2 * a) (by linarith)) (hray1 (2 * b) (by linarith))
    (by norm_num) (by norm_num) (by norm_num)

/-- **Example 1 (`main.tex` line 1254), Clarke subdifferential at `0`**:
`∂̄ h(0) = (-1, β) + ℝ²_- = {v | v₀ ≤ -1 ∧ v₁ ≤ β}`. -/
theorem example1Fun_innerErealClarkeSubdiff_zero (β : ℝ) :
    VariationalAnalysis.innerErealClarkeSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 =
      example1SubdiffSet β :=
  Subset.antisymm
    (innerErealClarkeSubdiff_example1Fun_zero_subset β)
    (subset_innerErealClarkeSubdiff_example1Fun_zero β)

/-- **Example 1 (`main.tex` line 1254), horizon subdifferential at `0`**:
`∂̄^∞ h(0) = ℝ²_-`. -/
theorem example1Fun_innerErealClarkeHorizonSubdiff_zero (β : ℝ) :
    innerErealClarkeHorizonSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 =
      nonposQuadrant2D := by
  have hne : (VariationalAnalysis.innerErealClarkeSubdiff
      (fun x ↦ (example1Fun β x : EReal)) 0).Nonempty := by
    rw [example1Fun_innerErealClarkeSubdiff_zero]
    exact (example1SubdiffSet_props β).1
  rw [← horizonCone_innerErealClarkeSubdiff_eq hne,
    example1Fun_innerErealClarkeSubdiff_zero, horizonCone_example1SubdiffSet]

/-- **Example 1 (`main.tex` line 1254), polar of the horizon subdifferential at `0`**:
`(∂̄^∞ h(0))^* = ℝ²_+`. -/
theorem example1Fun_polarSet_horizonSubdiff_zero (β : ℝ) :
    polarSet (innerErealClarkeHorizonSubdiff (fun x ↦ (example1Fun β x : EReal)) 0) =
      nonnegQuadrant2D := by
  have hne : (VariationalAnalysis.innerErealClarkeSubdiff
      (fun x ↦ (example1Fun β x : EReal)) 0).Nonempty := by
    rw [example1Fun_innerErealClarkeSubdiff_zero]
    exact (example1SubdiffSet_props β).1
  rw [← horizonCone_innerErealClarkeSubdiff_eq hne,
    example1Fun_innerErealClarkeSubdiff_zero, polarSet_horizonCone_example1SubdiffSet]

/-- **Example 1 (`main.tex` lines 1250–1266), steepest-descent projection dichotomy**:
for `h(x) = ⟪(-1, β), x⟫ + dist(x | ℝ²_+)^{1/2}`, the nearest point `p` of `∂̄ h(0)` to `0`
satisfies `-p = (1, 0) ∉ interior (∂̄^∞ h(0))^*` when `β ≥ 0`, and
`-p = (1, -β) ∈ interior (∂̄^∞ h(0))^*` when `β < 0`. -/
theorem example1Fun_neg_proj_dichotomy (β : ℝ) :
    (if 0 ≤ β then (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) else !₂[-1, β]) ∈
        VariationalAnalysis.innerErealClarkeSubdiff (fun x ↦ (example1Fun β x : EReal)) 0 ∧
      (∀ y ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun x ↦ (example1Fun β x : EReal)) 0,
        ⟪-(if 0 ≤ β then (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) else !₂[-1, β]),
          y - (if 0 ≤ β then (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) else !₂[-1, β])⟫_ℝ ≤ 0) ∧
      (-(if 0 ≤ β then (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) else !₂[-1, β]) ∈
        interior (polarSet
          (innerErealClarkeHorizonSubdiff (fun x ↦ (example1Fun β x : EReal)) 0)) ↔ β < 0) := by
  rw [example1Fun_innerErealClarkeSubdiff_zero, example1Fun_polarSet_horizonSubdiff_zero]
  set p : EuclideanSpace ℝ (Fin 2) := if 0 ≤ β then !₂[-1, 0] else !₂[-1, β]
  change p ∈ example1SubdiffSet β ∧ (∀ y ∈ example1SubdiffSet β, ⟪-p, y - p⟫_ℝ ≤ 0) ∧
    (-p ∈ interior nonnegQuadrant2D ↔ β < 0)
  have hint_eq : interior nonnegQuadrant2D =
      {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0 ∧ 0 < v 1} := by
    refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv)
      have hsub (e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ = 1) :
          v - (r / 2) • e ∈ nonnegQuadrant2D := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, he, mul_one]
        exact half_lt_self hr)
      have h0 := (hsub !₂[1, 0] (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two])).1
      have h1 := (hsub !₂[0, 1] (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two])).2
      change 0 ≤ (v - (r / 2) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).ofLp 0 at h0
      change 0 ≤ (v - (r / 2) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).ofLp 1 at h1
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · refine interior_maximal (by intro u hu; exact ⟨hu.1.le, hu.2.le⟩)
        ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))) hv
  rw [hint_eq]
  by_cases hβ : 0 ≤ β
  · dsimp [p]
    rw [ite_eq_left hβ]
    refine ⟨by simp [example1SubdiffSet, hβ], fun y hy ↦ ?_, by simp [not_lt.2 hβ]⟩
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      PiLp.neg_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hy0 : y.ofLp 0 ≤ -1 := hy.1
    linarith
  · dsimp [p]
    rw [ite_eq_right hβ]
    refine ⟨by simp [example1SubdiffSet], fun y hy ↦ ?_, by simp [lt_of_not_ge hβ]⟩
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      PiLp.neg_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hy0 : y.ofLp 0 ≤ -1 := hy.1
    have hy1 : y.ofLp 1 ≤ β := hy.2
    nlinarith

end Example1

end Papers.arxiv_2107_04918
