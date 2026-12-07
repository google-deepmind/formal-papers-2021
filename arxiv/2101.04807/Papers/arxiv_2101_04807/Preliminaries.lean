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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.List.TFAE

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Analysis.Convex.PolyhedralProximal
import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Preliminaries on Strong Convexity, Fenchel Conjugacy, and Bregman Projections

Formalization of Section 2 ("Preliminaries") of Ziyang Yuan, Hui Zhang, and Hongxia Wang,
*Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence* (`arXiv:2101.04807v2`,
`docsiamart.tex`), developed in full Hilbert-space generality
alongside finite-dimensional corollaries without explicit continuity hypotheses.

## Main declarations

- **Subdifferential & strong convexity**:
  - `Papers.arxiv_2101_04807.hilbertSubdiff_nonempty_of_continuous`,
    `Papers.arxiv_2101_04807.hilbertSubdiff_nonempty`,
    `Papers.arxiv_2101_04807.hilbertSubdiff_eq_singleton_gradient`,
    `Papers.arxiv_2101_04807.strongConvexOn_add_inner_add_sq_le`,
    `Papers.arxiv_2101_04807.strongConvexOn_iff_forall_mem_hilbertSubdiff`,
    `Papers.arxiv_2101_04807.strongConvexOn_iff_forall_mem_hilbertSubdiff_finiteDimensional`.
- **Fenchel conjugate & conjugate smoothness**:
  - `Papers.arxiv_2101_04807.fenchelConj`, `Papers.arxiv_2101_04807.fenchelConj_def`,
    `Papers.arxiv_2101_04807.inner_sub_le_fenchelConj`,
    `Papers.arxiv_2101_04807.add_fenchelConj_eq_inner_of_mem_hilbertSubdiff`,
    `Papers.arxiv_2101_04807.fenchelConj_eq_sub_of_mem_hilbertSubdiff`,
    `Papers.arxiv_2101_04807.fenchelConjugate_ne_top_of_strongConvexOn`,
    `Papers.arxiv_2101_04807.fenchelConj_add_const`,
    `Papers.arxiv_2101_04807.fenchelConj_conjugate_smoothness`,
    `Papers.arxiv_2101_04807.fenchelConj_conjugate_smoothness_finiteDimensional`,
    `Papers.arxiv_2101_04807.hasGradientAt_fenchelConj`,
    `Papers.arxiv_2101_04807.hasGradientAt_fenchelConj_finiteDimensional`,
    `Papers.arxiv_2101_04807.hasLipschitzGrad_fenchelConj`,
    `Papers.arxiv_2101_04807.hasLipschitzGrad_fenchelConj_finiteDimensional`,
    `Papers.arxiv_2101_04807.norm_gradient_fenchelConj_sub_le`,
    `Papers.arxiv_2101_04807.norm_gradient_fenchelConj_sub_le_finiteDimensional`,
    `Papers.arxiv_2101_04807.mem_hilbertSubdiff_iff_eq_gradient_fenchelConj`,
    `Papers.arxiv_2101_04807.mem_hilbertSubdiff_iff_eq_gradient_fenchelConj_finiteDimensional`.
- **Bregman distance & Schöpfer–Lorenz bounds**:
  - `Papers.arxiv_2101_04807.bregmanDist`, `Papers.arxiv_2101_04807.bregmanDist_def`,
    `Papers.arxiv_2101_04807.bregmanDist_apply`, `Papers.arxiv_2101_04807.bregmanDist_self`,
    `Papers.arxiv_2101_04807.bregmanDist_zero_subgrad`,
    `Papers.arxiv_2101_04807.bregmanDist_add_const`,
    `Papers.arxiv_2101_04807.bregmanDist_smul`,
    `Papers.arxiv_2101_04807.bregmanDist_nonneg`,
    `Papers.arxiv_2101_04807.bregmanDist_three_point`,
    `Papers.arxiv_2101_04807.bregmanDist_symmetrized`,
    `Papers.arxiv_2101_04807.bregmanDist_strongConvex_ineq`,
    `Papers.arxiv_2101_04807.bregmanDist_eq_zero_iff`,
    `Papers.arxiv_2101_04807.bregmanDist_half_norm_sq`,
    `Papers.arxiv_2101_04807.bregmanDist_norm_sq`.
- **Bregman projection & variational characterization**:
  - `Papers.arxiv_2101_04807.existsUnique_isMinOn_bregmanDist`,
    `Papers.arxiv_2101_04807.existsUnique_isMinOn_bregmanDist_finiteDimensional`,
    `Papers.arxiv_2101_04807.bregmanProj`, `Papers.arxiv_2101_04807.bregmanProj_def`,
    `Papers.arxiv_2101_04807.bregmanProj_of_not`,
    `Papers.arxiv_2101_04807.bregmanProj_mem`,
    `Papers.arxiv_2101_04807.bregmanProj_mem_finiteDimensional`,
    `Papers.arxiv_2101_04807.isMinOn_bregmanProj`,
    `Papers.arxiv_2101_04807.isMinOn_bregmanProj_finiteDimensional`,
    `Papers.arxiv_2101_04807.eq_bregmanProj_iff`,
    `Papers.arxiv_2101_04807.eq_bregmanProj_iff_finiteDimensional`,
    `Papers.arxiv_2101_04807.bregmanProj_eq_self`,
    `Papers.arxiv_2101_04807.bregmanProj_eq_metricProj_half_norm_sq`,
    `Papers.arxiv_2101_04807.bregmanDist_sub_le_iff_inner_nonneg`,
    `Papers.arxiv_2101_04807.bregmanDist_le_of_mem_hilbertSubdiff_of_inner_nonneg`,
    `Papers.arxiv_2101_04807.eq_bregmanProj_of_mem_hilbertSubdiff_of_forall_inner_nonneg`,
    `Papers.arxiv_2101_04807.exists_mem_hilbertSubdiff_forall_inner_nonneg_of_isMinOn`,
    `Papers.arxiv_2101_04807.exists_mem_hilbertSubdiff_forall_inner_nonneg_of_isMinOn_finDim`,
    `Papers.arxiv_2101_04807.isMinOn_bregmanDist_tfae`,
    `Papers.arxiv_2101_04807.isMinOn_bregmanDist_tfae_finiteDimensional`,
    `Papers.arxiv_2101_04807.bregmanProj_tfae`,
    `Papers.arxiv_2101_04807.bregmanProj_tfae_finiteDimensional`,
    `Papers.arxiv_2101_04807.eq_bregmanProj_iff_exists_inner_nonneg`,
    `Papers.arxiv_2101_04807.eq_bregmanProj_iff_exists_bregmanDist_le`,
    `Papers.arxiv_2101_04807.eq_bregmanProj_iff_exists_inner_nonneg_finiteDimensional`,
    `Papers.arxiv_2101_04807.eq_bregmanProj_iff_exists_bregmanDist_le_finiteDimensional`,
    `Papers.arxiv_2101_04807.exists_admissible_subgrad_bregmanProj`,
    `Papers.arxiv_2101_04807.exists_admissible_subgrad_bregmanProj_finiteDimensional`.
- **Non-vacuity & counterexample witnesses**:
  - `Papers.arxiv_2101_04807.bregmanProj_half_norm_sq_hyperplane_witness`,
    `Papers.arxiv_2101_04807.basisPursuit_l1_bregmanProj_witness`,
    `Papers.arxiv_2101_04807.lemma_inequality_errata_witnesses`.

## Source correspondence

Anchored to `docsiamart.tex` (`arXiv:2101.04807v2`, Section 2,
lines 235–315):
- Section 2.1 (lines 238–252): subdifferential, strong convexity (`\alpha`-strongly convex), Fenchel
  conjugate, and Rockafellar–Wets conjugate smoothness (line 249).
- Section 2.2 (lines 255–268): Definition `` (`bregmanDist`), differentiable
  singleton subdifferential identity (`hilbertSubdiff_eq_singleton_gradient`, line 260), quadratic
  Euclidean specialization (line 260), and Schöpfer–Lorenz strong-convexity Bregman inequalities
  (line 263).
- Section 2.3 (lines 277–315): Definition `` (`bregmanProj`),
  Euclidean orthogonal projection specialization (line 282), and repaired Lemma ``
  (lines 284–295).

## Formalization notes

Two omissions in Lemma `` (`docsiamart.tex`,
lines 284–295) are repaired here and documented by Lean counterexamples in
`Papers.arxiv_2101_04807.lemma_inequality_errata_witnesses`:
1. The source states "iff there are some $\mathbf{z}^*$" without requiring
   $\mathbf{z}^* \in \partial f(\mathbf{z})$. Without subgradient membership, setting
   $\mathbf{z}^* = \mathbf{x}^*$ makes both conditions hold for every $\mathbf{z} \in \mathbf{C}$.
2. Condition (2) omits the universal quantifier $\forall \mathbf{y} \in \mathbf{C}$ (leaving
   $\mathbf{y}$ unquantified; neither existential quantification in $\mathbf{C}$ nor universal
   quantification over all of $\mathbb{R}^n$ yields the claimed equivalence).
-/

public section

namespace Papers.arxiv_2101_04807

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Subdifferential nonemptiness and strong convexity characterization -/

section SubdiffAndStrongConvex

private lemma convex_strictEpigraph {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : Convex ℝ {p : E × ℝ | g p.1 < p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hle := hg.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hle
  have hlt : a * g p.1 + b * g q.1 < a * p.2 + b * q.2 := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq
    · have h1 : a * g p.1 < a * p.2 := mul_lt_mul_of_pos_left hp ha_pos
      have h2 : b * g q.1 ≤ b * q.2 := mul_le_mul_of_nonneg_left hq.le hb
      linarith
  exact hle.trans_lt hlt

private lemma isOpen_strictEpigraph {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : Continuous g) : IsOpen {p : E × ℝ | g p.1 < p.2} :=
  isOpen_lt (hg.comp continuous_fst) continuous_snd

private lemma exists_mem_hilbertSubdiff_and_forall_inner_nonneg_of_isMinOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g) {C : Set E} (hC : Convex ℝ C)
    {z : E} (hzC : z ∈ C) (hmin : IsMinOn g C z) :
    ∃ w ∈ Optimization.hilbertSubdiff g z, ∀ y ∈ C, 0 ≤ ⟪w, y - z⟫_ℝ := by
  let S : Set (E × ℝ) := {p : E × ℝ | g p.1 < p.2}
  let T : Set (E × ℝ) := C ×ˢ {g z}
  have hdisj : Disjoint S T := Set.disjoint_left.mpr fun p hpS hpT ↦ by
    simp only [S, Set.mem_ofPred_eq] at hpS
    simp only [T, Set.mem_prod, Set.mem_singleton_iff] at hpT
    have hle : g z ≤ g p.1 := hmin hpT.1
    linarith
  obtain ⟨φ, u, hS, hT⟩ := geometric_hahn_banach_open (convex_strictEpigraph hg_conv)
    (isOpen_strictEpigraph hg_cont) (hC.prod (convex_singleton (g z))) hdisj
  let ℓ : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c : ℝ := φ (0, 1)
  have hφ_decomp : ∀ y r, φ (y, r) = ℓ y + c * r := fun y r ↦ by
    have hyr : (y, r) = (y, 0) + r • ((0 : E), (1 : ℝ)) := by simp
    conv_lhs => rw [hyr]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hzT : u ≤ ℓ z + c * g z := by
    simpa only [hφ_decomp] using hT (z, g z) ⟨hzC, Set.mem_singleton _⟩
  have hc_neg : c < 0 := by
    have hlt : φ (z, g z + 1) < u := hS (z, g z + 1) (by change g z < g z + 1; linarith)
    rw [hφ_decomp] at hlt
    linarith
  have hmc_pos : 0 < -c := neg_pos.mpr hc_neg
  let w : E := (InnerProductSpace.toDual ℝ E).symm ((-c)⁻¹ • ℓ)
  have hw_inner : ∀ v : E, ⟪w, v⟫_ℝ = (-c)⁻¹ * ℓ v := fun v ↦ by
    simpa [w, smul_apply, smul_eq_mul] using
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (y := (-c)⁻¹ • ℓ) (x := v))
  refine ⟨w, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_, fun y hyC ↦ ?_⟩
  · have hle_sep : ℓ y + c * g y ≤ ℓ z + c * g z := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hlt : φ (y, g y + ε / (-c)) < u :=
        hS (y, g y + ε / (-c)) (by change g y < g y + ε / (-c); linarith [div_pos hε hmc_pos])
      rw [hφ_decomp] at hlt
      have hce : c * (ε / (-c)) = -ε := by
        rw [div_neg, mul_neg, mul_div_cancel₀ _ hc_neg.ne]
      have hlt' : ℓ y + c * (g y + ε / (-c)) < ℓ z + c * g z := hlt.trans_le hzT
      rw [mul_add, hce] at hlt'
      linarith
    have hmul : ℓ (y - z) ≤ (-c) * (g y - g z) := by
      rw [map_sub]; linarith
    rw [hw_inner]
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hmc_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hmc_pos.ne', one_mul] at hdiv
    linarith
  · have hle_sep : ℓ z + c * g z ≤ ℓ y + c * g z := by
      have hyT : u ≤ ℓ y + c * g z := by
        simpa only [hφ_decomp] using hT (y, g z) ⟨hyC, Set.mem_singleton _⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hlt : φ (z, g z + ε / (-c)) < u :=
        hS (z, g z + ε / (-c)) (by change g z < g z + ε / (-c); linarith [div_pos hε hmc_pos])
      rw [hφ_decomp] at hlt
      have hce : c * (ε / (-c)) = -ε := by
        rw [div_neg, mul_neg, mul_div_cancel₀ _ hc_neg.ne]
      have hlt' : ℓ z + c * (g z + ε / (-c)) < ℓ y + c * g z := hlt.trans_le hyT
      rw [mul_add, hce] at hlt'
      linarith
    have hmul : 0 ≤ ℓ (y - z) := by
      rw [map_sub]; linarith
    rw [hw_inner]
    exact mul_nonneg (inv_nonneg.mpr hmc_pos.le) hmul

/-- On a complete real inner product space, every globally convex continuous real-valued function
has a nonempty Hilbert subdifferential at every point. -/
theorem hilbertSubdiff_nonempty_of_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) (x : E) : (Optimization.hilbertSubdiff f x).Nonempty := by
  obtain ⟨w, hw, _⟩ := exists_mem_hilbertSubdiff_and_forall_inner_nonneg_of_isMinOn hf hcont
    (convex_singleton x) (Set.mem_singleton x) fun y hy ↦ by
      change f x ≤ f y
      simp only [Set.mem_singleton_iff] at hy
      rw [hy]
  exact ⟨w, hw⟩

/-- On a finite-dimensional real inner product space, every globally convex real-valued function
has a nonempty Hilbert subdifferential at every point. -/
theorem hilbertSubdiff_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (Optimization.hilbertSubdiff f x).Nonempty :=
  hilbertSubdiff_nonempty_of_continuous hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) x

/-- For a differentiable globally convex function `f` on a complete real inner product space,
the Hilbert subdifferential at `x` is the singleton `{gradient f x}`. -/
theorem hilbertSubdiff_eq_singleton_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : E} (hdiff : DifferentiableAt ℝ f x) :
    Optimization.hilbertSubdiff f x = {gradient f x} := by
  ext y
  rw [Optimization.hilbertSubdiff_def, Set.mem_singleton_iff]
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf
    (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt)

/-- First-order paraboloid inequality for `α`-strongly convex functions: if `f` is
`α`-strongly convex on `Set.univ` and `xStar ∈ Optimization.hilbertSubdiff f x`, then
`f x + ⟪xStar, y - x⟫_ℝ + (α / 2) * ‖x - y‖ ^ 2 ≤ f y`. -/
theorem strongConvexOn_add_inner_add_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ} {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    {x y xStar : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    f x + ⟪xStar, y - x⟫_ℝ + (α / 2) * ‖x - y‖ ^ 2 ≤ f y := by
  have hsc : VariationalAnalysis.IsStronglyConvexWith α (fun z ↦ (f z : EReal)) :=
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf
  rw [Optimization.hilbertSubdiff_def] at hx
  have hineq := hsc.toReal_add_inner_add_sq_le hx (EReal.coe_ne_top (f y))
  simp only [EReal.toReal_coe] at hineq
  rwa [real_inner_comm, norm_sub_rev] at hineq

private lemma strongConvexOn_of_forall_mem_hilbertSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ} {f : E → ℝ}
    (hne : ∀ z : E, (Optimization.hilbertSubdiff f z).Nonempty)
    (hsub : ∀ x y xStar : E, xStar ∈ Optimization.hilbertSubdiff f x →
      f x + ⟪xStar, y - x⟫_ℝ + (α / 2) * ‖x - y‖ ^ 2 ≤ f y) :
    StrongConvexOn Set.univ α f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z : E := a • x + b • y
  obtain ⟨zStar, hz⟩ := hne z
  have hx := hsub z x zStar hz
  have hy := hsub z y zStar hz
  have hxz : x - z = b • (x - y) := by
    calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hyz : y - z = (-a) • (x - y) := by
    calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module
  have hzx : z - x = (-b) • (x - y) := by rw [← neg_sub x z, hxz, neg_smul]
  have hzy : z - y = a • (x - y) := by rw [← neg_sub y z, hyz, neg_smul, neg_neg]
  rw [hxz, real_inner_smul_right, hzx, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hb, mul_pow] at hx
  rw [hyz, real_inner_smul_right, hzy, norm_smul, Real.norm_of_nonneg ha, mul_pow] at hy
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  have hf_comb : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  have hquad : a * ((α / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) +
      b * ((α / 2) * (a ^ 2 * ‖x - y‖ ^ 2)) =
      a * b * ((α / 2) * ‖x - y‖ ^ 2) := by
    calc a * ((α / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) + b * ((α / 2) * (a ^ 2 * ‖x - y‖ ^ 2))
        = (a + b) * (a * b * ((α / 2) * ‖x - y‖ ^ 2)) := by ring
      _ = a * b * ((α / 2) * ‖x - y‖ ^ 2) := by rw [hab, one_mul]
  linarith

/-- Characterization of global `α`-strong convexity (`0 ≤ α`) for continuous functions on a
complete real inner product space via convexity and the subdifferential paraboloid inequality. -/
theorem strongConvexOn_iff_forall_mem_hilbertSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 ≤ α) {f : E → ℝ}
    (hcont : Continuous f) :
    StrongConvexOn Set.univ α f ↔
      ConvexOn ℝ Set.univ f ∧
        ∀ x y xStar : E, xStar ∈ Optimization.hilbertSubdiff f x →
          f x + ⟪xStar, y - x⟫_ℝ + (α / 2) * ‖x - y‖ ^ 2 ≤ f y := by
  refine ⟨fun hf ↦ ⟨strongConvexOn_zero.mp (hf.mono hα),
      fun _ _ _ hx ↦ strongConvexOn_add_inner_add_sq_le hf hx⟩,
    fun ⟨hf, hsub⟩ ↦ strongConvexOn_of_forall_mem_hilbertSubdiff
      (hilbertSubdiff_nonempty_of_continuous hf hcont) hsub⟩

/-- Finite-dimensional characterization of global `α`-strong convexity (`0 ≤ α`) via convexity and
the subdifferential paraboloid inequality (without an explicit continuity assumption). -/
theorem strongConvexOn_iff_forall_mem_hilbertSubdiff_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 ≤ α)
    {f : E → ℝ} :
    StrongConvexOn Set.univ α f ↔
      ConvexOn ℝ Set.univ f ∧
        ∀ x y xStar : E, xStar ∈ Optimization.hilbertSubdiff f x →
          f x + ⟪xStar, y - x⟫_ℝ + (α / 2) * ‖x - y‖ ^ 2 ≤ f y := by
  refine ⟨fun hf ↦ ⟨strongConvexOn_zero.mp (hf.mono hα),
      fun _ _ _ hx ↦ strongConvexOn_add_inner_add_sq_le hf hx⟩,
    fun ⟨hf, hsub⟩ ↦ strongConvexOn_of_forall_mem_hilbertSubdiff
      (hilbertSubdiff_nonempty hf) hsub⟩

end SubdiffAndStrongConvex

/-! ### Fenchel conjugate and conjugate smoothness -/

section FenchelConjugate

/-- Real-valued Legendre–Fenchel conjugate `f* y = (sup_x (⟪x, y⟫_ℝ - f x)).toReal`, wrapping
`TauCeti.fenchelConjugate` with the real inner product pairing `innerₗ E`. -/
@[expose]
noncomputable def fenchelConj {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (y : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y).toReal

/-- Definitional unfolding of `fenchelConj`. -/
theorem fenchelConj_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (y : E) :
    fenchelConj f y =
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y).toReal := rfl

/-- Fenchel–Young inequality: whenever the extended-real conjugate at `y` is finite (`≠ ⊤`),
`⟪x, y⟫_ℝ - f x ≤ fenchelConj f y`. -/
theorem inner_sub_le_fenchelConj {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {y : E}
    (hy : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y ≠ ⊤) (x : E) :
    ⟪x, y⟫_ℝ - f x ≤ fenchelConj f y := by
  have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E)
    (f := fun z ↦ (f z : EReal)) (EReal.coe_ne_top (f x)) hy
  rw [innerₗ_apply_apply, EReal.toReal_coe] at hle
  rw [fenchelConj_def]
  linarith

/-- Fenchel–Young equality in additive form at a subgradient: if
`xStar ∈ Optimization.hilbertSubdiff f x`, then `f x + fenchelConj f xStar = ⟪x, xStar⟫_ℝ`. -/
theorem add_fenchelConj_eq_inner_of_mem_hilbertSubdiff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x xStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    f x + fenchelConj f xStar = ⟪x, xStar⟫_ℝ := by
  rw [Optimization.hilbertSubdiff_def] at hx
  have heq := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hx
  simpa only [EReal.toReal_coe, innerₗ_apply_apply, fenchelConj_def] using heq

/-- Fenchel–Young equality in subtraction form at a subgradient: if
`xStar ∈ Optimization.hilbertSubdiff f x`, then `fenchelConj f xStar = ⟪x, xStar⟫_ℝ - f x`. -/
theorem fenchelConj_eq_sub_of_mem_hilbertSubdiff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x xStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    fenchelConj f xStar = ⟪x, xStar⟫_ℝ - f x := by
  linarith [add_fenchelConj_eq_inner_of_mem_hilbertSubdiff hx]

private lemma strongConvexOn_regular_potential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) :
    VariationalAnalysis.IsProperPotential (fun z ↦ (f z : EReal)) ∧
      Convex ℝ {p : E × ℝ | ((f p.1 : EReal)) ≤ p.2} ∧
      LowerSemicontinuous (fun z ↦ (f z : EReal)) ∧
      VariationalAnalysis.IsStronglyConvexWith α (fun z ↦ (f z : EReal)) := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf.mono hα.le)
  have hgamma := TauCeti.inGamma0_coe_of_convexOn hf_conv hcont
  exact ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, hgamma.convex_epigraph,
    hgamma.lowerSemicontinuous, VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf⟩

/-- Rockafellar–Wets conjugate smoothness on complete inner product spaces: if `0 < α`,
`f` is continuous and `α`-strongly convex on `Set.univ`, then its Fenchel conjugate is
everywhere finite, Fréchet differentiable with `α⁻¹`-Lipschitz gradient, and inverts the
subdifferential via `xStar ∈ Optimization.hilbertSubdiff f x ↔ x = gradient (fenchelConj f) xStar`.
-/
theorem fenchelConj_conjugate_smoothness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) :
    (∀ y : E, TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y ≠ ⊤) ∧
      (∀ y : E, HasGradientAt (fenchelConj f) (gradient (fenchelConj f) y) y) ∧
      TauCeti.HasLipschitzGrad α⁻¹ (fenchelConj f) (gradient (fenchelConj f)) ∧
      (∀ x y : E, ‖gradient (fenchelConj f) x - gradient (fenchelConj f) y‖ ≤
        (1 / α) * ‖x - y‖) ∧
      (∀ x xStar : E,
        xStar ∈ Optimization.hilbertSubdiff f x ↔ x = gradient (fenchelConj f) xStar) := by
  obtain ⟨hprop, hconv, hlsc, hstr⟩ := strongConvexOn_regular_potential hα hf hcont
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hprop hconv hlsc hα hstr
  have hopInv := VariationalAnalysis.opInv_subdifferential_fenchelConjugate hprop hconv hlsc
  have hφ_eq : (fun y : E ↦
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y).toReal) =
      fenchelConj f := funext fun y ↦ (fenchelConj_def f y).symm
  rw [hφ_eq] at hspec
  rcases hspec with ⟨hfin, hgrad, hLip, hsing, -, -⟩
  refine ⟨hfin, hgrad, hLip, fun x y ↦ ?_, fun x xStar ↦ ?_⟩
  · simpa only [one_div] using hLip.lipschitz x y
  · rw [Optimization.hilbertSubdiff_def, ← hopInv, MonotoneOperator.mem_opInv_iff, hsing xStar,
      Set.mem_singleton_iff]

/-- Finite-dimensional Rockafellar–Wets conjugate smoothness (without an explicit continuity
hypothesis). -/
theorem fenchelConj_conjugate_smoothness_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) :
    (∀ y : E, TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y ≠ ⊤) ∧
      (∀ y : E, HasGradientAt (fenchelConj f) (gradient (fenchelConj f) y) y) ∧
      TauCeti.HasLipschitzGrad α⁻¹ (fenchelConj f) (gradient (fenchelConj f)) ∧
      (∀ x y : E, ‖gradient (fenchelConj f) x - gradient (fenchelConj f) y‖ ≤
        (1 / α) * ‖x - y‖) ∧
      (∀ x xStar : E,
        xStar ∈ Optimization.hilbertSubdiff f x ↔ x = gradient (fenchelConj f) xStar) :=
  fenchelConj_conjugate_smoothness hα hf
    (continuousOn_univ.mp ((strongConvexOn_zero.mp (hf.mono hα.le)).continuousOn isOpen_univ))

/-- Finiteness of the Fenchel conjugate for a continuous `α`-strongly convex function (`0 < α`). -/
theorem fenchelConjugate_ne_top_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) (y : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y ≠ ⊤ :=
  (fenchelConj_conjugate_smoothness hα hf hcont).1 y

/-- Adding a real constant `r` to `f` subtracts `r` from `fenchelConj f` wherever the conjugate
is finite (`≠ ⊤`). -/
theorem fenchelConj_add_const {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (r : ℝ) {y : E}
    (hy : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y ≠ ⊤) :
    fenchelConj (fun z ↦ f z + r) y = fenchelConj f y - r := by
  have hbot : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top (f 0)) y
  rw [fenchelConj_def, fenchelConj_def]
  have heq : (fun z ↦ ((f z + r : ℝ) : EReal)) = fun z ↦ (f z : EReal) + (r : EReal) := by
    ext z; exact EReal.coe_add (f z) r
  conv_lhs =>
    rw [heq, TauCeti.fenchelConjugate_add_const, ← EReal.coe_toReal hy hbot, ← EReal.coe_sub,
      EReal.toReal_coe]

/-- Differentiability of `fenchelConj f` with gradient `gradient (fenchelConj f) y`. -/
theorem hasGradientAt_fenchelConj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) (y : E) :
    HasGradientAt (fenchelConj f) (gradient (fenchelConj f) y) y :=
  (fenchelConj_conjugate_smoothness hα hf hcont).2.1 y

/-- Finite-dimensional differentiability of `fenchelConj f` (without an explicit continuity
hypothesis). -/
theorem hasGradientAt_fenchelConj_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (y : E) :
    HasGradientAt (fenchelConj f) (gradient (fenchelConj f) y) y :=
  (fenchelConj_conjugate_smoothness_finiteDimensional hα hf).2.1 y

/-- `α⁻¹`-Lipschitz gradient property of `fenchelConj f`. -/
theorem hasLipschitzGrad_fenchelConj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) :
    TauCeti.HasLipschitzGrad α⁻¹ (fenchelConj f) (gradient (fenchelConj f)) :=
  (fenchelConj_conjugate_smoothness hα hf hcont).2.2.1

/-- Finite-dimensional `α⁻¹`-Lipschitz gradient property of `fenchelConj f`. -/
theorem hasLipschitzGrad_fenchelConj_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) :
    TauCeti.HasLipschitzGrad α⁻¹ (fenchelConj f) (gradient (fenchelConj f)) :=
  (fenchelConj_conjugate_smoothness_finiteDimensional hα hf).2.2.1

/-- Lipschitz gradient norm bound `‖∇f*(x) - ∇f*(y)‖ ≤ (1 / α) * ‖x - y‖`. -/
theorem norm_gradient_fenchelConj_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) (x y : E) :
    ‖gradient (fenchelConj f) x - gradient (fenchelConj f) y‖ ≤ (1 / α) * ‖x - y‖ :=
  (fenchelConj_conjugate_smoothness hα hf hcont).2.2.2.1 x y

/-- Finite-dimensional Lipschitz gradient norm bound `‖∇f*(x) - ∇f*(y)‖ ≤ (1 / α) * ‖x - y‖`. -/
theorem norm_gradient_fenchelConj_sub_le_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (x y : E) :
    ‖gradient (fenchelConj f) x - gradient (fenchelConj f) y‖ ≤ (1 / α) * ‖x - y‖ :=
  (fenchelConj_conjugate_smoothness_finiteDimensional hα hf).2.2.2.1 x y

/-- Subgradient inversion via the conjugate gradient:
`xStar ∈ Optimization.hilbertSubdiff f x ↔ x = gradient (fenchelConj f) xStar`. -/
theorem mem_hilbertSubdiff_iff_eq_gradient_fenchelConj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) (x xStar : E) :
    xStar ∈ Optimization.hilbertSubdiff f x ↔ x = gradient (fenchelConj f) xStar :=
  (fenchelConj_conjugate_smoothness hα hf hcont).2.2.2.2 x xStar

/-- Finite-dimensional subgradient inversion via the conjugate gradient (without an explicit
continuity assumption). -/
theorem mem_hilbertSubdiff_iff_eq_gradient_fenchelConj_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf : StrongConvexOn Set.univ α f) (x xStar : E) :
    xStar ∈ Optimization.hilbertSubdiff f x ↔ x = gradient (fenchelConj f) xStar :=
  (fenchelConj_conjugate_smoothness_finiteDimensional hα hf).2.2.2.2 x xStar

end FenchelConjugate

/-! ### Bregman distance and Schöpfer–Lorenz strong convexity bounds -/

section BregmanDistance

section BasicBregman

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bregman distance `D_f^{x*}(x, y) = f y - f x - ⟪xStar, y - x⟫_ℝ` anchored at `x` with
subgradient `xStar` and target `y`, reusing `Optimization.subgradBregmanDiv`. -/
@[expose]
noncomputable def bregmanDist (f : E → ℝ) (xStar x y : E) : ℝ :=
  Optimization.subgradBregmanDiv f xStar y x

/-- Definitional unfolding of `bregmanDist` in terms of `Optimization.subgradBregmanDiv`. -/
theorem bregmanDist_def (f : E → ℝ) (xStar x y : E) :
    bregmanDist f xStar x y = Optimization.subgradBregmanDiv f xStar y x := rfl

/-- Explicit evaluation formula `bregmanDist f xStar x y = f y - f x - ⟪xStar, y - x⟫_ℝ`. -/
theorem bregmanDist_apply (f : E → ℝ) (xStar x y : E) :
    bregmanDist f xStar x y = f y - f x - ⟪xStar, y - x⟫_ℝ := by
  rw [bregmanDist_def, Optimization.subgradBregmanDiv_def]

/-- The Bregman distance from a point to itself vanishes. -/
@[simp, grind =]
theorem bregmanDist_self (f : E → ℝ) (xStar x : E) : bregmanDist f xStar x x = 0 := by
  rw [bregmanDist_def, Optimization.subgradBregmanDiv_self]

/-- The Bregman distance at the zero subgradient reduces to `f y - f x`. -/
@[simp, grind =]
theorem bregmanDist_zero_subgrad (f : E → ℝ) (x y : E) : bregmanDist f 0 x y = f y - f x := by
  rw [bregmanDist_def, Optimization.subgradBregmanDiv_zero_subgrad]

/-- Adding a constant to the potential leaves `bregmanDist` invariant. -/
@[simp]
theorem bregmanDist_add_const (f : E → ℝ) (c : ℝ) (xStar x y : E) :
    bregmanDist (fun z ↦ f z + c) xStar x y = bregmanDist f xStar x y := by
  rw [bregmanDist_apply, bregmanDist_apply]
  ring

/-- Positive or arbitrary scalar multiplication homogeneity of `bregmanDist`: scaling `f` by `c`
and `xStar` by `c • xStar` scales `bregmanDist` by `c`. -/
theorem bregmanDist_smul (f : E → ℝ) (c : ℝ) (xStar x y : E) :
    bregmanDist (fun z ↦ c * f z) (c • xStar) x y = c * bregmanDist f xStar x y := by
  rw [bregmanDist_def, bregmanDist_def, Optimization.subgradBregmanDiv_smul]

/-- Nonnegativity of `bregmanDist f xStar x y` when `xStar ∈ Optimization.hilbertSubdiff f x`. -/
theorem bregmanDist_nonneg {f : E → ℝ} {xStar x : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) (y : E) : 0 ≤ bregmanDist f xStar x y := by
  rw [bregmanDist_def]
  exact Optimization.subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff hx

/-- Three-point identity for `bregmanDist`:
`D_f^{x*}(x, z) + D_f^{z*}(z, y) - D_f^{x*}(x, y) = ⟪xStar - zStar, y - z⟫_ℝ`. -/
theorem bregmanDist_three_point (f : E → ℝ) (xStar zStar x z y : E) :
    bregmanDist f xStar x z + bregmanDist f zStar z y - bregmanDist f xStar x y =
      ⟪xStar - zStar, y - z⟫_ℝ := by
  have h := Optimization.subgradBregmanDiv_three_point f zStar xStar y z x
  simpa only [bregmanDist_def, add_comm] using h

/-- Symmetrized Bregman identity:
`D_f^{x*}(x, y) + D_f^{y*}(y, x) = ⟪xStar - yStar, x - y⟫_ℝ`. -/
theorem bregmanDist_symmetrized (f : E → ℝ) (xStar yStar x y : E) :
    bregmanDist f xStar x y + bregmanDist f yStar y x = ⟪xStar - yStar, x - y⟫_ℝ := by
  rw [bregmanDist_def, bregmanDist_def, Optimization.subgradBregmanDiv_symmetrized,
    ← neg_sub xStar yStar, ← neg_sub x y, inner_neg_neg]

/-- Specialization of `bregmanDist` to `z ↦ (1 / 2) * ‖z‖ ^ 2`:
`D_f^x(x, y) = (1 / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDist_half_norm_sq (x y : E) :
    bregmanDist (fun z : E ↦ (1 / 2) * ‖z‖ ^ 2) x x y = (1 / 2) * ‖x - y‖ ^ 2 := by
  rw [bregmanDist_def, Optimization.subgradBregmanDiv_half_norm_sq, norm_sub_rev]

/-- Specialization of `bregmanDist` to `z ↦ ‖z‖ ^ 2` with subgradient `2 • x`:
`D_f^{2x}(x, y) = ‖x - y‖ ^ 2`. -/
theorem bregmanDist_norm_sq (x y : E) :
    bregmanDist (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x y = ‖x - y‖ ^ 2 := by
  have h2 : (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ 2 * ((1 / 2) * ‖z‖ ^ 2) := by
    ext z; ring
  rw [bregmanDist_def, h2, Optimization.subgradBregmanDiv_smul,
    Optimization.subgradBregmanDiv_half_norm_sq, norm_sub_rev]
  ring

end BasicBregman

section StrongConvexBregman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Schöpfer–Lorenz Bregman inequalities for `α`-strongly convex functions: for any
`xStar ∈ Optimization.hilbertSubdiff f x` and `yStar ∈ Optimization.hilbertSubdiff f y`,
`(α / 2) * ‖x - y‖ ^ 2 ≤ D_f^{x*}(x, y) ≤ ⟪xStar - yStar, x - y⟫_ℝ ≤ ‖xStar - yStar‖ * ‖x - y‖`.
-/
theorem bregmanDist_strongConvex_ineq {α : ℝ} {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    {x y xStar yStar : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x)
    (hy : yStar ∈ Optimization.hilbertSubdiff f y) :
    (α / 2) * ‖x - y‖ ^ 2 ≤ bregmanDist f xStar x y ∧
      bregmanDist f xStar x y ≤ ⟪xStar - yStar, x - y⟫_ℝ ∧
      ⟪xStar - yStar, x - y⟫_ℝ ≤ ‖xStar - yStar‖ * ‖x - y‖ := by
  refine ⟨?_, ?_, real_inner_le_norm (xStar - yStar) (x - y)⟩
  · have hquad := strongConvexOn_add_inner_add_sq_le hf hx (y := y)
    rw [bregmanDist_apply]
    linarith
  · have hsym := bregmanDist_symmetrized f xStar yStar x y
    have hnonneg : 0 ≤ bregmanDist f yStar y x := bregmanDist_nonneg hy x
    linarith

/-- Identifiability of the Bregman distance for `α`-strongly convex functions (`0 < α`):
`bregmanDist f xStar x y = 0 ↔ x = y`. -/
theorem bregmanDist_eq_zero_iff {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) {x y xStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    bregmanDist f xStar x y = 0 ↔ x = y := by
  refine ⟨fun hzero ↦ ?_, fun hxy ↦ hxy ▸ bregmanDist_self f xStar x⟩
  have hquad := strongConvexOn_add_inner_add_sq_le hf hx (y := y)
  rw [bregmanDist_apply] at hzero
  have hle : (α / 2) * ‖x - y‖ ^ 2 ≤ 0 := by linarith
  have hsq : ‖x - y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (half_pos hα)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

end StrongConvexBregman

end BregmanDistance

/-! ### Bregman projection and repaired variational characterization -/

section BregmanProjection

private lemma strongConvexOn_bregmanDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ} {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (xStar x : E) : StrongConvexOn Set.univ α (bregmanDist f xStar x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, bregmanDist_apply]
  have hconv := hf.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hfx : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
  have hlin : ⟪xStar, (a • u + b • v) - x⟫_ℝ = a * ⟪xStar, u - x⟫_ℝ + b * ⟪xStar, v - x⟫_ℝ := by
    have hsub : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
      calc (a • u + b • v) - x = (a • u + b • v) - (a + b) • x := by rw [hab, one_smul]
        _ = a • (u - x) + b • (v - x) := by module
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

private lemma continuous_bregmanDist {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hcont : Continuous f) (xStar x : E) : Continuous (bregmanDist f xStar x) := by
  have hfun : bregmanDist f xStar x = fun y ↦ f y - f x - ⟪xStar, y - x⟫_ℝ :=
    funext (bregmanDist_apply f xStar x)
  rw [hfun]
  fun_prop

/-- Existence and uniqueness of the Bregman distance minimizer on a nonempty closed convex subset
`C` of a complete real inner product space, for continuous `α`-strongly convex `f` (`0 < α`). -/
theorem existsUnique_isMinOn_bregmanDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {x xStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    ∃! z : E, z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z := by
  let g : E → ℝ := bregmanDist f xStar x
  have hg_sc : StrongConvexOn Set.univ α g := strongConvexOn_bregmanDist hf xStar x
  have hg_cont : Continuous g := continuous_bregmanDist hcont xStar x
  have hbdd : BddBelow (g '' C) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact bregmanDist_nonneg hx y⟩
  have him_ne : (g '' C).Nonempty := hne.image g
  let m : ℝ := sInf (g '' C)
  have hm_le : ∀ y ∈ C, m ≤ g y := fun y hy ↦ csInf_le hbdd (Set.mem_image_of_mem g hy)
  have hex : ∀ n : ℕ, ∃ z ∈ C, g z < m + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨r, ⟨z, hzC, rfl⟩, hrz⟩ := exists_lt_of_csInf_lt him_ne (lt_add_of_pos_right m hpos)
    exact ⟨z, hzC, hrz⟩
  classical
  let zseq : ℕ → E := fun n ↦ (hex n).choose
  have hzC : ∀ n, zseq n ∈ C := fun n ↦ (hex n).choose_spec.1
  have hz_lt : ∀ n, g (zseq n) < m + ((n : ℝ) + 1)⁻¹ := fun n ↦ (hex n).choose_spec.2
  have hz_cauchy : CauchySeq zseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < (α / 8) * ε ^ 2 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε'
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hwC : (1 / 2 : ℝ) • zseq i + (1 / 2 : ℝ) • zseq j ∈ C :=
      hconv (hzC i) (hzC j) (by norm_num) (by norm_num) (by norm_num)
    have hmid := hg_sc.2 (Set.mem_univ (zseq i)) (Set.mem_univ (zseq j))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hm_mid : m ≤ g ((1 / 2 : ℝ) • zseq i + (1 / 2 : ℝ) • zseq j) := hm_le _ hwC
    have hi_bound : ((i : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
    have hj_bound : ((j : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
    have h1 : (α / 8) * ‖zseq i - zseq j‖ ^ 2 < ((N : ℝ) + 1)⁻¹ := by
      have hsub : (α / 8) * ‖zseq i - zseq j‖ ^ 2 ≤
          (1 / 2 : ℝ) * (g (zseq i) - m) + (1 / 2 : ℝ) * (g (zseq j) - m) := by linarith
      linarith [hz_lt i, hz_lt j]
    have h2 : (α / 8) * ‖zseq i - zseq j‖ ^ 2 < (α / 8) * ε ^ 2 :=
      h1.trans (by simpa [one_div] using hN)
    have hsq : ‖zseq i - zseq j‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left h2 (by positivity)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨z₀, hz₀_lim⟩ := cauchySeq_tendsto_of_complete hz_cauchy
  have hz₀C : z₀ ∈ C := hclosed.mem_of_tendsto hz₀_lim (Eventually.of_forall hzC)
  have hgz_lim : Tendsto (fun n ↦ g (zseq n)) atTop (𝓝 (g z₀)) :=
    (hg_cont.tendsto z₀).comp hz₀_lim
  have hinv_lim : Tendsto (fun n : ℕ ↦ m + ((n : ℝ) + 1)⁻¹) atTop (𝓝 m) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [one_div] using tendsto_const_nhds.add ht0
  have hgm_lim : Tendsto (fun n ↦ g (zseq n)) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun n ↦ hm_le _ (hzC n)) (fun n ↦ (hz_lt n).le)
  have hgz₀_eq : g z₀ = m := tendsto_nhds_unique hgz_lim hgm_lim
  refine ⟨z₀, ⟨hz₀C, fun y hyC ↦ hgz₀_eq.le.trans (hm_le y hyC)⟩, fun z₁ ⟨hz₁C, hz₁_min⟩ ↦ ?_⟩
  have hmid_C : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₀ ∈ C :=
    hconv hz₁C hz₀C (by norm_num) (by norm_num) (by norm_num)
  have hmid := hg_sc.2 (Set.mem_univ z₁) (Set.mem_univ z₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hle_mid : g z₀ ≤ g ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₀) :=
    hgz₀_eq.le.trans (hm_le _ hmid_C)
  have hz₁_eq : g z₁ = g z₀ := le_antisymm (hz₁_min hz₀C) (hgz₀_eq.le.trans (hm_le z₁ hz₁C))
  have hle0 : (α / 8) * ‖z₁ - z₀‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖z₁ - z₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

/-- Finite-dimensional existence and uniqueness of the Bregman distance minimizer on a nonempty
closed convex subset `C` (without an explicit continuity assumption). -/
theorem existsUnique_isMinOn_bregmanDist_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    ∃! z : E, z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z :=
  existsUnique_isMinOn_bregmanDist hα hf
    (continuousOn_univ.mp ((strongConvexOn_zero.mp (hf.mono hα.le)).continuousOn isOpen_univ))
    hne hclosed hconv hx

/-- Proof-irrelevant Bregman projection `Π_C^{x*}(x)` of `x` onto `C` with respect to `f` and
`xStar`: returns the unique minimizer of `y ↦ bregmanDist f xStar x y` on `C` when it exists
uniquely, and defaults to `x` otherwise. -/
@[expose]
noncomputable def bregmanProj {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (C : Set E) (x xStar : E) : E :=
  @dite E (∃! z : E, z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ x)

/-- Definitional unfolding of `bregmanProj`. -/
theorem bregmanProj_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (C : Set E) (x xStar : E) :
    bregmanProj f C x xStar =
      @dite E (∃! z : E, z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x) := rfl

/-- Outside the unique-minimizer hypothesis, `bregmanProj` defaults to `x`. -/
theorem bregmanProj_of_not {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {C : Set E} {x xStar : E}
    (h : ¬ ∃! z : E, z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z) :
    bregmanProj f C x xStar = x := by
  rw [bregmanProj_def, dite_eq_right h]

private lemma bregmanProj_spec_of_existsUnique {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {C : Set E} {x xStar : E}
    (h : ∃! z : E, z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z) :
    (bregmanProj f C x xStar ∈ C ∧ IsMinOn (bregmanDist f xStar x) C (bregmanProj f C x xStar)) ∧
      ∀ z : E, z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z → z = bregmanProj f C x xStar := by
  rw [bregmanProj_def, dite_eq_left h]
  exact h.choose_spec

section BregmanProjProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Bregman projection belongs to the target set `C`. -/
theorem bregmanProj_mem {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    bregmanProj f C x xStar ∈ C :=
  (bregmanProj_spec_of_existsUnique
    (existsUnique_isMinOn_bregmanDist hα hf hcont hne hclosed hconv hx)).1.1

/-- The Bregman projection minimizes `y ↦ bregmanDist f xStar x y` over `C`. -/
theorem isMinOn_bregmanProj {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    IsMinOn (bregmanDist f xStar x) C (bregmanProj f C x xStar) :=
  (bregmanProj_spec_of_existsUnique
    (existsUnique_isMinOn_bregmanDist hα hf hcont hne hclosed hconv hx)).1.2

/-- Unique minimization characterization of `bregmanProj`. -/
theorem eq_bregmanProj_iff {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar z : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    z = bregmanProj f C x xStar ↔ z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z := by
  have hspec := bregmanProj_spec_of_existsUnique
    (existsUnique_isMinOn_bregmanDist hα hf hcont hne hclosed hconv hx)
  exact ⟨fun hz ↦ hz ▸ hspec.1, fun hz ↦ hspec.2 z hz⟩

end BregmanProjProps

section BregmanProjFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional membership of `bregmanProj` in `C` (without an explicit continuity
hypothesis). -/
theorem bregmanProj_mem_finiteDimensional {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    bregmanProj f C x xStar ∈ C :=
  (bregmanProj_spec_of_existsUnique
    (existsUnique_isMinOn_bregmanDist_finiteDimensional hα hf hne hclosed hconv hx)).1.1

/-- Finite-dimensional minimization property of `bregmanProj` over `C` (without an explicit
continuity hypothesis). -/
theorem isMinOn_bregmanProj_finiteDimensional {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    IsMinOn (bregmanDist f xStar x) C (bregmanProj f C x xStar) :=
  (bregmanProj_spec_of_existsUnique
    (existsUnique_isMinOn_bregmanDist_finiteDimensional hα hf hne hclosed hconv hx)).1.2

/-- Finite-dimensional unique minimization characterization of `bregmanProj` (without an explicit
continuity hypothesis). -/
theorem eq_bregmanProj_iff_finiteDimensional {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar z : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    z = bregmanProj f C x xStar ↔ z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z := by
  have hspec := bregmanProj_spec_of_existsUnique
    (existsUnique_isMinOn_bregmanDist_finiteDimensional hα hf hne hclosed hconv hx)
  exact ⟨fun hz ↦ hz ▸ hspec.1, fun hz ↦ hspec.2 z hz⟩

end BregmanProjFiniteDim

/-- Points already in `C` are fixed unconditionally by `bregmanProj` whenever
`xStar ∈ Optimization.hilbertSubdiff f x`. -/
@[simp, grind =]
theorem bregmanProj_eq_self {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {C : Set E} {x xStar : E} (hxC : x ∈ C)
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) : bregmanProj f C x xStar = x := by
  by_cases h : ∃! z : E, z ∈ C ∧ IsMinOn (bregmanDist f xStar x) C z
  · have hmin : IsMinOn (bregmanDist f xStar x) C x := fun y _ ↦ by
      rw [bregmanDist_self]
      exact bregmanDist_nonneg hx y
    exact ((bregmanProj_spec_of_existsUnique h).2 x ⟨hxC, hmin⟩).symm
  · exact bregmanProj_of_not h

/-- For `f z = (1 / 2) * ‖z‖ ^ 2` and `xStar = x`, the Bregman projection coincides with
the Hilbert orthogonal metric projection `Optimization.metricProj`. -/
theorem bregmanProj_eq_metricProj_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (x : E) :
    bregmanProj (fun z : E ↦ (1 / 2) * ‖z‖ ^ 2) C x x = Optimization.metricProj C x := by
  let f : E → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun z : E ↦ f z - 1 / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 := by
      ext z; simp only [f]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hx_sub : x ∈ Optimization.hilbertSubdiff f x := by
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by positivity
    rw [← bregmanDist_half_norm_sq, bregmanDist_apply] at hnn
    dsimp [f] at hnn ⊢
    linarith
  let p : E := Optimization.metricProj C x
  have hpC : p ∈ C := Optimization.metricProj_mem hne hclosed hconv x
  have hp_min : IsMinOn (bregmanDist f x x) C p := fun y hyC ↦ by
    change bregmanDist f x x p ≤ bregmanDist f x x y
    dsimp only [f]
    rw [bregmanDist_half_norm_sq, bregmanDist_half_norm_sq]
    have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hyC
    have hpol : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
      rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real (x - p) (y - p)]
    linarith [sq_nonneg ‖y - p‖]
  exact ((eq_bregmanProj_iff one_pos hf_sc hf_cont hne hclosed hconv hx_sub).mpr
    ⟨hpC, hp_min⟩).symm

/-- Algebraic equivalence between the three-point Bregman inequality and the inner product
variational inequality at any target `y`:
`D_f^{z*}(z, y) ≤ D_f^{x*}(x, y) - D_f^{x*}(x, z) ↔ 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ`. -/
theorem bregmanDist_sub_le_iff_inner_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → ℝ) (xStar zStar x z y : E) :
    bregmanDist f zStar z y ≤ bregmanDist f xStar x y - bregmanDist f xStar x z ↔
      0 ≤ ⟪zStar - xStar, y - z⟫_ℝ := by
  have h3 := bregmanDist_three_point f xStar zStar x z y
  have hneg : ⟪xStar - zStar, y - z⟫_ℝ = -⟪zStar - xStar, y - z⟫_ℝ := by
    rw [← neg_sub zStar xStar, inner_neg_left]
  rw [hneg] at h3
  constructor <;> intro h <;> linarith

/-- Pointwise Bregman descent comparison from subgradient membership and the variational
inner product sign: if `zStar ∈ Optimization.hilbertSubdiff f z` and `0 ≤ ⟪zStar - xStar, y - z⟫_ℝ`,
then `bregmanDist f xStar x z ≤ bregmanDist f xStar x y`. -/
theorem bregmanDist_le_of_mem_hilbertSubdiff_of_inner_nonneg {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {xStar zStar x z y : E}
    (hz : zStar ∈ Optimization.hilbertSubdiff f z) (hinner : 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ) :
    bregmanDist f xStar x z ≤ bregmanDist f xStar x y := by
  have hle := (bregmanDist_sub_le_iff_inner_nonneg f xStar zStar x z y).mpr hinner
  have hnn : 0 ≤ bregmanDist f zStar z y := bregmanDist_nonneg hz y
  linarith

/-- Sufficient variational condition for the Bregman projection: if `z ∈ C`,
`zStar ∈ Optimization.hilbertSubdiff f z`, and `0 ≤ ⟪zStar - xStar, y - z⟫_ℝ` for all `y ∈ C`,
then `z = bregmanProj f C x xStar`. -/
theorem eq_bregmanProj_of_mem_hilbertSubdiff_of_forall_inner_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) {C : Set E}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {x xStar z zStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) (hzC : z ∈ C)
    (hz : zStar ∈ Optimization.hilbertSubdiff f z)
    (hinner : ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ) :
    z = bregmanProj f C x xStar :=
  (eq_bregmanProj_iff hα hf hcont ⟨z, hzC⟩ hclosed hconv hx).mpr
    ⟨hzC, fun y hyC ↦ bregmanDist_le_of_mem_hilbertSubdiff_of_inner_nonneg hz (hinner y hyC)⟩

/-- Necessary variational condition for minimizing `bregmanDist f xStar x` on a convex set `C`:
if `f` is continuous and globally convex, and `z ∈ C` minimizes `bregmanDist f xStar x` on `C`,
then there exists `zStar ∈ Optimization.hilbertSubdiff f z` such that
`0 ≤ ⟪zStar - xStar, y - z⟫_ℝ` for all `y ∈ C`. -/
theorem exists_mem_hilbertSubdiff_forall_inner_nonneg_of_isMinOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) {C : Set E} (hconv : Convex ℝ C)
    {x xStar z : E} (hzC : z ∈ C) (hmin : IsMinOn (bregmanDist f xStar x) C z) :
    ∃ zStar ∈ Optimization.hilbertSubdiff f z, ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ := by
  have hg_conv : ConvexOn ℝ Set.univ (bregmanDist f xStar x) := by
    have heq : bregmanDist f xStar x = fun u ↦ Optimization.subgradBregmanDiv f xStar u x :=
      funext (bregmanDist_def f xStar x)
    rw [heq]
    exact Optimization.convexOn_subgradBregmanDiv xStar x hf
  have hg_cont : Continuous (bregmanDist f xStar x) := continuous_bregmanDist hcont xStar x
  obtain ⟨w, hw, hinner⟩ := exists_mem_hilbertSubdiff_and_forall_inner_nonneg_of_isMinOn
    hg_conv hg_cont hconv hzC hmin
  have hw_sub : w ∈ Optimization.hilbertSubdiff
      (fun u ↦ Optimization.subgradBregmanDiv f xStar u x) z := by
    simpa only [← bregmanDist_def] using hw
  rw [Optimization.mem_hilbertSubdiff_subgradBregmanDiv_iff] at hw_sub
  refine ⟨w + xStar, hw_sub, fun y hyC ↦ ?_⟩
  simpa only [add_sub_cancel_right] using hinner y hyC

/-- Finite-dimensional necessary variational condition for minimizing `bregmanDist f xStar x`
on a convex set `C` (without an explicit continuity hypothesis). -/
theorem exists_mem_hilbertSubdiff_forall_inner_nonneg_of_isMinOn_finDim {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {C : Set E} (hconv : Convex ℝ C) {x xStar z : E} (hzC : z ∈ C)
    (hmin : IsMinOn (bregmanDist f xStar x) C z) :
    ∃ zStar ∈ Optimization.hilbertSubdiff f z, ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ :=
  exists_mem_hilbertSubdiff_forall_inner_nonneg_of_isMinOn hf
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hconv hzC hmin

/-- Three-way characterization of Bregman-distance minimization on a convex set `C` (for
continuous globally convex `f` on a complete real inner product space). -/
theorem isMinOn_bregmanDist_tfae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    {C : Set E} (hconv : Convex ℝ C) {x xStar z : E} (hzC : z ∈ C) :
    List.TFAE [
      IsMinOn (bregmanDist f xStar x) C z,
      ∃ zStar ∈ Optimization.hilbertSubdiff f z, ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ,
      ∃ zStar ∈ Optimization.hilbertSubdiff f z,
        ∀ y ∈ C, bregmanDist f zStar z y ≤ bregmanDist f xStar x y - bregmanDist f xStar x z
    ] := by
  tfae_have 1 → 2 := exists_mem_hilbertSubdiff_forall_inner_nonneg_of_isMinOn hf hcont hconv hzC
  tfae_have 2 → 3 := fun ⟨zStar, hz, hinner⟩ ↦
    ⟨zStar, hz, fun y hyC ↦
      (bregmanDist_sub_le_iff_inner_nonneg f xStar zStar x z y).mpr (hinner y hyC)⟩
  tfae_have 3 → 1 := fun ⟨zStar, hz, h3⟩ y hyC ↦
    bregmanDist_le_of_mem_hilbertSubdiff_of_inner_nonneg hz
      ((bregmanDist_sub_le_iff_inner_nonneg f xStar zStar x z y).mp (h3 y hyC))
  tfae_finish

/-- Finite-dimensional three-way characterization of Bregman-distance minimization on a convex
set `C` (without an explicit continuity hypothesis). -/
theorem isMinOn_bregmanDist_tfae_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {C : Set E} (hconv : Convex ℝ C) {x xStar z : E} (hzC : z ∈ C) :
    List.TFAE [
      IsMinOn (bregmanDist f xStar x) C z,
      ∃ zStar ∈ Optimization.hilbertSubdiff f z, ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ,
      ∃ zStar ∈ Optimization.hilbertSubdiff f z,
        ∀ y ∈ C, bregmanDist f zStar z y ≤ bregmanDist f xStar x y - bregmanDist f xStar x z
    ] :=
  isMinOn_bregmanDist_tfae hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hconv hzC

/-- Four-way characterization of the Bregman projection `bregmanProj f C x xStar` (repaired
necessary and sufficient optimality conditions). -/
theorem bregmanProj_tfae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {x xStar z : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) (hzC : z ∈ C) :
    List.TFAE [
      z = bregmanProj f C x xStar,
      IsMinOn (bregmanDist f xStar x) C z,
      ∃ zStar ∈ Optimization.hilbertSubdiff f z, ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ,
      ∃ zStar ∈ Optimization.hilbertSubdiff f z,
        ∀ y ∈ C, bregmanDist f zStar z y ≤ bregmanDist f xStar x y - bregmanDist f xStar x z
    ] := by
  have h12 : z = bregmanProj f C x xStar ↔ IsMinOn (bregmanDist f xStar x) C z :=
    (eq_bregmanProj_iff hα hf hcont ⟨z, hzC⟩ hclosed hconv hx).trans
      ⟨fun h ↦ h.2, fun h ↦ ⟨hzC, h⟩⟩
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf.mono hα.le)
  have ht := isMinOn_bregmanDist_tfae hf_conv hcont hconv hzC (x := x) (xStar := xStar)
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := ht.out 1 2
  tfae_have 3 ↔ 4 := ht.out 2 3
  tfae_finish

/-- Finite-dimensional four-way characterization of the Bregman projection
`bregmanProj f C x xStar` (without an explicit continuity hypothesis). -/
theorem bregmanProj_tfae_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {x xStar z : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x) (hzC : z ∈ C) :
    List.TFAE [
      z = bregmanProj f C x xStar,
      IsMinOn (bregmanDist f xStar x) C z,
      ∃ zStar ∈ Optimization.hilbertSubdiff f z, ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ,
      ∃ zStar ∈ Optimization.hilbertSubdiff f z,
        ∀ y ∈ C, bregmanDist f zStar z y ≤ bregmanDist f xStar x y - bregmanDist f xStar x z
    ] :=
  bregmanProj_tfae hα hf
    (continuousOn_univ.mp ((strongConvexOn_zero.mp (hf.mono hα.le)).continuousOn isOpen_univ))
    hclosed hconv hx hzC

/-- Equivalence between `z = bregmanProj f C x xStar` and existence of an admissible subgradient
`zStar ∈ Optimization.hilbertSubdiff f z` satisfying `∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ`. -/
theorem eq_bregmanProj_iff_exists_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) {C : Set E} (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar z : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x)
    (hzC : z ∈ C) :
    z = bregmanProj f C x xStar ↔
      ∃ zStar ∈ Optimization.hilbertSubdiff f z, ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ :=
  (bregmanProj_tfae hα hf hcont hclosed hconv hx hzC).out 1 3

/-- Equivalence between `z = bregmanProj f C x xStar` and existence of an admissible subgradient
`zStar ∈ Optimization.hilbertSubdiff f z` satisfying the three-point Bregman inequality for all
`y ∈ C`. -/
theorem eq_bregmanProj_iff_exists_bregmanDist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) {C : Set E} (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar z : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x)
    (hzC : z ∈ C) :
    z = bregmanProj f C x xStar ↔
      ∃ zStar ∈ Optimization.hilbertSubdiff f z,
        ∀ y ∈ C, bregmanDist f zStar z y ≤ bregmanDist f xStar x y - bregmanDist f xStar x z :=
  (bregmanProj_tfae hα hf hcont hclosed hconv hx hzC).out 1 4

/-- Finite-dimensional equivalence between `z = bregmanProj f C x xStar` and existence of an
admissible subgradient satisfying the variational inner-product inequality on `C`. -/
theorem eq_bregmanProj_iff_exists_inner_nonneg_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf : StrongConvexOn Set.univ α f) {C : Set E} (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar z : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x)
    (hzC : z ∈ C) :
    z = bregmanProj f C x xStar ↔
      ∃ zStar ∈ Optimization.hilbertSubdiff f z, ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ :=
  eq_bregmanProj_iff_exists_inner_nonneg hα hf
    (continuousOn_univ.mp ((strongConvexOn_zero.mp (hf.mono hα.le)).continuousOn isOpen_univ))
    hclosed hconv hx hzC

/-- Finite-dimensional equivalence between `z = bregmanProj f C x xStar` and existence of an
admissible subgradient satisfying the three-point Bregman inequality for all `y ∈ C`. -/
theorem eq_bregmanProj_iff_exists_bregmanDist_le_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf : StrongConvexOn Set.univ α f) {C : Set E} (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x xStar z : E} (hx : xStar ∈ Optimization.hilbertSubdiff f x)
    (hzC : z ∈ C) :
    z = bregmanProj f C x xStar ↔
      ∃ zStar ∈ Optimization.hilbertSubdiff f z,
        ∀ y ∈ C, bregmanDist f zStar z y ≤ bregmanDist f xStar x y - bregmanDist f xStar x z :=
  eq_bregmanProj_iff_exists_bregmanDist_le hα hf
    (continuousOn_univ.mp ((strongConvexOn_zero.mp (hf.mono hα.le)).continuousOn isOpen_univ))
    hclosed hconv hx hzC

/-- Existence of an admissible subgradient at `z = bregmanProj f C x xStar` satisfying both the
variational inner-product inequality and the three-point Bregman inequality on `C`. -/
theorem exists_admissible_subgrad_bregmanProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {x xStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    ∃ zStar ∈ Optimization.hilbertSubdiff f (bregmanProj f C x xStar),
      (∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - bregmanProj f C x xStar⟫_ℝ) ∧
      ∀ y ∈ C,
        bregmanDist f zStar (bregmanProj f C x xStar) y ≤
          bregmanDist f xStar x y - bregmanDist f xStar x (bregmanProj f C x xStar) := by
  have hzC : bregmanProj f C x xStar ∈ C :=
    bregmanProj_mem hα hf hcont hne hclosed hconv hx
  obtain ⟨zStar, hz, hinner⟩ :=
    (eq_bregmanProj_iff_exists_inner_nonneg hα hf hcont hclosed hconv hx hzC).mp rfl
  exact ⟨zStar, hz, hinner, fun y hyC ↦
    (bregmanDist_sub_le_iff_inner_nonneg f xStar zStar x _ y).mpr (hinner y hyC)⟩

/-- Finite-dimensional existence of an admissible subgradient at `z = bregmanProj f C x xStar`. -/
theorem exists_admissible_subgrad_bregmanProj_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf : StrongConvexOn Set.univ α f) {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {x xStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    ∃ zStar ∈ Optimization.hilbertSubdiff f (bregmanProj f C x xStar),
      (∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - bregmanProj f C x xStar⟫_ℝ) ∧
      ∀ y ∈ C,
        bregmanDist f zStar (bregmanProj f C x xStar) y ≤
          bregmanDist f xStar x y - bregmanDist f xStar x (bregmanProj f C x xStar) :=
  exists_admissible_subgrad_bregmanProj hα hf
    (continuousOn_univ.mp ((strongConvexOn_zero.mp (hf.mono hα.le)).continuousOn isOpen_univ))
    hne hclosed hconv hx

end BregmanProjection

/-! ### Non-vacuity and counterexample witnesses -/

section Witnesses

/-- Intended-domain non-vacuity witness on an arbitrary nontrivial complete real inner product
space: for `f z = (1 / 2) * ‖z‖ ^ 2`, `v ≠ 0`, and hyperplane `C = {y | ⟪v, y⟫_ℝ = ‖v‖ ^ 2}`,
all hypotheses are jointly satisfied, `(0 : E) ∉ C`, `0 < bregmanDist f 0 0 v`, and
`bregmanProj f C 0 0 = v` with admissible subgradient `v`. -/
theorem bregmanProj_half_norm_sq_hyperplane_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E} (hv : v ≠ 0) :
    let f : E → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let C : Set E := {y : E | ⟪v, y⟫_ℝ = ‖v‖ ^ 2}
    StrongConvexOn Set.univ 1 f ∧ Continuous f ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      (0 : E) ∉ C ∧ 0 < bregmanDist f 0 0 v ∧
      (0 : E) ∈ Optimization.hilbertSubdiff f 0 ∧
      bregmanProj f C 0 0 = v ∧
      v ∈ Optimization.hilbertSubdiff f v ∧
      (∀ y ∈ C, 0 ≤ ⟪v - 0, y - v⟫_ℝ) ∧
      (∀ y ∈ C, bregmanDist f v v y ≤ bregmanDist f 0 0 y - bregmanDist f 0 0 v) := by
  intro f C
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun z : E ↦ f z - 1 / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 := by
      ext z; simp only [f]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hvC : v ∈ C := by simp [C]
  have hC_closed : IsClosed C :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hC_conv : Convex ℝ C := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [C, Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hy₁, hy₂, ← add_mul, hab,
      one_mul]
  have h0_sub : (0 : E) ∈ Optimization.hilbertSubdiff f 0 := by
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      inner_zero_left, add_zero]
    positivity
  have hv_sub : v ∈ Optimization.hilbertSubdiff f v := by
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖v - y‖ ^ 2 := by positivity
    rw [← bregmanDist_half_norm_sq, bregmanDist_apply] at hnn
    dsimp [f] at *; linarith
  have hinner : ∀ y ∈ C, 0 ≤ ⟪v - 0, y - v⟫_ℝ := fun y hyC ↦ by
    simp only [C, Set.mem_ofPred_eq] at hyC
    rw [sub_zero, inner_sub_right, hyC, real_inner_self_eq_norm_sq, sub_self]
  have hproj : bregmanProj f C 0 0 = v :=
    (eq_bregmanProj_of_mem_hilbertSubdiff_of_forall_inner_nonneg one_pos hf_sc hf_cont
      hC_closed hC_conv h0_sub hvC hv_sub hinner).symm
  have h3pt : ∀ y ∈ C, bregmanDist f v v y ≤ bregmanDist f 0 0 y - bregmanDist f 0 0 v :=
    fun y hyC ↦ (bregmanDist_sub_le_iff_inner_nonneg f 0 v 0 v y).mpr (hinner y hyC)
  have h0_notC : (0 : E) ∉ C := by
    simp only [C, Set.mem_ofPred_eq, inner_zero_right]
    exact ne_of_lt (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hpos_dist : 0 < bregmanDist f 0 0 v := by
    rw [bregmanDist_half_norm_sq, zero_sub, norm_neg]
    positivity [norm_pos_iff.mpr hv]
  exact ⟨hf_sc, hf_cont, ⟨v, hvC⟩, hC_closed, hC_conv, h0_notC, hpos_dist,
    h0_sub, hproj, hv_sub, hinner, h3pt⟩

/-- Non-smooth augmented Basis Pursuit witness on `EuclideanSpace ℝ (Fin 2)`: for
`f z = |z 0| + |z 1| + (1 / 2) * ‖z‖ ^ 2` and hyperplane `C = {y | y 0 = 2}`, `f` is continuous
and `1`-strongly convex, `0 ∈ Optimization.hilbertSubdiff f 0`,
`bregmanProj f C 0 0 = EuclideanSpace.single 0 2`, and `EuclideanSpace.single 0 3` is an
admissible subgradient. -/
theorem basisPursuit_l1_bregmanProj_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ |z 0| + |z 1| + (1 / 2) * ‖z‖ ^ 2
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 = 2}
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let zStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
    StrongConvexOn Set.univ 1 f ∧ Continuous f ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.hilbertSubdiff f 0 ∧
      bregmanProj f C 0 0 = z₀ ∧
      zStar ∈ Optimization.hilbertSubdiff f z₀ ∧
      (∀ y ∈ C, 0 ≤ ⟪zStar - 0, y - z₀⟫_ℝ) := by
  intro f C z₀ zStar
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hdiff : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f z - 1 / 2 * ‖z‖ ^ 2) =
        fun z ↦ |z 0| + |z 1| := by
      ext z; simp only [f]; ring
    rw [hdiff]
    have hcoord (i : Fin 2) : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z i|) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (hcoord 0).add (hcoord 1)
  have hf_cont : Continuous f := by
    have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      PiLp.continuous_apply 2 _ 1
    dsimp [f]; fun_prop
  have hz₀_0 : z₀ 0 = 2 := by simp [z₀, EuclideanSpace.single]
  have hz₀_1 : z₀ 1 = 0 := by simp [z₀, EuclideanSpace.single]
  have hz₀C : z₀ ∈ C := hz₀_0
  have hC_closed : IsClosed C :=
    isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
  have hC_conv : Convex ℝ C := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [C, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
    rw [hy₁, hy₂, ← add_mul, hab, one_mul]
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.hilbertSubdiff f 0 := by
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    simp only [f, PiLp.zero_apply, abs_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, inner_zero_left, add_zero]
    positivity
  have hzStar_sub : zStar ∈ Optimization.hilbertSubdiff f z₀ := by
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    have hzStar_inner : ⟪zStar, y - z₀⟫_ℝ = 3 * (y 0 - 2) := by
      rw [show zStar = EuclideanSpace.single 0 3 from rfl, EuclideanSpace.inner_single_left,
        conj_trivial, PiLp.sub_apply, hz₀_0]
    have hz₀_norm : ‖z₀‖ ^ 2 = 4 := by
      rw [show z₀ = PiLp.single 2 (0 : Fin 2) (2 : ℝ) from rfl, PiLp.norm_single]
      norm_num
    have hy_norm : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
    have h_abs0 : 2 + (y 0 - 2) ≤ |y 0| := by linarith [le_abs_self (y 0)]
    have h_abs1 : 0 ≤ |y 1| := abs_nonneg (y 1)
    have h_sq0 : (1 / 2 : ℝ) * 4 + 2 * (y 0 - 2) ≤ (1 / 2 : ℝ) * y 0 ^ 2 := by
      nlinarith [sq_nonneg (y 0 - 2)]
    have h_sq1 : 0 ≤ (1 / 2 : ℝ) * y 1 ^ 2 := by positivity
    dsimp [f]
    rw [hzStar_inner, hz₀_norm, hy_norm, hz₀_0, hz₀_1]
    norm_num at h_abs0 h_sq0 ⊢
    linarith
  have hinner : ∀ y ∈ C, 0 ≤ ⟪zStar - 0, y - z₀⟫_ℝ := fun y hyC ↦ by
    simp only [C, Set.mem_ofPred_eq] at hyC
    rw [sub_zero, show zStar = EuclideanSpace.single 0 3 from rfl, EuclideanSpace.inner_single_left,
      conj_trivial, PiLp.sub_apply, hz₀_0, hyC, sub_self, mul_zero]
  have hproj : bregmanProj f C 0 0 = z₀ :=
    (eq_bregmanProj_of_mem_hilbertSubdiff_of_forall_inner_nonneg one_pos hf_sc hf_cont
      hC_closed hC_conv h0_sub hz₀C hzStar_sub hinner).symm
  exact ⟨hf_sc, hf_cont, ⟨z₀, hz₀C⟩, hC_closed, hC_conv, h0_sub, hproj, hzStar_sub, hinner⟩

/-- Counterexamples demonstrating why both repairs to Lemma `` are essential
for `f (t : ℝ) = (1 / 2) * t ^ 2` and `C = Set.Ici (1 : ℝ)` at `x = 0`, `xStar = 0`:
1. Dropping `zStar ∈ Optimization.hilbertSubdiff f z` allows the non-projection `z = 2 ∈ C` with
   `zStar = 0 ∉ Optimization.hilbertSubdiff f 2` to satisfy both variational inequalities on `C`.
2. Replacing `∀ y ∈ C` with `∃ y ∈ C` allows `z = 2 ∈ C` with
   `zStar = 2 ∈ Optimization.hilbertSubdiff f 2` to satisfy both inequalities at `y = 2 ∈ C`, while
   strengthening `∀ y ∈ C` to `∀ y : ℝ` fails at the true projection `z = 1`
   (`zStar = 1`, `y = 0`). -/
theorem lemma_inequality_errata_witnesses :
    let f : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2
    let C : Set ℝ := Set.Ici (1 : ℝ)
    bregmanProj f C 0 0 = 1 ∧
      ((2 : ℝ) ∈ C ∧ (2 : ℝ) ≠ bregmanProj f C 0 0 ∧
        (0 : ℝ) ∉ Optimization.hilbertSubdiff f 2 ∧
        (∀ y ∈ C, 0 ≤ ⟪(0 : ℝ) - 0, y - 2⟫_ℝ) ∧
        (∀ y ∈ C, bregmanDist f 0 2 y ≤ bregmanDist f 0 0 y - bregmanDist f 0 0 2)) ∧
      ((2 : ℝ) ∈ Optimization.hilbertSubdiff f 2 ∧
        ∃ y ∈ C, 0 ≤ ⟪(2 : ℝ) - 0, y - 2⟫_ℝ ∧
          bregmanDist f 2 2 y ≤ bregmanDist f 0 0 y - bregmanDist f 0 0 2) ∧
      ((1 : ℝ) ∈ Optimization.hilbertSubdiff f 1 ∧
        ¬ 0 ≤ ⟪(1 : ℝ) - 0, (0 : ℝ) - 1⟫_ℝ ∧
        ¬ bregmanDist f 1 1 0 ≤ bregmanDist f 0 0 0 - bregmanDist f 0 0 1) := by
  intro f C
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun t : ℝ ↦ f t - 1 / 2 * ‖t‖ ^ 2) = fun _ ↦ 0 := by
      ext t; simp only [f, Real.norm_eq_abs, sq_abs]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have h0_sub : (0 : ℝ) ∈ Optimization.hilbertSubdiff f 0 := by
    rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    dsimp [f]; simp only [map_zero, mul_zero, add_zero]; norm_num; positivity
  have hsub_eq (t : ℝ) : t ∈ Optimization.hilbertSubdiff f t := by
    rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    have hnn : 0 ≤ (1 / 2 : ℝ) * (y - t) ^ 2 := by positivity
    dsimp [f]; simp only [conj_trivial]; linarith
  have hproj : bregmanProj f C 0 0 = 1 := by
    refine (eq_bregmanProj_of_mem_hilbertSubdiff_of_forall_inner_nonneg one_pos hf_sc hf_cont
      isClosed_Ici (convex_Ici 1) h0_sub (by simp) (hsub_eq 1) fun y hyC ↦ ?_).symm
    simp only [Set.mem_Ici] at hyC
    rw [sub_zero, Real.inner_apply]
    linarith
  have h0_not_sub : (0 : ℝ) ∉ Optimization.hilbertSubdiff f 2 := by
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro h
    have h1 := h 0
    dsimp [f] at h1
    norm_num at h1
  refine ⟨hproj, ?_, ?_, ?_⟩
  · refine ⟨by norm_num [C], by rw [hproj]; norm_num, h0_not_sub, fun y _ ↦ by simp,
      fun y hyC ↦ ?_⟩
    exact (bregmanDist_sub_le_iff_inner_nonneg f 0 0 0 2 y).mpr (by simp)
  · refine ⟨hsub_eq 2, 2, by norm_num [C], by simp, ?_⟩
    exact (bregmanDist_sub_le_iff_inner_nonneg f 0 2 0 2 2).mpr (by simp)
  · refine ⟨hsub_eq 1, ?_, ?_⟩
    · rw [sub_zero, Real.inner_apply]; norm_num
    · rw [bregmanDist_sub_le_iff_inner_nonneg, sub_zero, Real.inner_apply]; norm_num

end Witnesses

end Papers.arxiv_2101_04807
