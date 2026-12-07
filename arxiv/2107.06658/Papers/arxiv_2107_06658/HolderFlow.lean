module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2107_06658.Defs

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder Observable Extensions and Flow Ergodic Measurability (`arXiv:2107.06658`)

Hölder observable extension lemmas on compact forward-invariant attractors `𝒜` together with
Birkhoff pointwise ergodic convergence and flow-integral measurability used in Section 5.2 and
Section 8.1 (Appendix) of Matthew E. Levine and Andrew M. Stuart, *A Framework for Machine Learning
of Model Error in Dynamical Systems* (`arXiv:2107.06658v3`):

1. **Hölder observable API and radial clamping extensions on compact attractors**:
   `IsHolderContinuous.{continuous,neg,const_smul}`, together with
   `exists_isHolderContinuous_eqOn_of_contDiff`, `exists_isHolderContinuous_eqOn_inner`, and
   `exists_isHolderContinuous_eqOn_finset_sum` via the `2`-Lipschitz projection `ballClamp R`.
2. **Flow Birkhoff ergodicity, measurability, and LIL absolute-value bounds**:
   `ae_mem_attractor`, `IsErgodicFlowCLTLIL.ae_tendsto_timeAvg` (via
   `MeasureTheory.IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_integral`),
   `centeredTimeAvg_eq_of_eqOn_attractor`, `measurable_intervalIntegral_flow`,
   `measurable_empGram_flow`, `measurable_empRhs_flow`, `measurable_thetaT_flow`,
   `continuous_toEuclideanLin_const`, and `exists_lil_abs_bound_of_eqOn_attractor`.

## Main declarations

* `Papers.arxiv_2107_06658.IsHolderContinuous.continuous`,
  `Papers.arxiv_2107_06658.IsHolderContinuous.neg`,
  `Papers.arxiv_2107_06658.IsHolderContinuous.const_smul`: basic `IsHolderContinuous` API.
* `Papers.arxiv_2107_06658.exists_isHolderContinuous_eqOn_of_contDiff`,
  `Papers.arxiv_2107_06658.exists_isHolderContinuous_eqOn_inner`,
  `Papers.arxiv_2107_06658.exists_isHolderContinuous_eqOn_finset_sum`: globally Hölder
  extensions agreeing on a compact set `𝒜`.
* `Papers.arxiv_2107_06658.ae_mem_attractor`,
  `Papers.arxiv_2107_06658.IsErgodicFlowCLTLIL.ae_tendsto_timeAvg`,
  `Papers.arxiv_2107_06658.centeredTimeAvg_eq_of_eqOn_attractor`,
  `Papers.arxiv_2107_06658.exists_lil_abs_bound_of_eqOn_attractor`: ergodic attractor support,
  pointwise Birkhoff convergence, and two-sided LIL bounds.
* `Papers.arxiv_2107_06658.measurable_intervalIntegral_flow`,
  `Papers.arxiv_2107_06658.measurable_empGram_flow`,
  `Papers.arxiv_2107_06658.measurable_empRhs_flow`,
  `Papers.arxiv_2107_06658.measurable_thetaT_flow`,
  `Papers.arxiv_2107_06658.continuous_toEuclideanLin_const`: measurability and continuity helpers
  for flow trajectory integrals and empirical estimators.

## Source correspondence

Corresponds to Section 5.2 (`\label{asp:1}`, `\label{asp:2}`) and Section 8.1 (Appendix) of
`main.tex` (`arXiv:2107.06658v3`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Set Topology WithLp
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section HolderAndFlowHelpers

variable {d p : ℕ}

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y}
    (h : ∀ x y : X, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderWith C r f :=
  holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ h x y)

/-- Every Hölder continuous function between metric spaces is continuous. -/
theorem IsHolderContinuous.continuous {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {φ : E → F} (hφ : IsHolderContinuous φ) : Continuous φ := by
  obtain ⟨H, α, hα₀, _, hH⟩ := isHolderContinuous_def.mp hφ
  exact hH.continuous hα₀

/-- Negation preserves `IsHolderContinuous`. -/
theorem IsHolderContinuous.neg {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {φ : E → F} (hφ : IsHolderContinuous φ) : IsHolderContinuous (fun x ↦ -φ x) := by
  obtain ⟨H, α, hα₀, hα₁, hH⟩ := isHolderContinuous_def.mp hφ
  refine isHolderContinuous_def.mpr ⟨H, α, hα₀, hα₁, fun x y ↦ ?_⟩
  simpa [edist_dist, dist_neg_neg] using hH x y

/-- Scalar multiplication preserves `IsHolderContinuous`. -/
theorem IsHolderContinuous.const_smul {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} (hφ : IsHolderContinuous φ) (c : ℝ) :
    IsHolderContinuous (fun x ↦ c • φ x) := by
  obtain ⟨H, α, hα₀, hα₁, hH⟩ := isHolderContinuous_def.mp hφ
  refine isHolderContinuous_def.mpr ⟨‖c‖₊ * H, α, hα₀, hα₁, holderWith_of_dist_le fun x y ↦ ?_⟩
  rw [dist_smul₀, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hH.dist_le x y) (norm_nonneg c)

private def ballClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma ballClamp_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} {x : E}
    (hx : ‖x‖ ≤ R) : ballClamp R x = x := by
  simp [ballClamp, hx]

private lemma norm_ballClamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) (x : E) : ‖ballClamp R x‖ ≤ R := by
  dsimp [ballClamp]
  split_ifs with hx
  · exact hx
  · push Not at hx
    have hpos : 0 < ‖x‖ := hR.trans hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hpos), div_mul_cancel₀ _ hpos.ne']

private lemma lipschitzWith_ballClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (ballClamp R : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · push Not at hxy
    have h := this y x hxy.le
    rwa [norm_sub_rev (ballClamp R y), norm_sub_rev y x] at h
  dsimp [ballClamp]
  split_ifs with hx hy hy2
  · linarith [norm_nonneg (x - y)]
  · push Not at hy
    have hy_pos : 0 < ‖y‖ := hR.trans hy
    have hsplit : x - (R / ‖y‖) • y = (x - y) + ((‖y‖ - R) / ‖y‖) • y := by
      have : (1 - R / ‖y‖) = (‖y‖ - R) / ‖y‖ := by field_simp
      calc
        x - (R / ‖y‖) • y = (x - y) + ((1 : ℝ) - R / ‖y‖) • y := by rw [sub_smul, one_smul]; abel
        _ = (x - y) + ((‖y‖ - R) / ‖y‖) • y := by rw [this]
    rw [hsplit]
    have h2 : ‖((‖y‖ - R) / ‖y‖) • y‖ = ‖y‖ - R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (sub_pos.mpr hy) hy_pos),
        div_mul_cancel₀ _ hy_pos.ne']
    have h3 : ‖y‖ - R ≤ ‖x - y‖ := by
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  · linarith
  · push Not at hx hy2
    have hx_pos : 0 < ‖x‖ := hR.trans hx
    have hy_pos : 0 < ‖y‖ := hR.trans hy2
    have hsplit : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y := by
      have hcoef : R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp
      calc
        (R / ‖x‖) • x - (R / ‖y‖) • y = (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by
          rw [smul_sub, sub_smul]; abel
        _ = _ := by rw [hcoef]
    rw [hsplit]
    have h1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hx_pos)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx.le)
    have h2 : ‖(R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg hR.le (sub_nonneg.mpr hxy)) (by positivity))]
      have hsimp : R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) * ‖y‖ = (R / ‖x‖) * (‖y‖ - ‖x‖) := by
        field_simp
      rw [hsimp]
      have hdiff : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rwa [norm_sub_rev] at this
      exact
        (mul_le_of_le_one_left (sub_nonneg.mpr hxy) ((div_le_one hx_pos).mpr hx.le)).trans hdiff
    exact (norm_add_le _ _).trans (by linarith)

private lemma dist_ballClamp_rpow_le {d : ℕ} {R : ℝ} (hR : 0 < R) {α β : ℝ≥0}
    (hα₀ : 0 < (α : ℝ)) (hβ : α ≤ β) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (ballClamp R x) (ballClamp R y) ^ (β : ℝ) ≤
      (2 * R + 1) ^ ((β : ℝ) - (α : ℝ)) * (2 : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
  let c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := ballClamp R
  have hc_lip : LipschitzWith 2 c := lipschitzWith_ballClamp hR
  have hc_dist : dist (c x) (c y) ≤ 2 * R := by
    rw [dist_eq_norm]
    calc
      ‖c x - c y‖ ≤ ‖c x‖ + ‖c y‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (norm_ballClamp_le hR x) (norm_ballClamp_le hR y)
      _ = 2 * R := by ring
  rcases eq_or_lt_of_le (dist_nonneg (x := c x) (y := c y)) with hd0 | hd_pos
  · change dist (c x) (c y) ^ (β : ℝ) ≤ _
    rw [← hd0, Real.zero_rpow (lt_of_lt_of_le hα₀ (NNReal.coe_le_coe.mpr hβ)).ne']
    positivity
  · have hsplit : dist (c x) (c y) ^ (β : ℝ) =
        dist (c x) (c y) ^ ((β : ℝ) - (α : ℝ)) * dist (c x) (c y) ^ (α : ℝ) := by
      rw [← Real.rpow_add hd_pos]; ring_nf
    have h1 : dist (c x) (c y) ^ ((β : ℝ) - (α : ℝ)) ≤ (2 * R + 1) ^ ((β : ℝ) - (α : ℝ)) :=
      Real.rpow_le_rpow hd_pos.le (hc_dist.trans (by linarith))
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hβ))
    have h2 : dist (c x) (c y) ^ (α : ℝ) ≤ (2 * dist x y) ^ (α : ℝ) :=
      Real.rpow_le_rpow hd_pos.le (by simpa using hc_lip.dist_le_mul x y) hα₀.le
    rw [Real.mul_rpow (by norm_num) dist_nonneg] at h2
    change dist (c x) (c y) ^ (β : ℝ) ≤ _
    rw [hsplit]
    calc
      dist (c x) (c y) ^ ((β : ℝ) - (α : ℝ)) * dist (c x) (c y) ^ (α : ℝ)
          ≤ (2 * R + 1) ^ ((β : ℝ) - (α : ℝ)) * ((2 : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring

private lemma exists_pos_radius_subset_closedBall {d : ℕ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin d))} (h𝒜 : IsCompact 𝒜) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ 𝒜, ‖x‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := h𝒜.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), fun x hx ↦ ?_⟩
  have hx0 := hR₀ hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx0
  exact hx0.trans (le_max_left R₀ 1)

/-- Any `C¹` map `g : ℝ^d → E` admits a globally Hölder continuous extension agreeing with `g` on
any compact set `𝒜`. -/
lemma exists_isHolderContinuous_eqOn_of_contDiff {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒜 : Set (EuclideanSpace ℝ (Fin d))} (h𝒜 : IsCompact 𝒜)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : ContDiff ℝ 1 g) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → E,
      IsHolderContinuous ψ ∧ ∀ x ∈ 𝒜, ψ x = g x := by
  obtain ⟨R, hR_pos, h𝒜_sub⟩ := exists_pos_radius_subset_closedBall h𝒜
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  let L : ℝ := max M 0
  have hL_nn : 0 ≤ L := le_max_right M 0
  have hdiff : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ L := fun z hz ↦ (hM z hz).trans (le_max_left M 0)
  have hlip_K : ∀ u ∈ K, ∀ v ∈ K, ‖g u - g v‖ ≤ L * ‖u - v‖ := fun u hu v hv ↦
    (convex_closedBall 0 R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hg.differentiable one_ne_zero z) hdiff hv hu
  let c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := ballClamp R
  have hc_lip := lipschitzWith_ballClamp (E := EuclideanSpace ℝ (Fin d)) hR_pos
  let H_nn : ℝ≥0 := ⟨2 * L, by positivity⟩
  refine ⟨fun x ↦ g (c x), isHolderContinuous_def.mpr
    ⟨H_nn, 1, zero_lt_one, le_rfl, holderWith_of_dist_le fun x y ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hcx : c x ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_ballClamp_le hR_pos x
    have hcy : c y ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_ballClamp_le hR_pos y
    rw [dist_eq_norm, NNReal.coe_one, Real.rpow_one]
    calc
      ‖g (c x) - g (c y)‖ ≤ L * ‖c x - c y‖ := hlip_K (c x) hcx (c y) hcy
      _ ≤ L * (2 * dist x y) := by
        refine mul_le_mul_of_nonneg_left ?_ hL_nn
        simpa [dist_eq_norm] using hc_lip.dist_le_mul x y
      _ = (H_nn : ℝ) * dist x y := by rw [show (H_nn : ℝ) = 2 * L from rfl]; ring
  · dsimp [c]; rw [ballClamp_of_le (h𝒜_sub x hx)]

/-- The inner product `⟪g₁, g₂⟫` of two Hölder vector fields admits a globally Hölder continuous
extension agreeing with it on any compact set `𝒜`. -/
lemma exists_isHolderContinuous_eqOn_inner {d m : ℕ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin d))} (h𝒜 : IsCompact 𝒜)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hg₁ : IsHolderContinuous g₁) (hg₂ : IsHolderContinuous g₂) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      IsHolderContinuous ψ ∧ ∀ x ∈ 𝒜, ψ x = ⟪g₁ x, g₂ x⟫_ℝ := by
  obtain ⟨R, hR_pos, h𝒜_sub⟩ := exists_pos_radius_subset_closedBall h𝒜
  have hg1_cont : Continuous g₁ := hg₁.continuous
  have hg2_cont : Continuous g₂ := hg₂.continuous
  obtain ⟨H₁, α₁, hα₁₀, hα₁₁, hH₁⟩ := isHolderContinuous_def.mp hg₁
  obtain ⟨H₂, α₂, hα₂₀, _, hH₂⟩ := isHolderContinuous_def.mp hg₂
  let α : ℝ≥0 := min α₁ α₂
  have hα₀ : 0 < (α : ℝ) := lt_min hα₁₀ hα₂₀
  have hα₁ : (α : ℝ) ≤ 1 := (min_le_left _ _).trans hα₁₁
  let c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := ballClamp R
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hg1_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hg2_cont.continuousOn
  let B₁ : ℝ := max M₁ 0
  let B₂ : ℝ := max M₂ 0
  have hB₁ (x : EuclideanSpace ℝ (Fin d)) : ‖g₁ (c x)‖ ≤ B₁ := by
    have hmem : c x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_ballClamp_le hR_pos x
    exact (hM₁ (c x) hmem).trans (le_max_left _ _)
  have hB₂ (x : EuclideanSpace ℝ (Fin d)) : ‖g₂ (c x)‖ ≤ B₂ := by
    have hmem : c x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_ballClamp_le hR_pos x
    exact (hM₂ (c x) hmem).trans (le_max_left _ _)
  let K₁ : ℝ := (H₁ : ℝ) * (2 * R + 1) ^ ((α₁ : ℝ) - (α : ℝ)) * (2 : ℝ) ^ (α : ℝ)
  let K₂ : ℝ := (H₂ : ℝ) * (2 * R + 1) ^ ((α₂ : ℝ) - (α : ℝ)) * (2 : ℝ) ^ (α : ℝ)
  let K : ℝ := B₂ * K₁ + B₁ * K₂
  have hK_nn : 0 ≤ K := by dsimp [K, K₁, K₂, B₁, B₂]; positivity
  let K_nn : ℝ≥0 := ⟨K, hK_nn⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪g₁ (c x), g₂ (c x)⟫_ℝ
  refine ⟨ψ, isHolderContinuous_def.mpr
    ⟨K_nn, α, hα₀, hα₁, holderWith_of_dist_le fun x y ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hg1_xy : ‖g₁ (c x) - g₁ (c y)‖ ≤ K₁ * dist x y ^ (α : ℝ) := by
      have h0 : ‖g₁ (c x) - g₁ (c y)‖ ≤ (H₁ : ℝ) * dist (c x) (c y) ^ (α₁ : ℝ) := by
        simpa [dist_eq_norm] using hH₁.dist_le (c x) (c y)
      have hpow := dist_ballClamp_rpow_le hR_pos hα₀ (min_le_left α₁ α₂) x y
      exact h0.trans ((mul_le_mul_of_nonneg_left hpow H₁.coe_nonneg).trans_eq
        (by dsimp [K₁]; ring))
    have hg2_xy : ‖g₂ (c x) - g₂ (c y)‖ ≤ K₂ * dist x y ^ (α : ℝ) := by
      have h0 : ‖g₂ (c x) - g₂ (c y)‖ ≤ (H₂ : ℝ) * dist (c x) (c y) ^ (α₂ : ℝ) := by
        simpa [dist_eq_norm] using hH₂.dist_le (c x) (c y)
      have hpow := dist_ballClamp_rpow_le hR_pos hα₀ (min_le_right α₁ α₂) x y
      exact h0.trans ((mul_le_mul_of_nonneg_left hpow H₂.coe_nonneg).trans_eq
        (by dsimp [K₂]; ring))
    rw [Real.dist_eq]
    change |ψ x - ψ y| ≤ K * dist x y ^ (α : ℝ)
    have hdiff : ψ x - ψ y = ⟪g₁ (c x) - g₁ (c y), g₂ (c x)⟫_ℝ +
        ⟪g₁ (c y), g₂ (c x) - g₂ (c y)⟫_ℝ := by
      dsimp [ψ]; rw [inner_sub_left, inner_sub_right]; ring
    rw [hdiff]
    calc
      |⟪g₁ (c x) - g₁ (c y), g₂ (c x)⟫_ℝ + ⟪g₁ (c y), g₂ (c x) - g₂ (c y)⟫_ℝ|
          ≤ |⟪g₁ (c x) - g₁ (c y), g₂ (c x)⟫_ℝ| + |⟪g₁ (c y), g₂ (c x) - g₂ (c y)⟫_ℝ| :=
        abs_add_le _ _
      _ ≤ ‖g₁ (c x) - g₁ (c y)‖ * ‖g₂ (c x)‖ + ‖g₁ (c y)‖ * ‖g₂ (c x) - g₂ (c y)‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (K₁ * dist x y ^ (α : ℝ)) * B₂ + B₁ * (K₂ * dist x y ^ (α : ℝ)) :=
        add_le_add (mul_le_mul hg1_xy (hB₂ x) (norm_nonneg _) (by dsimp [K₁]; positivity))
          (mul_le_mul (hB₁ y) hg2_xy (norm_nonneg _) (by dsimp [B₁]; positivity))
      _ = K * dist x y ^ (α : ℝ) := by dsimp [K]; ring
  · dsimp [ψ, c]
    rw [ballClamp_of_le (h𝒜_sub x hx)]

/-- Any finite linear combination of Hölder observables admits a globally Hölder continuous
extension agreeing with it on any compact set `𝒜`. -/
lemma exists_isHolderContinuous_eqOn_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {𝒜 : Set (EuclideanSpace ℝ (Fin d))} (h𝒜 : IsCompact 𝒜)
    (c : ι → ℝ) {φ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i ∈ s, IsHolderContinuous (φ i)) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      IsHolderContinuous ψ ∧ ∀ x ∈ 𝒜, ψ x = ∑ i ∈ s, c i * φ i x := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨fun _ ↦ 0, isHolderContinuous_def.mpr
      ⟨0, 1, zero_lt_one, le_rfl, HolderWith.const⟩, fun _ _ ↦ by simp⟩
  | cons a s _ ih =>
    obtain ⟨ψs, hψs_hold, hψs_eq⟩ := ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi)
    have ha_hold : IsHolderContinuous (fun x ↦ c a * φ a x) :=
      (hφ a (Finset.mem_cons_self a s)).const_smul (c a)
    obtain ⟨R, hR_pos, h𝒜_sub⟩ := exists_pos_radius_subset_closedBall h𝒜
    obtain ⟨H₁, α₁, hα₁₀, hα₁₁, hH₁⟩ := isHolderContinuous_def.mp ha_hold
    obtain ⟨H₂, α₂, hα₂₀, _, hH₂⟩ := isHolderContinuous_def.mp hψs_hold
    let α : ℝ≥0 := min α₁ α₂
    have hα₀ : 0 < (α : ℝ) := lt_min hα₁₀ hα₂₀
    have hα₁ : (α : ℝ) ≤ 1 := (min_le_left _ _).trans hα₁₁
    let cl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := ballClamp R
    let K₁ : ℝ := (H₁ : ℝ) * (2 * R + 1) ^ ((α₁ : ℝ) - (α : ℝ)) * (2 : ℝ) ^ (α : ℝ)
    let K₂ : ℝ := (H₂ : ℝ) * (2 * R + 1) ^ ((α₂ : ℝ) - (α : ℝ)) * (2 : ℝ) ^ (α : ℝ)
    have hK_nn : 0 ≤ K₁ + K₂ := by dsimp [K₁, K₂]; positivity
    let K_nn : ℝ≥0 := ⟨K₁ + K₂, hK_nn⟩
    refine ⟨fun x ↦ c a * φ a (cl x) + ψs (cl x),
      isHolderContinuous_def.mpr
        ⟨K_nn, α, hα₀, hα₁, holderWith_of_dist_le fun x y ↦ ?_⟩, fun x hx ↦ ?_⟩
    · have h1 : |c a * φ a (cl x) - c a * φ a (cl y)| ≤ K₁ * dist x y ^ (α : ℝ) := by
        have h0 : |c a * φ a (cl x) - c a * φ a (cl y)| ≤
            (H₁ : ℝ) * dist (cl x) (cl y) ^ (α₁ : ℝ) := by
          simpa [Real.dist_eq] using hH₁.dist_le (cl x) (cl y)
        have hpow := dist_ballClamp_rpow_le hR_pos hα₀ (min_le_left α₁ α₂) x y
        exact h0.trans ((mul_le_mul_of_nonneg_left hpow H₁.coe_nonneg).trans_eq
          (by dsimp [K₁]; ring))
      have h2 : |ψs (cl x) - ψs (cl y)| ≤ K₂ * dist x y ^ (α : ℝ) := by
        have h0 : |ψs (cl x) - ψs (cl y)| ≤ (H₂ : ℝ) * dist (cl x) (cl y) ^ (α₂ : ℝ) := by
          simpa [Real.dist_eq] using hH₂.dist_le (cl x) (cl y)
        have hpow := dist_ballClamp_rpow_le hR_pos hα₀ (min_le_right α₁ α₂) x y
        exact h0.trans ((mul_le_mul_of_nonneg_left hpow H₂.coe_nonneg).trans_eq
          (by dsimp [K₂]; ring))
      rw [Real.dist_eq]
      change |(c a * φ a (cl x) + ψs (cl x)) - (c a * φ a (cl y) + ψs (cl y))| ≤
        (K₁ + K₂) * dist x y ^ (α : ℝ)
      calc
        |(c a * φ a (cl x) + ψs (cl x)) - (c a * φ a (cl y) + ψs (cl y))|
            = |(c a * φ a (cl x) - c a * φ a (cl y)) + (ψs (cl x) - ψs (cl y))| := by ring_nf
        _ ≤ |c a * φ a (cl x) - c a * φ a (cl y)| + |ψs (cl x) - ψs (cl y)| := abs_add_le _ _
        _ ≤ K₁ * dist x y ^ (α : ℝ) + K₂ * dist x y ^ (α : ℝ) := add_le_add h1 h2
        _ = (K₁ + K₂) * dist x y ^ (α : ℝ) := by ring
    · dsimp [cl]
      rw [ballClamp_of_le (h𝒜_sub x hx), hψs_eq x hx, Finset.sum_cons]

/-- Under Assumption `asp:1`, `μ`-almost every initial condition lies on the compact
attractor `𝒜`. -/
lemma ae_mem_attractor {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {𝒜 : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ] :
    ∀ᵐ x₀ ∂μ, x₀ ∈ 𝒜 := by
  rw [ae_iff]
  have heq : {x₀ : EuclideanSpace ℝ (Fin d) | ¬ x₀ ∈ 𝒜} = 𝒜ᶜ := rfl
  rw [heq]
  exact hErg.measure_compl_attractor

/-- Pointwise Birkhoff ergodicity along `Φ` for any continuous observable `φ : ℝ^d → ℝ`,
derived from `IsErgodicFlowCLTLIL.isErgodicSemiflow` via
`MeasureTheory.IsErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_integral`. -/
theorem IsErgodicFlowCLTLIL.ae_tendsto_timeAvg
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ timeAvg φ (fun t ↦ Φ t x₀) T) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  let _ : IsProbabilityMeasure μ := hErg.isProbabilityMeasure
  obtain ⟨B, hB⟩ := hErg.isCompact_attractor.exists_bound_of_continuousOn hφ.continuousOn
  have hφ_int : Integrable φ μ := by
    refine Integrable.of_bound hφ.aestronglyMeasurable B ?_
    filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x hx
    exact hB x hx
  have hΦ_meas : Measurable (Function.uncurry (fun t x ↦ Φ t x)) :=
    (Φ.continuous continuous_fst continuous_snd).measurable
  have hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, Φ (s + t) x = Φ t (Φ s x) :=
    fun s t _ _ x ↦ by rw [add_comm]; exact Φ.map_add' t s x
  have hmp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (Φ t) μ μ :=
    fun t ht ↦ hErg.measurePreserving t ht
  simpa [timeAvg_def, flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul] using
    hErg.isErgodicSemiflow.ae_tendsto_flowBirkhoffAverage_integral
      Φ.map_zero' hadd hΦ_meas hmp hφ_int

/-- Observables agreeing on `𝒜` have identical centered time averages for trajectories starting
in `𝒜`. -/
lemma centeredTimeAvg_eq_of_eqOn_attractor
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ]
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (heq : ∀ x ∈ 𝒜, φ x = ψ x)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ 𝒜) {T : ℝ} (hT : 0 ≤ T) :
    centeredTimeAvg μ Φ φ T x₀ = centeredTimeAvg μ Φ ψ T x₀ := by
  have hint_eq : ∫ x, φ x ∂μ = ∫ x, ψ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x hx
    exact heq x hx
  have havg_eq : timeAvg φ (fun t ↦ Φ t x₀) T = timeAvg ψ (fun t ↦ Φ t x₀) T := by
    rw [timeAvg_def, timeAvg_def]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    exact heq (Φ t x₀) (hErg.invariant_attractor x₀ hx₀ t ht.1)
  rw [centeredTimeAvg_def, centeredTimeAvg_def, havg_eq, hint_eq]

/-- Measurability of `x₀ ↦ ∫₀ᵀ g(Φ_t(x₀)) dt` for continuous observables `g`. -/
lemma measurable_intervalIntegral_flow {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (T : ℝ) :
    Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ ∫ t in (0 : ℝ)..T, g (Φ t x₀)) := by
  have hcont : Continuous (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ ∫ t in (0 : ℝ)..T, g (Φ t x₀)) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := uIcc 0 T ×ˢ Metric.closedBall x₀ 1
    have hK : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall x₀ 1)
    have hjoint : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ g (Φ q.1 q.2)) :=
      hg.comp (Φ.continuous continuous_fst continuous_snd)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hjoint.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x _
      exact (hg.comp (Φ.continuous continuous_id continuous_const)).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
      exact ae_of_all _ fun t ht ↦ hB (t, x) ⟨uIoc_subset_uIcc ht, hx⟩
    · exact ae_of_all _ fun t _ ↦
        (hg.comp (Φ.continuous continuous_const continuous_id)).continuousAt
  exact hcont.measurable

/-- Measurability of the empirical Gram matrix `x₀ ↦ empGram f (fun t ↦ Φ t x₀) T`. -/
lemma measurable_empGram_flow {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ ℓ : Fin p, Continuous (f ℓ)) (T : ℝ) :
    Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ empGram f (fun t ↦ Φ t x₀) T) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_const.mul (measurable_intervalIntegral_flow ((hf i).inner (hf j)) T)

/-- Measurability of the empirical right-hand side `x₀ ↦ empRhs f mDag (fun t ↦ Φ t x₀) T`. -/
lemma measurable_empRhs_flow {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ ℓ : Fin p, Continuous (f ℓ)) (hm : Continuous mDag) (T : ℝ) :
    Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ empRhs f mDag (fun t ↦ Φ t x₀) T) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp <|
    Measurable.of_eval fun j ↦
      measurable_const.mul (measurable_intervalIntegral_flow (hm.inner (hf j)) T)

/-- Measurability of the empirical normal-equation minimizer
`x₀ ↦ thetaT f mDag (fun t ↦ Φ t x₀) T`. -/
lemma measurable_thetaT_flow {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ ℓ : Fin p, Continuous (f ℓ)) (hm : Continuous mDag) (T : ℝ) :
    Measurable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ thetaT f mDag (fun t ↦ Φ t x₀) T) := by
  have hinv_m : Measurable (fun x₀ ↦ (empGram f (fun t ↦ Φ t x₀) T)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp (measurable_empGram_flow hf T)
  have hbT_m := measurable_empRhs_flow (Φ := Φ) hf hm T
  have hcoord (k : Fin p) : Measurable (fun x₀ ↦
      ∑ j : Fin p, (empGram f (fun t ↦ Φ t x₀) T)⁻¹ k j *
        (empRhs f mDag (fun t ↦ Φ t x₀) T).ofLp j) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p)),
        Measurable (fun x₀ ↦ (empGram f (fun t ↦ Φ t x₀) T)⁻¹ k j *
          (empRhs f mDag (fun t ↦ Φ t x₀) T).ofLp j) := fun j _ ↦
      (Matrix.measurable_apply.comp hinv_m).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp hbT_m)
    simpa using Finset.measurable_sum Finset.univ hterm
  have hvec : Measurable (fun x₀ ↦ WithLp.toLp 2 (fun k : Fin p ↦
      ∑ j : Fin p, (empGram f (fun t ↦ Φ t x₀) T)⁻¹ k j *
        (empRhs f mDag (fun t ↦ Φ t x₀) T).ofLp j)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp (Measurable.of_eval hcoord)
  have heq : (fun x₀ ↦ thetaT f mDag (fun t ↦ Φ t x₀) T) = fun x₀ ↦ WithLp.toLp 2
      (fun k : Fin p ↦ ∑ j : Fin p, (empGram f (fun t ↦ Φ t x₀) T)⁻¹ k j *
        (empRhs f mDag (fun t ↦ Φ t x₀) T).ofLp j) := by
    ext x₀ k
    simp [thetaT_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rwa [heq]

/-- Continuity of `M ↦ M.toEuclideanLin v` for a fixed vector `v`. -/
lemma continuous_toEuclideanLin_const {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin v) := by
  have hpi : Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦
      fun k : Fin m ↦ ∑ j : Fin n, M k j * v.ofLp j) :=
    continuous_pi fun k ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (Continuous.matrix_elem continuous_id k j).mul continuous_const
  have heq : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin v) =
      fun M ↦ WithLp.toLp 2 (fun k : Fin m ↦ ∑ j : Fin n, M k j * v.ofLp j) := by
    ext M k
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hpi

/-- Two-sided LIL upper bound for `|centeredTimeAvg μ Φ φ T x₀|` when `φ` agrees on `𝒜` with a
globally Hölder observable `ψ`. -/
lemma exists_lil_abs_bound_of_eqOn_attractor
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ]
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsHolderContinuous ψ)
    (heq : ∀ x ∈ 𝒜, φ x = ψ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x₀ ∂μ,
      IsBoundedUnder (· ≤ ·) atTop
        (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
          |centeredTimeAvg μ Φ φ T x₀|) ∧
      limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
        |centeredTimeAvg μ Φ φ T x₀|) atTop ≤ C := by
  obtain ⟨σ₁, _, hlil₁⟩ := hErg.exists_clt_lil ψ hψ
  obtain ⟨σ₂, _, hlil₂⟩ := hErg.exists_clt_lil (fun x ↦ -ψ x) hψ.neg
  refine ⟨max (σ₁ : ℝ) (σ₂ : ℝ), by positivity, ?_⟩
  filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ), hlil₁, hlil₂] with x₀ hx₀ h₁ h₂
  let s : ℝ → ℝ := fun T ↦ Real.sqrt (T / Real.log (Real.log T))
  have hneg_avg (T : ℝ) :
      centeredTimeAvg μ Φ (fun x ↦ -ψ x) T x₀ = -centeredTimeAvg μ Φ ψ T x₀ := by
    simp only [centeredTimeAvg_def, timeAvg_def, intervalIntegral.integral_neg, integral_neg]
    ring
  have hbdd_abs : IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℝ ↦ s T * |centeredTimeAvg μ Φ φ T x₀|) := by
    obtain ⟨B₁, hB₁⟩ := h₁.1
    obtain ⟨B₂, hB₂⟩ := h₂.1
    refine ⟨max B₁ B₂, ?_⟩
    simp only [eventually_map] at hB₁ hB₂ ⊢
    filter_upwards [hB₁, hB₂, eventually_ge_atTop (0 : ℝ)] with T hT₁ hT₂ hT0
    rw [centeredTimeAvg_eq_of_eqOn_attractor heq hx₀ hT0]
    have hT₂' : s T * (-centeredTimeAvg μ Φ ψ T x₀) ≤ B₂ := by rwa [← hneg_avg T]
    rcases le_total 0 (centeredTimeAvg μ Φ ψ T x₀) with hc | hc
    · rw [abs_of_nonneg hc]; exact hT₁.trans (le_max_left B₁ B₂)
    · rw [abs_of_nonpos hc]; exact hT₂'.trans (le_max_right B₁ B₂)
  refine ⟨hbdd_abs, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt₁ : limsup (fun T : ℝ ↦ s T * centeredTimeAvg μ Φ ψ T x₀) atTop <
      max (σ₁ : ℝ) (σ₂ : ℝ) + ε := by
    rw [h₁.2]; linarith [le_max_left (σ₁ : ℝ) (σ₂ : ℝ)]
  have hlt₂ : limsup (fun T : ℝ ↦ s T * centeredTimeAvg μ Φ (fun x ↦ -ψ x) T x₀) atTop <
      max (σ₁ : ℝ) (σ₂ : ℝ) + ε := by
    rw [h₂.2]; linarith [le_max_right (σ₁ : ℝ) (σ₂ : ℝ)]
  have hev₁ : ∀ᶠ T : ℝ in atTop, s T * centeredTimeAvg μ Φ ψ T x₀ < max (σ₁ : ℝ) (σ₂ : ℝ) + ε :=
    eventually_lt_of_limsup_lt hlt₁ h₁.1
  have hev₂ : ∀ᶠ T : ℝ in atTop, s T * centeredTimeAvg μ Φ (fun x ↦ -ψ x) T x₀ <
      max (σ₁ : ℝ) (σ₂ : ℝ) + ε := eventually_lt_of_limsup_lt hlt₂ h₂.1
  refine limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
    (Eventually.frequently (Eventually.of_forall fun T ↦
      mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))) ?_
  filter_upwards [hev₁, hev₂, eventually_ge_atTop (0 : ℝ)] with T hT₁ hT₂ hT0
  rw [centeredTimeAvg_eq_of_eqOn_attractor heq hx₀ hT0]
  rw [hneg_avg T] at hT₂
  rcases le_total 0 (centeredTimeAvg μ Φ ψ T x₀) with hc | hc
  · rw [abs_of_nonneg hc]; exact hT₁.le
  · rw [abs_of_nonpos hc]; exact hT₂.le

end HolderAndFlowHelpers

end Papers.arxiv_2107_06658
