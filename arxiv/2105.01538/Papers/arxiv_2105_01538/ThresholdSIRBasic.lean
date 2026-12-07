module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Giacomo Como, Fabio
   Fagnani, "On SIR epidemic models with feedback-controlled interactions and network effects",
   arXiv:2105.01538 (v1), https://arxiv.org/abs/2105.01538. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2105_01538.SmoothSIRBasic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise-Constant Threshold SIR Model: Filippov Solutions, Sliding Geometry, and Phase Uniqueness

Foundational Filippov differential inclusion theory for Section III ("SIR model with threshold
terms") of Alutto, Como, and Fagnani (`arXiv:2105.01538v2`), modeling the scalar SIR epidemic
system with piecewise-constant lockdown contact rate
$$f(y) = \begin{cases} \beta & \text{if } y < k, \\ \bar\beta & \text{if } y \ge k \end{cases}$$
for $0 < \bar\beta < \beta$, $\gamma > 0$, $\rho = \gamma / \beta$, and
$\bar\rho = \gamma / \bar\beta$.

1. **Definitions and Filippov convexification**: `sirThresholdRate`, `sirThresholdField`,
   `sirSlidingManifold`, `sirThresholdCritical`, `IsSIRThresholdSolFrom`, exact evaluation of
   `ODE.filippovSet volume (sirThresholdField β βBar γ k)` (`filippovSet_sirThresholdField`), and
   convex-combination rate parameterization (`exists_rate_of_mem_filippovSet_sirThresholdField`).
2. **Sliding-mode geometry and explicit sliding segment**: attracting-sliding verification and
   exact sliding velocity `(-γ * k, 0, γ * k)` (`sirThreshold_sliding_vec_mem`), together with
   exact Filippov-solution verification for affine sliding trajectories
   (`isFilippovSolOn_sliding_segment`).
3. **General Filippov invariance and monotonicity**: total-mass conservation
   (`sum_eq_const_of_isSIRThresholdSolFrom`), strict positivity of infected and susceptible
   fractions (`snd_fst_pos_of_isSIRThresholdSolFrom`, `fst_pos_of_isSIRThresholdSolFrom`),
   simplex invariance (`mem_sirSimplex_of_isSIRThresholdSolFrom`), and strict susceptible decay
   (`strictAntiOn_fst_of_isSIRThresholdSolFrom`).
4. **Five-phase uniqueness and piecewise gluing**: classical agreement below and above the
   threshold (`eqOn_classical_of_lt_threshold`, `eqOn_Ici_classical_of_lt_threshold`,
   `eqOn_classical_of_gt_threshold`), subthreshold exit (`exit_below_of_fst_le_rho`), superthreshold
   entry (`enter_above_of_rhoBar_lt_fst`), unique affine sliding on the sliding manifold
   (`sliding_unique_of_mem_slidingManifold`), and global piecewise-gluing existence constructors
   (`isFilippovSolOn_of_classical_lt`, `isFilippovSolFrom_of_classical_lt`,
   `isFilippovSolOn_of_classical_gt`, `isFilippovSolFrom_exit_below`,
   `isFilippovSolFrom_sliding_then_classical`).

## Main declarations

- `Papers.arxiv_2105_01538.sirThresholdRate`,
  `Papers.arxiv_2105_01538.sirThresholdField`,
  `Papers.arxiv_2105_01538.sirSlidingManifold`,
  `Papers.arxiv_2105_01538.sirThresholdCritical`,
  `Papers.arxiv_2105_01538.IsSIRThresholdSolFrom`.
- `Papers.arxiv_2105_01538.filippovSet_sirThresholdField`,
  `Papers.arxiv_2105_01538.exists_rate_of_mem_filippovSet_sirThresholdField`,
  `Papers.arxiv_2105_01538.sirThreshold_sliding_vec_mem`,
  `Papers.arxiv_2105_01538.isFilippovSolOn_sliding_segment`.
- `Papers.arxiv_2105_01538.sum_eq_const_of_isSIRThresholdSolFrom`,
  `Papers.arxiv_2105_01538.snd_fst_pos_of_isSIRThresholdSolFrom`,
  `Papers.arxiv_2105_01538.fst_pos_of_isSIRThresholdSolFrom`,
  `Papers.arxiv_2105_01538.mem_sirSimplex_of_isSIRThresholdSolFrom`,
  `Papers.arxiv_2105_01538.strictAntiOn_fst_of_isSIRThresholdSolFrom`.
- `Papers.arxiv_2105_01538.eqOn_classical_of_lt_threshold`,
  `Papers.arxiv_2105_01538.eqOn_Ici_classical_of_lt_threshold`,
  `Papers.arxiv_2105_01538.eqOn_classical_of_gt_threshold`,
  `Papers.arxiv_2105_01538.exit_below_of_fst_le_rho`,
  `Papers.arxiv_2105_01538.enter_above_of_rhoBar_lt_fst`,
  `Papers.arxiv_2105_01538.sliding_unique_of_mem_slidingManifold`,
  `Papers.arxiv_2105_01538.isFilippovSolOn_of_classical_lt`,
  `Papers.arxiv_2105_01538.isFilippovSolFrom_of_classical_lt`,
  `Papers.arxiv_2105_01538.isFilippovSolOn_of_classical_gt`,
  `Papers.arxiv_2105_01538.isFilippovSolFrom_exit_below`,
  `Papers.arxiv_2105_01538.isFilippovSolFrom_sliding_then_classical`.

## Source correspondence

- Source file: `SIR-nonlinear-CDC21-Giacomo.tex`, Section III
  (`\label{sec:3}`, lines 348–379):
  - `\label{piecewise-constant}` (lines 352–353): `sirThresholdRate`, `sirThresholdField`.
  - Sliding manifold $\Omega$ (line 357): `sirSlidingManifold`, `sirThreshold_sliding_vec_mem`,
    `isFilippovSolOn_sliding_segment`, `sliding_unique_of_mem_slidingManifold`.
  - Critical threshold function $m(\epsilon, \rho, \bar\rho)$ (lines 376–378):
    `sirThresholdCritical`.
  - Filippov solution formulation (lines 349, 379): `IsSIRThresholdSolFrom`,
    `filippovSet_sirThresholdField`.

## Formalization Notes

None for the Filippov formulation and phase-uniqueness foundations in this module; see
`ThresholdSIR.lean` and `README.md#formalization-notes` for statement discrepancies in the
main threshold classification.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric ODE Real Set
open scoped Topology

namespace Papers.arxiv_2105_01538

/-! ### 1. Definitions and Basic APIs -/

/-- Piecewise-constant **threshold contact rate** taking value `β` when `y < k` and `βBar` when
`k ≤ y`. -/
noncomputable def sirThresholdRate (β βBar k y : ℝ) : ℝ :=
  if y < k then β else βBar

/-- Defining equality for `sirThresholdRate`. -/
theorem sirThresholdRate_def (β βBar k y : ℝ) :
    sirThresholdRate β βBar k y = if y < k then β else βBar := by
  rfl

@[simp]
theorem sirThresholdRate_of_lt {β βBar k y : ℝ} (hy : y < k) :
    sirThresholdRate β βBar k y = β := by
  rw [sirThresholdRate_def, ite_eq_left hy]

@[simp]
theorem sirThresholdRate_of_le {β βBar k y : ℝ} (hy : k ≤ y) :
    sirThresholdRate β βBar k y = βBar := by
  rw [sirThresholdRate_def, ite_eq_right (not_lt.mpr hy)]

/-- Discontinuous **threshold SIR vector field** on `ℝ × ℝ × ℝ`, equal to `sirClassicalField β γ`
on `{p | p.2.1 < k}` and `sirClassicalField βBar γ` on `{p | k ≤ p.2.1}`. -/
noncomputable def sirThresholdField (β βBar γ k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  sirModifiedField (fun q ↦ sirThresholdRate β βBar k q.2) γ p

/-- Defining equality for `sirThresholdField`. -/
theorem sirThresholdField_def (β βBar γ k : ℝ) (p : ℝ × ℝ × ℝ) :
    sirThresholdField β βBar γ k p =
      sirModifiedField (fun q ↦ sirThresholdRate β βBar k q.2) γ p := by
  rfl

/-- Piecewise characterization of `sirThresholdField` in terms of `sirClassicalField`. -/
theorem sirThresholdField_eq_ite (β βBar γ k : ℝ) (p : ℝ × ℝ × ℝ) :
    sirThresholdField β βBar γ k p =
      if p.2.1 < k then sirClassicalField β γ p else sirClassicalField βBar γ p := by
  by_cases h : p.2.1 < k
  · simp [sirThresholdField_def, sirThresholdRate_of_lt h, sirModifiedField_def,
      sirClassicalField_def, ite_eq_left h]
  · simp [sirThresholdField_def, sirThresholdRate_of_le (not_lt.mp h), sirModifiedField_def,
      sirClassicalField_def, ite_eq_right h]

@[simp]
theorem sirThresholdField_of_lt {β βBar γ k : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.2.1 < k) :
    sirThresholdField β βBar γ k p = sirClassicalField β γ p := by
  rw [sirThresholdField_eq_ite, ite_eq_left hp]

@[simp]
theorem sirThresholdField_of_le {β βBar γ k : ℝ} {p : ℝ × ℝ × ℝ} (hp : k ≤ p.2.1) :
    sirThresholdField β βBar γ k p = sirClassicalField βBar γ p := by
  rw [sirThresholdField_eq_ite, ite_eq_right (not_lt.mpr hp)]

/-- The **sliding manifold** `Ω = {(x, y) | ρ ≤ x ≤ min ρBar 1 ∧ y = k}` in the `(x, y)`-plane. -/
def sirSlidingManifold (ρ ρBar k : ℝ) : Set (ℝ × ℝ) :=
  {p | ρ ≤ p.1 ∧ p.1 ≤ min ρBar 1 ∧ p.2 = k}

/-- Defining equality for `sirSlidingManifold`. -/
theorem sirSlidingManifold_def (ρ ρBar k : ℝ) :
    sirSlidingManifold ρ ρBar k = {p : ℝ × ℝ | ρ ≤ p.1 ∧ p.1 ≤ min ρBar 1 ∧ p.2 = k} := by
  rfl

@[simp, grind =]
theorem mem_sirSlidingManifold_iff {ρ ρBar k : ℝ} {p : ℝ × ℝ} :
    p ∈ sirSlidingManifold ρ ρBar k ↔ ρ ≤ p.1 ∧ p.1 ≤ min ρBar 1 ∧ p.2 = k := by
  rfl

/-- Critical threshold level `m(ε, ρ, ρBar)` separating the pure-sliding regime from the
lockdown-overshoot regime: `1 - ρBar + ρ * log (ρBar / (1 - ε))` when `ρBar < 1 - ε`, and `ε`
otherwise. -/
noncomputable def sirThresholdCritical (ε ρ ρBar : ℝ) : ℝ :=
  if ρBar < 1 - ε then 1 - ρBar + ρ * Real.log (ρBar / (1 - ε)) else ε

/-- Defining equality for `sirThresholdCritical`. -/
theorem sirThresholdCritical_def (ε ρ ρBar : ℝ) :
    sirThresholdCritical ε ρ ρBar =
      if ρBar < 1 - ε then 1 - ρBar + ρ * Real.log (ρBar / (1 - ε)) else ε := by
  rfl

@[simp]
theorem sirThresholdCritical_of_lt {ε ρ ρBar : ℝ} (h : ρBar < 1 - ε) :
    sirThresholdCritical ε ρ ρBar = 1 - ρBar + ρ * Real.log (ρBar / (1 - ε)) := by
  rw [sirThresholdCritical_def, ite_eq_left h]

@[simp]
theorem sirThresholdCritical_of_le {ε ρ ρBar : ℝ} (h : 1 - ε ≤ ρBar) :
    sirThresholdCritical ε ρ ρBar = ε := by
  rw [sirThresholdCritical_def, ite_eq_right (not_lt.mpr h)]

/-- Forward global **Filippov solution** predicate on `[t₀, ∞)` for the threshold SIR system
`sirThresholdField β βBar γ k` with respect to Lebesgue `volume` on `ℝ × ℝ × ℝ`. -/
def IsSIRThresholdSolFrom (β βBar γ k t₀ : ℝ) (q : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ODE.IsFilippovSolFrom volume (sirThresholdField β βBar γ k) t₀ q

/-- Defining equality for `IsSIRThresholdSolFrom`. -/
theorem isSIRThresholdSolFrom_def (β βBar γ k t₀ : ℝ) (q : ℝ → ℝ × ℝ × ℝ) :
    IsSIRThresholdSolFrom β βBar γ k t₀ q =
      ODE.IsFilippovSolFrom volume (sirThresholdField β βBar γ k) t₀ q := by
  rfl

@[simp, grind =]
theorem isSIRThresholdSolFrom_iff {β βBar γ k t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ} :
    IsSIRThresholdSolFrom β βBar γ k t₀ q ↔
      ODE.IsFilippovSolFrom volume (sirThresholdField β βBar γ k) t₀ q := by
  rfl

/-- Every forward global Filippov threshold SIR solution is continuous on `[t₀, ∞)`. -/
theorem IsSIRThresholdSolFrom.continuousOn {β βBar γ k t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) : ContinuousOn q (Ici t₀) :=
  (isSIRThresholdSolFrom_iff.mp hq).continuousOn

/-- Restricting a forward global Filippov threshold SIR solution from `[t₀, ∞)` to `[t₁, ∞)`. -/
theorem IsSIRThresholdSolFrom.mono_from {β βBar γ k t₀ t₁ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) (ht : t₀ ≤ t₁) :
    IsSIRThresholdSolFrom β βBar γ k t₁ q := by
  rw [isSIRThresholdSolFrom_iff, ODE.isFilippovSolFrom_iff_forall_Icc] at hq ⊢
  exact fun a b ha hab ↦ hq a b (ht.trans ha) hab

/-- Restricting a forward global Filippov threshold SIR solution to any compact subinterval
`[a, b] ⊆ [t₀, ∞)`. -/
theorem IsSIRThresholdSolFrom.isFilippovSolOn {β βBar γ k t₀ a b : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) (ha : t₀ ≤ a) (hab : a ≤ b) :
    ODE.IsFilippovSolOn volume (sirThresholdField β βBar γ k) a b q :=
  (ODE.isFilippovSolFrom_iff_forall_Icc.mp (isSIRThresholdSolFrom_iff.mp hq)) a b ha hab

/-! ### 2. Filippov Set Evaluation and Sliding-Mode Geometry -/

private lemma continuous_sirClassicalField (β γ : ℝ) : Continuous (sirClassicalField β γ) := by
  have heq : sirClassicalField β γ =
      fun p : ℝ × ℝ × ℝ ↦ (-β * p.1 * p.2.1, β * p.1 * p.2.1 - γ * p.2.1, γ * p.2.1) := by
    ext p <;> simp
  rw [heq]
  have hx : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hy : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  exact (((continuous_const.mul hx).mul hy).prodMk
    ((((continuous_const.mul hx).mul hy).sub (continuous_const.mul hy)).prodMk
      (continuous_const.mul hy)))

/-- Exact evaluation of `ODE.filippovSet volume (sirThresholdField β βBar γ k) p`: singleton
`{sirClassicalField β γ p}` for `p.2.1 < k`, singleton `{sirClassicalField βBar γ p}` for
`k < p.2.1`, and the closed line segment joining them for `p.2.1 = k`. -/
theorem filippovSet_sirThresholdField (β βBar γ k : ℝ) (p : ℝ × ℝ × ℝ) :
    (p.2.1 < k →
      ODE.filippovSet volume (sirThresholdField β βBar γ k) p = {sirClassicalField β γ p}) ∧
    (k < p.2.1 →
      ODE.filippovSet volume (sirThresholdField β βBar γ k) p = {sirClassicalField βBar γ p}) ∧
    (p.2.1 = k →
      ODE.filippovSet volume (sirThresholdField β βBar γ k) p =
        segment ℝ (sirClassicalField β γ p) (sirClassicalField βBar γ p)) := by
  have hfun : sirThresholdField β βBar γ k =
      fun q : ℝ × ℝ × ℝ ↦
        if q.2.1 < k then sirClassicalField β γ q else sirClassicalField βBar γ q :=
    funext fun q ↦ sirThresholdField_eq_ite β βBar γ k q
  rw [hfun]
  exact ODE.filippovSet_volume_prod3_snd_lt k
    (continuous_sirClassicalField β γ).continuousAt
    (continuous_sirClassicalField βBar γ).continuousAt

/-- Every velocity in `ODE.filippovSet volume (sirThresholdField β βBar γ k) p` is of the form
`sirClassicalField β' γ p` for some effective contact rate `β' ∈ Icc βBar β`. -/
theorem exists_rate_of_mem_filippovSet_sirThresholdField {β βBar γ k : ℝ} (hβ : βBar ≤ β)
    {p v : ℝ × ℝ × ℝ}
    (hv : v ∈ ODE.filippovSet volume (sirThresholdField β βBar γ k) p) :
    ∃ β' ∈ Icc βBar β, v = sirClassicalField β' γ p := by
  have hseg : v ∈ segment ℝ (sirClassicalField β γ p) (sirClassicalField βBar γ p) := by
    have hev := filippovSet_sirThresholdField β βBar γ k p
    rcases lt_trichotomy p.2.1 k with hlt | heq | hgt
    · rw [hev.1 hlt, mem_singleton_iff] at hv
      exact hv ▸ left_mem_segment ℝ _ _
    · rwa [hev.2.2 heq] at hv
    · rw [hev.2.1 hgt, mem_singleton_iff] at hv
      exact hv ▸ right_mem_segment ℝ _ _
  rw [segment_eq_image] at hseg
  obtain ⟨lam, ⟨hlam0, hlam1⟩, hveq⟩ := hseg
  refine ⟨(1 - lam) * β + lam * βBar, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [← hveq]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    sirClassicalField_fst, sirClassicalField_snd_fst, sirClassicalField_snd_snd] <;> ring

private def sirYNormal : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private lemma filippovSlidingVec_sirThreshold_eq {β βBar : ℝ} (γ : ℝ) {x k z : ℝ}
    (hβ : βBar ≠ β) (hx : x ≠ 0) (hk : k ≠ 0) :
    ODE.filippovSlidingVec sirYNormal.toLinearMap
        (sirClassicalField βBar γ (x, k, z)) (sirClassicalField β γ (x, k, z)) =
      (-γ * k, 0, γ * k) := by
  have hden : (β - βBar) * x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hβ.symm) hx
  have hw : ODE.filippovWeight sirYNormal.toLinearMap
      (sirClassicalField βBar γ (x, k, z)) (sirClassicalField β γ (x, k, z)) =
      (β * x - γ) / ((β - βBar) * x) := by
    rw [ODE.filippovWeight_def]
    change (sirClassicalField β γ (x, k, z)).2.1 /
      ((sirClassicalField β γ (x, k, z)).2.1 - (sirClassicalField βBar γ (x, k, z)).2.1) = _
    simp only [sirClassicalField_snd_fst]
    have hsub : (β * x * k - γ * k) - (βBar * x * k - γ * k) = ((β - βBar) * x) * k := by ring
    rw [hsub]
    field_simp [hden, hk]
  rw [ODE.filippovSlidingVec_def, hw]
  ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      sirClassicalField_fst, sirClassicalField_snd_fst, sirClassicalField_snd_snd] <;>
    field_simp [hden] <;> ring

/-- **Sliding-mode geometry on the switching plane `y = k`**: for `0 < βBar < β`, `0 < γ`,
`0 < k`, and `γ / β ≤ x ≤ γ / βBar`, the tangent vector `(-γ * k, 0, γ * k)` lies in the
Filippov segment `segment ℝ (sirClassicalField β γ (x, k, z)) (sirClassicalField βBar γ (x, k, z))`
and equals `ODE.filippovSlidingVec`; on the strict interior `γ / β < x < γ / βBar`, the switching
surface is attracting (`ODE.IsFilippovAttracting`). -/
theorem sirThreshold_sliding_vec_mem {β βBar γ k x z : ℝ} (hβBar : 0 < βBar) (hβ : βBar < β)
    (hγ : 0 < γ) (hk : 0 < k) (hx_lo : γ / β ≤ x) (hx_hi : x ≤ γ / βBar) :
    let ν : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).toLinearMap
    (-γ * k, 0, γ * k) ∈
      segment ℝ (sirClassicalField β γ (x, k, z)) (sirClassicalField βBar γ (x, k, z)) ∧
    ODE.filippovSlidingVec ν (sirClassicalField βBar γ (x, k, z))
      (sirClassicalField β γ (x, k, z)) = (-γ * k, 0, γ * k) ∧
    (γ / β < x → x < γ / βBar →
      ODE.IsFilippovAttracting ν (sirClassicalField βBar γ (x, k, z))
        (sirClassicalField β γ (x, k, z))) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hx_pos : 0 < x := (div_pos hγ hβ_pos).trans_le hx_lo
  have hden_pos : 0 < (β - βBar) * x := mul_pos (sub_pos.mpr hβ) hx_pos
  have hnum_nn : 0 ≤ β * x - γ := by linarith [(div_le_iff₀ hβ_pos).mp hx_lo]
  have hrem_nn : 0 ≤ γ - βBar * x := by linarith [(le_div_iff₀ hβBar).mp hx_hi]
  refine ⟨?_, filippovSlidingVec_sirThreshold_eq γ hβ.ne hx_pos.ne' hk.ne', fun hgt hlt ↦ ?_⟩
  · rw [segment_eq_image]
    refine ⟨(β * x - γ) / ((β - βBar) * x),
      ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).mpr (by nlinarith)⟩, ?_⟩
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        sirClassicalField_fst, sirClassicalField_snd_fst, sirClassicalField_snd_snd] <;>
      field_simp [hden_pos.ne'] <;> ring
  · rw [ODE.isFilippovAttracting_iff]
    have h1 : βBar * x < γ := by nlinarith [(lt_div_iff₀ hβBar).mp hlt]
    have h2 : γ < β * x := by nlinarith [(div_lt_iff₀ hβ_pos).mp hgt]
    change (sirClassicalField βBar γ (x, k, z)).2.1 < 0 ∧
      0 < (sirClassicalField β γ (x, k, z)).2.1
    simp only [sirClassicalField_snd_fst]
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Explicit sliding-segment Filippov solution**: the affine trajectory
`t ↦ (x₀ - γ * k * (t - t₀), k, z₀ + γ * k * (t - t₀))` is a Filippov solution on `[t₀, t₁]`
whenever `x₀ ≤ γ / βBar` and `γ / β ≤ x₀ - γ * k * (t₁ - t₀)`. -/
theorem isFilippovSolOn_sliding_segment {β βBar γ k x₀ z₀ t₀ t₁ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar < β) (hγ : 0 < γ) (hk : 0 < k) (ht : t₀ ≤ t₁)
    (hx_lo : γ / β ≤ x₀ - γ * k * (t₁ - t₀)) (hx_hi : x₀ ≤ γ / βBar) :
    ODE.IsFilippovSolOn volume (sirThresholdField β βBar γ k) t₀ t₁
      (fun t ↦ (x₀ - γ * k * (t - t₀), k, z₀ + γ * k * (t - t₀))) := by
  let g : ℝ → ℝ × ℝ × ℝ := fun t ↦ (x₀ - γ * k * (t - t₀), k, z₀ + γ * k * (t - t₀))
  refine ODE.isFilippovSolOn_of_hasDerivWithinAt_Ioo (F₁ := fun _ ↦ (-γ * k, 0, γ * k)) ht
    ?_ continuousOn_const (fun t _ ↦ ?_) (fun t htIoo ↦ ?_)
  · exact ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).prodMk
      (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))))
      |>.continuousOn
  · have hd1 : HasDerivAt (fun s ↦ x₀ - γ * k * (s - t₀)) (-γ * k) t :=
      ((((hasDerivAt_id' t).sub_const t₀).const_mul (γ * k)).const_sub x₀).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s ↦ z₀ + γ * k * (s - t₀)) (γ * k) t :=
      ((((hasDerivAt_id' t).sub_const t₀).const_mul (γ * k)).const_add z₀).congr_deriv (by ring)
    exact hd1.prodMk ((hasDerivAt_const t k).prodMk hd3)
  · rw [(filippovSet_sirThresholdField β βBar γ k (g t)).2.2 rfl]
    have hγk : 0 < γ * k := mul_pos hγ hk
    exact (sirThreshold_sliding_vec_mem hβBar hβ hγ hk
      (hx_lo.trans (by nlinarith [htIoo.2]))
      ((by nlinarith [htIoo.1] : x₀ - γ * k * (t - t₀) ≤ x₀).trans hx_hi)).1

/-! ### 3. General Filippov Invariance, Sign Preservation, and Susceptible Monotonicity -/

private lemma isAbsolutelyContinuousOn_clm_comp {a b : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : ODE.IsAbsolutelyContinuousOn q a b) (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ L (q t)) a b := by
  obtain ⟨v, hv, hrep⟩ := hq
  refine ⟨fun s ↦ L (v s), ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩, fun t ht ↦ ?_⟩
  dsimp only
  rw [hrep t ht, map_add, L.intervalIntegral_comp_comm
    (hv.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ht.1 ht.2)))]

private lemma le_of_ac_ae_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ODE.IsAbsolutelyContinuousOn f a b)
    (hd : ∀ᵐ s ∂(volume.restrict (Icc a b)), 0 ≤ deriv f s) : f a ≤ f b := by
  have hneg : ODE.IsAbsolutelyContinuousOn (fun t ↦ -f t) a b := by
    obtain ⟨v, hv, hrep⟩ := hf
    refine ⟨fun s ↦ -v s, hv.neg, fun t ht ↦ ?_⟩
    dsimp only; rw [intervalIntegral.integral_neg, hrep t ht]; ring
  have hle := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab hneg <| by
    filter_upwards [hd] with s hs
    have hfun : (fun t ↦ -f t) = -f := rfl
    rw [hfun, deriv.neg']; linarith
  linarith

private lemma lt_of_ac_ae_deriv_le_neg {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hf : ODE.IsAbsolutelyContinuousOn f a b)
    (hd : ∀ᵐ s ∂(volume.restrict (Icc a b)), deriv f s ≤ -c) : f b < f a := by
  obtain ⟨v, hv, hrep⟩ := hf
  have hv_le : ∀ᵐ s ∂(volume.restrict (Icc a b)), v s ≤ -c := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab.le hv hrep, hd] with s hds hle
    rwa [← hds.deriv]
  have hint := intervalIntegral.integral_mono_ae_restrict hab.le hv intervalIntegrable_const hv_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hfb := hrep b (right_mem_Icc.mpr hab.le)
  nlinarith

private lemma lt_of_ac_ae_deriv_ge_pos {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hf : ODE.IsAbsolutelyContinuousOn f a b)
    (hd : ∀ᵐ s ∂(volume.restrict (Icc a b)), c ≤ deriv f s) : f a < f b := by
  have hneg : ODE.IsAbsolutelyContinuousOn (fun t ↦ -f t) a b := by
    obtain ⟨v, hv, hrep⟩ := hf
    refine ⟨fun s ↦ -v s, hv.neg, fun t ht ↦ ?_⟩
    dsimp only; rw [intervalIntegral.integral_neg, hrep t ht]; ring
  have hlt := lt_of_ac_ae_deriv_le_neg hab hc hneg <| by
    filter_upwards [hd] with s hs
    have hfun : (fun t ↦ -f t) = -f := rfl
    rw [hfun, deriv.neg']; linarith
  linarith

private lemma hasDerivAt_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) : HasDerivAt (fun s ↦ (g s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_snd_fst {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) : HasDerivAt (fun s ↦ (g s).2.1) v.2.1 t :=
  sirYNormal.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_snd_snd {g : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hg : HasDerivAt g v t) : HasDerivAt (fun s ↦ (g s).2.2) v.2.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hg)

private lemma pos_of_ac_neg_gronwall {f : ℝ → ℝ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hf_cont : ContinuousOn f (Icc t₀ T)) (hf0 : 0 < f t₀)
    (hgronwall : ∀ t₁ ∈ Ioc t₀ T, (∀ s ∈ Icc t₀ t₁, 0 ≤ f s) →
      ∃ ρ : ℝ, ODE.IsAbsolutelyContinuousOn (fun s ↦ -f s) t₀ t₁ ∧
        ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), deriv (fun r ↦ -f r) s ≤ -ρ * -f s) :
    0 < f T := by
  by_contra hnot
  let S : Set ℝ := {s ∈ Icc t₀ T | f s ≤ 0}
  have hS_closed : IsClosed S := hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, not_lt.mp hnot⟩
    ⟨t₀, fun _ hs ↦ hs.1.1⟩
  have ht₁_gt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by linarith [h0 ▸ ht₁_mem.2]
  have hf_nn : ∀ s ∈ Icc t₀ t₁, 0 ≤ f s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hlim : Tendsto f (𝓝[<] t₁) (𝓝 (f t₁)) :=
        (hf_cont t₁ ht₁_mem.1).mono_left <| nhdsWithin_le_of_mem <|
          mem_of_superset (Ioo_mem_nhdsLT ht₁_gt) fun r hr ↦ ⟨hr.1.le, hr.2.le.trans ht₁_mem.1.2⟩
      exact ge_of_tendsto hlim <| mem_of_superset (Ioo_mem_nhdsLT ht₁_gt) fun r hr ↦ by
        by_contra hneg
        exact (not_le_of_gt hr.2) (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩
          ⟨⟨hr.1.le, hr.2.le.trans ht₁_mem.1.2⟩, (not_le.mp hneg).le⟩)
    · by_contra hneg
      exact (not_le_of_gt hlt) (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩
        ⟨⟨hs.1, hlt.le.trans ht₁_mem.1.2⟩, (not_le.mp hneg).le⟩)
  have hf_zero : f t₁ = 0 := le_antisymm ht₁_mem.2 (hf_nn t₁ ⟨ht₁_gt.le, le_rfl⟩)
  obtain ⟨ρ, hac, hd⟩ := hgronwall t₁ ⟨ht₁_gt, ht₁_mem.1.2⟩ hf_nn
  have hexp := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht₁_gt.le hac hd
  have hneg_rhs : -f t₀ * Real.exp (-ρ * (t₁ - t₀)) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hf0) (Real.exp_pos _)
  linarith

/-- **Total-mass conservation** along any forward Filippov solution of the threshold SIR model:
`(q t).1 + (q t).2.1 + (q t).2.2 = (q t₀).1 + (q t₀).2.1 + (q t₀).2.2` for all `t ≥ t₀`. -/
theorem sum_eq_const_of_isSIRThresholdSolFrom {β βBar γ k t₀ : ℝ} (hβ : βBar ≤ β)
    {q : ℝ → ℝ × ℝ × ℝ} (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) :
    ∀ t ∈ Ici t₀, (q t).1 + (q t).2.1 + (q t).2.2 = (q t₀).1 + (q t₀).2.1 + (q t₀).2.2 := by
  intro t ht
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) + sirYNormal +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hsol := hq.isFilippovSolOn le_rfl ht
  have hL_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ L (q s)) t₀ t :=
    isAbsolutelyContinuousOn_clm_comp hsol.isAbsolutelyContinuousOn L
  have hderiv_zero : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), deriv (fun r ↦ L (q r)) s = 0 := by
    filter_upwards [hsol.ae_hasDerivAt_mem ht] with s ⟨hds, hmem⟩
    obtain ⟨β', -, hveq⟩ := exists_rate_of_mem_filippovSet_sirThresholdField hβ hmem
    have hdL : HasDerivAt (fun r ↦ L (q r)) (L (deriv q s)) s := L.hasFDerivAt.comp_hasDerivAt s hds
    rw [hdL.deriv, hveq]
    change (sirClassicalField β' γ (q s)).1 + (sirClassicalField β' γ (q s)).2.1 +
      (sirClassicalField β' γ (q s)).2.2 = 0
    simp only [sirClassicalField_fst, sirClassicalField_snd_fst, sirClassicalField_snd_snd]
    ring
  exact le_antisymm
    (ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht hL_ac
      (hderiv_zero.mono fun _ h ↦ h.le))
    (le_of_ac_ae_deriv_nonneg ht hL_ac (hderiv_zero.mono fun _ h ↦ h.ge))

/-- **Strict positivity of the infected fraction** along any Filippov threshold SIR solution
starting with `0 < (q t₀).2.1`. -/
theorem snd_fst_pos_of_isSIRThresholdSolFrom {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar ≤ β) {q : ℝ → ℝ × ℝ × ℝ} (hy0 : 0 < (q t₀).2.1)
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) :
    ∀ t ∈ Ici t₀, 0 < (q t).2.1 := by
  intro T hT
  have hx_cont : ContinuousOn (fun s ↦ (q s).1) (Icc t₀ T) :=
    continuous_fst.comp_continuousOn (hq.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let M' : ℝ := max M 0
  refine pos_of_ac_neg_gronwall (f := fun s ↦ (q s).2.1) hT
    ((continuous_fst.comp continuous_snd).comp_continuousOn
      (hq.continuousOn.mono Icc_subset_Ici_self))
    hy0 fun t₁ ht₁ hy_nn ↦ ?_
  have hsol := hq.isFilippovSolOn le_rfl ht₁.1.le
  refine ⟨β * M' + γ, isAbsolutelyContinuousOn_clm_comp hsol.isAbsolutelyContinuousOn (-sirYNormal),
    ?_⟩
  filter_upwards [hsol.ae_hasDerivAt_mem ht₁.1.le, ae_restrict_mem measurableSet_Icc]
    with s ⟨hds, hmem⟩ hs
  obtain ⟨β', ⟨hβ'_lo, hβ'_hi⟩, hveq⟩ := exists_rate_of_mem_filippovSet_sirThresholdField hβ hmem
  have hdy : HasDerivAt (fun r ↦ -(q r).2.1) (-(deriv q s).2.1) s := (hasDerivAt_snd_fst hds).neg
  rw [hdy.deriv, hveq, sirClassicalField_snd_fst]
  have hx_le : |(q s).1| ≤ M' :=
    (Real.norm_eq_abs _ ▸ hM s ⟨hs.1, hs.2.trans ht₁.2⟩).trans (le_max_left M 0)
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hlow : -(β * M') ≤ β' * (q s).1 := by
    have h1 : -(M' : ℝ) ≤ (q s).1 := (abs_le.mp hx_le).1
    have hβ'_pos : 0 < β' := hβBar.trans_le hβ'_lo
    nlinarith
  have hys : 0 ≤ (q s).2.1 := hy_nn s hs
  nlinarith

/-- **Strict positivity of the susceptible fraction** along any Filippov threshold SIR solution
starting with `0 < (q t₀).1`. -/
theorem fst_pos_of_isSIRThresholdSolFrom {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar ≤ β) {q : ℝ → ℝ × ℝ × ℝ} (hx0 : 0 < (q t₀).1)
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) :
    ∀ t ∈ Ici t₀, 0 < (q t).1 := by
  intro T hT
  have hy_cont : ContinuousOn (fun s ↦ (q s).2.1) (Icc t₀ T) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn
      (hq.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let M' : ℝ := max M 0
  refine pos_of_ac_neg_gronwall (f := fun s ↦ (q s).1) hT
    (continuous_fst.comp_continuousOn (hq.continuousOn.mono Icc_subset_Ici_self))
    hx0 fun t₁ ht₁ hx_nn ↦ ?_
  have hsol := hq.isFilippovSolOn le_rfl ht₁.1.le
  refine ⟨β * M', isAbsolutelyContinuousOn_clm_comp hsol.isAbsolutelyContinuousOn
    (-(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))), ?_⟩
  filter_upwards [hsol.ae_hasDerivAt_mem ht₁.1.le, ae_restrict_mem measurableSet_Icc]
    with s ⟨hds, hmem⟩ hs
  obtain ⟨β', ⟨hβ'_lo, hβ'_hi⟩, hveq⟩ := exists_rate_of_mem_filippovSet_sirThresholdField hβ hmem
  have hdx : HasDerivAt (fun r ↦ -(q r).1) (-(deriv q s).1) s := (hasDerivAt_fst hds).neg
  rw [hdx.deriv, hveq, sirClassicalField_fst]
  have hy_le : |(q s).2.1| ≤ M' :=
    (Real.norm_eq_abs _ ▸ hM s ⟨hs.1, hs.2.trans ht₁.2⟩).trans (le_max_left M 0)
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hβ'_pos : 0 < β' := hβBar.trans_le hβ'_lo
  have hβ'y : β' * (q s).2.1 ≤ β * M' := by nlinarith [(abs_le.mp hy_le).2]
  have hxs : 0 ≤ (q s).1 := hx_nn s hs
  nlinarith

/-- **Forward simplex invariance** for every Filippov threshold SIR solution starting in
`sirSimplex` with strictly positive susceptible and infected fractions. -/
theorem mem_sirSimplex_of_isSIRThresholdSolFrom {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar ≤ β) (hγ : 0 ≤ γ) {q : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex)
    (hx0 : 0 < (q t₀).1) (hy0 : 0 < (q t₀).2.1) (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) :
    ∀ t ∈ Ici t₀, q t ∈ sirSimplex := by
  have hx_pos := fst_pos_of_isSIRThresholdSolFrom hβBar hβ hx0 hq
  have hy_pos := snd_fst_pos_of_isSIRThresholdSolFrom hβBar hβ hy0 hq
  have hsum := sum_eq_const_of_isSIRThresholdSolFrom hβ hq
  intro t ht
  have hsol := hq.isFilippovSolOn le_rfl ht
  have hz_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ (q s).2.2) t₀ t :=
    isAbsolutelyContinuousOn_clm_comp hsol.isAbsolutelyContinuousOn
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hz_ge : (q t₀).2.2 ≤ (q t).2.2 := le_of_ac_ae_deriv_nonneg ht hz_ac <| by
    filter_upwards [hsol.ae_hasDerivAt_mem ht, ae_restrict_mem measurableSet_Icc]
      with s ⟨hds, hmem⟩ hs
    obtain ⟨β', -, hveq⟩ := exists_rate_of_mem_filippovSet_sirThresholdField hβ hmem
    rw [(hasDerivAt_snd_snd hds).deriv, hveq, sirClassicalField_snd_snd]
    exact mul_nonneg hγ (hy_pos s hs.1).le
  exact ⟨(hx_pos t ht).le, (hy_pos t ht).le, hq0.2.2.1.trans hz_ge, (hsum t ht).trans hq0.2.2.2⟩

/-- **Strict susceptible monotonicity**: along every Filippov threshold SIR solution starting with
`0 < (q t₀).1` and `0 < (q t₀).2.1`, the susceptible fraction `t ↦ (q t).1` is strictly decreasing
on `[t₀, ∞)`. -/
theorem strictAntiOn_fst_of_isSIRThresholdSolFrom {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar ≤ β) {q : ℝ → ℝ × ℝ × ℝ} (hx0 : 0 < (q t₀).1) (hy0 : 0 < (q t₀).2.1)
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) :
    StrictAntiOn (fun t ↦ (q t).1) (Ici t₀) := by
  have hx_pos := fst_pos_of_isSIRThresholdSolFrom hβBar hβ hx0 hq
  have hy_pos := snd_fst_pos_of_isSIRThresholdSolFrom hβBar hβ hy0 hq
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Ici t₀ := fun _ hs ↦ ha.trans hs.1
  have hx_cont : ContinuousOn (fun s ↦ (q s).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (hq.continuousOn.mono hsub)
  have hy_cont : ContinuousOn (fun s ↦ (q s).2.1) (Icc a b) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn (hq.continuousOn.mono hsub)
  obtain ⟨tx, htx, htx_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hx_cont
  obtain ⟨ty, hty, hty_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hy_cont
  have hmx : 0 < (q tx).1 := hx_pos tx (hsub htx)
  have hmy : 0 < (q ty).2.1 := hy_pos ty (hsub hty)
  have hsol := hq.isFilippovSolOn ha hab.le
  have hx_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ (q s).1) a b :=
    isAbsolutelyContinuousOn_clm_comp hsol.isAbsolutelyContinuousOn
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  refine lt_of_ac_ae_deriv_le_neg hab (mul_pos (mul_pos hβBar hmx) hmy) hx_ac ?_
  filter_upwards [hsol.ae_hasDerivAt_mem hab.le, ae_restrict_mem measurableSet_Icc]
    with s ⟨hds, hmem⟩ hs
  obtain ⟨β', ⟨hβ'_lo, -⟩, hveq⟩ := exists_rate_of_mem_filippovSet_sirThresholdField hβ hmem
  rw [(hasDerivAt_fst hds).deriv, hveq, sirClassicalField_fst]
  have hxy : (q tx).1 * (q ty).2.1 ≤ (q s).1 * (q s).2.1 :=
    mul_le_mul (htx_min hs) (hty_min hs) hmy.le (hx_pos s (hsub hs)).le
  have hprod : βBar * ((q tx).1 * (q ty).2.1) ≤ β' * ((q s).1 * (q s).2.1) :=
    mul_le_mul hβ'_lo hxy (mul_pos hmx hmy).le (hβBar.trans_le hβ'_lo).le
  linarith

/-! ### 4. Phase Classification, Uniqueness, and Piecewise Gluing -/

private lemma eqOn_Icc_classical_of_hasDerivAt_Ioo {β γ t₀ t₁ : ℝ} (hγ : 0 < γ) (ht : t₀ ≤ t₁)
    {q qC : ℝ → ℝ × ℝ × ℝ} (hqt₀ : q t₀ ∈ sirSimplex) (hqt₁ : q t₁ ∈ sirSimplex)
    (hq_cont : ContinuousOn q (Icc t₀ t₁))
    (hq_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt q (sirClassicalField β γ (q t)) t)
    (hqC0 : qC t₀ = q t₀) (hqC : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ qC) :
    EqOn q qC (Icc t₀ t₁) := by
  rcases ht.eq_or_lt with rfl | hlt
  · intro t htIcc
    rw [le_antisymm htIcc.2 htIcc.1, hqC0]
  · obtain ⟨qTail, hqTail0, -, hqTail_d, hqTail_sol, -⟩ :=
      existsUnique_sirModifiedSolFrom (f := fun _ ↦ β) hγ contDiff_const t₁ hqt₁
    let qExt : ℝ → ℝ × ℝ × ℝ := fun t ↦ if t ≤ t₁ then q t else qTail t
    have hqExt_le : ∀ t ≤ t₁, qExt t = q t := fun _ h ↦ ite_eq_left h
    have hqExt_ge : ∀ t ≥ t₁, qExt t = qTail t := fun t h ↦ by
      rcases h.eq_or_lt with rfl | hgt
      · simp [qExt, hqTail0]
      · exact ite_eq_right (not_le_of_gt hgt)
    have hqExt_cont : ContinuousOn qExt (Ici t₀) := by
      have hunion : Ici t₀ = Icc t₀ t₁ ∪ Ici t₁ := by
        ext t; simp only [mem_Ici, mem_union, mem_Icc]
        exact ⟨fun h ↦ (le_total t t₁).imp (fun h' ↦ ⟨h, h'⟩) id,
          fun h ↦ h.elim And.left ht.trans⟩
      rw [hunion]
      exact ContinuousOn.union_of_isClosed (hq_cont.congr fun t ht' ↦ hqExt_le t ht'.2)
        (hqTail_sol.continuousOn.congr fun t ht' ↦ hqExt_ge t ht') isClosed_Icc isClosed_Ici
    have hF_cont : ContinuousOn (fun s ↦ sirClassicalField β γ (qExt s)) (Ici t₀) :=
      (continuous_sirClassicalField β γ).comp_continuousOn hqExt_cont
    have hrep : ∀ t ∈ Ici t₀, qExt t = qExt t₀ + ∫ s in t₀..t, sirClassicalField β γ (qExt s) := by
      intro t htIci
      have hrep_le : ∀ r ∈ Icc t₀ t₁,
          q r = q t₀ + ∫ s in t₀..r, sirClassicalField β γ (qExt s) := by
        intro r hr
        have hint : IntervalIntegrable (fun s ↦ sirClassicalField β γ (q s)) volume t₀ r :=
          ((continuous_sirClassicalField β γ).comp_continuousOn
            (hq_cont.mono (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2))).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
          (hq_cont.mono (Icc_subset_Icc_right hr.2))
          (fun s hs ↦ hq_deriv s ⟨hs.1, hs.2.trans_le hr.2⟩) hint
        have hcongr : ∫ s in t₀..r, sirClassicalField β γ (q s) =
            ∫ s in t₀..r, sirClassicalField β γ (qExt s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hr.1] at hs; rw [hqExt_le s (hs.2.trans hr.2)]
        rw [← hcongr, hftc, add_sub_cancel]
      rcases le_or_gt t t₁ with htle | htgt
      · rw [hqExt_le t htle, hqExt_le t₀ ht]; exact hrep_le t ⟨htIci, htle⟩
      · have hint1 : IntervalIntegrable (fun s ↦ sirClassicalField β γ (qExt s)) volume t₀ t₁ :=
          (uIcc_of_le ht ▸ hF_cont.mono Icc_subset_Ici_self).intervalIntegrable
        have hint2 : IntervalIntegrable (fun s ↦ sirClassicalField β γ (qExt s)) volume t₁ t :=
          (hF_cont.mono fun _ hs ↦ ht.trans (uIcc_of_le htgt.le ▸ hs).1).intervalIntegrable
        have hint_tail : IntervalIntegrable (fun s ↦ sirClassicalField β γ (qTail s)) volume t₁ t :=
          ((continuous_sirClassicalField β γ).comp_continuousOn
            (hqTail_sol.continuousOn.mono fun _ hs ↦ (uIcc_of_le htgt.le ▸ hs).1))
            |>.intervalIntegrable
        have hftc2 : ∫ s in t₁..t, sirClassicalField β γ (qTail s) = qTail t - qTail t₁ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htgt.le
            (hqTail_sol.continuousOn.mono Icc_subset_Ici_self)
            (fun s hs ↦ by simpa only [← sirClassicalField_def] using hqTail_d s hs.1.le) hint_tail
        have hcongr2 : ∫ s in t₁..t, sirClassicalField β γ (qTail s) =
            ∫ s in t₁..t, sirClassicalField β γ (qExt s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le htgt.le] at hs; rw [hqExt_ge s hs.1]
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ← add_assoc,
          hqExt_le t₀ ht, ← hrep_le t₁ ⟨ht, le_rfl⟩, ← hqTail0, ← hcongr2, hftc2,
          add_sub_cancel, hqExt_ge t htgt.le]
    have hqExt_sol : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ qExt := by
      refine isSIRModifiedSolFrom_of_hasDerivAt_Ioi continuousAt_const hqExt_cont fun t ht_gt ↦ ?_
      have hInt : IntervalIntegrable (fun s ↦ sirClassicalField β γ (qExt s)) volume t₀ t :=
        (uIcc_of_le ht_gt.le ▸ hF_cont.mono Icc_subset_Ici_self).intervalIntegrable
      have hftc : HasDerivAt (fun r ↦ qExt t₀ + ∫ s in t₀..r, sirClassicalField β γ (qExt s))
          (sirClassicalField β γ (qExt t)) t :=
        (intervalIntegral.integral_hasDerivAt_right hInt
          ((hF_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_gt)
          (hF_cont.continuousAt (Ici_mem_nhds ht_gt))).const_add (qExt t₀)
      exact hftc.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht_gt) fun r hr ↦ hrep r hr.le)
    obtain ⟨qU, -, -, -, -, huniq⟩ :=
      existsUnique_sirModifiedSolFrom (f := fun _ ↦ β) hγ contDiff_const t₀ hqt₀
    have hEqExt := huniq qExt (hqExt_le t₀ ht) hqExt_sol
    have hEqC := huniq qC hqC0 hqC
    intro t htIcc
    rw [← hqExt_le t htIcc.2, hEqExt htIcc.1, hEqC htIcc.1]

/-- **Phase 1 (sub-threshold classical agreement on `[t₀, t₁]`)**: if a Filippov threshold SIR
solution stays strictly below `k` on `(t₀, t₁)`, then it coincides on `[t₀, t₁]` with the classical
`β`-SIR solution starting from `q t₀`. -/
theorem eqOn_classical_of_lt_threshold {β βBar γ k t₀ t₁ : ℝ} (hβBar : 0 < βBar) (hβ : βBar ≤ β)
    (hγ : 0 < γ) {q qβ : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hx0 : 0 < (q t₀).1)
    (hy0 : 0 < (q t₀).2.1) (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) (ht : t₀ ≤ t₁)
    (hlt : ∀ t ∈ Ioo t₀ t₁, (q t).2.1 < k) (hqβ0 : qβ t₀ = q t₀)
    (hqβ : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ qβ) :
    EqOn q qβ (Icc t₀ t₁) := by
  have hmem := mem_sirSimplex_of_isSIRThresholdSolFrom hβBar hβ hγ.le hq0 hx0 hy0 hq
  have hU_open : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < k} :=
    isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have hF_cont : ContinuousOn (sirThresholdField β βBar γ k) {p | p.2.1 < k} :=
    (continuous_sirClassicalField β γ).continuousOn.congr fun _ hp ↦ sirThresholdField_of_lt hp
  have hd := ODE.hasDerivAt_of_isFilippovSolOn_open hU_open hF_cont
    (hq.isFilippovSolOn le_rfl ht) hlt
  exact eqOn_Icc_classical_of_hasDerivAt_Ioo hγ ht hq0 (hmem t₁ ht)
    (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun t htIoo ↦ by simpa [sirThresholdField_of_lt (hlt t htIoo)] using hd t htIoo)
    hqβ0 hqβ

/-- **Global sub-threshold classical agreement**: if `(q t).2.1 < k` for all `t > t₀`, then `q`
coincides with the classical `β`-SIR solution on `[t₀, ∞)`. -/
theorem eqOn_Ici_classical_of_lt_threshold {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar) (hβ : βBar ≤ β)
    (hγ : 0 < γ) {q qβ : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hx0 : 0 < (q t₀).1)
    (hy0 : 0 < (q t₀).2.1) (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q)
    (hlt : ∀ t > t₀, (q t).2.1 < k) (hqβ0 : qβ t₀ = q t₀)
    (hqβ : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ qβ) :
    EqOn q qβ (Ici t₀) := fun _ ht ↦
  eqOn_classical_of_lt_threshold hβBar hβ hγ hq0 hx0 hy0 hq ht
    (fun s hs ↦ hlt s hs.1) hqβ0 hqβ ⟨ht, le_rfl⟩

/-- **Phase 2 (super-threshold classical agreement on `[t₀, t₁]`)**: if a Filippov threshold SIR
solution stays strictly above `k` on `(t₀, t₁)`, then it coincides on `[t₀, t₁]` with the classical
`βBar`-SIR solution starting from `q t₀`. -/
theorem eqOn_classical_of_gt_threshold {β βBar γ k t₀ t₁ : ℝ} (hβBar : 0 < βBar) (hβ : βBar ≤ β)
    (hγ : 0 < γ) {q qβBar : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hx0 : 0 < (q t₀).1)
    (hy0 : 0 < (q t₀).2.1) (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) (ht : t₀ ≤ t₁)
    (hgt : ∀ t ∈ Ioo t₀ t₁, k < (q t).2.1) (hqβBar0 : qβBar t₀ = q t₀)
    (hqβBar : IsSIRModifiedSolFrom (fun _ ↦ βBar) γ t₀ qβBar) :
    EqOn q qβBar (Icc t₀ t₁) := by
  have hmem := mem_sirSimplex_of_isSIRThresholdSolFrom hβBar hβ hγ.le hq0 hx0 hy0 hq
  have hU_open : IsOpen {p : ℝ × ℝ × ℝ | k < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hF_cont : ContinuousOn (sirThresholdField β βBar γ k) {p | k < p.2.1} :=
    (continuous_sirClassicalField βBar γ).continuousOn.congr fun _ hp ↦
      sirThresholdField_of_le (le_of_lt hp)
  have hd := ODE.hasDerivAt_of_isFilippovSolOn_open hU_open hF_cont
    (hq.isFilippovSolOn le_rfl ht) hgt
  exact eqOn_Icc_classical_of_hasDerivAt_Ioo hγ ht hq0 (hmem t₁ ht)
    (hq.continuousOn.mono Icc_subset_Ici_self)
    (fun t htIoo ↦ by simpa [sirThresholdField_of_le (hgt t htIoo).le] using hd t htIoo)
    hqβBar0 hqβBar

/-- **Phase 3 (subthreshold exit below `k`)**: if `(q t₀).1 ≤ γ / β` and `(q t₀).2.1 ≤ k`, then
`(q t).2.1 < k` for every `t > t₀` and `q` coincides on `[t₀, ∞)` with the classical `β`-SIR
solution starting from `q t₀`. -/
theorem exit_below_of_fst_le_rho {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar) (hβ : βBar ≤ β)
    (hγ : 0 < γ) {q qβ : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hx0 : 0 < (q t₀).1)
    (hy0 : 0 < (q t₀).2.1) (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q)
    (hx_le : (q t₀).1 ≤ γ / β) (hy_le : (q t₀).2.1 ≤ k) (hqβ0 : qβ t₀ = q t₀)
    (hqβ : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ qβ) :
    (∀ t > t₀, (q t).2.1 < k) ∧ EqOn q qβ (Ici t₀) := by
  have hβ_pos : 0 < β := hβBar.trans_le hβ
  have hx_santi := strictAntiOn_fst_of_isSIRThresholdSolFrom hβBar hβ hx0 hy0 hq
  have hy_pos := snd_fst_pos_of_isSIRThresholdSolFrom hβBar hβ hy0 hq
  have hlt_all : ∀ t > t₀, (q t).2.1 < k := by
    intro t ht
    let tm : ℝ := (t₀ + t) / 2
    have htm_gt : t₀ < tm := by dsimp [tm]; linarith
    have htm_lt : tm < t := by dsimp [tm]; linarith
    have hsol1 := hq.isFilippovSolOn le_rfl htm_gt.le
    have hy_ac1 : ODE.IsAbsolutelyContinuousOn (fun s ↦ (q s).2.1) t₀ tm :=
      isAbsolutelyContinuousOn_clm_comp hsol1.isAbsolutelyContinuousOn sirYNormal
    have hytm_le : (q tm).2.1 ≤ (q t₀).2.1 :=
      ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos htm_gt.le hy_ac1 <| by
        filter_upwards [hsol1.ae_hasDerivAt_mem htm_gt.le, ae_restrict_mem measurableSet_Icc]
          with s ⟨hds, hmem⟩ hs
        obtain ⟨β', ⟨-, hβ'_hi⟩, hveq⟩ := exists_rate_of_mem_filippovSet_sirThresholdField hβ hmem
        rw [(hasDerivAt_snd_fst hds).deriv, hveq, sirClassicalField_snd_fst]
        have hxs_le : (q s).1 ≤ γ / β := (hx_santi.antitoneOn le_rfl hs.1 hs.1).trans hx_le
        have hxs_nn : 0 ≤ (q s).1 := (fst_pos_of_isSIRThresholdSolFrom hβBar hβ hx0 hq s hs.1).le
        have hβ'x : β' * (q s).1 ≤ γ :=
          (mul_le_mul_of_nonneg_right hβ'_hi hxs_nn).trans
            (by linarith [(le_div_iff₀ hβ_pos).mp hxs_le])
        have hys_nn : 0 ≤ (q s).2.1 := (hy_pos s hs.1).le
        nlinarith
    have hsub : Icc tm t ⊆ Ici t₀ := fun _ hs ↦ htm_gt.le.trans hs.1
    have hy_cont2 : ContinuousOn (fun s ↦ (q s).2.1) (Icc tm t) :=
      (continuous_fst.comp continuous_snd).comp_continuousOn (hq.continuousOn.mono hsub)
    obtain ⟨ty, hty, hty_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨tm, left_mem_Icc.mpr htm_lt.le⟩ hy_cont2
    have hmy : 0 < (q ty).2.1 := hy_pos ty (hsub hty)
    have hxm_lt : (q tm).1 < γ / β := (hx_santi le_rfl htm_gt.le htm_gt).trans_le hx_le
    have hgap : 0 < γ - β * (q tm).1 := sub_pos.mpr (by linarith [(lt_div_iff₀ hβ_pos).mp hxm_lt])
    have hsol2 := hq.isFilippovSolOn htm_gt.le htm_lt.le
    have hy_ac2 : ODE.IsAbsolutelyContinuousOn (fun s ↦ (q s).2.1) tm t :=
      isAbsolutelyContinuousOn_clm_comp hsol2.isAbsolutelyContinuousOn sirYNormal
    have hyt_lt : (q t).2.1 < (q tm).2.1 :=
      lt_of_ac_ae_deriv_le_neg htm_lt (mul_pos hgap hmy) hy_ac2 <| by
      filter_upwards [hsol2.ae_hasDerivAt_mem htm_lt.le, ae_restrict_mem measurableSet_Icc]
        with s ⟨hds, hmem⟩ hs
      obtain ⟨β', ⟨-, hβ'_hi⟩, hveq⟩ := exists_rate_of_mem_filippovSet_sirThresholdField hβ hmem
      rw [(hasDerivAt_snd_fst hds).deriv, hveq, sirClassicalField_snd_fst]
      have hxs_le : (q s).1 ≤ (q tm).1 := hx_santi.antitoneOn htm_gt.le (hsub hs) hs.1
      have hxs_nn : 0 ≤ (q s).1 := (fst_pos_of_isSIRThresholdSolFrom hβBar hβ hx0 hq s (hsub hs)).le
      have hβx_le : β' * (q s).1 - γ ≤ β * (q tm).1 - γ := by
        have h1 : β' * (q s).1 ≤ β * (q s).1 := mul_le_mul_of_nonneg_right hβ'_hi hxs_nn
        nlinarith
      have hys_ge : (q ty).2.1 ≤ (q s).2.1 := hty_min hs
      nlinarith
    exact hyt_lt.trans_le (hytm_le.trans hy_le)
  exact ⟨hlt_all, eqOn_Ici_classical_of_lt_threshold hβBar hβ hγ hq0 hx0 hy0 hq hlt_all hqβ0 hqβ⟩

/-- **Phase 4 (superthreshold entry above `k`)**: if `γ / βBar < (q t₀).1`, `k ≤ (q t₀).2.1`, and
the classical `βBar`-SIR solution `qβBar` starting from `q t₀` satisfies `k < (qβBar t).2.1` on
`(t₀, t₂)`, then `q` coincides with `qβBar` on `[t₀, t₂]`. -/
theorem enter_above_of_rhoBar_lt_fst {β βBar γ k t₀ t₂ : ℝ} (hβBar : 0 < βBar) (hβ : βBar ≤ β)
    (hγ : 0 < γ) {q qβBar : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex) (hy0 : 0 < (q t₀).2.1)
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) (hx_gt : γ / βBar < (q t₀).1)
    (hy_ge : k ≤ (q t₀).2.1) (ht : t₀ < t₂) (hqβBar0 : qβBar t₀ = q t₀)
    (hqβBar : IsSIRModifiedSolFrom (fun _ ↦ βBar) γ t₀ qβBar)
    (hgt_cl : ∀ t ∈ Ioo t₀ t₂, k < (qβBar t).2.1) :
    EqOn q qβBar (Icc t₀ t₂) := by
  have hx0 : 0 < (q t₀).1 := (div_pos hγ hβBar).trans hx_gt
  have hy_pos := snd_fst_pos_of_isSIRThresholdSolFrom hβBar hβ hy0 hq
  have hx_cont : ContinuousOn (fun s ↦ (q s).1) (Ici t₀) :=
    continuous_fst.comp_continuousOn hq.continuousOn
  let xm : ℝ := (γ / βBar + (q t₀).1) / 2
  have hxm_gt : γ / βBar < xm := by dsimp [xm]; linarith
  have hxm_lt : xm < (q t₀).1 := by dsimp [xm]; linarith
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((hx_cont t₀ le_rfl).eventually (Ioi_mem_nhds hxm_lt))
  let δ : ℝ := min (δ₀ / 2) ((t₂ - t₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr ht))
  have hx_Icc : ∀ s ∈ Icc t₀ (t₀ + δ), xm < (q s).1 := fun s hs ↦ by
    refine hball ⟨?_, hs.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have : δ ≤ δ₀ / 2 := min_le_left _ _
    linarith [hs.2]
  have hy_cont_δ : ContinuousOn (fun s ↦ (q s).2.1) (Icc t₀ (t₀ + δ)) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn
      (hq.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨ty, hty, hty_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₀, left_mem_Icc.mpr (by linarith)⟩ hy_cont_δ
  have hmy : 0 < (q ty).2.1 := hy_pos ty hty.1
  have hgap : 0 < βBar * xm - γ := sub_pos.mpr (by linarith [(div_lt_iff₀ hβBar).mp hxm_gt])
  have hgt_local : ∀ t ∈ Ioc t₀ (t₀ + δ), k < (q t).2.1 := by
    intro t htIoc
    have hsol := hq.isFilippovSolOn le_rfl htIoc.1.le
    have hy_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ (q s).2.1) t₀ t :=
      isAbsolutelyContinuousOn_clm_comp hsol.isAbsolutelyContinuousOn sirYNormal
    have hlt := lt_of_ac_ae_deriv_ge_pos htIoc.1 (mul_pos hgap hmy) hy_ac <| by
      filter_upwards [hsol.ae_hasDerivAt_mem htIoc.1.le, ae_restrict_mem measurableSet_Icc]
        with s ⟨hds, hmem⟩ hs
      obtain ⟨β', ⟨hβ'_lo, -⟩, hveq⟩ := exists_rate_of_mem_filippovSet_sirThresholdField hβ hmem
      rw [(hasDerivAt_snd_fst hds).deriv, hveq, sirClassicalField_snd_fst]
      have hxs : xm < (q s).1 := hx_Icc s ⟨hs.1, hs.2.trans htIoc.2⟩
      have hys : (q ty).2.1 ≤ (q s).2.1 := hty_min ⟨hs.1, hs.2.trans htIoc.2⟩
      have hxm_pos : 0 < xm := (div_pos hγ hβBar).trans hxm_gt
      have hβx_ge : βBar * xm - γ ≤ β' * (q s).1 - γ := by nlinarith
      nlinarith
    exact hy_ge.trans_lt hlt
  have hgt_all : ∀ t ∈ Ioo t₀ t₂, k < (q t).2.1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨tb, htb, hytb⟩ := hnot
    have htb_gt : t₀ + δ < tb := by
      by_contra hle
      exact not_lt.mpr hytb (hgt_local tb ⟨htb.1, not_lt.mp hle⟩)
    let S : Set ℝ := {s ∈ Icc (t₀ + δ) t₂ | (q s).2.1 ≤ k}
    have hsub2 : Icc (t₀ + δ) t₂ ⊆ Ici t₀ := fun _ hs ↦ by
      change t₀ ≤ _; linarith [hs.1, hδ]
    have hy_cont2 : ContinuousOn (fun s ↦ (q s).2.1) (Icc (t₀ + δ) t₂) :=
      (continuous_fst.comp continuous_snd).comp_continuousOn (hq.continuousOn.mono hsub2)
    have hS_closed : IsClosed S := hy_cont2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨t₀ + δ, fun _ hs ↦ hs.1.1⟩
    let tHit : ℝ := sInf S
    have htb_mem : tb ∈ S := ⟨⟨htb_gt.le, htb.2.le⟩, hytb⟩
    have htHit_mem : tHit ∈ S := hS_closed.csInf_mem ⟨tb, htb_mem⟩ hS_bdd
    have htHit_lt : tHit < t₂ := (csInf_le hS_bdd htb_mem).trans_lt htb.2
    have htHit_gt : t₀ < tHit := by linarith [htHit_mem.1.1]
    have hgt_before : ∀ s ∈ Ioo t₀ tHit, k < (q s).2.1 := fun s hs ↦ by
      rcases le_or_gt s (t₀ + δ) with hsle | hsgt
      · exact hgt_local s ⟨hs.1, hsle⟩
      · by_contra hle
        exact (not_le_of_gt hs.2)
          (csInf_le hS_bdd ⟨⟨hsgt.le, hs.2.le.trans htHit_lt.le⟩, not_lt.mp hle⟩)
    have heq := eqOn_classical_of_gt_threshold hβBar hβ hγ hq0 hx0 hy0 hq htHit_gt.le
      hgt_before hqβBar0 hqβBar ⟨htHit_gt.le, le_rfl⟩
    have hgt_cl_hit := hgt_cl tHit ⟨htHit_gt, htHit_lt⟩
    rw [← heq] at hgt_cl_hit
    linarith [htHit_mem.2]
  exact eqOn_classical_of_gt_threshold hβBar hβ hγ hq0 hx0 hy0 hq ht.le hgt_all hqβBar0 hqβBar

private lemma snd_fst_le_of_mem_slidingManifold {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar < β) (hγ : 0 < γ) (hk : 0 < k) {q : ℝ → ℝ × ℝ × ℝ}
    (hx_gt : γ / β < (q t₀).1) (hx_le : (q t₀).1 ≤ γ / βBar) (hy_eq : (q t₀).2.1 = k)
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) :
    ∀ t ≥ t₀, (q t).2.1 ≤ k := by
  have hx0 : 0 < (q t₀).1 := (div_pos hγ (hβBar.trans hβ)).trans hx_gt
  have hy0 : 0 < (q t₀).2.1 := hy_eq ▸ hk
  have hx_santi := strictAntiOn_fst_of_isSIRThresholdSolFrom hβBar hβ.le hx0 hy0 hq
  have hy_pos := snd_fst_pos_of_isSIRThresholdSolFrom hβBar hβ.le hy0 hq
  intro t₁ ht₁
  by_contra hgt
  have hyt₁ : k < (q t₁).2.1 := not_le.mp hgt
  have hy_cont : ContinuousOn (fun s ↦ (q s).2.1) (Icc t₀ t₁) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn
      (hq.continuousOn.mono Icc_subset_Ici_self)
  let S : Set ℝ := {s ∈ Icc t₀ t₁ | (q s).2.1 ≤ k}
  have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let ta : ℝ := sSup S
  have hta_mem : ta ∈ S :=
    hS_closed.csSup_mem ⟨t₀, ⟨le_rfl, ht₁⟩, hy_eq.le⟩ ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hta_lt : ta < t₁ := lt_of_le_of_ne hta_mem.1.2 fun hEq ↦ by linarith [hEq ▸ hta_mem.2]
  have hgt_Ioo : ∀ s ∈ Ioo ta t₁, k < (q s).2.1 := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t₁, fun _ h ↦ h.1.2⟩ ⟨⟨hta_mem.1.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hle⟩)
  have hU_open : IsOpen {p : ℝ × ℝ × ℝ | k < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hF_cont : ContinuousOn (sirThresholdField β βBar γ k) {p | k < p.2.1} :=
    (continuous_sirClassicalField βBar γ).continuousOn.congr fun _ hp ↦
      sirThresholdField_of_le hp.le
  have hd := ODE.hasDerivAt_of_isFilippovSolOn_open hU_open hF_cont
    (hq.isFilippovSolOn hta_mem.1.1 hta_lt.le) hgt_Ioo
  have hanti : AntitoneOn (fun s ↦ (q s).2.1) (Icc ta t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ta t₁)
      (f' := fun s ↦ (sirClassicalField βBar γ (q s)).2.1)
      (hy_cont.mono (Icc_subset_Icc_left hta_mem.1.1))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        simpa [sirThresholdField_of_le (hgt_Ioo s hs).le] using
          (hasDerivAt_snd_fst (hd s hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hxs_lt : (q s).1 < γ / βBar :=
          (hx_santi le_rfl (hta_mem.1.1.trans hs.1.le) (hta_mem.1.1.trans_lt hs.1)).trans_le hx_le
        have hβx : βBar * (q s).1 < γ := by linarith [(lt_div_iff₀ hβBar).mp hxs_lt]
        have hys : 0 ≤ (q s).2.1 := (hy_pos s (hta_mem.1.1.trans hs.1.le)).le
        simp only [sirClassicalField_snd_fst]; nlinarith)
  linarith [hanti ⟨le_rfl, hta_lt.le⟩ ⟨hta_lt.le, le_rfl⟩ hta_lt.le, hta_mem.2]

private lemma sliding_affine_of_fst_ge_rho {β βBar γ k t₀ t₁ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar < β) (hγ : 0 < γ) (hk : 0 < k) {q : ℝ → ℝ × ℝ × ℝ}
    (hx_gt : γ / β < (q t₀).1) (hx_le : (q t₀).1 ≤ γ / βBar) (hy_eq : (q t₀).2.1 = k)
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q) (ht₁ : t₀ ≤ t₁) (hxt₁ : γ / β ≤ (q t₁).1) :
    ∀ t ∈ Icc t₀ t₁, q t = ((q t₀).1 - γ * k * (t - t₀), k, (q t₀).2.2 + γ * k * (t - t₀)) := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hx0 : 0 < (q t₀).1 := (div_pos hγ hβ_pos).trans hx_gt
  have hy0 : 0 < (q t₀).2.1 := hy_eq ▸ hk
  have hx_santi := strictAntiOn_fst_of_isSIRThresholdSolFrom hβBar hβ.le hx0 hy0 hq
  have hy_pos := snd_fst_pos_of_isSIRThresholdSolFrom hβBar hβ.le hy0 hq
  have hy_le_all := snd_fst_le_of_mem_slidingManifold hβBar hβ hγ hk hx_gt hx_le hy_eq hq
  have hy_eq_Icc : ∀ t ∈ Icc t₀ t₁, (q t).2.1 = k := by
    intro t₂ ht₂
    refine le_antisymm (hy_le_all t₂ ht₂.1) ?_
    by_contra hlt
    have hyt₂ : (q t₂).2.1 < k := not_le.mp hlt
    have hy_cont : ContinuousOn (fun s ↦ (q s).2.1) (Icc t₀ t₂) :=
      (continuous_fst.comp continuous_snd).comp_continuousOn
        (hq.continuousOn.mono Icc_subset_Ici_self)
    let S : Set ℝ := {s ∈ Icc t₀ t₂ | k ≤ (q s).2.1}
    have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let ta : ℝ := sSup S
    have hta_mem : ta ∈ S :=
      hS_closed.csSup_mem ⟨t₀, ⟨le_rfl, ht₂.1⟩, hy_eq.ge⟩ ⟨t₂, fun _ hs ↦ hs.1.2⟩
    have hta_lt : ta < t₂ := lt_of_le_of_ne hta_mem.1.2 fun hEq ↦ by linarith [hEq ▸ hta_mem.2]
    have hlt_Ioo : ∀ s ∈ Ioo ta t₂, (q s).2.1 < k := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.1)
        (le_csSup ⟨t₂, fun _ h ↦ h.1.2⟩ ⟨⟨hta_mem.1.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hge⟩)
    have hU_open : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < k} :=
      isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
    have hF_cont : ContinuousOn (sirThresholdField β βBar γ k) {p | p.2.1 < k} :=
      (continuous_sirClassicalField β γ).continuousOn.congr fun _ hp ↦ sirThresholdField_of_lt hp
    have hd := ODE.hasDerivAt_of_isFilippovSolOn_open hU_open hF_cont
      (hq.isFilippovSolOn hta_mem.1.1 hta_lt.le) hlt_Ioo
    have hmono : MonotoneOn (fun s ↦ (q s).2.1) (Icc ta t₂) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ta t₂)
        (f' := fun s ↦ (sirClassicalField β γ (q s)).2.1)
        (hy_cont.mono (Icc_subset_Icc_left hta_mem.1.1))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          simpa [sirThresholdField_of_lt (hlt_Ioo s hs)] using
            (hasDerivAt_snd_fst (hd s hs)).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hxs_gt : γ / β < (q s).1 :=
            hxt₁.trans_lt (hx_santi (hta_mem.1.1.trans hs.1.le) ht₁ (hs.2.trans_le ht₂.2))
          have hβx : γ < β * (q s).1 := by linarith [(div_lt_iff₀ hβ_pos).mp hxs_gt]
          have hys : 0 ≤ (q s).2.1 := (hy_pos s (hta_mem.1.1.trans hs.1.le)).le
          simp only [sirClassicalField_snd_fst]; nlinarith)
    linarith [hmono ⟨le_rfl, hta_lt.le⟩ ⟨hta_lt.le, le_rfl⟩ hta_lt.le, hta_mem.2]
  have hslide_d := ODE.hasDerivAt_filippovSlidingVec_of_mem_hyperplane
    (F₁ := sirClassicalField β γ) (F₂ := sirClassicalField βBar γ) (c := k)
    (hq.isFilippovSolOn le_rfl ht₁) sirYNormal
    (fun s hs ↦ hy_eq_Icc s hs)
    (fun s hs ↦ (filippovSet_sirThresholdField β βBar γ k (q s)).2.2
      (hy_eq_Icc s (Ioo_subset_Icc_self hs)))
    (fun s hs ↦ by
      have hxs : (q s).1 ≠ 0 :=
        (fst_pos_of_isSIRThresholdSolFrom hβBar hβ.le hx0 hq s hs.1.le).ne'
      have hys : (q s).2.1 = k := hy_eq_Icc s (Ioo_subset_Icc_self hs)
      change (sirClassicalField βBar γ (q s)).2.1 ≠ (sirClassicalField β γ (q s)).2.1
      simp only [sirClassicalField_snd_fst, hys]
      intro hEq
      have hfac : (β - βBar) * (q s).1 * k = 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hβ.ne') hxs) hk.ne' hfac)
    ((continuous_sirClassicalField β γ).comp_continuousOn (hq.continuousOn.mono fun _ hs ↦ hs.1.le))
    ((continuous_sirClassicalField βBar γ).comp_continuousOn
      (hq.continuousOn.mono fun _ hs ↦ hs.1.le))
  have hconst_d : ∀ s ∈ Ioo t₀ t₁, HasDerivAt q (-γ * k, 0, γ * k) s := fun s hs ↦ by
    have hxs : (q s).1 ≠ 0 := (fst_pos_of_isSIRThresholdSolFrom hβBar hβ.le hx0 hq s hs.1.le).ne'
    have hqeq : q s = ((q s).1, k, (q s).2.2) := by
      ext <;> simp [hy_eq_Icc s (Ioo_subset_Icc_self hs)]
    have hvec := filippovSlidingVec_sirThreshold_eq γ (z := (q s).2.2) hβ.ne hxs hk.ne'
    rw [← hqeq] at hvec
    simpa only [hvec] using hslide_d s hs
  let g : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((q t₀).1 - γ * k * (t - t₀), k, (q t₀).2.2 + γ * k * (t - t₀))
  have hg_cont : ContinuousOn g (Icc t₀ t₁) :=
    ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).prodMk
      (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))))
      |>.continuousOn
  have hg_d : ∀ s ∈ Ioo t₀ t₁, HasDerivAt g (-γ * k, 0, γ * k) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun r ↦ (q t₀).1 - γ * k * (r - t₀)) (-γ * k) s :=
      ((((hasDerivAt_id' s).sub_const t₀).const_mul (γ * k)).const_sub (q t₀).1).congr_deriv
        (by ring)
    have hd3 : HasDerivAt (fun r ↦ (q t₀).2.2 + γ * k * (r - t₀)) (γ * k) s :=
      ((((hasDerivAt_id' s).sub_const t₀).const_mul (γ * k)).const_add (q t₀).2.2).congr_deriv
        (by ring)
    exact hd1.prodMk ((hasDerivAt_const s k).prodMk hd3)
  intro t ht
  have hd_zero : ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun r ↦ q r - g r) 0 s := fun s hs ↦
    ((hconst_d s hs).sub (hg_d s hs)).congr_deriv (sub_self _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((hq.continuousOn.mono Icc_subset_Ici_self).sub hg_cont).mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hd_zero s ⟨hs.1, hs.2.trans_le ht.2⟩) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have h0 : q t₀ - g t₀ = 0 := by ext <;> simp [g, hy_eq]
  exact sub_eq_zero.mp ((eq_of_sub_eq_zero hftc.symm).trans h0)

/-- **Phase 5 (unique affine sliding on `Ω` followed by classical `β`-SIR exit)**: if
`γ / β < (q t₀).1 ≤ γ / βBar` and `(q t₀).2.1 = k`, then letting
`t_e = t₀ + ((q t₀).1 - γ / β) / (γ * k)`, the Filippov solution `q` slides affinely at `y = k`
on `[t₀, t_e]` to `(γ / β, k, (q t₀).2.2 + ((q t₀).1 - γ / β))` and coincides on `[t_e, ∞)` with
the classical `β`-SIR solution starting from `q t_e`. -/
theorem sliding_unique_of_mem_slidingManifold {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar < β) (hγ : 0 < γ) (hk : 0 < k) {q qβ : ℝ → ℝ × ℝ × ℝ} (hq0 : q t₀ ∈ sirSimplex)
    (hx_gt : γ / β < (q t₀).1) (hx_le : (q t₀).1 ≤ γ / βBar) (hy_eq : (q t₀).2.1 = k)
    (hq : IsSIRThresholdSolFrom β βBar γ k t₀ q)
    (hqβ0 : qβ (t₀ + ((q t₀).1 - γ / β) / (γ * k)) =
      (γ / β, k, (q t₀).2.2 + ((q t₀).1 - γ / β)))
    (hqβ : IsSIRModifiedSolFrom (fun _ ↦ β) γ (t₀ + ((q t₀).1 - γ / β) / (γ * k)) qβ) :
    let t_e : ℝ := t₀ + ((q t₀).1 - γ / β) / (γ * k)
    t₀ < t_e ∧
    (∀ t ∈ Icc t₀ t_e,
      q t = ((q t₀).1 - γ * k * (t - t₀), k, (q t₀).2.2 + γ * k * (t - t₀))) ∧
    q t_e = (γ / β, k, (q t₀).2.2 + ((q t₀).1 - γ / β)) ∧
    (∀ t > t_e, (q t).2.1 < k) ∧
    EqOn q qβ (Ici t_e) := by
  intro t_e
  have hβ_pos : 0 < β := hβBar.trans hβ
  have hx0 : 0 < (q t₀).1 := (div_pos hγ hβ_pos).trans hx_gt
  have hy0 : 0 < (q t₀).2.1 := hy_eq ▸ hk
  have hmem := mem_sirSimplex_of_isSIRThresholdSolFrom hβBar hβ.le hγ.le hq0 hx0 hy0 hq
  have hγk_pos : 0 < γ * k := mul_pos hγ hk
  have hte_gt : t₀ < t_e := by
    dsimp [t_e]; linarith [div_pos (sub_pos.mpr hx_gt) hγk_pos]
  have hxte_ge : γ / β ≤ (q t_e).1 := by
    by_contra hlt
    have hx_cont : ContinuousOn (fun s ↦ (q s).1) (Icc t₀ t_e) :=
      continuous_fst.comp_continuousOn (hq.continuousOn.mono Icc_subset_Ici_self)
    obtain ⟨tf, htf, hxtf⟩ :=
      intermediate_value_Icc' hte_gt.le hx_cont ⟨(not_le.mp hlt).le, hx_gt.le⟩
    have htf_lt : tf < t_e := lt_of_le_of_ne htf.2 fun hEq ↦ by linarith [hEq ▸ hxtf]
    have hfst := congrArg Prod.fst
      (sliding_affine_of_fst_ge_rho hβBar hβ hγ hk hx_gt hx_le hy_eq hq htf.1 hxtf.ge tf
        ⟨htf.1, le_rfl⟩)
    dsimp only at hfst
    have hsub : tf - t₀ = ((q t₀).1 - γ / β) / (γ * k) :=
      (eq_div_iff hγk_pos.ne').mpr (by linarith)
    have htf_eq : tf = t_e := by dsimp [t_e]; linarith
    linarith
  have haff_te := sliding_affine_of_fst_ge_rho hβBar hβ hγ hk hx_gt hx_le hy_eq hq hte_gt.le hxte_ge
  have hqte_eq : q t_e = (γ / β, k, (q t₀).2.2 + ((q t₀).1 - γ / β)) := by
    rw [haff_te t_e ⟨hte_gt.le, le_rfl⟩]
    have hcancel : γ * k * (t_e - t₀) = (q t₀).1 - γ / β := by
      dsimp [t_e]; field_simp [hγk_pos.ne']; ring
    ext <;> dsimp only <;> linarith
  have hexit := exit_below_of_fst_le_rho hβBar hβ.le hγ (hmem t_e hte_gt.le)
    (by rw [hqte_eq]; exact div_pos hγ hβ_pos) (by rw [hqte_eq]; exact hk)
    (hq.mono_from hte_gt.le) (by rw [hqte_eq]) (by rw [hqte_eq])
    (hqβ0.trans hqte_eq.symm) hqβ
  exact ⟨hte_gt, haff_te, hqte_eq, hexit.1, hexit.2⟩

/-- **Sub-threshold finite-horizon Filippov sufficiency**: any classical `β`-SIR solution remaining
strictly below `k` on `(t₀, t₁)` is a Filippov threshold SIR solution on `[t₀, t₁]`. -/
theorem isFilippovSolOn_of_classical_lt {β βBar γ k t₀ t₁ : ℝ} {q : ℝ → ℝ × ℝ × ℝ} (ht : t₀ ≤ t₁)
    (hq : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ q) (hlt : ∀ t ∈ Ioo t₀ t₁, (q t).2.1 < k) :
    ODE.IsFilippovSolOn volume (sirThresholdField β βBar γ k) t₀ t₁ q :=
  ODE.isFilippovSolOn_of_hasDerivAt_Ioo_open (F₁ := sirClassicalField β γ)
    (U := {p | p.2.1 < k}) ht
    (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)
    (fun _ hp ↦ sirThresholdField_of_lt hp)
    (continuous_sirClassicalField β γ).continuousOn
    (hq.continuousOn.mono Icc_subset_Ici_self)
    ((continuous_sirClassicalField β γ).comp_continuousOn
      (hq.continuousOn.mono Icc_subset_Ici_self))
    hlt (fun _ htIoo ↦ hq.hasDerivAt_of_gt htIoo.1)

/-- **Sub-threshold global Filippov sufficiency**: any classical `β`-SIR solution remaining strictly
below `k` on `(t₀, ∞)` is a forward global Filippov threshold SIR solution from `t₀`. -/
theorem isFilippovSolFrom_of_classical_lt {β βBar γ k t₀ : ℝ} {q : ℝ → ℝ × ℝ × ℝ}
    (hq : IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ q) (hlt : ∀ t > t₀, (q t).2.1 < k) :
    IsSIRThresholdSolFrom β βBar γ k t₀ q := by
  rw [isSIRThresholdSolFrom_iff, ODE.isFilippovSolFrom_iff_forall_ge]
  exact fun T hT ↦ isFilippovSolOn_of_classical_lt hT hq fun t ht ↦ hlt t ht.1

/-- **Super-threshold finite-horizon Filippov sufficiency**: any classical `βBar`-SIR solution
remaining strictly above `k` on `(t₀, t₁)` is a Filippov threshold SIR solution on `[t₀, t₁]`. -/
theorem isFilippovSolOn_of_classical_gt {β βBar γ k t₀ t₁ : ℝ} {q : ℝ → ℝ × ℝ × ℝ} (ht : t₀ ≤ t₁)
    (hq : IsSIRModifiedSolFrom (fun _ ↦ βBar) γ t₀ q) (hgt : ∀ t ∈ Ioo t₀ t₁, k < (q t).2.1) :
    ODE.IsFilippovSolOn volume (sirThresholdField β βBar γ k) t₀ t₁ q :=
  ODE.isFilippovSolOn_of_hasDerivAt_Ioo_open (F₁ := sirClassicalField βBar γ)
    (U := {p | k < p.2.1}) ht
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
    (fun _ hp ↦ sirThresholdField_of_le hp.le)
    (continuous_sirClassicalField βBar γ).continuousOn
    (hq.continuousOn.mono Icc_subset_Ici_self)
    ((continuous_sirClassicalField βBar γ).comp_continuousOn
      (hq.continuousOn.mono Icc_subset_Ici_self))
    hgt (fun _ htIoo ↦ hq.hasDerivAt_of_gt htIoo.1)

/-- **Global existence of the subthreshold exit branch**: from any state `p₀ ∈ sirSimplex` with
`0 < p₀.1 ≤ γ / β` and `0 < p₀.2.1 ≤ k`, the classical `β`-SIR solution starting at `p₀` is a
global Filippov threshold SIR solution with strictly decreasing infected fraction converging to
`0`. -/
theorem isFilippovSolFrom_exit_below {β βBar γ k t₀ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ sirSimplex) (hx0 : 0 < p₀.1) (hx_le : p₀.1 ≤ γ / β)
    (hy0 : 0 < p₀.2.1) (hy_le : p₀.2.1 ≤ k) :
    ∃ q : ℝ → ℝ × ℝ × ℝ,
      q t₀ = p₀ ∧
      IsSIRModifiedSolFrom (fun _ ↦ β) γ t₀ q ∧
      IsSIRThresholdSolFrom β βBar γ k t₀ q ∧
      StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₀) ∧
      Tendsto (fun t ↦ (q t).2.1) atTop (𝓝 0) := by
  obtain ⟨q, hq0, -, -, hq_sol, -⟩ :=
    existsUnique_sirModifiedSolFrom (f := fun _ ↦ β) hγ contDiff_const t₀ hp₀
  have hx_santi := strictAntiOn_fst_of_pos hγ.le continuous_const (fun _ _ ↦ hβ)
    (hq0 ▸ hp₀) (hq0 ▸ hx0) (hq0 ▸ hy0) hq_sol
  have hy_pos := snd_fst_pos_of_init_pos continuous_const (hq0 ▸ hy0) hq_sol
  have hx0_le : (q t₀).1 ≤ γ / β := by rw [hq0]; exact hx_le
  have hy_santi : StrictAntiOn (fun t ↦ (q t).2.1) (Ici t₀) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici t₀)
      (f' := fun t ↦ (sirClassicalField β γ (q t)).2.1)
      ((continuous_fst.comp continuous_snd).comp_continuousOn hq_sol.continuousOn)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hasDerivAt_snd_fst (hq_sol.hasDerivAt_of_gt ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have hxt_lt : (q t).1 < γ / β := (hx_santi le_rfl ht.le ht).trans_le hx0_le
        have hβx : β * (q t).1 < γ := by linarith [(lt_div_iff₀ hβ).mp hxt_lt]
        have hyt : 0 < (q t).2.1 := hy_pos t ht.le
        simp only [sirClassicalField_snd_fst]; nlinarith)
  have hy0_le : (q t₀).2.1 ≤ k := by rw [hq0]; exact hy_le
  have hlt : ∀ t > t₀, (q t).2.1 < k := fun t ht ↦ (hy_santi le_rfl ht.le ht).trans_le hy0_le
  exact ⟨q, hq0, hq_sol, isFilippovSolFrom_of_classical_lt hq_sol hlt, hy_santi,
    tendsto_snd_fst_zero_of_isSIRModifiedSolFrom hγ continuous_const (fun _ _ ↦ hβ.le)
      (hq0 ▸ hp₀) hq_sol⟩

/-- **Global existence of the sliding-then-exit branch**: from any state `p₀ ∈ sirSimplex` with
`γ / β < p₀.1 ≤ γ / βBar` and `p₀.2.1 = k`, concatenating the affine sliding segment on `[t₀, t_e]`
with the subthreshold classical `β`-SIR exit branch on `[t_e, ∞)` produces a forward global
Filippov threshold SIR solution. -/
theorem isFilippovSolFrom_sliding_then_classical {β βBar γ k t₀ : ℝ} (hβBar : 0 < βBar)
    (hβ : βBar < β) (hγ : 0 < γ) (hk : 0 < k) {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ sirSimplex)
    (hx_gt : γ / β < p₀.1) (hx_le : p₀.1 ≤ γ / βBar) (hy_eq : p₀.2.1 = k) :
    ∃ q : ℝ → ℝ × ℝ × ℝ, q t₀ = p₀ ∧ IsSIRThresholdSolFrom β βBar γ k t₀ q := by
  have hβ_pos : 0 < β := hβBar.trans hβ
  let t_e : ℝ := t₀ + (p₀.1 - γ / β) / (γ * k)
  have hte_gt : t₀ < t_e := by
    dsimp [t_e]; linarith [div_pos (sub_pos.mpr hx_gt) (mul_pos hγ hk)]
  have hγk_ne : γ * k ≠ 0 := (mul_pos hγ hk).ne'
  have hcancel : γ * k * (t_e - t₀) = p₀.1 - γ / β := by
    dsimp [t_e]; field_simp [hγk_ne]; ring
  let g : ℝ → ℝ × ℝ × ℝ := fun t ↦ (p₀.1 - γ * k * (t - t₀), k, p₀.2.2 + γ * k * (t - t₀))
  have hslide : ODE.IsFilippovSolOn volume (sirThresholdField β βBar γ k) t₀ t_e g :=
    isFilippovSolOn_sliding_segment hβBar hβ hγ hk hte_gt.le (by linarith [hcancel]) hx_le
  let pe : ℝ × ℝ × ℝ := (γ / β, k, p₀.2.2 + (p₀.1 - γ / β))
  have hpe_mem : pe ∈ sirSimplex := by
    rw [mem_sirSimplex_iff]
    exact ⟨(div_pos hγ hβ_pos).le, hk.le, by linarith [hp₀.2.2.1, hx_gt],
      by linarith [hp₀.2.2.2, hy_eq]⟩
  obtain ⟨qExit, hqExit0, -, hqExit_sol, -, -⟩ := isFilippovSolFrom_exit_below (βBar := βBar)
    hβ_pos hγ hpe_mem (div_pos hγ hβ_pos) le_rfl hk le_rfl (t₀ := t_e)
  have hmatch : qExit t_e = g t_e := by
    rw [hqExit0]; ext <;> dsimp [pe, g] <;> linarith [hcancel]
  refine ⟨fun t ↦ if t ≤ t_e then g t else qExit t, ?_, ?_⟩
  · dsimp only; rw [ite_eq_left hte_gt.le]; ext <;> simp [g, hy_eq]
  · exact isSIRThresholdSolFrom_iff.mpr (hslide.concat_from hte_gt.le
      (isSIRThresholdSolFrom_iff.mp hqExit_sol) hmatch)

end Papers.arxiv_2105_01538
