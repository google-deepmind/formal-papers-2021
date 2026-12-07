module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, Gabriele Steidl, "On
   α-Firmly Nonexpansive Operators in r-Uniformly Convex Spaces", arXiv:2104.05304v3,
   https://arxiv.org/abs/2104.05304, DOI: https://doi.org/10.1007/s00025-021-01481-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.ByrneSullivanProjection
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2104_05304.FixedPointConvergence

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Papers.arxiv_2104_05304.QuasiAlphaFirmly
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Contractive Projections in $L^p$ Spaces (`arXiv:2104.05304v3`)

This module formalizes Subsection 6.3 (`Contractive Projections in L_p Spaces`, lines 1112–1216) of
Arian Bërdëllima and Gabriele Steidl, *On $\alpha$-Firmly Nonexpansive Operators in $r$-Uniformly
Convex Spaces* (`arXiv:2104.05304v3`):

1. **Theorem 6.2 (`\label{t:byrne}`, lines 1126–1130)**: Byrne–Sullivan characterization of
   contractive projections `P` with contractive complement `id - P` on `MeasureTheory.Lp ℝ p μ`
   (`1 < p < ∞`) over $\sigma$-finite and probability measure spaces (`≃ₗᵢ[ℝ]` and `→L[ℝ]` forms),
   plus the unconditional Hilbert base case `p = 2` on `Lp ℝ 2 μ` under standard Lean axioms.
2. **Averaged and $\alpha$-firmly nonexpansive structure (lines 1134–1135)**: when `P` and `id - P`
   are contractive projections on `Lp ℝ p μ` (`1 < p < ∞`, `[SigmaFinite μ]`), both are
   `(1 / 2)`-averaged and $\alpha$-firmly nonexpansive for all `α ∈ [1 / 2, 1)` (concretely with
   `r = max 2 p.toReal`).
3. **Theorem 6.3 (`\label{th:alternating}`, lines 1163–1199)**: weak convergence of alternating
   contractive projections `operatorFinComp (fun i x ↦ P i x)` in `Lp ℝ p μ` (`1 < p < ∞`, set,
   submodule, probability-measure, and unconditional `Lp ℝ 2 μ` forms).
4. **$\ell^p(\mathbb{N})$ coordinate-swap example (`Lp ℝ p (Measure.count : Measure ℕ)`, line
   1201)**: involutive linear isometries `lpCountSwapU` (`0 ↔ 1`) and `lpCountSwapV` (`1 ↔ 2`),
   contractive projections `lpCountProjU` and `lpCountProjV`, closed subspaces `lpCountSubspaceU`
   and `lpCountSubspaceV`, nontrivial intersection `{f | f 0 = f 1 ∧ f 1 = f 2}`, and weak
   convergence of `(lpCountProjV p ∘ lpCountProjU p)^[k] x₀` (both via Theorems 6.2–6.3 and
   directly without invoking Byrne–Sullivan).
5. **Theorem 6.4 (lines 1207–1215)**: weak convergence of averaged contractive projections
   `operatorConvComb Finset.univ w (fun i x ↦ P i x)` in `Lp ℝ p μ` (`1 < p < ∞`).

## Main declarations

* `byrne_sullivan_lp_contractive_projection_iff`,
  `byrne_sullivan_lp_contractive_projection_iff_clm`,
  `byrne_sullivan_lp_prob_contractive_projection_iff`,
  `byrne_sullivan_lp_prob_contractive_projection_iff_clm`,
  `byrne_sullivan_lp_two_contractive_projection_iff`.
* `isAlphaAveraged_half_of_lp_contractiveProjection`,
  `isAlphaFirmlyNonexpansive_of_lp_contractiveProjection`,
  `exists_isAlphaFirmlyNonexpansive_of_lp_contractiveProjection`.
* `fixedPoints_and_isClosed_of_contractiveProjection_subspace`,
  `alternating_contractive_projections_lp_sets`, `alternating_contractive_projections_lp`,
  `alternating_contractive_projections_lp_prob`, `alternating_contractive_projections_L2`.
* `lpCountSwapEquiv`, `lpCountSwapU`, `lpCountSwapV`, `lpCountProjU`, `lpCountProjV`,
  `lpCountSubspaceU`, `lpCountSubspaceV`, `lpCount_alternating_swap_weak_convergence`,
  `lpCount_alternating_swap_weak_convergence_unconditional`.
* `averaged_contractive_projections_lp_sets`, `averaged_contractive_projections_lp`,
  `averaged_contractive_projections_lp_Ioo`, `averaged_contractive_projections_lp_prob`.

## Axiom footprint

All results in this module (including the general-$L^p$ Byrne–Sullivan characterization,
Theorems 6.2–6.4, the `p = 2` base case, and the $\ell^p(\mathbb{N})$ coordinate-swap
constructions) are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* `fne_Berdellima--Steidl.tex`: Subsection 6.3, Theorem 6.2
  (`\label{t:byrne}`, lines 1126–1130), lines 1134–1135, Theorem 6.3 (`\label{th:alternating}`,
  lines 1163–1199), $\ell^p(\mathbb{N})$ example (line 1201), and Theorem 6.4 (lines 1207–1215).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_05304

open Filter MeasureTheory NormedSpace Real Set
open scoped ENNReal Topology

/-! ### Byrne–Sullivan structure of contractive projections in $L^p$ -/

section ByrneSullivanLp

/-- On `Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite `μ`), `P` and `id - P` are contractive projections
iff `P = (2 : ℝ)⁻¹ • (id + U)` for a self-inverse linear isometric equivalence `U`. -/
theorem byrne_sullivan_lp_contractive_projection_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    (IsContractiveProjection P ∧
        IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) ↔
      ∃ U : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ,
        (∀ f : Lp ℝ p μ, U (U f) = f) ∧ ∀ f : Lp ℝ p μ, P f = (2 : ℝ)⁻¹ • (f + U f) :=
  MeasureTheory.Lp.byrne_sullivan_contractive_projection_iff hp1 hp_top P

/-- Continuous-linear-map form of the Byrne–Sullivan contractive projection characterization on
`Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite `μ`). -/
theorem byrne_sullivan_lp_contractive_projection_iff_clm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    (IsContractiveProjection P ∧
        IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) ↔
      ∃ U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
        (∀ f : Lp ℝ p μ, ‖U f‖ = ‖f‖) ∧ U.comp U = ContinuousLinearMap.id ℝ (Lp ℝ p μ) ∧
        P = (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (Lp ℝ p μ) + U) :=
  MeasureTheory.Lp.byrne_sullivan_contractive_projection_iff_exists_isometry hp1 hp_top P

/-- Probability-space specialization (`≃ₗᵢ[ℝ]` form) of the Byrne–Sullivan contractive projection
characterization on `Lp ℝ p μ` (`1 < p < ∞`). -/
theorem byrne_sullivan_lp_prob_contractive_projection_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    (IsContractiveProjection P ∧
        IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) ↔
      ∃ U : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p μ,
        (∀ f : Lp ℝ p μ, U (U f) = f) ∧ ∀ f : Lp ℝ p μ, P f = (2 : ℝ)⁻¹ • (f + U f) :=
  byrne_sullivan_lp_contractive_projection_iff hp1 hp_top P

/-- Probability-space specialization (`→L[ℝ]` form) of the Byrne–Sullivan contractive projection
characterization on `Lp ℝ p μ` (`1 < p < ∞`). -/
theorem byrne_sullivan_lp_prob_contractive_projection_iff_clm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    (IsContractiveProjection P ∧
        IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) ↔
      ∃ U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
        (∀ f : Lp ℝ p μ, ‖U f‖ = ‖f‖) ∧ U.comp U = ContinuousLinearMap.id ℝ (Lp ℝ p μ) ∧
        P = (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (Lp ℝ p μ) + U) :=
  byrne_sullivan_lp_contractive_projection_iff_clm hp1 hp_top P

/-- On `Lp ℝ 2 μ`, `P` is a contractive projection iff `P = (2 : ℝ)⁻¹ • (id + U)` for a
self-inverse linear isometric equivalence `U`, proved under standard Lean axioms. -/
theorem byrne_sullivan_lp_two_contractive_projection_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    IsContractiveProjection P ↔
      ∃ U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ,
        (∀ f : Lp ℝ 2 μ, U (U f) = f) ∧ ∀ f : Lp ℝ 2 μ, P f = (2 : ℝ)⁻¹ • (f + U f) :=
  MeasureTheory.Lp.isContractiveProjection_L2_iff P

end ByrneSullivanLp

/-! ### $\frac{1}{2}$-averaged and $\alpha$-firmly nonexpansive structure of `P` and `id - P` -/

section AveragedAndAlphaFirmlyLp

private lemma isAlphaAveraged_half_of_linearIsometryEquiv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (U : E ≃ₗᵢ[ℝ] E) {P : E →L[ℝ] E}
    (hP : ∀ x : E, P x = (2 : ℝ)⁻¹ • (x + U x)) :
    IsAlphaAveraged (1 / 2) P ∧ IsAlphaAveraged (1 / 2) (ContinuousLinearMap.id ℝ E - P) := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨isAlphaAveraged_iff.mpr ⟨hα, U, U.isometry.lipschitzWith, fun x ↦ by
      rw [hP x, smul_add]; norm_num⟩,
    isAlphaAveraged_iff.mpr ⟨hα, fun x ↦ -U x, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_,
      fun x ↦ ?_⟩⟩
  · simp only [NNReal.coe_one, one_mul, dist_eq_norm, neg_sub_neg, ← map_sub, U.norm_map,
      norm_sub_rev, le_rfl]
  · change x - P x = (1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-U x); rw [hP x]; module

/-- If `P` and `id - P` are contractive projections on `Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite
`μ`), then both `P` and `id - P` are `(1 / 2)`-averaged. -/
theorem isAlphaAveraged_half_of_lp_contractiveProjection
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hP : IsContractiveProjection P)
    (hPc : IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) :
    IsAlphaAveraged (1 / 2) P ∧
      IsAlphaAveraged (1 / 2) (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P) := by
  obtain ⟨U, _, hPU⟩ := (byrne_sullivan_lp_contractive_projection_iff hp1 hp_top P).mp ⟨hP, hPc⟩
  exact isAlphaAveraged_half_of_linearIsometryEquiv U hPU

/-- If `P` and `id - P` are contractive projections on `Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite
`μ`), then both satisfy `IsAlphaFirmlyNonexpansive r c α` for all `(r, c)` with
`IsRUniformConvexWith (Lp ℝ p μ) r c` and all `α ∈ [1 / 2, 1)`. -/
theorem isAlphaFirmlyNonexpansive_of_lp_contractiveProjection
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {r c α : ℝ} (hX : IsRUniformConvexWith (Lp ℝ p μ) r c)
    (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) {P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hP : IsContractiveProjection P)
    (hPc : IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) :
    IsAlphaFirmlyNonexpansive r c α P ∧
      IsAlphaFirmlyNonexpansive r c α (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P) := by
  have hc : 0 ≤ c := (isRUniformConvexWith_iff.mp hX).2.1.le
  obtain ⟨havgP, havgPc⟩ := isAlphaAveraged_half_of_lp_contractiveProjection hp1 hp_top hP hPc
  exact ⟨(havgP.isAlphaFirmlyNonexpansive hX).mono_alpha hc hα.1 hα.2,
    (havgPc.isAlphaFirmlyNonexpansive hX).mono_alpha hc hα.1 hα.2⟩

/-- On `Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite `μ`), if `P` and `id - P` are contractive
projections then there exists `c > 0` with `IsRUniformConvexWith (Lp ℝ p μ) (max 2 p.toReal) c`
such that both `P` and `id - P` are $\alpha$-firmly nonexpansive for all `α ∈ [1 / 2, 1)`. -/
theorem exists_isAlphaFirmlyNonexpansive_of_lp_contractiveProjection
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {P : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hP : IsContractiveProjection P)
    (hPc : IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P)) :
    ∃ c > 0, IsRUniformConvexWith (Lp ℝ p μ) (max 2 p.toReal) c ∧
      ∀ α ∈ Set.Ico (1 / 2 : ℝ) 1,
        IsAlphaFirmlyNonexpansive (max 2 p.toReal) c α P ∧
          IsAlphaFirmlyNonexpansive (max 2 p.toReal) c α
            (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P) := by
  obtain ⟨c, hX⟩ := isRUniformConvex_iff.mp (MeasureTheory.Lp.exists_isRUniformConvex hp1 hp_top)
  exact ⟨c, (isRUniformConvexWith_iff.mp hX).2.1, hX, fun _ hα ↦
    isAlphaFirmlyNonexpansive_of_lp_contractiveProjection hp1 hp_top hX hα hP hPc⟩

end AveragedAndAlphaFirmlyLp

/-! ### Method of alternating contractive projections in $L^p$ -/

section AlternatingContractiveProjections

/-- For any contractive projection `P` on a real normed space with linear range `S`,
`Function.fixedPoints P = (S : Set E)` and `S` is closed. -/
theorem fixedPoints_and_isClosed_of_contractiveProjection_subspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E →L[ℝ] E} {S : Submodule ℝ E}
    (hP : IsContractiveProjection P) (hrange : LinearMap.range P.toLinearMap = S) :
    Function.fixedPoints P = (S : Set E) ∧ IsClosed (S : Set E) :=
  ⟨by rw [hP.fixedPoints_eq_linearMap_range, hrange],
    by rw [← hrange]; exact hP.isClosed_linearMap_range⟩

/-- Set-indexed alternating contractive projections on `Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite
`μ`): if `0 < n`, `(⋂ i, S i).Nonempty`, and `P i` and `id - P i` are contractive projections
with `Set.range (P i) = S i`, then `P_alt^[k] x₀` converges weakly to a unique `x_star ∈ ⋂ i, S i`.
-/
theorem alternating_contractive_projections_lp_sets
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {n : ℕ} (hn : 0 < n) {S : Fin n → Set (Lp ℝ p μ)}
    (hS_nonempty : (⋂ i, S i).Nonempty) {P : Fin n → Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hP : ∀ i, IsContractiveProjection (P i))
    (hPc : ∀ i, IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P i))
    (hrange : ∀ i, Set.range (P i) = S i) (x₀ : Lp ℝ p μ) :
    let P_alt : Lp ℝ p μ → Lp ℝ p μ := operatorFinComp (fun i x ↦ P i x)
    ∃! x_star : Lp ℝ p μ, x_star ∈ (⋂ i, S i) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) (P_alt^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x_star)) := by
  intro P_alt
  have hfix_i : ∀ i, Function.fixedPoints (P i) = S i := fun i ↦ by
    rw [(hP i).fixedPoints_eq_range, hrange i]
  obtain ⟨y₀, hy₀⟩ : (⋂ i, Function.fixedPoints (fun x ↦ P i x)).Nonempty := by
    convert hS_nonempty using 1; exact Set.iInter_congr hfix_i
  obtain ⟨c, hX⟩ := isRUniformConvex_iff.mp (MeasureTheory.Lp.exists_isRUniformConvex hp1 hp_top)
  have hquasi_i : ∀ i, IsQuasiAlphaFirmlyNonexpansive (max 2 p.toReal) c (1 / 2) (fun x ↦ P i x) :=
    fun i ↦ ((isAlphaFirmlyNonexpansive_of_lp_contractiveProjection hp1 hp_top hX
      ⟨le_rfl, by norm_num⟩ (hP i) (hPc i)).1).isQuasiAlphaFirmlyNonexpansive
        ⟨y₀, Set.mem_iInter.mp hy₀ i⟩
  have hquasi_alt := isQuasiAlphaFirmlyNonexpansive_operatorFinComp hn hX hquasi_i ⟨y₀, hy₀⟩
  have hfix_alt : Function.fixedPoints P_alt = ⋂ i, S i := by
    rw [fixedPoints_operatorFinComp_eq_iInter hX hquasi_i ⟨y₀, hy₀⟩]; exact Set.iInter_congr hfix_i
  have hlip_alt : LipschitzWith 1 P_alt :=
    lipschitzWith_one_operatorFinComp fun i ↦ (hP i).lipschitzWith_one
  have : HasFrechetDiffNorm (Lp ℝ p μ) := MeasureTheory.Lp.hasFrechetDiffNorm hp1 hp_top
  simpa only [hfix_alt] using
    hquasi_alt.existsUnique_fixedPoint_tendsto_toWeakSpace hX hlip_alt x₀

/-- Submodule-indexed alternating contractive projections on `Lp ℝ p μ` (`1 < p < ∞`,
$\sigma$-finite `μ`): each `S i` is automatically closed and `(⋂ i, S i)` contains `0`. -/
theorem alternating_contractive_projections_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {n : ℕ} (hn : 0 < n) {S : Fin n → Submodule ℝ (Lp ℝ p μ)}
    {P : Fin n → Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hP : ∀ i, IsContractiveProjection (P i))
    (hPc : ∀ i, IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P i))
    (hrange : ∀ i, LinearMap.range (P i).toLinearMap = S i) (x₀ : Lp ℝ p μ) :
    let P_alt : Lp ℝ p μ → Lp ℝ p μ := operatorFinComp (fun i x ↦ P i x)
    ∃! x_star : Lp ℝ p μ, x_star ∈ (⋂ i, (S i : Set (Lp ℝ p μ))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) (P_alt^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x_star)) :=
  alternating_contractive_projections_lp_sets hp1 hp_top hn
    ⟨0, Set.mem_iInter.mpr fun i ↦ (S i).zero_mem⟩ hP hPc (fun i ↦ by rw [← hrange i]; rfl) x₀

/-- Probability-space specialization of submodule-indexed alternating contractive projections on
`Lp ℝ p μ` (`1 < p < ∞`). -/
theorem alternating_contractive_projections_lp_prob
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {n : ℕ} (hn : 0 < n)
    {S : Fin n → Submodule ℝ (Lp ℝ p μ)} {P : Fin n → Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hP : ∀ i, IsContractiveProjection (P i))
    (hPc : ∀ i, IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P i))
    (hrange : ∀ i, LinearMap.range (P i).toLinearMap = S i) (x₀ : Lp ℝ p μ) :
    let P_alt : Lp ℝ p μ → Lp ℝ p μ := operatorFinComp (fun i x ↦ P i x)
    ∃! x_star : Lp ℝ p μ, x_star ∈ (⋂ i, (S i : Set (Lp ℝ p μ))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) (P_alt^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x_star)) :=
  alternating_contractive_projections_lp hp1 hp_top hn hP hPc hrange x₀

/-- Unconditional Hilbert-space (`p = 2`) alternating contractive projections on `Lp ℝ 2 μ` under
standard Lean axioms, yielding both weak iterate convergence and strong metric-projection
convergence. -/
theorem alternating_contractive_projections_L2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 0 < n)
    {S : Fin n → Submodule ℝ (Lp ℝ 2 μ)} {P : Fin n → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : ∀ i, IsContractiveProjection (P i))
    (hrange : ∀ i, LinearMap.range (P i).toLinearMap = S i) (x₀ : Lp ℝ 2 μ) :
    let P_alt : Lp ℝ 2 μ → Lp ℝ 2 μ := operatorFinComp (fun i x ↦ P i x)
    ∃! x_star : Lp ℝ 2 μ, x_star ∈ (⋂ i, (S i : Set (Lp ℝ 2 μ))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (P_alt^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) x_star)) ∧
      Tendsto (fun k ↦ metricProj (⋂ i, (S i : Set (Lp ℝ 2 μ))) (P_alt^[k] x₀))
        atTop (𝓝 x_star) := by
  intro P_alt
  have hX : IsRUniformConvexWith (Lp ℝ 2 μ) 2 2 := InnerProductSpace.isRUniformConvexWith_two_two
  have hfix_i : ∀ i, Function.fixedPoints (fun x ↦ P i x) = (S i : Set (Lp ℝ 2 μ)) := fun i ↦ by
    rw [(hP i).fixedPoints_eq_linearMap_range, hrange i]
  have h0_mem : (0 : Lp ℝ 2 μ) ∈ ⋂ i, Function.fixedPoints (fun x ↦ P i x) :=
    Set.mem_iInter.mpr fun i ↦ by rw [hfix_i i]; exact (S i).zero_mem
  have hquasi_i : ∀ i, IsQuasiAlphaFirmlyNonexpansive 2 2 (1 / 2) (fun x ↦ P i x) := fun i ↦ by
    obtain ⟨U, _, hPU⟩ := (MeasureTheory.Lp.isContractiveProjection_L2_iff (P i)).mp (hP i)
    exact (((isAlphaAveraged_half_of_linearIsometryEquiv U hPU).1).isAlphaFirmlyNonexpansive
      hX).isQuasiAlphaFirmlyNonexpansive ⟨0, Set.mem_iInter.mp h0_mem i⟩
  have hquasi_alt := isQuasiAlphaFirmlyNonexpansive_operatorFinComp hn hX hquasi_i ⟨0, h0_mem⟩
  have hfix_alt : Function.fixedPoints P_alt = ⋂ i, (S i : Set (Lp ℝ 2 μ)) := by
    rw [fixedPoints_operatorFinComp_eq_iInter hX hquasi_i ⟨0, h0_mem⟩]
    exact Set.iInter_congr hfix_i
  have hlip_alt : LipschitzWith 1 P_alt :=
    lipschitzWith_one_operatorFinComp fun i ↦ (hP i).lipschitzWith_one
  simpa only [hfix_alt] using
    existsUnique_fixedPoint_weak_and_metricProj_tendsto hX hlip_alt hquasi_alt x₀

end AlternatingContractiveProjections

/-! ### Illustrative example on $\ell^p(\mathbb{N})$ as `Lp ℝ p (Measure.count : Measure ℕ)` -/

section LpCountSwapExample

private lemma measurePreserving_count_equiv (e : ℕ ≃ ℕ) :
    MeasurePreserving e (Measure.count : Measure ℕ) (Measure.count : Measure ℕ) := by
  refine ⟨Measurable.of_discrete, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete hs, ← e.image_symm_eq_preimage s,
    Measure.count_injective_image e.symm.injective s]

private lemma lpCount_add_apply {p : ℝ≥0∞}
    (f g : Lp ℝ p (Measure.count : Measure ℕ)) (k : ℕ) :
    ((f + g : Lp ℝ p (Measure.count : Measure ℕ)) : ℕ → ℝ) k = f k + g k :=
  Measure.ae_count_iff.mp (Lp.coeFn_add f g) k

private lemma lpCount_smul_apply {p : ℝ≥0∞} (c : ℝ)
    (f : Lp ℝ p (Measure.count : Measure ℕ)) (k : ℕ) :
    ((c • f : Lp ℝ p (Measure.count : Measure ℕ)) : ℕ → ℝ) k = c * f k :=
  Measure.ae_count_iff.mp (Lp.coeFn_smul c f) k

private lemma lpCount_zero_apply {p : ℝ≥0∞} (k : ℕ) :
    ((0 : Lp ℝ p (Measure.count : Measure ℕ)) : ℕ → ℝ) k = 0 :=
  Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ p (Measure.count : Measure ℕ)) k

private lemma lpCount_norm_apply_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (Measure.count : Measure ℕ)) (k : ℕ) :
    ‖(f : ℕ → ℝ) k‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hen := MeasureTheory.eNorm_le_eLpNorm_count (f : ℕ → ℝ) k hp0
  have hfin : eLpNorm (f : ℕ → ℝ) p (Measure.count : Measure ℕ) ≠ ∞ := (Lp.eLpNorm_lt_top f).ne
  rw [Lp.norm_def]
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
    using ENNReal.toReal_mono hfin hen

private noncomputable def lpCountEvalCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Lp ℝ p (Measure.count : Measure ℕ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (f : ℕ → ℝ) k
      map_add' := fun f g ↦ lpCount_add_apply f g k
      map_smul' := fun c f ↦ lpCount_smul_apply c f k }
    1 (fun f ↦ by change ‖(f : ℕ → ℝ) k‖ ≤ 1 * ‖f‖; rw [one_mul]; exact lpCount_norm_apply_le f k)

/-- Coordinate-swap linear isometric equivalence on `Lp ℝ p (Measure.count : Measure ℕ)` induced by
`Equiv.swap i j : ℕ ≃ ℕ`. -/
noncomputable def lpCountSwapEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ) :
    Lp ℝ p (Measure.count : Measure ℕ) ≃ₗᵢ[ℝ] Lp ℝ p (Measure.count : Measure ℕ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_count_equiv (Equiv.swap i j))
    (measurePreserving_count_equiv (Equiv.swap i j))
    (Filter.Eventually.of_forall fun k ↦ Equiv.swap_apply_self i j k)

@[simp, grind =]
theorem lpCountSwapEquiv_apply_coe (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ)
    (f : Lp ℝ p (Measure.count : Measure ℕ)) (k : ℕ) :
    (lpCountSwapEquiv p i j f : ℕ → ℝ) k = f (Equiv.swap i j k) :=
  Measure.ae_count_iff.mp
    (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_count_equiv (Equiv.swap i j))
      (measurePreserving_count_equiv (Equiv.swap i j))
      (Filter.Eventually.of_forall fun m ↦ Equiv.swap_apply_self i j m) f) k

@[simp]
theorem lpCountSwapEquiv_self_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ)
    (f : Lp ℝ p (Measure.count : Measure ℕ)) :
    lpCountSwapEquiv p i j (lpCountSwapEquiv p i j f) = f :=
  Lp.ext (Measure.ae_count_iff.mpr fun _ ↦ by simp)

private noncomputable def lpCountSymmProj (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ) :
    Lp ℝ p (Measure.count : Measure ℕ) →L[ℝ] Lp ℝ p (Measure.count : Measure ℕ) :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure ℕ)) +
    (lpCountSwapEquiv p i j).toLinearIsometry.toContinuousLinearMap)

private lemma lpCountSymmProj_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ)
    (f : Lp ℝ p (Measure.count : Measure ℕ)) :
    lpCountSymmProj p i j f = (2 : ℝ)⁻¹ • (f + lpCountSwapEquiv p i j f) := by
  simp [lpCountSymmProj]

private def lpCountEqSubmodule (p : ℝ≥0∞) (i j : ℕ) :
    Submodule ℝ (Lp ℝ p (Measure.count : Measure ℕ)) where
  carrier := {f : Lp ℝ p (Measure.count : Measure ℕ) | (f : ℕ → ℝ) i = (f : ℕ → ℝ) j}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change ((f + g : Lp ℝ p _) : ℕ → ℝ) i = ((f + g : Lp ℝ p _) : ℕ → ℝ) j
    rw [lpCount_add_apply, lpCount_add_apply, hf, hg]
  smul_mem' c {f} hf := by
    change ((c • f : Lp ℝ p _) : ℕ → ℝ) i = ((c • f : Lp ℝ p _) : ℕ → ℝ) j
    rw [lpCount_smul_apply, lpCount_smul_apply, hf]

private lemma lpCountSwapEquiv_eq_self_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ)
    (f : Lp ℝ p (Measure.count : Measure ℕ)) :
    lpCountSwapEquiv p i j f = f ↔ (f : ℕ → ℝ) i = (f : ℕ → ℝ) j := by
  refine ⟨fun h ↦ ?_, fun hf ↦ Lp.ext (Measure.ae_count_iff.mpr fun k ↦ ?_)⟩
  · simpa using (congrArg (fun g : Lp ℝ p (Measure.count : Measure ℕ) ↦ (g : ℕ → ℝ) i) h).symm
  · rw [lpCountSwapEquiv_apply_coe]
    rcases eq_or_ne k i with rfl | hki
    · simpa using hf.symm
    · rcases eq_or_ne k j with rfl | hkj
      · simpa using hf
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

private lemma range_lpCountSymmProj (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : ℕ) :
    LinearMap.range (lpCountSymmProj p i j).toLinearMap = lpCountEqSubmodule p i j := by
  ext f; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  change (∃ g, lpCountSymmProj p i j g = f) ↔ (f : ℕ → ℝ) i = (f : ℕ → ℝ) j
  refine ⟨?_, fun hf ↦ ⟨f, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    rw [lpCountSymmProj_apply, lpCount_smul_apply, lpCount_smul_apply, lpCount_add_apply,
      lpCount_add_apply, lpCountSwapEquiv_apply_coe, lpCountSwapEquiv_apply_coe,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  · rw [lpCountSymmProj_apply, (lpCountSwapEquiv_eq_self_iff p i j f).mpr hf, ← two_smul ℝ f,
      smul_smul]; norm_num

/-- Coordinate-swap linear isometric equivalence `U` on `Lp ℝ p (Measure.count : Measure ℕ)`
swapping coordinates `0` and `1`. -/
noncomputable def lpCountSwapU (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (Measure.count : Measure ℕ) ≃ₗᵢ[ℝ] Lp ℝ p (Measure.count : Measure ℕ) :=
  lpCountSwapEquiv p 0 1

/-- Definitional formula for `lpCountSwapU`. -/
theorem lpCountSwapU_def (p : ℝ≥0∞) [Fact (1 ≤ p)] : lpCountSwapU p = lpCountSwapEquiv p 0 1 := by
  rfl

@[simp, grind =]
theorem lpCountSwapU_apply_coe (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (Measure.count : Measure ℕ)) (k : ℕ) :
    (lpCountSwapU p f : ℕ → ℝ) k = f (Equiv.swap 0 1 k) := lpCountSwapEquiv_apply_coe p 0 1 f k

@[simp]
theorem lpCountSwapU_self_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (Measure.count : Measure ℕ)) : lpCountSwapU p (lpCountSwapU p f) = f :=
  lpCountSwapEquiv_self_apply p 0 1 f

/-- Coordinate-swap linear isometric equivalence `V` on `Lp ℝ p (Measure.count : Measure ℕ)`
swapping coordinates `1` and `2`. -/
noncomputable def lpCountSwapV (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (Measure.count : Measure ℕ) ≃ₗᵢ[ℝ] Lp ℝ p (Measure.count : Measure ℕ) :=
  lpCountSwapEquiv p 1 2

/-- Definitional formula for `lpCountSwapV`. -/
theorem lpCountSwapV_def (p : ℝ≥0∞) [Fact (1 ≤ p)] : lpCountSwapV p = lpCountSwapEquiv p 1 2 := by
  rfl

@[simp, grind =]
theorem lpCountSwapV_apply_coe (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (Measure.count : Measure ℕ)) (k : ℕ) :
    (lpCountSwapV p f : ℕ → ℝ) k = f (Equiv.swap 1 2 k) := lpCountSwapEquiv_apply_coe p 1 2 f k

@[simp]
theorem lpCountSwapV_self_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (Measure.count : Measure ℕ)) : lpCountSwapV p (lpCountSwapV p f) = f :=
  lpCountSwapEquiv_self_apply p 1 2 f

/-- Averaging contractive projection `P_U := (2 : ℝ)⁻¹ • (id + U)` on
`Lp ℝ p (Measure.count : Measure ℕ)`. -/
noncomputable def lpCountProjU (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (Measure.count : Measure ℕ) →L[ℝ] Lp ℝ p (Measure.count : Measure ℕ) :=
  lpCountSymmProj p 0 1

/-- Definitional formula for `lpCountProjU`. -/
theorem lpCountProjU_def (p : ℝ≥0∞) [Fact (1 ≤ p)] : lpCountProjU p =
    (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure ℕ)) +
      (lpCountSwapU p).toLinearIsometry.toContinuousLinearMap) := by rfl

@[simp, grind =]
theorem lpCountProjU_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p (Measure.count : Measure ℕ)) :
    lpCountProjU p f = (2 : ℝ)⁻¹ • (f + lpCountSwapU p f) := lpCountSymmProj_apply p 0 1 f

/-- Averaging contractive projection `P_V := (2 : ℝ)⁻¹ • (id + V)` on
`Lp ℝ p (Measure.count : Measure ℕ)`. -/
noncomputable def lpCountProjV (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (Measure.count : Measure ℕ) →L[ℝ] Lp ℝ p (Measure.count : Measure ℕ) :=
  lpCountSymmProj p 1 2

/-- Definitional formula for `lpCountProjV`. -/
theorem lpCountProjV_def (p : ℝ≥0∞) [Fact (1 ≤ p)] : lpCountProjV p =
    (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (Lp ℝ p (Measure.count : Measure ℕ)) +
      (lpCountSwapV p).toLinearIsometry.toContinuousLinearMap) := by rfl

@[simp, grind =]
theorem lpCountProjV_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p (Measure.count : Measure ℕ)) :
    lpCountProjV p f = (2 : ℝ)⁻¹ • (f + lpCountSwapV p f) := lpCountSymmProj_apply p 1 2 f

/-- Unconditional proof (for `1 ≤ p ≤ ∞` under standard Lean axioms) that `P_U`, `id - P_U`,
`P_V`, and `id - P_V` are contractive projections on `Lp ℝ p (Measure.count : Measure ℕ)`. -/
theorem isContractiveProjection_lpCountProjU_and_V_unconditional (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (IsContractiveProjection (lpCountProjU p) ∧
        IsContractiveProjection (.id ℝ _ - lpCountProjU p)) ∧
      (IsContractiveProjection (lpCountProjV p) ∧
        IsContractiveProjection (.id ℝ _ - lpCountProjV p)) := by
  have hU_comp : (lpCountSwapU p).toLinearIsometry.toContinuousLinearMap.comp
      (lpCountSwapU p).toLinearIsometry.toContinuousLinearMap = .id ℝ _ :=
    ContinuousLinearMap.ext fun f ↦ lpCountSwapU_self_apply p f
  have hV_comp : (lpCountSwapV p).toLinearIsometry.toContinuousLinearMap.comp
      (lpCountSwapV p).toLinearIsometry.toContinuousLinearMap = .id ℝ _ :=
    ContinuousLinearMap.ext fun f ↦ lpCountSwapV_self_apply p f
  rw [lpCountProjU_def, lpCountProjV_def]
  obtain ⟨hU1, hU2, _⟩ := isContractiveProjection_and_id_sub_inv_two_smul_id_add hU_comp
    (fun f ↦ (lpCountSwapU p).norm_map f)
  obtain ⟨hV1, hV2, _⟩ := isContractiveProjection_and_id_sub_inv_two_smul_id_add hV_comp
    (fun f ↦ (lpCountSwapV p).norm_map f)
  exact ⟨⟨hU1, hU2⟩, ⟨hV1, hV2⟩⟩

/-- For `1 < p < ∞`, `P_U`, `id - P_U`, `P_V`, and `id - P_V` are contractive projections on
`Lp ℝ p (Measure.count : Measure ℕ)` via the Byrne–Sullivan characterization. -/
theorem isContractiveProjection_lpCountProjU_and_V_by_byrne_sullivan
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (IsContractiveProjection (lpCountProjU p) ∧
        IsContractiveProjection (.id ℝ _ - lpCountProjU p)) ∧
      (IsContractiveProjection (lpCountProjV p) ∧
        IsContractiveProjection (.id ℝ _ - lpCountProjV p)) :=
  ⟨(byrne_sullivan_lp_contractive_projection_iff hp1 hp_top (lpCountProjU p)).mpr
      ⟨lpCountSwapU p, lpCountSwapU_self_apply p, lpCountProjU_apply p⟩,
    (byrne_sullivan_lp_contractive_projection_iff hp1 hp_top (lpCountProjV p)).mpr
      ⟨lpCountSwapV p, lpCountSwapV_self_apply p, lpCountProjV_apply p⟩⟩

/-- Subspace `S_U = {f : Lp ℝ p (Measure.count : Measure ℕ) | f 0 = f 1}`. -/
def lpCountSubspaceU (p : ℝ≥0∞) : Submodule ℝ (Lp ℝ p (Measure.count : Measure ℕ)) :=
  lpCountEqSubmodule p 0 1

@[simp, grind =]
theorem mem_lpCountSubspaceU_iff {p : ℝ≥0∞} {f : Lp ℝ p (Measure.count : Measure ℕ)} :
    f ∈ lpCountSubspaceU p ↔ (f : ℕ → ℝ) 0 = (f : ℕ → ℝ) 1 := Iff.rfl

/-- Carrier set of `lpCountSubspaceU`. -/
theorem coe_lpCountSubspaceU (p : ℝ≥0∞) :
    (lpCountSubspaceU p : Set (Lp ℝ p (Measure.count : Measure ℕ))) =
      {f : Lp ℝ p (Measure.count : Measure ℕ) | (f : ℕ → ℝ) 0 = (f : ℕ → ℝ) 1} := by rfl

/-- Subspace `S_V = {f : Lp ℝ p (Measure.count : Measure ℕ) | f 1 = f 2}`. -/
def lpCountSubspaceV (p : ℝ≥0∞) : Submodule ℝ (Lp ℝ p (Measure.count : Measure ℕ)) :=
  lpCountEqSubmodule p 1 2

@[simp, grind =]
theorem mem_lpCountSubspaceV_iff {p : ℝ≥0∞} {f : Lp ℝ p (Measure.count : Measure ℕ)} :
    f ∈ lpCountSubspaceV p ↔ (f : ℕ → ℝ) 1 = (f : ℕ → ℝ) 2 := Iff.rfl

/-- Carrier set of `lpCountSubspaceV`. -/
theorem coe_lpCountSubspaceV (p : ℝ≥0∞) :
    (lpCountSubspaceV p : Set (Lp ℝ p (Measure.count : Measure ℕ))) =
      {f : Lp ℝ p (Measure.count : Measure ℕ) | (f : ℕ → ℝ) 1 = (f : ℕ → ℝ) 2} := by rfl

/-- Both `S_U` and `S_V` are closed linear subspaces of `Lp ℝ p (Measure.count : Measure ℕ)`. -/
theorem isClosed_lpCountSubspaceU_and_V (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (lpCountSubspaceU p : Set (Lp ℝ p (Measure.count : Measure ℕ))) ∧
      IsClosed (lpCountSubspaceV p : Set (Lp ℝ p (Measure.count : Measure ℕ))) :=
  ⟨isClosed_eq (lpCountEvalCLM p 0).continuous (lpCountEvalCLM p 1).continuous,
    isClosed_eq (lpCountEvalCLM p 1).continuous (lpCountEvalCLM p 2).continuous⟩

/-- Pointwise invariance of `S_U` under `U` and `S_V` under `V`. -/
theorem lpCountSwap_eq_self_iff_mem_subspace (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (Measure.count : Measure ℕ)) :
    (lpCountSwapU p f = f ↔ f ∈ lpCountSubspaceU p) ∧
      (lpCountSwapV p f = f ↔ f ∈ lpCountSubspaceV p) :=
  ⟨lpCountSwapEquiv_eq_self_iff p 0 1 f, lpCountSwapEquiv_eq_self_iff p 1 2 f⟩

/-- Range identities `LinearMap.range P_U = S_U` and `LinearMap.range P_V = S_V`. -/
theorem range_lpCountProjU_and_V (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LinearMap.range (lpCountProjU p).toLinearMap = lpCountSubspaceU p ∧
      LinearMap.range (lpCountProjV p).toLinearMap = lpCountSubspaceV p :=
  ⟨range_lpCountSymmProj p 0 1, range_lpCountSymmProj p 1 2⟩

/-- Intersection identity `((S_U ⊓ S_V : Submodule ℝ _) : Set _) = {f | f 0 = f 1 ∧ f 1 = f 2}`. -/
theorem coe_inf_lpCountSubspaceU_V (p : ℝ≥0∞) :
    ((lpCountSubspaceU p ⊓ lpCountSubspaceV p : Submodule ℝ _) : Set _) =
      {f : Lp ℝ p (Measure.count : Measure ℕ) |
        (f : ℕ → ℝ) 0 = (f : ℕ → ℝ) 1 ∧ (f : ℕ → ℝ) 1 = (f : ℕ → ℝ) 2} := by rfl

/-- Nontriviality of `S_U ⊓ S_V`: nonzero `f ∈ S_U ⊓ S_V` with `f 0 = f 1 = f 2 = 1`. -/
theorem exists_ne_zero_mem_inf_lpCountSubspaceU_V (p : ℝ≥0∞) :
    ∃ f : Lp ℝ p (Measure.count : Measure ℕ), f ≠ 0 ∧ f ∈ lpCountSubspaceU p ⊓ lpCountSubspaceV p ∧
      (f : ℕ → ℝ) 0 = 1 ∧ (f : ℕ → ℝ) 1 = 1 ∧ (f : ℕ → ℝ) 2 = 1 := by
  let A : Set ℕ := ({0, 1, 2} : Set ℕ)
  have hA_lt : (Measure.count : Measure ℕ) A < ∞ := Measure.count_apply_lt_top.mpr (Set.toFinite A)
  have hmem : MemLp (A.indicator fun _ : ℕ ↦ (1 : ℝ)) p (Measure.count : Measure ℕ) :=
    memLp_indicator_const p MeasurableSet.of_discrete.nullMeasurableSet 1 (Or.inr hA_lt.ne)
  let f : Lp ℝ p (Measure.count : Measure ℕ) := hmem.toLp (A.indicator fun _ : ℕ ↦ (1 : ℝ))
  have hf_val : ∀ k : ℕ, (f : ℕ → ℝ) k = A.indicator (fun _ : ℕ ↦ (1 : ℝ)) k :=
    Measure.ae_count_iff.mp (MemLp.coeFn_toLp hmem)
  have hf0 : (f : ℕ → ℝ) 0 = 1 := by rw [hf_val 0]; simp [A]
  have hf1 : (f : ℕ → ℝ) 1 = 1 := by rw [hf_val 1]; simp [A]
  have hf2 : (f : ℕ → ℝ) 2 = 1 := by rw [hf_val 2]; simp [A]
  refine ⟨f, fun h0 ↦ by rw [h0, lpCount_zero_apply] at hf0; norm_num at hf0, ?_, hf0, hf1, hf2⟩
  rw [Submodule.mem_inf, mem_lpCountSubspaceU_iff, mem_lpCountSubspaceV_iff, hf0, hf1, hf2]
  exact ⟨rfl, rfl⟩

/-- For `1 < p < ∞` and any `x₀ : Lp ℝ p (Measure.count : Measure ℕ)`, the alternating iterates
`(lpCountProjV p ∘ lpCountProjU p)^[k] x₀` converge weakly to a unique `x_star` satisfying
`x_star 0 = x_star 1 ∧ x_star 1 = x_star 2`. -/
theorem lpCount_alternating_swap_weak_convergence
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (x₀ : Lp ℝ p (Measure.count : Measure ℕ)) :
    ∃! x_star : Lp ℝ p (Measure.count : Measure ℕ),
      ((x_star : ℕ → ℝ) 0 = (x_star : ℕ → ℝ) 1 ∧ (x_star : ℕ → ℝ) 1 = (x_star : ℕ → ℝ) 2) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (Measure.count : Measure ℕ))
        ((⇑(lpCountProjV p) ∘ ⇑(lpCountProjU p))^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (Measure.count : Measure ℕ)) x_star)) := by
  let S : Fin 2 → Submodule ℝ _ := ![lpCountSubspaceU p, lpCountSubspaceV p]
  let P : Fin 2 → _ →L[ℝ] _ := ![lpCountProjU p, lpCountProjV p]
  obtain ⟨⟨hPU, hPUc⟩, ⟨hPV, hPVc⟩⟩ :=
    isContractiveProjection_lpCountProjU_and_V_by_byrne_sullivan hp1 hp_top
  obtain ⟨hrU, hrV⟩ := range_lpCountProjU_and_V p
  have hcomp : operatorFinComp (fun i x ↦ P i x) = ⇑(lpCountProjV p) ∘ ⇑(lpCountProjU p) := by
    have hfun : (fun i : Fin 2 ↦ (fun x ↦ P i x)) = ![⇑(lpCountProjU p), ⇑(lpCountProjV p)] := by
      ext i x; fin_cases i <;> rfl
    rw [hfun, operatorFinComp_two]
  have hinter_iff : ∀ x : Lp ℝ p (Measure.count : Measure ℕ),
      x ∈ (⋂ i : Fin 2, (S i : Set _)) ↔
        (x : ℕ → ℝ) 0 = (x : ℕ → ℝ) 1 ∧ (x : ℕ → ℝ) 1 = (x : ℕ → ℝ) 2 :=
    fun x ↦ by simp [Fin.forall_fin_two, S]
  have hconv := alternating_contractive_projections_lp (S := S) (P := P) hp1 hp_top
    Nat.zero_lt_two (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption) x₀
  dsimp only at hconv; rw [hcomp] at hconv; simpa only [hinter_iff] using hconv

/-- Unconditional proof of weak convergence for `(lpCountProjV p ∘ lpCountProjU p)^[k] x₀` on
`Lp ℝ p (Measure.count : Measure ℕ)` (`1 < p < ∞`) under standard Lean axioms alone. -/
theorem lpCount_alternating_swap_weak_convergence_unconditional
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (x₀ : Lp ℝ p (Measure.count : Measure ℕ)) :
    ∃! x_star : Lp ℝ p (Measure.count : Measure ℕ),
      ((x_star : ℕ → ℝ) 0 = (x_star : ℕ → ℝ) 1 ∧ (x_star : ℕ → ℝ) 1 = (x_star : ℕ → ℝ) 2) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (Measure.count : Measure ℕ))
        ((⇑(lpCountProjV p) ∘ ⇑(lpCountProjU p))^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (Measure.count : Measure ℕ)) x_star)) := by
  obtain ⟨c, hX⟩ := isRUniformConvex_iff.mp (MeasureTheory.Lp.exists_isRUniformConvex hp1 hp_top)
  have havgU := (isAlphaAveraged_half_of_linearIsometryEquiv (lpCountSwapU p)
    (lpCountProjU_apply p)).1
  have havgV := (isAlphaAveraged_half_of_linearIsometryEquiv (lpCountSwapV p)
    (lpCountProjV_apply p)).1
  obtain ⟨⟨hPU, _⟩, ⟨hPV, _⟩⟩ := isContractiveProjection_lpCountProjU_and_V_unconditional p
  obtain ⟨hrU, hrV⟩ := range_lpCountProjU_and_V p
  have hfixU : Function.fixedPoints (lpCountProjU p) = (lpCountSubspaceU p : Set _) := by
    rw [hPU.fixedPoints_eq_linearMap_range, hrU]
  have hfixV : Function.fixedPoints (lpCountProjV p) = (lpCountSubspaceV p : Set _) := by
    rw [hPV.fixedPoints_eq_linearMap_range, hrV]
  let Ts : Fin 2 → _ → _ := ![⇑(lpCountProjU p), ⇑(lpCountProjV p)]
  have h0_inter : (0 : Lp ℝ p (Measure.count : Measure ℕ)) ∈
      ⋂ i : Fin 2, Function.fixedPoints (Ts i) := Set.mem_iInter.mpr fun i ↦ by
    fin_cases i
    · change (0 : Lp ℝ p _) ∈ Function.fixedPoints (lpCountProjU p)
      rw [hfixU]; exact (lpCountSubspaceU p).zero_mem
    · change (0 : Lp ℝ p _) ∈ Function.fixedPoints (lpCountProjV p)
      rw [hfixV]; exact (lpCountSubspaceV p).zero_mem
  have hquasi_i : ∀ i : Fin 2,
      IsQuasiAlphaFirmlyNonexpansive (max 2 p.toReal) c (1 / 2) (Ts i) := fun i ↦ by
    fin_cases i
    · exact (havgU.isAlphaFirmlyNonexpansive hX).isQuasiAlphaFirmlyNonexpansive
        ⟨0, Set.mem_iInter.mp h0_inter 0⟩
    · exact (havgV.isAlphaFirmlyNonexpansive hX).isQuasiAlphaFirmlyNonexpansive
        ⟨0, Set.mem_iInter.mp h0_inter 1⟩
  have hquasi_comp :=
    isQuasiAlphaFirmlyNonexpansive_operatorFinComp Nat.zero_lt_two hX hquasi_i ⟨0, h0_inter⟩
  have hfix_eq := fixedPoints_operatorFinComp_eq_iInter hX hquasi_i ⟨0, h0_inter⟩
  have hlip_comp : LipschitzWith 1 (operatorFinComp Ts) :=
    lipschitzWith_one_operatorFinComp fun i ↦ by
      fin_cases i <;> [exact hPU.lipschitzWith_one; exact hPV.lipschitzWith_one]
  rw [operatorFinComp_two] at hquasi_comp hfix_eq hlip_comp
  have hfix_iff : ∀ x : Lp ℝ p (Measure.count : Measure ℕ),
      x ∈ Function.fixedPoints (⇑(lpCountProjV p) ∘ ⇑(lpCountProjU p)) ↔
        (x : ℕ → ℝ) 0 = (x : ℕ → ℝ) 1 ∧ (x : ℕ → ℝ) 1 = (x : ℕ → ℝ) 2 := fun x ↦ by
    rw [hfix_eq, Set.mem_iInter, Fin.forall_fin_two]
    change x ∈ Function.fixedPoints (lpCountProjU p) ∧
      x ∈ Function.fixedPoints (lpCountProjV p) ↔ _
    rw [hfixU, hfixV, SetLike.mem_coe, SetLike.mem_coe, mem_lpCountSubspaceU_iff,
      mem_lpCountSubspaceV_iff]
  have : HasFrechetDiffNorm (Lp ℝ p (Measure.count : Measure ℕ)) :=
    MeasureTheory.Lp.hasFrechetDiffNorm hp1 hp_top
  simpa only [hfix_iff] using
    hquasi_comp.existsUnique_fixedPoint_tendsto_toWeakSpace hX hlip_comp x₀

end LpCountSwapExample

/-! ### Method of averaged contractive projections in $L^p$ -/

section AveragedContractiveProjections

/-- Set-indexed averaged contractive projections on `Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite `μ`):
if `(⋂ i, S i).Nonempty`, `P i` and `id - P i` are contractive projections with
`Set.range (P i) = S i`, `∀ i, 0 < w i`, and `∑ i, w i = 1`, then `P_avg^[k] x₀` converges weakly
to a unique `x_star ∈ ⋂ i, S i`. -/
theorem averaged_contractive_projections_lp_sets
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {n : ℕ} {S : Fin n → Set (Lp ℝ p μ)}
    (hS_nonempty : (⋂ i, S i).Nonempty) {P : Fin n → Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hP : ∀ i, IsContractiveProjection (P i))
    (hPc : ∀ i, IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P i))
    (hrange : ∀ i, Set.range (P i) = S i)
    {w : Fin n → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (x₀ : Lp ℝ p μ) :
    let P_avg : Lp ℝ p μ → Lp ℝ p μ := operatorConvComb Finset.univ w (fun i x ↦ P i x)
    ∃! x_star : Lp ℝ p μ, x_star ∈ (⋂ i, S i) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) (P_avg^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x_star)) := by
  intro P_avg
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hw_sum
  have hw_le_one : ∀ i : Fin n, w i ≤ 1 := fun i ↦ by
    rw [← hw_sum]; exact Finset.single_le_sum (fun j _ ↦ (hw_pos j).le) (Finset.mem_univ i)
  have hw_Icc : ∀ i : Fin n, w i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨(hw_pos i).le, hw_le_one i⟩
  have hw_Ioc : ∀ i : Fin n, w i ∈ Set.Ioc (0 : ℝ) 1 := fun i ↦ ⟨hw_pos i, hw_le_one i⟩
  have hfix_i : ∀ i, Function.fixedPoints (fun x ↦ P i x) = S i := fun i ↦ by
    rw [(hP i).fixedPoints_eq_range, hrange i]
  obtain ⟨y₀, hy₀⟩ : (⋂ i, Function.fixedPoints (fun x ↦ P i x)).Nonempty := by
    convert hS_nonempty using 1; exact Set.iInter_congr hfix_i
  obtain ⟨c, hX⟩ := isRUniformConvex_iff.mp (MeasureTheory.Lp.exists_isRUniformConvex hp1 hp_top)
  have havg_i : ∀ i, IsAlphaAveraged (1 / 2) (fun x ↦ P i x) := fun i ↦
    (isAlphaAveraged_half_of_lp_contractiveProjection hp1 hp_top (hP i) (hPc i)).1
  have hquasi_i : ∀ i, IsQuasiAlphaFirmlyNonexpansive (max 2 p.toReal) c (1 / 2) (fun x ↦ P i x) :=
    fun i ↦ ((havg_i i).isAlphaFirmlyNonexpansive hX).isQuasiAlphaFirmlyNonexpansive
      ⟨y₀, Set.mem_iInter.mp hy₀ i⟩
  have hquasi_avg :=
    isQuasiAlphaFirmlyNonexpansive_operatorConvComb hn hX hquasi_i hw_Icc hw_sum ⟨y₀, hy₀⟩
  have hfix_avg : Function.fixedPoints P_avg = ⋂ i, S i := by
    rw [fixedPoints_operatorConvComb_eq_iInter hX hquasi_i hw_Ioc hw_sum ⟨y₀, hy₀⟩]
    exact Set.iInter_congr hfix_i
  have hlip_avg : LipschitzWith 1 P_avg :=
    (isAlphaAveraged_operatorConvComb havg_i hw_Icc hw_sum).lipschitzWith_one
  have : HasFrechetDiffNorm (Lp ℝ p μ) := MeasureTheory.Lp.hasFrechetDiffNorm hp1 hp_top
  simpa only [hfix_avg] using
    hquasi_avg.existsUnique_fixedPoint_tendsto_toWeakSpace hX hlip_avg x₀

/-- Submodule-indexed averaged contractive projections on `Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite
`μ`) with positive convex weights `∀ i, 0 < w i` and `∑ i, w i = 1`. -/
theorem averaged_contractive_projections_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {n : ℕ} {S : Fin n → Submodule ℝ (Lp ℝ p μ)}
    {P : Fin n → Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hP : ∀ i, IsContractiveProjection (P i))
    (hPc : ∀ i, IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P i))
    (hrange : ∀ i, LinearMap.range (P i).toLinearMap = S i)
    {w : Fin n → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (x₀ : Lp ℝ p μ) :
    let P_avg : Lp ℝ p μ → Lp ℝ p μ := operatorConvComb Finset.univ w (fun i x ↦ P i x)
    ∃! x_star : Lp ℝ p μ, x_star ∈ (⋂ i, (S i : Set (Lp ℝ p μ))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) (P_avg^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x_star)) :=
  averaged_contractive_projections_lp_sets hp1 hp_top
    ⟨0, Set.mem_iInter.mpr fun i ↦ (S i).zero_mem⟩ hP hPc
    (fun i ↦ by rw [← hrange i]; rfl) hw_pos hw_sum x₀

/-- Submodule-indexed averaged contractive projections on `Lp ℝ p μ` (`1 < p < ∞`, $\sigma$-finite
`μ`) with weights `∀ i, w i ∈ Set.Ioo 0 1` and `∑ i, w i = 1`. -/
theorem averaged_contractive_projections_lp_Ioo
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {n : ℕ} {S : Fin n → Submodule ℝ (Lp ℝ p μ)}
    {P : Fin n → Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hP : ∀ i, IsContractiveProjection (P i))
    (hPc : ∀ i, IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P i))
    (hrange : ∀ i, LinearMap.range (P i).toLinearMap = S i)
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ Set.Ioo (0 : ℝ) 1) (hw_sum : ∑ i, w i = 1) (x₀ : Lp ℝ p μ) :
    let P_avg : Lp ℝ p μ → Lp ℝ p μ := operatorConvComb Finset.univ w (fun i x ↦ P i x)
    ∃! x_star : Lp ℝ p μ, x_star ∈ (⋂ i, (S i : Set (Lp ℝ p μ))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) (P_avg^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x_star)) :=
  averaged_contractive_projections_lp hp1 hp_top hP hPc hrange (fun i ↦ (hw i).1) hw_sum x₀

/-- Probability-space specialization `[IsProbabilityMeasure μ]` of submodule-indexed averaged
contractive projections on `Lp ℝ p μ` (`1 < p < ∞`). -/
theorem averaged_contractive_projections_lp_prob
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {n : ℕ} {S : Fin n → Submodule ℝ (Lp ℝ p μ)}
    {P : Fin n → Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hP : ∀ i, IsContractiveProjection (P i))
    (hPc : ∀ i, IsContractiveProjection (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - P i))
    (hrange : ∀ i, LinearMap.range (P i).toLinearMap = S i)
    {w : Fin n → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (x₀ : Lp ℝ p μ) :
    let P_avg : Lp ℝ p μ → Lp ℝ p μ := operatorConvComb Finset.univ w (fun i x ↦ P i x)
    ∃! x_star : Lp ℝ p μ, x_star ∈ (⋂ i, (S i : Set (Lp ℝ p μ))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p μ) (P_avg^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x_star)) :=
  averaged_contractive_projections_lp hp1 hp_top hP hPc hrange hw_pos hw_sum x₀

end AveragedContractiveProjections

end Papers.arxiv_2104_05304
