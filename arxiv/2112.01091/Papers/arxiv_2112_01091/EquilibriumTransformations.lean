module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01091.QuasiPotential
public import Papers.arxiv_2112_01091.ClausiusInequality

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transformation Along Equilibrium States: Infinite-Horizon Work

This module formalizes the first part of Section 5 (`\label{sec4}`, lines 1099–1182) of Angèle
Bouley and Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak
contact with boundary reservoirs* (`arXiv:2112.01091v2`), all proved under standard Lean axioms:

1. **Infinite-horizon work, repaired `\eqref{11}`, and strict irreversibility** (`totalWork`,
   `tendsto_workFunctional_totalWork`, `IsEquilibriumState.bulk_dissipation_eq_zero`,
   `IsEquilibriumState.bdTaylorFunctional_eq_zero_frontier`,
   `totalWork_eq_freeEnergy_diff_add_dissipation`, `totalWork_ge_freeEnergy_diff`,
   `totalWork_gt_freeEnergy_diff_of_bulk_pos`, `totalWork_gt_freeEnergy_diff_of_boundary_pos`):
   the infinite-time work functional $W(\lambda(\cdot), E(\cdot), \bar\rho_0)$, vanishing of bulk
   and boundary dissipation rates at equilibrium, the exact infinite-horizon work-dissipation
   balance, the Clausius inequality $W \ge F(\bar\rho_1) - F(\bar\rho_0)$, and strict inequality
   under non-zero bulk or boundary dissipation.
2. **Concrete 1D diffusive medium and sign counterexample** (`modelOneD`,
   `modelOneD_isDiffusiveMedium`, `modelOneD_isEquilibriumBoundary`,
   `modelOneD_hasQuadraticBoundaryTaylor`, `totalWork_printed_minus_sign_counterexample`): a smooth
   one-dimensional nearest-neighbor jump / unit-mobility diffusive medium on $(0, 1)$ refuting the
   printed minus sign before the boundary dissipation integral in `\eqref{11}`.

Quasi-static equilibrium transformations (`\eqref{12}`), excess work (`\eqref{exwork}`), and the
relaxation-path quasi-potential identity (`\eqref{exw=qp}`) are formalized in
`Papers.arxiv_2112_01091.EquilibriumExcessWork`.

## Main declarations

* `Papers.arxiv_2112_01091.totalWork`,
  `Papers.arxiv_2112_01091.tendsto_workFunctional_totalWork`,
  `Papers.arxiv_2112_01091.integrableOn_instantaneousPower_Ici`.
* `Papers.arxiv_2112_01091.IsEquilibriumState.bulk_dissipation_eq_zero`,
  `Papers.arxiv_2112_01091.IsEquilibriumState.bdTaylorFunctional_eq_zero_frontier`.
* `Papers.arxiv_2112_01091.totalWork_eq_freeEnergy_diff_add_dissipation`,
  `Papers.arxiv_2112_01091.totalWork_ge_freeEnergy_diff`,
  `Papers.arxiv_2112_01091.totalWork_gt_freeEnergy_diff_of_bulk_pos`,
  `Papers.arxiv_2112_01091.totalWork_gt_freeEnergy_diff_of_boundary_pos`.
* `Papers.arxiv_2112_01091.modelOneD`,
  `Papers.arxiv_2112_01091.modelOneD_isDiffusiveMedium`,
  `Papers.arxiv_2112_01091.modelOneD_isEquilibriumBoundary`,
  `Papers.arxiv_2112_01091.modelOneD_hasQuadraticBoundaryTaylor`,
  `Papers.arxiv_2112_01091.totalWork_printed_minus_sign_counterexample`.

## Source correspondence

* `main.tex`, Section 5 (`\label{sec4}`, lines 1099–1182):
  - `\eqref{bl02-bis}` and equilibrium vanishing (lines 1107–1141) —
    `IsEquilibriumState.bulk_dissipation_eq_zero`,
    `IsEquilibriumState.bdTaylorFunctional_eq_zero_frontier`.
  - `\eqref{11}` and infinite-horizon work-dissipation balance (lines 1142–1172) — `totalWork`,
    `tendsto_workFunctional_totalWork`, `integrableOn_instantaneousPower_Ici`,
    `totalWork_eq_freeEnergy_diff_add_dissipation`, `totalWork_ge_freeEnergy_diff`.
  - Strict inequality for irreversible protocols (lines 1173–1182) —
    `totalWork_gt_freeEnergy_diff_of_bulk_pos`, `totalWork_gt_freeEnergy_diff_of_boundary_pos`.

## Formalization Notes

* `arXiv:2112.01091v2`, Section 5, equation `\eqref{11}` (`main.tex` line 1150): the boundary
  dissipation integral is printed with a leading minus sign
  `-\int_0^\infty dt \int_{\partial\Omega} \mathfrak{A}_{\lambda(t)}(u(t), f'(u(t)) - \lambda(t))`
  rather than a plus sign `+`, whereas passing to the $T \to \infty$ limit in `\eqref{04}` and the
  subsequent formulas in lines 1197–1200 and `\eqref{exwork}` require `+`. Because
  $\mathfrak{A}_{\lambda(t)} \ge 0$, the printed minus sign fails on smooth equilibrium
  protocols with strictly positive boundary dissipation; see
  `totalWork_printed_minus_sign_counterexample` for a concrete 1D counterexample and
  `totalWork_eq_freeEnergy_diff_add_dissipation` for the `+` identity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2112_01091

/-! ### 1. Infinite-Horizon Work, Work-Dissipation Identity, and Strict Inequality -/

section InfiniteHorizonWork

variable {d : ℕ}

private lemma tendsto_setIntegral_Icc_atTop {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ici 0)) :
    Tendsto (fun T ↦ ∫ t in Set.Icc 0 T, f t) atTop (𝓝 (∫ t in Set.Ici 0, f t)) := by
  have hdom : Tendsto (fun T : ℝ ↦ ∫ t in Set.Ici 0, (Set.Icc 0 T).indicator f t)
      atTop (𝓝 (∫ t in Set.Ici 0, f t)) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
      (Filter.Eventually.of_forall fun T ↦ hf.aestronglyMeasurable.indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun T ↦
        Filter.Eventually.of_forall fun t ↦ norm_indicator_le_norm_self f t)
      hf.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop t] with T hT
        exact (indicator_of_mem (mem_Icc.mpr ⟨ht, hT⟩) f).symm)
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr Icc_subset_Ici_self]

private lemma setIntegral_Ici_pos_of_continuousAt_pos {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ici 0)) (hg_nn : ∀ t ∈ Set.Ici 0, 0 ≤ g t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hg_cont : ContinuousAt g t₀) (hg_pos : 0 < g t₀) :
    0 < ∫ t in Set.Ici 0, g t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont (g t₀ / 2) (half_pos hg_pos)
  let r : ℝ := min (δ / 2) (t₀ / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos ht₀)
  have hsub : Set.Icc (t₀ - r) (t₀ + r) ⊆ Set.Ici 0 := fun t ht ↦ by
    have : r ≤ t₀ / 2 := min_le_right _ _; change 0 ≤ t; linarith [ht.1]
  have hlow : ∀ t ∈ Set.Icc (t₀ - r) (t₀ + r), g t₀ / 2 ≤ g t := fun t ht ↦ by
    have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hlt := hball (x := t)
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [Real.dist_eq, abs_lt] at hlt; linarith [hlt.1]
  have hle1 := setIntegral_mono_on
    (integrableOn_const (C := g t₀ / 2) (hs := measure_Icc_lt_top.ne))
    (hg_int.mono_set hsub) measurableSet_Icc hlow
  have hle2 := setIntegral_mono_set hg_int ((ae_restrict_mem measurableSet_Ici).mono hg_nn)
    (Filter.Eventually.of_forall hsub)
  have hconst : (∫ _ in Set.Icc (t₀ - r) (t₀ + r), g t₀ / 2) = r * g t₀ := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  linarith [mul_pos hr hg_pos]

private lemma ae_mem_frontier_surface (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, y ∈ frontier Ω := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  exact ae_restrict_mem isClosed_frontier.measurableSet

private lemma bulk_dissipation_nonneg_time {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_maps : ∀ t ∈ Set.Ici 0, MapsTo (u t) U M.densityRange) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    0 ≤ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ :=
  setIntegral_nonneg hM.isBoundedLipschitzDomain.isOpen.measurableSet fun _ hx ↦
    inner_mobility_inv_self_nonneg hM (hu_maps t ht (hΩU (subset_closure hx))) _

private lemma bd_dissipation_nonneg_time {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    (hbd : IsEquilibriumBoundary M) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩU : closure M.domain ⊆ U) {lam u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_maps : ∀ t ∈ Set.Ici 0, MapsTo (u t) U M.densityRange)
    (hlam_maps : ∀ t ∈ Set.Ici 0, MapsTo (lam t) (frontier M.domain) M.potentialRange)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    0 ≤ ∫ y, bdTaylorFunctional M y (lam t y) (u t y) (freeEnergyDeriv M (u t y) - lam t y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain :=
  integral_nonneg_of_ae ((ae_mem_frontier_surface M.domain).mono fun y hy ↦
    bdTaylorFunctional_freeEnergyDeriv_sub_nonneg hM hbd y (hlam_maps t ht hy)
      (hu_maps t ht (hΩU (frontier_subset_closure hy))))

/-- Infinite-horizon work `W(λ(·), E(·), u) = ∫_0^∞ instantaneousPower(λ(t), E(t), u(t)) dt`
exchanged between the diffusive medium and the external reservoirs and bulk driving field on
`[0, ∞)`. -/
def totalWork (M : DiffusiveMedium d) (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ t in Set.Ici 0, instantaneousPower M (lam t) (E t) (u t)

/-- Definitional expansion of `totalWork`. -/
theorem totalWork_def (M : DiffusiveMedium d) (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    totalWork M lam E u = ∫ t in Set.Ici 0, instantaneousPower M (lam t) (E t) (u t) := by
  rfl

/-- As `T → +∞`, the finite-horizon work `workFunctional M lam E T u` converges to `totalWork`
whenever the instantaneous power is integrable on `[0, ∞)`. -/
theorem tendsto_workFunctional_totalWork (M : DiffusiveMedium d)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hp_int : IntegrableOn (fun t ↦ instantaneousPower M (lam t) (E t) (u t)) (Set.Ici 0)) :
    Tendsto (fun T ↦ workFunctional M lam E T u) atTop (𝓝 (totalWork M lam E u)) := by
  simp_rw [workFunctional_def, totalWork_def]; exact tendsto_setIntegral_Icc_atTop hp_int

/-- At an equilibrium state `(E, lam, rhoBar)`, the bulk dissipation integrand
`⟪J_E(rhoBar)(x), σ(rhoBar(x))⁻¹ J_E(rhoBar)(x)⟫` vanishes for every `x ∈ M.domain`. -/
theorem IsEquilibriumState.bulk_dissipation_eq_zero {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : IsEquilibriumState M E lam rhoBar) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.domain) :
    ⟪current M E rhoBar x,
      Matrix.toEuclideanLin (M.mobility (rhoBar x))⁻¹ (current M E rhoBar x)⟫_ℝ = 0 := by
  rw [heq.current_eq_zero_domain hx, map_zero, inner_zero_left]

/-- At an equilibrium state `(E, lam, rhoBar)`, the boundary dissipation integrand
`𝔄_λ(y, rhoBar(y), f'(rhoBar(y)) - λ(y))` vanishes on `∂Ω`. -/
theorem IsEquilibriumState.bdTaylorFunctional_eq_zero_frontier {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : IsEquilibriumState M E lam rhoBar) (hM : IsDiffusiveMedium M)
    (hbd : IsEquilibriumBoundary M) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier M.domain)
    (hl : lam y ∈ M.potentialRange) (hr : rhoBar y ∈ M.densityRange) :
    bdTaylorFunctional M y (lam y) (rhoBar y) (freeEnergyDeriv M (rhoBar y) - lam y) = 0 := by
  rw [heq.freeEnergyDeriv_eq_lam_frontier hM hbd hy hl hr, sub_self, bdTaylorFunctional_zero]

/-- Integrability of `instantaneousPower` on `[0, ∞)` from integrability of the free-energy time
derivative, bulk dissipation rate, and boundary dissipation rate along a hydrodynamic solution. -/
theorem integrableOn_instantaneousPower_Ici {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sol : SolvesHydrodynamicEq M E lam (Set.Ici 0) u)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Ici 0, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hf_int : IntegrableOn (fun t ↦ ∫ x in M.domain,
      freeEnergyDeriv M (u t x) * (-divergence (current M (E t) (u t)) x)) (Set.Ici 0))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
      (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Ici 0)) :
    IntegrableOn (fun t ↦ instantaneousPower M (lam t) (E t) (u t)) (Set.Ici 0) :=
  ((hf_int.add hb_int).add hbd_int).congr_fun (fun t ht ↦
    (instantaneousPower_eq_dissipation_of_solvesHydrodynamicEq hM hbd hU hΩU hu_sol ht
      (hu_reg t ht).1 (hu_reg t ht).2 (hE_reg t ht) (hlam_reg t ht).1 (hlam_reg t ht).2).symm)
    measurableSet_Ici

/-- Infinite-horizon work-dissipation identity: passing to the `T → +∞` limit in
`workFunctional_eq_freeEnergy_diff_add_dissipation` along a solution `u` of
`SolvesHydrodynamicEq M E lam (Set.Ici 0) u` with `u 0 = rhoBar₀` and
`freeEnergyFunctional M (u T) → freeEnergyFunctional M rhoBar₁` yields
`W = F(rhoBar₁) - F(rhoBar₀) + ∫_0^∞ ∫_Ω j · σ(u)⁻¹ j dx dt + ∫_0^∞ ∫_{∂Ω} 𝔄_λ dS dt`
with `+` before both dissipation integrals. -/
theorem totalWork_eq_freeEnergy_diff_add_dissipation {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar₀ rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_init : u 0 = rhoBar₀) (hu_sol : SolvesHydrodynamicEq M E lam (Set.Ici 0) u)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Ici 0, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hdom : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C)
    (hF_lim : Tendsto (fun T ↦ freeEnergyFunctional M (u T)) atTop
      (𝓝 (freeEnergyFunctional M rhoBar₁)))
    (hp_int : IntegrableOn (fun t ↦ instantaneousPower M (lam t) (E t) (u t)) (Set.Ici 0))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
      (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Ici 0)) :
    totalWork M lam E u =
      freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀ +
        (∫ t in Set.Ici 0, ∫ x in M.domain, ⟪current M (E t) (u t) x,
          Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) +
        ∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
          (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  have h_lhs := tendsto_workFunctional_totalWork M lam E u hp_int
  have h_rhs := ((hF_lim.sub_const (freeEnergyFunctional M rhoBar₀)).add
    (tendsto_setIntegral_Icc_atTop hb_int)).add (tendsto_setIntegral_Icc_atTop hbd_int)
  refine tendsto_nhds_unique (h_lhs.congr' ?_) h_rhs
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hu_sol_T : SolvesHydrodynamicEq M E lam (Set.Icc 0 T) u := by
    rw [solvesHydrodynamicEq_iff]
    exact ⟨fun t ht ↦ (solvesHydrodynamicEq_iff.mp hu_sol).1 t (Icc_subset_Ici_self ht),
      fun t ht ↦ (solvesHydrodynamicEq_iff.mp hu_sol).2 t (Icc_subset_Ici_self ht)⟩
  exact workFunctional_eq_freeEnergy_diff_add_dissipation hM hbd hU hΩU hT hu_init hu_sol_T
    (fun t ht ↦ hu_reg t (Icc_subset_Ici_self ht)) (fun t ht ↦ hE_reg t (Icc_subset_Ici_self ht))
    (fun t ht ↦ hlam_reg t (Icc_subset_Ici_self ht)) (hdom T hT)
    (hb_int.mono_set Icc_subset_Ici_self) (hbd_int.mono_set Icc_subset_Ici_self)

/-- Infinite-horizon Clausius inequality: along any smooth infinite-horizon hydrodynamic
transformation with `F(u(T)) → F(rhoBar₁)` as `T → +∞`,
`F(rhoBar₁) - F(rhoBar₀) ≤ totalWork M lam E u`. -/
theorem totalWork_ge_freeEnergy_diff {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar₀ rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_init : u 0 = rhoBar₀) (hu_sol : SolvesHydrodynamicEq M E lam (Set.Ici 0) u)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Ici 0, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hdom : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C)
    (hF_lim : Tendsto (fun T ↦ freeEnergyFunctional M (u T)) atTop
      (𝓝 (freeEnergyFunctional M rhoBar₁)))
    (hp_int : IntegrableOn (fun t ↦ instantaneousPower M (lam t) (E t) (u t)) (Set.Ici 0))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
      (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Ici 0)) :
    freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀ ≤ totalWork M lam E u := by
  rw [totalWork_eq_freeEnergy_diff_add_dissipation hM hbd hU hΩU hu_init hu_sol hu_reg hE_reg
    hlam_reg hdom hF_lim hp_int hb_int hbd_int]
  have h1 := setIntegral_nonneg (μ := volume) measurableSet_Ici fun t ht ↦
    bulk_dissipation_nonneg_time hM hΩU (E := E) (fun s hs ↦ (hu_reg s hs).2) ht
  have h2 := setIntegral_nonneg (μ := volume) measurableSet_Ici fun t ht ↦
    bd_dissipation_nonneg_time hM hbd hΩU (fun s hs ↦ (hu_reg s hs).2)
      (fun s hs ↦ (hlam_reg s hs).2) ht
  linarith

/-- Strict infinite-horizon Clausius inequality from bulk dissipation: whenever the spatial bulk
dissipation rate is continuous and strictly positive at some `t₀ > 0`,
`F(rhoBar₁) - F(rhoBar₀) < totalWork M lam E u`. -/
theorem totalWork_gt_freeEnergy_diff_of_bulk_pos {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar₀ rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_init : u 0 = rhoBar₀) (hu_sol : SolvesHydrodynamicEq M E lam (Set.Ici 0) u)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Ici 0, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hdom : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C)
    (hF_lim : Tendsto (fun T ↦ freeEnergyFunctional M (u T)) atTop
      (𝓝 (freeEnergyFunctional M rhoBar₁)))
    (hp_int : IntegrableOn (fun t ↦ instantaneousPower M (lam t) (E t) (u t)) (Set.Ici 0))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
      (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Ici 0))
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hb_cont : ContinuousAt (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) t₀)
    (hb_pos : 0 < ∫ x in M.domain, ⟪current M (E t₀) (u t₀) x,
      Matrix.toEuclideanLin (M.mobility (u t₀ x))⁻¹ (current M (E t₀) (u t₀) x)⟫_ℝ) :
    freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀ < totalWork M lam E u := by
  rw [totalWork_eq_freeEnergy_diff_add_dissipation hM hbd hU hΩU hu_init hu_sol hu_reg hE_reg
    hlam_reg hdom hF_lim hp_int hb_int hbd_int]
  have h1 := setIntegral_Ici_pos_of_continuousAt_pos hb_int
    (fun t ht ↦ bulk_dissipation_nonneg_time hM hΩU (E := E) (fun s hs ↦ (hu_reg s hs).2) ht)
    ht₀ hb_cont hb_pos
  have h2 := setIntegral_nonneg (μ := volume) measurableSet_Ici fun t ht ↦
    bd_dissipation_nonneg_time hM hbd hΩU (fun s hs ↦ (hu_reg s hs).2)
      (fun s hs ↦ (hlam_reg s hs).2) ht
  linarith

/-- Strict infinite-horizon Clausius inequality from boundary dissipation: whenever the boundary
dissipation rate is continuous and strictly positive at some `t₀ > 0`,
`F(rhoBar₁) - F(rhoBar₀) < totalWork M lam E u`. -/
theorem totalWork_gt_freeEnergy_diff_of_boundary_pos {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar₀ rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_init : u 0 = rhoBar₀) (hu_sol : SolvesHydrodynamicEq M E lam (Set.Ici 0) u)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hE_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 1 (E t) U)
    (hlam_reg : ∀ t ∈ Set.Ici 0, ContinuousOn (lam t) (frontier M.domain) ∧
      MapsTo (lam t) (frontier M.domain) M.potentialRange)
    (hdom : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u t x) * divergence (current M (E t) (u t)) x| ≤ C)
    (hF_lim : Tendsto (fun T ↦ freeEnergyFunctional M (u T)) atTop
      (𝓝 (freeEnergyFunctional M rhoBar₁)))
    (hp_int : IntegrableOn (fun t ↦ instantaneousPower M (lam t) (E t) (u t)) (Set.Ici 0))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
      (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Ici 0))
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hbd_cont : ContinuousAt (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
      (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) t₀)
    (hbd_pos : 0 < ∫ y, bdTaylorFunctional M y (lam t₀ y) (u t₀ y)
      (freeEnergyDeriv M (u t₀ y) - lam t₀ y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) :
    freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀ < totalWork M lam E u := by
  rw [totalWork_eq_freeEnergy_diff_add_dissipation hM hbd hU hΩU hu_init hu_sol hu_reg hE_reg
    hlam_reg hdom hF_lim hp_int hb_int hbd_int]
  have h1 := setIntegral_nonneg (μ := volume) measurableSet_Ici fun t ht ↦
    bulk_dissipation_nonneg_time hM hΩU (E := E) (fun s hs ↦ (hu_reg s hs).2) ht
  have h2 := setIntegral_Ici_pos_of_continuousAt_pos hbd_int
    (fun t ht ↦ bd_dissipation_nonneg_time hM hbd hΩU (fun s hs ↦ (hu_reg s hs).2)
      (fun s hs ↦ (hlam_reg s hs).2) ht) ht₀ hbd_cont hbd_pos
  linarith

end InfiniteHorizonWork

/-! ### 2. Concrete 1D Diffusive Medium and Boundary-Sign Counterexample -/

section CounterexampleOneD

/-- Canonical one-dimensional diffusive medium on `(0, 1)` with unit diffusivity, unit mobility,
quadratic free energy `f(r) = r^2 / 2`, and nearest-neighbor exponential jump rates
`e^l δ_1 + e^r δ_{-1}`. -/
def modelOneD : DiffusiveMedium 1 where
  domain := MeasureTheory.euclideanInterval 0 1
  densityRange := Set.univ
  potentialRange := Set.univ
  kappa := fun _ ↦ 1
  diffusivity := fun _ ↦ 1
  mobility := fun _ ↦ 1
  freeEnergy := fun r ↦ r ^ 2 / 2
  bdJumpMeasure := fun l r ↦
    ENNReal.ofReal (Real.exp l) • Measure.dirac 1 +
      ENNReal.ofReal (Real.exp r) • Measure.dirac (-1)

/-- Definitional expansion of `modelOneD`. -/
theorem modelOneD_def :
    modelOneD =
      { domain := MeasureTheory.euclideanInterval 0 1
        densityRange := Set.univ
        potentialRange := Set.univ
        kappa := fun _ ↦ 1
        diffusivity := fun _ ↦ 1
        mobility := fun _ ↦ 1
        freeEnergy := fun r ↦ r ^ 2 / 2
        bdJumpMeasure := fun l r ↦
          ENNReal.ofReal (Real.exp l) • Measure.dirac 1 +
            ENNReal.ofReal (Real.exp r) • Measure.dirac (-1) } := by
  rfl

@[simp, grind =]
theorem modelOneD_domain : modelOneD.domain = MeasureTheory.euclideanInterval 0 1 := by
  rw [modelOneD_def]

@[simp, grind =]
theorem modelOneD_densityRange : modelOneD.densityRange = Set.univ := by
  rw [modelOneD_def]

@[simp, grind =]
theorem modelOneD_potentialRange : modelOneD.potentialRange = Set.univ := by
  rw [modelOneD_def]

@[simp, grind =]
theorem modelOneD_kappa (x : EuclideanSpace ℝ (Fin 1)) : modelOneD.kappa x = 1 := by
  rw [modelOneD_def]

@[simp, grind =]
theorem modelOneD_diffusivity (r : ℝ) : modelOneD.diffusivity r = 1 := by
  rw [modelOneD_def]

@[simp, grind =]
theorem modelOneD_mobility (r : ℝ) : modelOneD.mobility r = 1 := by
  rw [modelOneD_def]

@[simp, grind =]
theorem modelOneD_freeEnergy (r : ℝ) : modelOneD.freeEnergy r = r ^ 2 / 2 := by
  rw [modelOneD_def]

/-- First derivative `f'(r) = r` of the free energy of `modelOneD`. -/
theorem modelOneD_freeEnergyDeriv (r : ℝ) : freeEnergyDeriv modelOneD r = r := by
  rw [freeEnergyDeriv_def]
  exact (by convert (hasDerivAt_pow 2 r).div_const 2 using 1; ring :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) r r).deriv

private lemma modelOneD_freeEnergySecondDeriv (r : ℝ) :
    freeEnergySecondDeriv modelOneD r = 1 := by
  rw [freeEnergySecondDeriv_def]
  have hfe : deriv modelOneD.freeEnergy = id := funext fun s ↦ by
    rw [← freeEnergyDeriv_def, modelOneD_freeEnergyDeriv]; rfl
  rw [hfe]; exact (hasDerivAt_id r).deriv

private lemma modelOneD_integrable_exp (l r q : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (q * x)) (modelOneD.bdJumpMeasure l r) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma modelOneD_bdMoment (l r p : ℝ) :
    bdMoment modelOneD l r p =
      Real.exp l * (Real.exp p - 1) + Real.exp r * (Real.exp (-p) - 1) :=
  bdMoment_dirac_pair modelOneD l r p (Real.exp l) (Real.exp r)
    (Real.exp_pos l).le (Real.exp_pos r).le rfl

/-- Boundary moment derivative `(ℳ^{bd}_{l, r})'(0) = e^l - e^r` for `modelOneD`. -/
theorem modelOneD_bdMomentDerivP_zero (l r : ℝ) :
    bdMomentDerivP modelOneD l r 0 = Real.exp l - Real.exp r := by
  rw [bdMomentDerivP_def, show bdMoment modelOneD l r = _ from funext (modelOneD_bdMoment l r)]
  have hd1 : HasDerivAt (fun p : ℝ ↦ Real.exp l * (Real.exp p - 1)) (Real.exp l) 0 := by
    convert ((Real.hasDerivAt_exp 0).sub_const 1).const_mul (Real.exp l) using 1; simp
  have hd2 : HasDerivAt (fun p : ℝ ↦ Real.exp r * (Real.exp (-p) - 1)) (-Real.exp r) 0 := by
    have hneg : HasDerivAt (fun p : ℝ ↦ Real.exp (-p)) (-1) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).neg).exp using 1; norm_num
    convert (hneg.sub_const 1).const_mul (Real.exp r) using 1; ring
  exact (hd1.add hd2).deriv

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simp [dotProduct, mul_self_pos.mpr hx0]

/-- `modelOneD` satisfies the bulk regularity and Einstein-relation axioms of
`IsDiffusiveMedium`. -/
theorem modelOneD_isDiffusiveMedium : IsDiffusiveMedium modelOneD := by
  rw [isDiffusiveMedium_iff]
  refine ⟨isBoundedLipschitzDomain_euclideanInterval zero_lt_one,
    ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), by
      dsimp only [modelOneD]; rw [mem_euclideanInterval]; simp; norm_num⟩,
    isOpen_univ, univ_nonempty, isOpen_univ, univ_nonempty, continuous_const, fun _ ↦ one_pos,
    fun _ _ ↦ ⟨posDef_one_fin1, posDef_one_fin1⟩, fun _ _ ↦ contDiffOn_const,
    fun _ _ ↦ contDiffOn_const, ((contDiff_id.pow 2).div_const 2).contDiffOn, ?_, fun l _ r _ ↦ ?_⟩
  · rw [hasEinsteinRelation_iff]
    intro r _; rw [modelOneD_freeEnergySecondDeriv]; simp
  · dsimp only [modelOneD]
    have _ : IsFiniteMeasure (ENNReal.ofReal (Real.exp l) • Measure.dirac (1 : ℝ)) :=
      (Measure.dirac 1).smul_finite ENNReal.ofReal_ne_top
    have _ : IsFiniteMeasure (ENNReal.ofReal (Real.exp r) • Measure.dirac (-1 : ℝ)) :=
      (Measure.dirac (-1)).smul_finite ENNReal.ofReal_ne_top
    infer_instance

/-- `modelOneD` satisfies equilibrium boundary compatibility `IsEquilibriumBoundary`. -/
theorem modelOneD_isEquilibriumBoundary : IsEquilibriumBoundary modelOneD := by
  rw [isEquilibriumBoundary_iff]
  intro l _ r _
  refine ⟨modelOneD_integrable_exp l r _, ?_,
    ⟨-1, 1, by norm_num, by norm_num, modelOneD_integrable_exp l r (-1),
      modelOneD_integrable_exp l r 1⟩, ?_, ?_⟩
  · rw [modelOneD_freeEnergyDeriv, modelOneD_bdMoment]
    have h1 : Real.exp l * Real.exp (r - l) = Real.exp r := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp r * Real.exp (-(r - l)) = Real.exp l := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  · rw [modelOneD_freeEnergyDeriv, modelOneD_bdMomentDerivP_zero]
    rcases le_total l r with hlr | hrl
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlr)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr hlr))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrl)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr hrl))
  · rw [modelOneD_freeEnergyDeriv, modelOneD_bdMomentDerivP_zero, sub_eq_zero,
      Real.exp_eq_exp, eq_comm]

private lemma exp_sub_one_sub_le_sq {q : ℝ} (hq : q ≤ 1) :
    Real.exp q - 1 - q ≤ Real.exp 1 * q ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp 1 * s ^ 2 - (Real.exp s - 1 - s)
  let g' : ℝ → ℝ := fun s ↦ 2 * Real.exp 1 * s - (Real.exp s - 1)
  have hg_d : ∀ s, HasDerivAt g (g' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp 1 * τ ^ 2) (2 * Real.exp 1 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (Real.exp 1) using 1; ring
    exact h1.sub (((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s))
  have hg'_d : ∀ s, HasDerivAt g' (2 * Real.exp 1 - Real.exp s) s := fun s ↦
    (by convert (hasDerivAt_id' s).const_mul (2 * Real.exp 1) using 1; ring :
      HasDerivAt (fun τ : ℝ ↦ 2 * Real.exp 1 * τ) (2 * Real.exp 1) s).sub
        ((Real.hasDerivAt_exp s).sub_const 1)
  have hg'_mono : MonotoneOn g' (Set.Iic 1) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 1)
      (fun s _ ↦ (hg'_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg'_d s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hg'_d s).deriv]
        linarith [Real.exp_le_exp.mpr (interior_subset hs : s ≤ 1), Real.exp_pos 1]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g]
  suffices h0 : 0 ≤ g q by dsimp only [g] at h0; linarith
  rcases le_or_gt 0 q with hq0 | hq0
  · rw [← hg0]
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hg_d s).deriv, ← hg'0]
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
        exact hg'_mono (by norm_num : (0 : ℝ) ∈ Set.Iic 1) hs'.2 hs'.1)
      ⟨le_rfl, zero_le_one⟩ ⟨hq0, hq⟩ hq0
  · rw [← hg0]
    exact antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hg_d s).deriv, ← hg'0]
        have hs0 : s ≤ 0 := interior_subset hs
        exact hg'_mono (hs0.trans zero_le_one) (by norm_num : (0 : ℝ) ∈ Set.Iic 1) hs0)
      hq0.le le_rfl hq0.le

private lemma modelOneD_bdTaylorFunctional (y : EuclideanSpace ℝ (Fin 1)) (l r p : ℝ) :
    bdTaylorFunctional modelOneD y l r p =
      Real.exp l * (Real.exp p - 1 - p) + Real.exp r * (Real.exp (-p) - 1 - (-p)) := by
  rw [bdTaylorFunctional_eq_sub, modelOneD_bdMoment, modelOneD_bdMomentDerivP_zero]
  change 1 * _ = _; ring

/-- `modelOneD` satisfies the nonnegativity and local quadratic boundary Taylor bound
`HasQuadraticBoundaryTaylor`. -/
theorem modelOneD_hasQuadraticBoundaryTaylor : HasQuadraticBoundaryTaylor modelOneD := by
  rw [hasQuadraticBoundaryTaylor_iff]
  refine ⟨fun y l r p _ _ _ ↦ ?_, fun K_l _ hKl K_r _ hKr ↦ ?_⟩
  · rw [modelOneD_bdTaylorFunctional]
    exact add_nonneg (mul_nonneg (Real.exp_pos l).le (by linarith [Real.add_one_le_exp p]))
      (mul_nonneg (Real.exp_pos r).le (by linarith [Real.add_one_le_exp (-p)]))
  · obtain ⟨Ml, hMl⟩ := hKl.exists_bound_of_continuousOn Real.continuous_exp.continuousOn
    obtain ⟨Mr, hMr⟩ := hKr.exists_bound_of_continuousOn Real.continuous_exp.continuousOn
    let C₀ : ℝ := (max Ml 0 + max Mr 0) * Real.exp 1
    refine ⟨1, one_pos, C₀, mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
      (Real.exp_pos 1).le, fun y _ l hl r hr p hp ↦ ?_⟩
    rw [modelOneD_bdTaylorFunctional]; rw [abs_le] at hp
    have hl_le : Real.exp l ≤ max Ml 0 := by
      have h := hMl l hl; rw [Real.norm_of_nonneg (Real.exp_pos l).le] at h
      exact h.trans (le_max_left _ _)
    have hr_le : Real.exp r ≤ max Mr 0 := by
      have h := hMr r hr; rw [Real.norm_of_nonneg (Real.exp_pos r).le] at h
      exact h.trans (le_max_left _ _)
    calc Real.exp l * (Real.exp p - 1 - p) + Real.exp r * (Real.exp (-p) - 1 - (-p))
        ≤ max Ml 0 * (Real.exp 1 * p ^ 2) + max Mr 0 * (Real.exp 1 * p ^ 2) :=
          add_le_add
            (mul_le_mul hl_le (exp_sub_one_sub_le_sq hp.2)
              (by linarith [Real.add_one_le_exp p]) (le_max_right _ _))
            (mul_le_mul hr_le
              (by simpa [neg_sq] using exp_sub_one_sub_le_sq (by linarith [hp.1] : -p ≤ 1))
              (by linarith [Real.add_one_le_exp (-p)]) (le_max_right _ _))
      _ = C₀ * p ^ 2 := by dsimp only [C₀]; ring

private lemma modelOneD_surface_integral (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    (∫ y, g y ∂TauCeti.PDE.euclideanSurfaceMeasure modelOneD.domain) =
      g (EuclideanSpace.single 0 0) + g (EuclideanSpace.single 0 1) := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  exact setIntegral_frontier_euclideanInterval zero_lt_one g

/-- The closure `[0, 1]` of `modelOneD.domain` is contained in the open interval `(-1/4, 5/4)`. -/
theorem closure_modelOneD_subset_U1D :
    closure modelOneD.domain ⊆ MeasureTheory.euclideanInterval (-1 / 4) (5 / 4) := by
  intro x hx
  have hcl : closure modelOneD.domain ⊆ closedBall (EuclideanSpace.single 0 (1 / 2)) (1 / 2) := by
    rw [show modelOneD.domain = ball (EuclideanSpace.single 0 ((0 + 1) / 2)) ((1 - 0) / 2) from
      euclideanInterval_eq_ball 0 1]
    convert closure_ball_subset_closedBall using 2 <;> norm_num
  have hdist := mem_closedBall.mp (hcl hx)
  rw [PiLp.dist_eq_of_L2] at hdist
  have hdist' : dist (x 0) (2⁻¹ : ℝ) ≤ 2⁻¹ := by simpa using hdist
  rw [Real.dist_eq, abs_le] at hdist'
  exact mem_euclideanInterval.mpr ⟨by linarith, by linarith⟩

private lemma integrableOn_Ici_of_continuous_zero_ge_one {g : ℝ → ℝ}
    (hg : Continuous g) (hsupp : ∀ t ≥ 1, g t = 0) : IntegrableOn g (Set.Ici 0) := by
  rw [← Icc_union_Ioi_eq_Ici zero_le_one]
  exact hg.integrableOn_Icc.union
    ((integrableOn_zero (s := Set.Ioi 1)).congr_fun
      (fun t ht ↦ (hsupp t ht.le).symm) measurableSet_Ioi)

/-- Concrete 1D counterexample to subtracting the boundary dissipation integral in the
infinite-horizon work balance: there exist a smooth 1D diffusive medium satisfying
`IsDiffusiveMedium`, `IsEquilibriumBoundary`, and `HasQuadraticBoundaryTaylor`, equilibrium
endpoints `(0, 0, rhoBar₀)` and `(0, 0, rhoBar₁)`, smooth compactly supported driving `(E, lam)`
equal to `(0, 0)` on `(-∞, 0] ∪ [1, ∞)`, and a smooth global solution `u` of
`SolvesHydrodynamicEq M E lam Set.univ u` equal to `rhoBar₁` for `t ≥ 1` whose boundary dissipation
integral is strictly positive, so `totalWork M lam E u` strictly disagrees with subtracting the
boundary dissipation integral. -/
theorem totalWork_printed_minus_sign_counterexample :
    ∃ (M : DiffusiveMedium 1)
      (E : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (lam u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (rhoBar₀ rhoBar₁ : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsDiffusiveMedium M ∧ IsEquilibriumBoundary M ∧ HasQuadraticBoundaryTaylor M ∧
      IsEquilibriumState M 0 0 rhoBar₀ ∧ IsEquilibriumState M 0 0 rhoBar₁ ∧
      (∀ t ≤ 0, E t = 0 ∧ lam t = 0) ∧ (∀ t ≥ 1, E t = 0 ∧ lam t = 0 ∧ u t = rhoBar₁) ∧
      u 0 = rhoBar₀ ∧ SolvesHydrodynamicEq M E lam Set.univ u ∧
      IntegrableOn (fun t ↦ instantaneousPower M (lam t) (E t) (u t)) (Set.Ici 0) ∧
      IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M (E t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) (Set.Ici 0) ∧
      IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
        (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
        (Set.Ici 0) ∧
      0 < (∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
        (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) ∧
      totalWork M lam E u ≠
        freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀ +
          (∫ t in Set.Ici 0, ∫ x in M.domain, ⟪current M (E t) (u t) x,
            Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) -
          ∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
            (freeEnergyDeriv M (u t y) - lam t y)
            ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  let α : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t) * Real.smoothTransition (2 * (1 - t))
  have hα_cont : Continuous α :=
    (Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)).mul
      (Real.smoothTransition.continuous.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
  have hα_nn : ∀ t, 0 ≤ α t := fun t ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hα_le : ∀ t, α t ≤ 1 := fun t ↦ by
    dsimp only [α]
    nlinarith [Real.smoothTransition.nonneg (2 * t), Real.smoothTransition.le_one (2 * t),
      Real.smoothTransition.nonneg (2 * (1 - t)), Real.smoothTransition.le_one (2 * (1 - t))]
  have hα_half : α (1 / 2) = 1 := by dsimp only [α]; norm_num [Real.smoothTransition.one_of_one_le]
  have hα_zero_le : ∀ t ≤ 0, α t = 0 := fun t ht ↦ by
    dsimp only [α]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have hα_zero_ge : ∀ t ≥ 1, α t = 0 := fun t ht ↦ by
    dsimp only [α]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (1 - t) ≤ 0), mul_zero]
  let E : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t _ ↦ EuclideanSpace.single 0 ((1 / 2 : ℝ) * α t)
  let lam : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t x ↦ Real.log (1 + (1 / 2 : ℝ) * α t * (1 - 2 * x 0))
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let rhoBar₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  have hcur0 : ∀ x, current modelOneD 0 rhoBar₀ x = 0 := fun x ↦ by
    rw [current_apply]; dsimp only [rhoBar₀, Pi.zero_apply]; simp
  have heq0 : IsEquilibriumState modelOneD 0 0 rhoBar₀ := by
    rw [isEquilibriumState_iff, isStationaryProfile_iff]
    refine ⟨⟨fun x _ ↦ ?_, fun y _ ↦ ?_⟩, fun x _ ↦ hcur0 x, fun y _ ↦ hcur0 y⟩
    · rw [show current modelOneD 0 rhoBar₀ = 0 from funext hcur0, divergence_def]; simp
    · rw [hcur0 y, inner_zero_left, bdHamiltonianDerivF_def]
      change (0 : ℝ) = -(1 * bdMomentDerivP modelOneD 0 0 0)
      rw [modelOneD_bdMomentDerivP_zero, sub_self, mul_zero, neg_zero]
  have hcur_t : ∀ t, current modelOneD (E t) (u t) =
      fun _ ↦ EuclideanSpace.single 0 ((1 / 2 : ℝ) * α t) := fun t ↦ by
    ext x i; fin_cases i; rw [current_apply]
    simp [u, E, Matrix.toEuclideanLin]
  have hdiv_t : ∀ t x, divergence (current modelOneD (E t) (u t)) x = 0 := fun t x ↦ by
    simp [hcur_t t, divergence_def]
  have hsol : SolvesHydrodynamicEq modelOneD E lam Set.univ u := by
    rw [solvesHydrodynamicEq_iff]
    refine ⟨fun t _ x _ ↦ by rw [hdiv_t t x, neg_zero]; exact hasDerivAt_const t 0,
      fun t _ y hy ↦ ?_⟩
    dsimp only [modelOneD] at hy
    rw [frontier_euclideanInterval zero_lt_one] at hy
    rcases hy with rfl | rfl
    · rw [hcur_t t, outerUnitNormal_def]
      change ⟪EuclideanSpace.single 0 ((1 / 2 : ℝ) * α t),
          TauCeti.outerNormal volume _ (euclideanInterval 0 1) (EuclideanSpace.single 0 0)⟫_ℝ =
        -bdHamiltonianDerivF modelOneD (lam t) (u t) 0 (EuclideanSpace.single 0 0)
      rw [outerNormal_euclideanInterval_left zero_lt_one, inner_neg_right,
        EuclideanSpace.inner_single_right, bdHamiltonianDerivF_def]
      change _ = -(1 * bdMomentDerivP modelOneD (lam t (EuclideanSpace.single 0 0)) 0 0)
      dsimp only [lam]
      rw [modelOneD_bdMomentDerivP_zero,
        Real.exp_log (by simp; linarith [hα_nn t]), Real.exp_zero]; simp
    · rw [hcur_t t, outerUnitNormal_def]
      change ⟪EuclideanSpace.single 0 ((1 / 2 : ℝ) * α t),
          TauCeti.outerNormal volume _ (euclideanInterval 0 1) (EuclideanSpace.single 0 1)⟫_ℝ =
        -bdHamiltonianDerivF modelOneD (lam t) (u t) 0 (EuclideanSpace.single 0 1)
      rw [outerNormal_euclideanInterval_right zero_lt_one, EuclideanSpace.inner_single_right,
        bdHamiltonianDerivF_def]
      change _ = -(1 * bdMomentDerivP modelOneD (lam t (EuclideanSpace.single 0 1)) 0 0)
      dsimp only [lam]
      rw [modelOneD_bdMomentDerivP_zero,
        Real.exp_log (by simp; linarith [hα_le t]), Real.exp_zero]; simp; ring
  let B : ℝ → ℝ := fun t ↦ ∫ x in modelOneD.domain, ⟪current modelOneD (E t) (u t) x,
    Matrix.toEuclideanLin (modelOneD.mobility (u t x))⁻¹ (current modelOneD (E t) (u t) x)⟫_ℝ
  let A : ℝ → ℝ := fun t ↦ ∫ y, bdTaylorFunctional modelOneD y (lam t y) (u t y)
    (freeEnergyDeriv modelOneD (u t y) - lam t y)
    ∂TauCeti.PDE.euclideanSurfaceMeasure modelOneD.domain
  have hB_eq : B = fun t ↦ volume.real modelOneD.domain * ((1 / 2 : ℝ) * α t) ^ 2 := by
    ext t; dsimp only [B]
    have hpt : (fun x ↦ ⟪current modelOneD (E t) (u t) x,
        Matrix.toEuclideanLin (modelOneD.mobility (u t x))⁻¹
          (current modelOneD (E t) (u t) x)⟫_ℝ) = fun _ ↦ ((1 / 2 : ℝ) * α t) ^ 2 := by
      ext x; rw [hcur_t t]; dsimp only [modelOneD]; rw [inv_one]
      simp [Matrix.toEuclideanLin, abs_of_nonneg (hα_nn t), sq]
    rw [hpt, setIntegral_const, smul_eq_mul]
  have hA_eq : A = fun t ↦
      bdTaylorFunctional modelOneD (EuclideanSpace.single 0 0)
        (lam t (EuclideanSpace.single 0 0)) 0 (-lam t (EuclideanSpace.single 0 0)) +
      bdTaylorFunctional modelOneD (EuclideanSpace.single 0 1)
        (lam t (EuclideanSpace.single 0 1)) 0 (-lam t (EuclideanSpace.single 0 1)) := by
    ext t; dsimp only [A, u]
    rw [modelOneD_surface_integral, modelOneD_freeEnergyDeriv 0]; simp_rw [zero_sub]
  have hA_cont : Continuous A := by
    rw [hA_eq]
    have hc : ∀ (y : EuclideanSpace ℝ (Fin 1)) (g : ℝ → ℝ), Continuous g →
        Continuous (fun t ↦ bdTaylorFunctional modelOneD y (g t) 0 (-g t)) := fun y g hg ↦ by
      simp_rw [modelOneD_bdTaylorFunctional, neg_neg, Real.exp_zero]
      exact ((Real.continuous_exp.comp hg).mul
        (((Real.continuous_exp.comp hg.neg).sub continuous_const).sub hg.neg)).add
        (continuous_const.mul (((Real.continuous_exp.comp hg).sub continuous_const).sub hg))
    refine (hc _ _ (Continuous.log
      (continuous_const.add ((continuous_const.mul hα_cont).mul continuous_const))
      fun t ↦ by simp; linarith [hα_nn t])).add (hc _ _ (Continuous.log
      (continuous_const.add ((continuous_const.mul hα_cont).mul continuous_const))
      fun t ↦ by simp; linarith [hα_le t]))
  have hB_int : IntegrableOn B (Set.Ici 0) :=
    integrableOn_Ici_of_continuous_zero_ge_one
      (by rw [hB_eq]; exact continuous_const.mul ((continuous_const.mul hα_cont).pow 2))
      (fun t ht ↦ by rw [hB_eq]; dsimp only; rw [hα_zero_ge t ht]; ring)
  have hA_int : IntegrableOn A (Set.Ici 0) :=
    integrableOn_Ici_of_continuous_zero_ge_one hA_cont fun t ht ↦ by
      rw [hA_eq]; dsimp only; simp [lam, hα_zero_ge t ht]
  have hlam_reg : ∀ t ∈ Set.Ici 0, ContinuousOn (lam t) (frontier modelOneD.domain) ∧
      MapsTo (lam t) (frontier modelOneD.domain) modelOneD.potentialRange := fun t _ ↦
    ⟨ContinuousOn.log (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub (continuousOn_const.mul
          (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousOn)))) fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := mem_euclideanInterval.mp
          (closure_modelOneD_subset_U1D (frontier_subset_closure hy))
        nlinarith [hα_nn t, hα_le t],
      fun _ _ ↦ mem_univ _⟩
  have hsol_Ici : SolvesHydrodynamicEq modelOneD E lam (Set.Ici 0) u :=
    ⟨fun t _ ↦ (solvesHydrodynamicEq_iff.mp hsol).1 t (mem_univ t),
      fun t _ ↦ (solvesHydrodynamicEq_iff.mp hsol).2 t (mem_univ t)⟩
  have hp_int : IntegrableOn
      (fun t ↦ instantaneousPower modelOneD (lam t) (E t) (u t)) (Set.Ici 0) :=
    integrableOn_instantaneousPower_Ici modelOneD_isDiffusiveMedium modelOneD_isEquilibriumBoundary
      (isOpen_euclideanInterval _ _) closure_modelOneD_subset_U1D hsol_Ici
      (fun _ _ ↦ ⟨contDiffOn_const, fun _ _ ↦ mem_univ _⟩) (fun _ _ ↦ contDiffOn_const) hlam_reg
      (integrableOn_zero.congr_fun (fun t _ ↦ by simp [hdiv_t t]) measurableSet_Ici) hB_int hA_int
  have hA_pos : 0 < ∫ t in Set.Ici 0, A t := by
    refine setIntegral_Ici_pos_of_continuousAt_pos hA_int (fun t _ ↦
      bd_dissipation_nonneg_time modelOneD_isDiffusiveMedium modelOneD_isEquilibriumBoundary
        closure_modelOneD_subset_U1D (fun _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _)
        (show t ∈ Set.Ici 0 from ‹_›))
      (by norm_num : (0 : ℝ) < 1 / 2) hA_cont.continuousAt ?_
    rw [hA_eq]
    have h0_pos : 0 < bdTaylorFunctional modelOneD (EuclideanSpace.single 0 0)
        (lam (1 / 2) (EuclideanSpace.single 0 0)) 0
        (freeEnergyDeriv modelOneD 0 - lam (1 / 2) (EuclideanSpace.single 0 0)) := by
      rw [bdTaylorFunctional_freeEnergyDeriv_sub_pos_iff modelOneD_isDiffusiveMedium
        modelOneD_isEquilibriumBoundary _ (mem_univ _) (mem_univ 0), modelOneD_freeEnergyDeriv 0,
        show lam (1 / 2) (EuclideanSpace.single 0 0) = Real.log (3 / 2) by
          dsimp only [lam]; rw [hα_half]; simp; norm_num]
      exact (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne
    have h1_nn := bdTaylorFunctional_freeEnergyDeriv_sub_nonneg modelOneD_isDiffusiveMedium
      modelOneD_isEquilibriumBoundary (EuclideanSpace.single 0 1) (mem_univ _) (mem_univ 0)
      (l := lam (1 / 2) (EuclideanSpace.single 0 1))
    rw [modelOneD_freeEnergyDeriv 0, zero_sub] at h0_pos h1_nn; linarith
  have hW_eq := totalWork_eq_freeEnergy_diff_add_dissipation modelOneD_isDiffusiveMedium
    modelOneD_isEquilibriumBoundary (isOpen_euclideanInterval _ _) closure_modelOneD_subset_U1D
    (rhoBar₀ := rhoBar₀) (rhoBar₁ := rhoBar₀) rfl hsol_Ici
    (fun _ _ ↦ ⟨contDiffOn_const, fun _ _ ↦ mem_univ _⟩) (fun _ _ ↦ contDiffOn_const) hlam_reg
    (fun _ _ ↦ ⟨0, fun t _ x _ ↦ by simp [hdiv_t t x]⟩) tendsto_const_nhds hp_int hB_int hA_int
  refine ⟨modelOneD, E, lam, u, rhoBar₀, rhoBar₀, modelOneD_isDiffusiveMedium,
    modelOneD_isEquilibriumBoundary, modelOneD_hasQuadraticBoundaryTaylor, heq0, heq0,
    fun t ht ↦ ⟨by ext x i; fin_cases i; simp [E, hα_zero_le t ht],
      by ext x; simp [lam, hα_zero_le t ht]⟩,
    fun t ht ↦ ⟨by ext x i; fin_cases i; simp [E, hα_zero_ge t ht],
      by ext x; simp [lam, hα_zero_ge t ht], rfl⟩,
    rfl, hsol, hp_int, hB_int, hA_int, hA_pos, ?_⟩
  rw [hW_eq]; dsimp only [A] at hA_pos; linarith

end CounterexampleOneD

end Papers.arxiv_2112_01091

end
