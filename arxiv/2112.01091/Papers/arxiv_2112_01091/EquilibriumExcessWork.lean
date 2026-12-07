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

public import Papers.arxiv_2112_01091.EquilibriumTransformations

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quasi-Static Equilibrium Transformations, Excess Work, and Relaxation

This module formalizes the second part of Section 5 (`\label{sec4}`, lines 1183–1339) of Angèle
Bouley and Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak
contact with boundary reservoirs* (`arXiv:2112.01091v2`), building on
`Papers.arxiv_2112_01091.EquilibriumTransformations`, all proved under standard Lean axioms:

1. **Quasi-static transformations and thermodynamic optimality** (`rescaleTime`,
   `bulk_dissipation_eq_equilibrium_grad_diff`, `bdTaylorFunctional_eq_equilibrium_deriv_diff`,
   `tendsto_bulk_dissipation_quasiStatic_equilibrium`,
   `tendsto_boundary_dissipation_quasiStatic_equilibrium`,
   `tendsto_totalWork_quasiStatic_equilibrium`): slow-time rescaling
   $(\lambda_\delta(t), E_\delta(t)) = (\lambda(\delta t), E(\delta t))$ along a path of
   equilibrium states and convergence $W_\delta \to F(\bar\rho_1) - F(\bar\rho_0)$ as
   $\delta \to 0^+$ (`\eqref{12}`; see `Papers.arxiv_2112_01091.LinearRobinQuasiStatic` for the
   non-vacuity witness `quasiStatic_equilibrium_nonvacuous`).
2. **Excess work and relaxation path availability** (`excessWork`, `excessWork_eq_dissipation`,
   `excessWork_nonneg`, `tendsto_excessWork_quasiStatic_equilibrium`,
   `relaxation_dissipation_eq_div_current`,
   `relaxation_dissipation_Icc_eq_eqQuasiPotential_diff`,
   `excessWork_relaxation_eq_eqQuasiPotential`): the excess work
   $W_{\mathrm{ex}} = W - (F(\bar\rho_1) - F(\rho))$ (`\eqref{exwork}`) and the integration-by-parts
   proof that along a constant-driving relaxation path to an equilibrium state
   $(E_1, \lambda_1, \bar\rho_1)$,
   $W_{\mathrm{ex}}(E_1, \lambda_1, \bar\rho_0) = V_{E_1, \lambda_1}(\bar\rho_0)$
   (`\eqref{exw=qp}`).

## Main declarations

* `Papers.arxiv_2112_01091.rescaleTime`,
  `Papers.arxiv_2112_01091.bulk_dissipation_eq_equilibrium_grad_diff`,
  `Papers.arxiv_2112_01091.bdTaylorFunctional_eq_equilibrium_deriv_diff`,
  `Papers.arxiv_2112_01091.tendsto_totalWork_quasiStatic_equilibrium`.
* `Papers.arxiv_2112_01091.excessWork`, `Papers.arxiv_2112_01091.excessWork_eq_dissipation`,
  `Papers.arxiv_2112_01091.excessWork_nonneg`,
  `Papers.arxiv_2112_01091.tendsto_excessWork_quasiStatic_equilibrium`,
  `Papers.arxiv_2112_01091.relaxation_dissipation_eq_div_current`,
  `Papers.arxiv_2112_01091.relaxation_dissipation_Icc_eq_eqQuasiPotential_diff`,
  `Papers.arxiv_2112_01091.excessWork_relaxation_eq_eqQuasiPotential`.

## Source correspondence

* `main.tex`, Section 5 (`\label{sec4}`, lines 1183–1339):
  - `\eqref{12}` and quasi-static limit (lines 1183–1246) — `rescaleTime`,
    `bulk_dissipation_eq_equilibrium_grad_diff`, `bdTaylorFunctional_eq_equilibrium_deriv_diff`,
    `tendsto_bulk_dissipation_quasiStatic_equilibrium`,
    `tendsto_boundary_dissipation_quasiStatic_equilibrium`,
    `tendsto_totalWork_quasiStatic_equilibrium`.
  - `\eqref{exwork}` (lines 1247–1275) — `excessWork`, `excessWork_eq_dissipation`,
    `excessWork_nonneg`, `tendsto_excessWork_quasiStatic_equilibrium`.
  - `\eqref{exw=qp}` (lines 1276–1339) — `relaxation_dissipation_eq_div_current`,
    `relaxation_dissipation_Icc_eq_eqQuasiPotential_diff`,
    `excessWork_relaxation_eq_eqQuasiPotential`.

## Formalization Notes

None for lines 1183–1339 of Section 5; uses the `+` boundary dissipation identity
`totalWork_eq_freeEnergy_diff_add_dissipation` established in
`Papers.arxiv_2112_01091.EquilibriumTransformations`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2112_01091

/-! ### 1. Quasi-Static Transformations and Thermodynamic Optimality -/

section QuasiStatic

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

private lemma ae_mem_frontier_surface {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, y ∈ frontier Ω := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  exact ae_restrict_mem isClosed_frontier.measurableSet

private lemma bulk_dissipation_nonneg_time {d : ℕ} {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩU : closure M.domain ⊆ U) {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_maps : ∀ t ∈ Set.Ici 0, MapsTo (u t) U M.densityRange) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    0 ≤ ∫ x in M.domain, ⟪current M (E t) (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ :=
  setIntegral_nonneg hM.isBoundedLipschitzDomain.isOpen.measurableSet fun _ hx ↦
    inner_mobility_inv_self_nonneg hM (hu_maps t ht (hΩU (subset_closure hx))) _

variable {d : ℕ}

/-- Slow-time rescaling `(rescaleTime δ g)(t) = g(δ * t)` of a time-dependent protocol. -/
def rescaleTime {α : Type*} (δ : ℝ) (g : ℝ → α) (t : ℝ) : α := g (δ * t)

/-- Definitional expansion of `rescaleTime`. -/
theorem rescaleTime_def {α : Type*} (δ : ℝ) (g : ℝ → α) :
    rescaleTime δ g = fun t ↦ g (δ * t) := by
  rfl

@[simp, grind =]
theorem rescaleTime_apply {α : Type*} (δ : ℝ) (g : ℝ → α) (t : ℝ) :
    rescaleTime δ g t = g (δ * t) := by
  rw [rescaleTime_def]

/-- Equilibrium bulk dissipation rewrite: when `(E(δ t), λ(δ t), rhoBar(δ t))` is an equilibrium
state, `E(δ t) = ∇(f' ∘ rhoBar(δ t))` on `M.domain`, so the inverse-mobility quadratic form on
`J_{E_δ(t)}(u(t))` equals the mobility quadratic form on
`∇(f' ∘ u(t)) - ∇(f' ∘ rhoBar(δ t))`. -/
theorem bulk_dissipation_eq_equilibrium_grad_diff {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : closure M.domain ⊆ U) {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {δ t : ℝ}
    (heq : IsEquilibriumState M (E (δ * t)) (lam (δ * t)) (rhoBar (δ * t)))
    (hrhoBar : ContDiffOn ℝ 1 (rhoBar (δ * t)) U)
    (hmapsBar : MapsTo (rhoBar (δ * t)) U M.densityRange)
    (hu : ContDiffOn ℝ 1 (u t) U) (hu_maps : MapsTo (u t) U M.densityRange)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.domain) :
    ⟪current M (rescaleTime δ E t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (rescaleTime δ E t) (u t) x)⟫_ℝ =
      ⟪∇ (fun z ↦ freeEnergyDeriv M (u t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv M (rhoBar (δ * t) z)) x,
        Matrix.toEuclideanLin (M.mobility (u t x))
          (∇ (fun z ↦ freeEnergyDeriv M (u t z)) x -
            ∇ (fun z ↦ freeEnergyDeriv M (rhoBar (δ * t) z)) x)⟫_ℝ := by
  have hxU : x ∈ U := hΩU (subset_closure hx)
  rw [rescaleTime_apply, bulk_dissipation_eq_mobility_grad_sub hM _
      ((hu.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)) (hu_maps hxU),
    heq.eq_gradient_freeEnergyDeriv hM hU hΩU hrhoBar hmapsBar hx]

/-- Equilibrium boundary dissipation rewrite: when `(E(δ t), λ(δ t), rhoBar(δ t))` is an
equilibrium state, `λ(δ t) = f'(rhoBar(δ t))` on `∂Ω`, so
`f'(u(t)) - λ_δ(t) = f'(u(t)) - f'(rhoBar(δ t))` inside `bdTaylorFunctional`. -/
theorem bdTaylorFunctional_eq_equilibrium_deriv_diff {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {δ t : ℝ}
    (heq : IsEquilibriumState M (E (δ * t)) (lam (δ * t)) (rhoBar (δ * t)))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier M.domain)
    (hl : lam (δ * t) y ∈ M.potentialRange) (hr : rhoBar (δ * t) y ∈ M.densityRange) :
    bdTaylorFunctional M y (rescaleTime δ lam t y) (u t y)
        (freeEnergyDeriv M (u t y) - rescaleTime δ lam t y) =
      bdTaylorFunctional M y (lam (δ * t) y) (u t y)
        (freeEnergyDeriv M (u t y) - freeEnergyDeriv M (rhoBar (δ * t) y)) := by
  rw [rescaleTime_apply, ← heq.freeEnergyDeriv_eq_lam_frontier hM hbd hy hl hr]

private lemma compact_mobility_quadratic_bound {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange) (hKr : IsCompact K_r) :
    ∃ C_σ ≥ 0, ∀ r ∈ K_r, ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, Matrix.toEuclideanLin (M.mobility r) v⟫_ℝ ≤ C_σ * ‖v‖ ^ 2 := by
  let s : ℝ → ℝ := fun r ↦ ∑ i : Fin d, ∑ j : Fin d, |M.mobility r i j|
  have hs_cont : ContinuousOn s K_r :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
      continuous_abs.comp_continuousOn ((hM.contDiffOn_mobility i j).continuousOn.mono hKr_sub)
  obtain ⟨Cm, hCm⟩ := hKr.exists_bound_of_continuousOn hs_cont
  refine ⟨max Cm 0, le_max_right _ _, fun r hr v ↦ ?_⟩
  have hsr : s r ≤ max Cm 0 :=
    ((le_abs_self (s r)).trans (by rw [← Real.norm_eq_abs]; exact hCm r hr)).trans (le_max_left _ _)
  have hinner : ⟪v, Matrix.toEuclideanLin (M.mobility r) v⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, v i * (M.mobility r i j * v j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (_ : ℝ) (v i), Finset.mul_sum]
  rw [hinner]
  have hsum_le : (∑ i : Fin d, ∑ j : Fin d, v i * (M.mobility r i j * v j)) ≤ s r * ‖v‖ ^ 2 := by
    dsimp only [s]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    calc v i * (M.mobility r i j * v j) ≤ |v i * (M.mobility r i j * v j)| := le_abs_self _
      _ = |M.mobility r i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |M.mobility r i j| * (‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = |M.mobility r i j| * ‖v‖ ^ 2 := by ring
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hsr (sq_nonneg _))

private lemma tendsto_integral_quasiStatic_bound {T δ₁ γ : ℝ} (K : ℝ)
    (hT : 0 < T) (hδ₁ : 0 < δ₁) (hγ : 0 < γ) {f : ℝ → ℝ → ℝ}
    (hf_int : ∀ δ ∈ Set.Ioo 0 δ₁, IntegrableOn (f δ) (Set.Ici 0))
    (hf_nn : ∀ δ ∈ Set.Ioo 0 δ₁, ∀ t ∈ Set.Ici 0, 0 ≤ f δ t)
    (hf_win : ∀ δ ∈ Set.Ioo 0 δ₁, ∀ t ∈ Set.Icc 0 (T / δ), f δ t ≤ K * δ ^ 2)
    (hf_tail : ∀ δ ∈ Set.Ioo 0 δ₁, ∀ t ≥ T / δ,
      f δ t ≤ K * δ ^ 2 * Real.exp (-2 * γ * (t - T / δ))) :
    Tendsto (fun δ ↦ ∫ t in Set.Ici 0, f δ t) (𝓝[>] 0) (𝓝 0) := by
  have hupper_lim : Tendsto (fun δ : ℝ ↦ K * T * δ + K * δ ^ 2 / (2 * γ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦ K * T * δ + K * δ ^ 2 / (2 * γ)) :=
      (continuous_const.mul continuous_id).add
        ((continuous_const.mul (continuous_id.pow 2)).div_const (2 * γ))
    have h0 : K * T * (0 : ℝ) + K * (0 : ℝ) ^ 2 / (2 * γ) = 0 := by ring
    simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (by filter_upwards [Ioo_mem_nhdsGT hδ₁] with δ hδ
        exact setIntegral_nonneg measurableSet_Ici (hf_nn δ hδ)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁] with δ hδ
  let a : ℝ := T / δ
  have ha : 0 < a := div_pos hT hδ.1
  rw [← Icc_union_Ioi_eq_Ici ha.le, setIntegral_union
    (Set.disjoint_left.mpr fun _ (ht1 : _ ∈ Set.Icc 0 a) (ht2 : _ ∈ Set.Ioi a) ↦
      not_lt_of_ge ht1.2 ht2) measurableSet_Ioi
    ((hf_int δ hδ).mono_set Icc_subset_Ici_self) ((hf_int δ hδ).mono_set (Ioi_subset_Ici ha.le))]
  have h1 : (∫ t in Set.Icc 0 a, f δ t) ≤ K * T * δ := by
    have hle := setIntegral_mono_on ((hf_int δ hδ).mono_set Icc_subset_Ici_self)
      (integrableOn_const (C := K * δ ^ 2) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      (hf_win δ hδ)
    rw [setIntegral_const, Real.volume_real_Icc_of_le ha.le, sub_zero, smul_eq_mul] at hle
    have : a * (K * δ ^ 2) = K * T * δ := by dsimp only [a]; field_simp [hδ.1.ne']
    linarith
  let g' : ℝ → ℝ := fun t ↦ Real.exp (-2 * γ * (t - a))
  let G : ℝ → ℝ := fun t ↦ -(1 / (2 * γ)) * Real.exp (-2 * γ * (t - a))
  have hg'_int : IntegrableOn g' (Set.Ioi a) := by
    rw [show g' = fun t ↦ Real.exp (2 * γ * a) * Real.exp (-(2 * γ) * t) from funext fun t ↦ by
      dsimp only [g']; rw [← Real.exp_add]; congr 1; ring]
    exact (exp_neg_integrableOn_Ioi a (by positivity : 0 < 2 * γ)).const_mul _
  have hG_deriv : ∀ t ∈ Set.Ici a, HasDerivAt G (g' t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * γ * (τ - a)) (-2 * γ) t := by
      convert ((hasDerivAt_id' t).sub_const a).const_mul (-2 * γ) using 1; ring
    convert hlin.exp.const_mul (-(1 / (2 * γ))) using 1; dsimp only [g']; field_simp [hγ.ne']
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hexp0 : Tendsto g' atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_atTop_add_const_right atTop (-a) tendsto_id))
    simpa only [mul_zero] using hexp0.const_mul (-(1 / (2 * γ)))
  have hg'_val : ∫ t in Set.Ioi a, g' t = 1 / (2 * γ) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv (fun _ _ ↦ (Real.exp_pos _).le) hG_lim]
    simp [G]
  have h2 : (∫ t in Set.Ioi a, f δ t) ≤ K * δ ^ 2 / (2 * γ) := by
    have hle := setIntegral_mono_on ((hf_int δ hδ).mono_set (Ioi_subset_Ici ha.le))
      (hg'_int.const_mul (K * δ ^ 2)) measurableSet_Ioi fun t ht ↦ hf_tail δ hδ t ht.le
    have : (∫ t in Set.Ioi a, K * δ ^ 2 * g' t) = K * δ ^ 2 / (2 * γ) := by
      rw [integral_const_mul, hg'_val]; ring
    linarith
  linarith

/-- Vanishing of bulk dissipation in the quasi-static limit: under slow-time rescaling
`(E_δ, λ_δ) = (E(δ·), λ(δ·))` of an equilibrium protocol constant for `s ≥ T`, if `u_δ` tracks
`rhoBar(δ t)` to `O(δ)` on `[0, T/δ]` and relaxes exponentially to `rhoBar₁` on `[T/δ, ∞)`, the
integrated bulk dissipation tends to `0` as `δ → 0⁺`. -/
theorem tendsto_bulk_dissipation_quasiStatic_equilibrium {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : closure M.domain ⊆ U) {T δ₀ : ℝ} (hT : 0 < T) (hδ₀ : 0 < δ₀)
    {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange) (hKr : IsCompact K_r)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : ∀ s ≥ 0, IsEquilibriumState M (E s) (lam s) (rhoBar s))
    (hpost : ∀ s ≥ T, rhoBar s = rhoBar₁)
    (hrhoBar_reg : ∀ s ≥ 0, ContDiffOn ℝ 1 (rhoBar s) U ∧ MapsTo (rhoBar s) U K_r)
    (hu_reg : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u δ t) U ∧ MapsTo (u δ t) U K_r)
    (hb_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ x in M.domain,
      ⟪current M (rescaleTime δ E t) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (current M (rescaleTime δ E t) (u δ t) x)⟫_ℝ) (Set.Ici 0))
    (htrack_bulk : ∃ C_tr > 0, ∃ γ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Icc 0 (T / δ), ∀ x ∈ M.domain,
        ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv M (rhoBar (δ * t) z)) x‖ ≤ C_tr * δ) ∧
      (∀ t ≥ T / δ, ∀ x ∈ M.domain,
        ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv M (rhoBar₁ z)) x‖ ≤
          C_tr * δ * Real.exp (-γ * (t - T / δ)))) :
    Tendsto (fun δ ↦ ∫ t in Set.Ici 0, ∫ x in M.domain,
      ⟪current M (rescaleTime δ E t) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (current M (rescaleTime δ E t) (u δ t) x)⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C_σ, hCσ, hmob_bd⟩ := compact_mobility_quadratic_bound hM hKr_sub hKr
  obtain ⟨C_tr, hCtr, γ, hγ, htr⟩ := htrack_bulk
  let hΩ := hM.isBoundedLipschitzDomain
  have hfin_dom : volume M.domain ≠ ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  let K : ℝ := volume.real M.domain * (C_σ * C_tr ^ 2)
  have hstep : ∀ (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 δ₀) (t : ℝ) (ht : t ∈ Set.Ici 0) (B : ℝ) (_ : 0 ≤ B),
      (∀ x ∈ M.domain, ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
        ∇ (fun z ↦ freeEnergyDeriv M (rhoBar (δ * t) z)) x‖ ≤ B) →
      (∫ x in M.domain, ⟪current M (rescaleTime δ E t) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (current M (rescaleTime δ E t) (u δ t) x)⟫_ℝ) ≤ volume.real M.domain * (C_σ * B ^ 2) := by
    intro δ hδ t ht B _ hB
    have hs : 0 ≤ δ * t := mul_nonneg hδ.1.le ht
    by_cases hint : IntegrableOn (fun x ↦ ⟪current M (rescaleTime δ E t) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (current M (rescaleTime δ E t) (u δ t) x)⟫_ℝ) M.domain
    · have hle := setIntegral_mono_on hint (integrableOn_const (C := C_σ * B ^ 2) (hs := hfin_dom))
        hΩ.isOpen.measurableSet fun x hx ↦ by
          rw [bulk_dissipation_eq_equilibrium_grad_diff hM hU hΩU (heq _ hs)
            (hrhoBar_reg _ hs).1 ((hrhoBar_reg _ hs).2.mono_right hKr_sub)
            ((hu_reg δ hδ t ht).1.of_le (by norm_num)) ((hu_reg δ hδ t ht).2.mono_right hKr_sub) hx]
          exact (hmob_bd _ ((hu_reg δ hδ t ht).2 (hΩU (subset_closure hx))) _).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB x hx) 2) hCσ)
      rwa [setIntegral_const, smul_eq_mul] at hle
    · rw [integral_undef hint]
      exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hCσ (sq_nonneg _))
  refine tendsto_integral_quasiStatic_bound K hT hδ₀ hγ hb_int
    (fun δ hδ t ht ↦ bulk_dissipation_nonneg_time hM hΩU (E := rescaleTime δ E)
      (fun s hs ↦ (hu_reg δ hδ s hs).2.mono_right hKr_sub) ht)
    (fun δ hδ t ht ↦ by
      have h := hstep δ hδ t (Icc_subset_Ici_self ht) (C_tr * δ) (mul_nonneg hCtr.le hδ.1.le)
        ((htr δ hδ).1 t ht)
      refine h.trans_eq ?_; dsimp only [K]; ring)
    (fun δ hδ t ht ↦ by
      have ht0 : t ∈ Set.Ici (0 : ℝ) := le_trans (div_nonneg hT.le hδ.1.le) ht
      have hsT : δ * t ≥ T := by
        have h := mul_le_mul_of_nonneg_left ht hδ.1.le; rwa [mul_div_cancel₀ T hδ.1.ne'] at h
      have h := hstep δ hδ t ht0 (C_tr * δ * Real.exp (-γ * (t - T / δ)))
        (mul_nonneg (mul_nonneg hCtr.le hδ.1.le) (Real.exp_pos _).le)
        (fun x hx ↦ by rw [hpost _ hsT]; exact (htr δ hδ).2 t ht x hx)
      have hexp_sq : (Real.exp (-γ * (t - T / δ))) ^ 2 = Real.exp (-2 * γ * (t - T / δ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      refine h.trans_eq ?_; dsimp only [K]; rw [mul_pow, hexp_sq]; ring)

/-- Vanishing of boundary dissipation in the quasi-static limit: under
`HasQuadraticBoundaryTaylor` and the `O(δ)` / post-`T/δ` exponential relaxation bound on `∂Ω`,
the integrated boundary dissipation tends to `0` as `δ → 0⁺`. -/
theorem tendsto_boundary_dissipation_quasiStatic_equilibrium {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M) (hQ : HasQuadraticBoundaryTaylor M)
    {T δ₀ : ℝ} (hT : 0 < T) (hδ₀ : 0 < δ₀)
    {K_l : Set ℝ} (hKl_sub : K_l ⊆ M.potentialRange) (hKl : IsCompact K_l)
    {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange) (hKr : IsCompact K_r)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : ∀ s ≥ 0, IsEquilibriumState M (E s) (lam s) (rhoBar s))
    (hpost : ∀ s ≥ T, rhoBar s = rhoBar₁)
    (hlam_K : ∀ s ≥ 0, MapsTo (lam s) (frontier M.domain) K_l)
    (hrhoBar_K : ∀ s ≥ 0, MapsTo (rhoBar s) (frontier M.domain) K_r)
    (hu_K : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0, MapsTo (u δ t) (frontier M.domain) K_r)
    (hbd_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ y,
      bdTaylorFunctional M y (rescaleTime δ lam t y) (u δ t y)
        (freeEnergyDeriv M (u δ t y) - rescaleTime δ lam t y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0))
    (htrack_bd : ∃ C_tr > 0, ∃ γ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Icc 0 (T / δ), ∀ y ∈ frontier M.domain,
        |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar (δ * t) y)| ≤ C_tr * δ) ∧
      (∀ t ≥ T / δ, ∀ y ∈ frontier M.domain,
        |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar₁ y)| ≤
          C_tr * δ * Real.exp (-γ * (t - T / δ)))) :
    Tendsto (fun δ ↦ ∫ t in Set.Ici 0, ∫ y,
      bdTaylorFunctional M y (rescaleTime δ lam t y) (u δ t y)
        (freeEnergyDeriv M (u δ t y) - rescaleTime δ lam t y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ_q, hδ_q, C₀, hC₀, hquad⟩ := hQ.exists_quadratic_bound hKl_sub hKl hKr_sub hKr
  obtain ⟨C_tr, hCtr, γ, hγ, htr⟩ := htrack_bd
  let σ : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.PDE.euclideanSurfaceMeasure M.domain
  have _ : IsFiniteMeasure σ := hM.isFiniteMeasure_euclideanSurface
  have hfr_ae := ae_mem_frontier_surface M.domain
  let δ₁ : ℝ := min δ₀ (δ_q / C_tr)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (div_pos hδ_q hCtr)
  let K : ℝ := σ.real Set.univ * (C₀ * C_tr ^ 2)
  have hstep : ∀ (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 δ₁) (t : ℝ) (ht : t ∈ Set.Ici 0) (B : ℝ),
      B ≤ δ_q → (∀ y ∈ frontier M.domain,
        |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar (δ * t) y)| ≤ B) →
      (∫ y, bdTaylorFunctional M y (rescaleTime δ lam t y) (u δ t y)
        (freeEnergyDeriv M (u δ t y) - rescaleTime δ lam t y) ∂σ) ≤
        σ.real Set.univ * (C₀ * B ^ 2) := by
    intro δ hδ t ht B hB_le hB
    have hδ0 : δ ∈ Set.Ioo 0 δ₀ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
    have hs : 0 ≤ δ * t := mul_nonneg hδ.1.le ht
    by_cases hint : Integrable (fun y ↦ bdTaylorFunctional M y (rescaleTime δ lam t y) (u δ t y)
        (freeEnergyDeriv M (u δ t y) - rescaleTime δ lam t y)) σ
    · have hle := integral_mono_ae hint (integrable_const (C₀ * B ^ 2)) (hfr_ae.mono fun y hy ↦ by
        dsimp only
        rw [bdTaylorFunctional_eq_equilibrium_deriv_diff hM hbd (heq _ hs) hy
          (hKl_sub (hlam_K _ hs hy)) (hKr_sub (hrhoBar_K _ hs hy))]
        have hp := hB y hy
        exact (hquad y hy _ (hlam_K _ hs hy) _ (hu_K δ hδ0 t ht hy) _ (hp.trans hB_le)).trans
          (mul_le_mul_of_nonneg_left
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2) hC₀))
      rwa [integral_const, smul_eq_mul] at hle
    · rw [integral_undef hint]
      exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hC₀ (sq_nonneg _))
  refine tendsto_integral_quasiStatic_bound K hT hδ₁ hγ
    (fun δ hδ ↦ hbd_int δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩)
    (fun δ hδ t ht ↦ integral_nonneg_of_ae (hfr_ae.mono fun y hy ↦
      bdTaylorFunctional_freeEnergyDeriv_sub_nonneg hM hbd y
        (hKl_sub (hlam_K (δ * t) (mul_nonneg hδ.1.le ht) hy))
        (hKr_sub (hu_K δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ t ht hy))))
    (fun δ hδ t ht ↦ by
      have hCtr_δ : C_tr * δ ≤ δ_q := ((lt_div_iff₀' hCtr).mp (hδ.2.trans_le (min_le_right _ _))).le
      have h := hstep δ hδ t (Icc_subset_Ici_self ht) (C_tr * δ) hCtr_δ
        ((htr δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩).1 t ht)
      refine h.trans_eq ?_; dsimp only [K]; ring)
    (fun δ hδ t ht ↦ by
      have hδ0 : δ ∈ Set.Ioo 0 δ₀ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
      have hCtr_δ : C_tr * δ ≤ δ_q := ((lt_div_iff₀' hCtr).mp (hδ.2.trans_le (min_le_right _ _))).le
      have ht0 : t ∈ Set.Ici (0 : ℝ) := le_trans (div_nonneg hT.le hδ.1.le) ht
      have hsT : δ * t ≥ T := by
        have h := mul_le_mul_of_nonneg_left ht hδ.1.le; rwa [mul_div_cancel₀ T hδ.1.ne'] at h
      have hB_le : C_tr * δ * Real.exp (-γ * (t - T / δ)) ≤ δ_q :=
        (mul_le_of_le_one_right (mul_nonneg hCtr.le hδ.1.le)
          (Real.exp_le_one_iff.mpr (by nlinarith))).trans hCtr_δ
      have h := hstep δ hδ t ht0 (C_tr * δ * Real.exp (-γ * (t - T / δ))) hB_le
        (fun y hy ↦ by rw [hpost _ hsT]; exact (htr δ hδ0).2 t ht y hy)
      have hexp_sq : (Real.exp (-γ * (t - T / δ))) ^ 2 = Real.exp (-2 * γ * (t - T / δ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      refine h.trans_eq ?_; dsimp only [K]; rw [mul_pow, hexp_sq]; ring)

/-- Quasi-static equilibrium transformation limit: along a rescaled family
`(E_δ(t), λ_δ(t)) = (E(δ t), λ(δ t))` of equilibrium states connecting `rhoBar₀` to `rhoBar₁`
(with `(E(s), λ(s), rhoBar(s))` reaching `rhoBar₁` for `s ≥ T`), the total work
`totalWork M (rescaleTime δ lam) (rescaleTime δ E) (u δ)` converges to the free-energy difference
`F(rhoBar₁) - F(rhoBar₀)` as `δ → 0⁺`. -/
theorem tendsto_totalWork_quasiStatic_equilibrium {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M) (hQ : HasQuadraticBoundaryTaylor M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T δ₀ : ℝ} (hT : 0 < T) (hδ₀ : 0 < δ₀)
    {K_l : Set ℝ} (hKl_sub : K_l ⊆ M.potentialRange) (hKl : IsCompact K_l)
    {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange) (hKr : IsCompact K_r)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar₀ rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : ∀ s ≥ 0, IsEquilibriumState M (E s) (lam s) (rhoBar s))
    (hpost : ∀ s ≥ T, rhoBar s = rhoBar₁)
    (hrhoBar_reg : ∀ s ≥ 0, ContDiffOn ℝ 1 (rhoBar s) U ∧ MapsTo (rhoBar s) U K_r)
    (hE_reg : ∀ s ≥ 0, ContDiffOn ℝ 1 (E s) U)
    (hlam_reg : ∀ s ≥ 0, ContinuousOn (lam s) (frontier M.domain) ∧
      MapsTo (lam s) (frontier M.domain) K_l)
    (hu_init : ∀ δ ∈ Set.Ioo 0 δ₀, u δ 0 = rhoBar₀)
    (hu_sol : ∀ δ ∈ Set.Ioo 0 δ₀,
      SolvesHydrodynamicEq M (rescaleTime δ E) (rescaleTime δ lam) (Set.Ici 0) (u δ))
    (hu_reg : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u δ t) U ∧ MapsTo (u δ t) U K_r)
    (hdom : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ R ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 R, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u δ t x) * divergence (current M (rescaleTime δ E t) (u δ t)) x| ≤ C)
    (hF_lim : ∀ δ ∈ Set.Ioo 0 δ₀, Tendsto (fun R ↦ freeEnergyFunctional M (u δ R)) atTop
      (𝓝 (freeEnergyFunctional M rhoBar₁)))
    (hp_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ instantaneousPower M (rescaleTime δ lam t)
      (rescaleTime δ E t) (u δ t)) (Set.Ici 0))
    (hb_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ x in M.domain,
      ⟪current M (rescaleTime δ E t) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (current M (rescaleTime δ E t) (u δ t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ y,
      bdTaylorFunctional M y (rescaleTime δ lam t y) (u δ t y)
        (freeEnergyDeriv M (u δ t y) - rescaleTime δ lam t y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0))
    (htrack : ∃ C_tr > 0, ∃ γ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Icc 0 (T / δ),
        (∀ x ∈ M.domain, ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv M (rhoBar (δ * t) z)) x‖ ≤ C_tr * δ) ∧
        (∀ y ∈ frontier M.domain,
          |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar (δ * t) y)| ≤ C_tr * δ)) ∧
      (∀ t ≥ T / δ,
        (∀ x ∈ M.domain, ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv M (rhoBar₁ z)) x‖ ≤
            C_tr * δ * Real.exp (-γ * (t - T / δ))) ∧
        (∀ y ∈ frontier M.domain,
          |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar₁ y)| ≤
            C_tr * δ * Real.exp (-γ * (t - T / δ))))) :
    Tendsto (fun δ ↦ totalWork M (rescaleTime δ lam) (rescaleTime δ E) (u δ))
      (𝓝[>] 0) (𝓝 (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀)) := by
  obtain ⟨C_tr, hCtr, γ, hγ, htr⟩ := htrack
  have hfrU : frontier M.domain ⊆ U := frontier_subset_closure.trans hΩU
  have hbulk_0 := tendsto_bulk_dissipation_quasiStatic_equilibrium hM hU hΩU hT hδ₀ hKr_sub hKr
    heq hpost hrhoBar_reg hu_reg hb_int
    ⟨C_tr, hCtr, γ, hγ, fun δ hδ ↦
      ⟨fun t ht x hx ↦ ((htr δ hδ).1 t ht).1 x hx, fun t ht x hx ↦ ((htr δ hδ).2 t ht).1 x hx⟩⟩
  have hbd_0 := tendsto_boundary_dissipation_quasiStatic_equilibrium hM hbd hQ hT hδ₀
    hKl_sub hKl hKr_sub hKr heq hpost (fun s hs ↦ (hlam_reg s hs).2)
    (fun s hs ↦ (hrhoBar_reg s hs).2.mono_left hfrU)
    (fun δ hδ t ht ↦ (hu_reg δ hδ t ht).2.mono_left hfrU) hbd_int
    ⟨C_tr, hCtr, γ, hγ, fun δ hδ ↦
      ⟨fun t ht y hy ↦ ((htr δ hδ).1 t ht).2 y hy, fun t ht y hy ↦ ((htr δ hδ).2 t ht).2 y hy⟩⟩
  have hrhs_lim : Tendsto
      (fun δ ↦ freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀ +
        (∫ t in Set.Ici 0, ∫ x in M.domain, ⟪current M (rescaleTime δ E t) (u δ t) x,
          Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
            (current M (rescaleTime δ E t) (u δ t) x)⟫_ℝ) +
        ∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (rescaleTime δ lam t y) (u δ t y)
          (freeEnergyDeriv M (u δ t y) - rescaleTime δ lam t y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (𝓝[>] 0) (𝓝 (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hbulk_0).add hbd_0
  refine hrhs_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  exact (totalWork_eq_freeEnergy_diff_add_dissipation hM hbd hU hΩU (hu_init δ hδ) (hu_sol δ hδ)
    (fun t ht ↦ ⟨(hu_reg δ hδ t ht).1, (hu_reg δ hδ t ht).2.mono_right hKr_sub⟩)
    (fun t ht ↦ hE_reg (δ * t) (mul_nonneg hδ.1.le ht))
    (fun t ht ↦ ⟨(hlam_reg (δ * t) (mul_nonneg hδ.1.le ht)).1,
      (hlam_reg (δ * t) (mul_nonneg hδ.1.le ht)).2.mono_right hKl_sub⟩)
    (hdom δ hδ) (hF_lim δ hδ) (hp_int δ hδ) (hb_int δ hδ) (hbd_int δ hδ)).symm

end QuasiStatic

/-! ### 2. Excess Work and Relaxation Path Quasi-Potential Identity -/

section ExcessWorkAndRelaxation

variable {d : ℕ}

/-- Excess work `W_ex = W(λ(·), E(·), u) - (F(rhoBar₁) - F(rho))` relative to a reversible
transformation from initial profile `rho` to terminal equilibrium profile `rhoBar₁`. -/
def excessWork (M : DiffusiveMedium d) (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rhoBar₁ rho : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  totalWork M lam E u - (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rho)

/-- Definitional expansion of `excessWork`. -/
theorem excessWork_def (M : DiffusiveMedium d) (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rhoBar₁ rho : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    excessWork M lam E rhoBar₁ rho u =
      totalWork M lam E u - (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rho) := by
  rfl

/-- Along a smooth infinite-horizon hydrodynamic solution `u` starting at `rho` with
`F(u(T)) → F(rhoBar₁)` as `T → +∞`, the excess work equals the sum of the infinite-horizon bulk
and boundary dissipation integrals. -/
theorem excessWork_eq_dissipation {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar₁ rho : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_init : u 0 = rho) (hu_sol : SolvesHydrodynamicEq M E lam (Set.Ici 0) u)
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
    excessWork M lam E rhoBar₁ rho u =
      (∫ t in Set.Ici 0, ∫ x in M.domain, ⟪current M (E t) (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M (E t) (u t) x)⟫_ℝ) +
      ∫ t in Set.Ici 0, ∫ y, bdTaylorFunctional M y (lam t y) (u t y)
        (freeEnergyDeriv M (u t y) - lam t y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  rw [excessWork_def, totalWork_eq_freeEnergy_diff_add_dissipation hM hbd hU hΩU hu_init hu_sol
    hu_reg hE_reg hlam_reg hdom hF_lim hp_int hb_int hbd_int]
  ring

/-- Nonnegativity of the excess work (`0 ≤ W_ex`) along any smooth infinite-horizon hydrodynamic
transformation with `F(u(T)) → F(rhoBar₁)`. -/
theorem excessWork_nonneg {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar₁ rho : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_init : u 0 = rho) (hu_sol : SolvesHydrodynamicEq M E lam (Set.Ici 0) u)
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
    0 ≤ excessWork M lam E rhoBar₁ rho u := by
  rw [excessWork_def, sub_nonneg]
  exact totalWork_ge_freeEnergy_diff hM hbd hU hΩU hu_init hu_sol hu_reg hE_reg hlam_reg hdom
    hF_lim hp_int hb_int hbd_int

/-- Along a quasi-static sequence of equilibrium transformations connecting `rhoBar₀` to
`rhoBar₁`, `excessWork` converges to `0` as `δ → 0⁺`. -/
theorem tendsto_excessWork_quasiStatic_equilibrium {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M) (hQ : HasQuadraticBoundaryTaylor M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T δ₀ : ℝ} (hT : 0 < T) (hδ₀ : 0 < δ₀)
    {K_l : Set ℝ} (hKl_sub : K_l ⊆ M.potentialRange) (hKl : IsCompact K_l)
    {K_r : Set ℝ} (hKr_sub : K_r ⊆ M.densityRange) (hKr : IsCompact K_r)
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar₀ rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : ∀ s ≥ 0, IsEquilibriumState M (E s) (lam s) (rhoBar s))
    (hpost : ∀ s ≥ T, rhoBar s = rhoBar₁)
    (hrhoBar_reg : ∀ s ≥ 0, ContDiffOn ℝ 1 (rhoBar s) U ∧ MapsTo (rhoBar s) U K_r)
    (hE_reg : ∀ s ≥ 0, ContDiffOn ℝ 1 (E s) U)
    (hlam_reg : ∀ s ≥ 0, ContinuousOn (lam s) (frontier M.domain) ∧
      MapsTo (lam s) (frontier M.domain) K_l)
    (hu_init : ∀ δ ∈ Set.Ioo 0 δ₀, u δ 0 = rhoBar₀)
    (hu_sol : ∀ δ ∈ Set.Ioo 0 δ₀,
      SolvesHydrodynamicEq M (rescaleTime δ E) (rescaleTime δ lam) (Set.Ici 0) (u δ))
    (hu_reg : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u δ t) U ∧ MapsTo (u δ t) U K_r)
    (hdom : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ R ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 R, ∀ x ∈ M.domain,
      |freeEnergyDeriv M (u δ t x) * divergence (current M (rescaleTime δ E t) (u δ t)) x| ≤ C)
    (hF_lim : ∀ δ ∈ Set.Ioo 0 δ₀, Tendsto (fun R ↦ freeEnergyFunctional M (u δ R)) atTop
      (𝓝 (freeEnergyFunctional M rhoBar₁)))
    (hp_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ instantaneousPower M (rescaleTime δ lam t)
      (rescaleTime δ E t) (u δ t)) (Set.Ici 0))
    (hb_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ x in M.domain,
      ⟪current M (rescaleTime δ E t) (u δ t) x,
        Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
          (current M (rescaleTime δ E t) (u δ t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : ∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ y,
      bdTaylorFunctional M y (rescaleTime δ lam t y) (u δ t y)
        (freeEnergyDeriv M (u δ t y) - rescaleTime δ lam t y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0))
    (htrack : ∃ C_tr > 0, ∃ γ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Icc 0 (T / δ),
        (∀ x ∈ M.domain, ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv M (rhoBar (δ * t) z)) x‖ ≤ C_tr * δ) ∧
        (∀ y ∈ frontier M.domain,
          |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar (δ * t) y)| ≤ C_tr * δ)) ∧
      (∀ t ≥ T / δ,
        (∀ x ∈ M.domain, ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv M (rhoBar₁ z)) x‖ ≤
            C_tr * δ * Real.exp (-γ * (t - T / δ))) ∧
        (∀ y ∈ frontier M.domain,
          |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar₁ y)| ≤
            C_tr * δ * Real.exp (-γ * (t - T / δ))))) :
    Tendsto (fun δ ↦ excessWork M (rescaleTime δ lam) (rescaleTime δ E) rhoBar₁ rhoBar₀ (u δ))
      (𝓝[>] 0) (𝓝 0) := by
  simp_rw [excessWork_def]
  have hlim := tendsto_totalWork_quasiStatic_equilibrium hM hbd hQ hU hΩU hT hδ₀ hKl_sub hKl
    hKr_sub hKr heq hpost hrhoBar_reg hE_reg hlam_reg hu_init hu_sol hu_reg hdom hF_lim hp_int
    hb_int hbd_int htrack
  simpa only [sub_self] using
    hlim.sub_const (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀)

private lemma contDiffOn_freeEnergyDeriv_local {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M) :
    ContDiffOn ℝ 1 (freeEnergyDeriv M) M.densityRange := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ M.freeEnergy) M.densityRange :=
    hM.contDiffOn_freeEnergy.fderiv_of_isOpen hM.isOpen_densityRange (by norm_num)
  rw [show freeEnergyDeriv M = fun r ↦
    ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ M.freeEnergy r) from
      funext fun r ↦ by rw [freeEnergyDeriv_def]; rfl]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd

private lemma contDiffOn_current_local {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hE : ContDiffOn ℝ 1 E U)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContDiffOn ℝ 2 rho U)
    (hmaps : MapsTo rho U M.densityRange) :
    ContDiffOn ℝ 1 (current M E rho) U := by
  have hrho1 : ContDiffOn ℝ 1 rho U := hrho.of_le (by norm_num)
  let toDualSymm :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  have hg : ContDiffOn ℝ 1 (∇ rho) U :=
    toDualSymm.contDiff.comp_contDiffOn (hrho.fderiv_of_isOpen hU (by norm_num))
  have hlin : ∀ (A : ℝ → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, ContDiffOn ℝ 1 (fun r ↦ A r i j) M.densityRange) →
      ∀ {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}, ContDiffOn ℝ 1 v U →
        ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (A (rho x)) (v x)) U :=
    fun A hA {v} hv ↦ contDiffOn_piLp' (p := 2) fun i ↦ by
      rw [show (fun x ↦ (Matrix.toEuclideanLin (A (rho x)) (v x)) i) =
          fun x ↦ ∑ j : Fin d, A (rho x) i j * v x j by
        ext x; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]]
      exact ContDiffOn.sum fun j _ ↦ ((hA i j).comp hrho1 hmaps).mul
        ((contDiffOn_piLp_apply (p := 2)).comp hv (fun _ _ ↦ mem_univ _))
  rw [show current M E rho = fun x ↦ -(Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) +
    Matrix.toEuclideanLin (M.mobility (rho x)) (E x) from funext fun x ↦ current_def M E rho x]
  exact (hlin M.diffusivity hM.contDiffOn_diffusivity hg).neg.add
    (hlin M.mobility hM.contDiffOn_mobility hE)

/-- Instantaneous relaxation integration-by-parts identity: along a constant-driving relaxation
trajectory `u` with equilibrium parameters `(E₁, lam₁, rhoBar₁)`, substituting
`E₁ = ∇(f' ∘ rhoBar₁)` on `Ω` and `lam₁ = f'(rhoBar₁)` on `∂Ω` and applying the Gauss–Green
theorem cancels the boundary `𝔄_{lam₁}` term identically, reducing the total instantaneous
dissipation rate to `∫_Ω (f'(u(t)) - f'(rhoBar₁)) (∇ · J_{E₁}(u(t))) dx`. -/
theorem relaxation_dissipation_eq_div_current {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ rhoBar₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq₁ : IsEquilibriumState M E₁ lam₁ rhoBar₁) (hE₁ : ContDiffOn ℝ 1 E₁ U)
    (hlam₁ : MapsTo lam₁ (frontier M.domain) M.potentialRange)
    (hrhoBar₁ : ContDiffOn ℝ 1 rhoBar₁ U) (hmapsBar₁ : MapsTo rhoBar₁ U M.densityRange)
    {I : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sol : SolvesHydrodynamicEq M (fun _ ↦ E₁) (fun _ ↦ lam₁) I u)
    {t : ℝ} (ht : t ∈ I) (hu : ContDiffOn ℝ 2 (u t) U) (hu_maps : MapsTo (u t) U M.densityRange) :
    (∫ x in M.domain, ⟪current M E₁ (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M E₁ (u t) x)⟫_ℝ) +
      (∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (freeEnergyDeriv M (u t y) - lam₁ y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      ∫ x in M.domain, (freeEnergyDeriv M (u t x) - freeEnergyDeriv M (rhoBar₁ x)) *
        divergence (current M E₁ (u t)) x := by
  let hΩ := hM.isBoundedLipschitzDomain
  let g : EuclideanSpace ℝ (Fin d) → ℝ := eqQuasiPotentialDeriv M rhoBar₁ (u t)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := current M E₁ (u t)
  have hu1 : ContDiffOn ℝ 1 (u t) U := hu.of_le (by norm_num)
  have hdf := contDiffOn_freeEnergyDeriv_local hM
  have hg : ContDiffOn ℝ 1 g U := by
    rw [show g = _ from eqQuasiPotentialDeriv_def M rhoBar₁ (u t)]
    exact (hdf.comp hu1 hu_maps).sub (hdf.comp hrhoBar₁ hmapsBar₁)
  have hφ : ContDiffOn ℝ 1 φ U := contDiffOn_current_local hM hU hE₁ hu hu_maps
  have hbulk_eq : (∫ x in M.domain, ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (φ x)⟫_ℝ) =
      -(∫ x in M.domain, ⟪∇ g x, φ x⟫_ℝ) := by
    rw [← integral_neg]; refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hxU : x ∈ U := hΩU (subset_closure hx)
    have hconst := (bulk_dissipation_pointwise hM E₁
      ((hu1.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU))
      (hu_maps hxU)).symm
    have hE_eq := heq₁.eq_gradient_freeEnergyDeriv hM hU hΩU hrhoBar₁ hmapsBar₁ hx
    have hgrad := gradient_eqQuasiPotentialDeriv hM hU hrhoBar₁ hmapsBar₁ hu1 hu_maps hxU
    dsimp only [φ, g] at *
    rw [hconst, hE_eq, hgrad, inner_sub_left,
      real_inner_comm (current M E₁ (u t) x) (∇ (fun z ↦ freeEnergyDeriv M (rhoBar₁ z)) x)]; ring
  have hgg' : (∫ x in M.domain, ⟪∇ g x, φ x⟫_ℝ) + (∫ x in M.domain, g x * divergence φ x) =
      ∫ y, g y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    simpa only [divergence_def, outerUnitNormal_def] using
      hΩ.integral_inner_gradient_add_mul_trace_eq_surface hU hΩU hg hφ
  have hbd_eq : (∫ y, g y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (freeEnergyDeriv M (u t y) - lam₁ y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    refine integral_congr_ae ((ae_mem_frontier_surface M.domain).mono fun y hy ↦ ?_)
    have hyU : y ∈ U := hΩU (frontier_subset_closure hy)
    have hbc := (solvesHydrodynamicEq_iff.mp hu_sol).2 t ht y hy
    have hlam_eq := heq₁.freeEnergyDeriv_eq_lam_frontier hM hbd hy (hlam₁ hy) (hmapsBar₁ hyU)
    dsimp only [g, φ] at *
    rw [eqQuasiPotentialDeriv_apply, hlam_eq, hbc]
    linarith [bdTaylorFunctional_profile_eq hbd (hlam₁ hy) (hu_maps hyU)]
  have hg_div : (∫ x in M.domain, g x * divergence φ x) =
      ∫ x in M.domain,
        (freeEnergyDeriv M (u t x) - freeEnergyDeriv M (rhoBar₁ x)) * divergence φ x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
      dsimp only [g]; rw [eqQuasiPotentialDeriv_apply]
  change (∫ x in M.domain, ⟪φ x, Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (φ x)⟫_ℝ) +
      (∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (freeEnergyDeriv M (u t y) - lam₁ y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
    ∫ x in M.domain, (freeEnergyDeriv M (u t x) - freeEnergyDeriv M (rhoBar₁ x)) * divergence φ x
  linarith [hbulk_eq, hgg', hbd_eq, hg_div]

/-- Finite-horizon relaxation identity on `[0, T]`: integrating
`relaxation_dissipation_eq_div_current` over `[0, T]` along a solution `u` of the hydrodynamic
equation with `u 0 = rhoBar₀` yields
`∫_0^T (bulkDissip + bdDissip) dt = V_{E₁, λ₁}(rhoBar₀) - V_{E₁, λ₁}(u(T))`. -/
theorem relaxation_dissipation_Icc_eq_eqQuasiPotential_diff {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {T : ℝ} (hT : 0 ≤ T) {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq₁ : IsEquilibriumState M E₁ lam₁ rhoBar₁) (hE₁ : ContDiffOn ℝ 1 E₁ U)
    (hlam₁ : MapsTo lam₁ (frontier M.domain) M.potentialRange)
    (hrhoBar₁ : ContDiffOn ℝ 1 rhoBar₁ U) (hmapsBar₁ : MapsTo rhoBar₁ U M.densityRange)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_init : u 0 = rhoBar₀)
    (hu_sol : SolvesHydrodynamicEq M (fun _ ↦ E₁) (fun _ ↦ lam₁) (Set.Icc 0 T) u)
    (hu_reg : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hdom : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |(freeEnergyDeriv M (u t x) - freeEnergyDeriv M (rhoBar₁ x)) *
        divergence (current M E₁ (u t)) x| ≤ C)
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M E₁ (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M E₁ (u t) x)⟫_ℝ) (Set.Icc 0 T))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y)
      (freeEnergyDeriv M (u t y) - lam₁ y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Icc 0 T)) :
    (∫ t in Set.Icc 0 T, ∫ x in M.domain, ⟪current M E₁ (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M E₁ (u t) x)⟫_ℝ) +
      (∫ t in Set.Icc 0 T, ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y)
        (freeEnergyDeriv M (u t y) - lam₁ y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      eqQuasiPotential M rhoBar₁ rhoBar₀ - eqQuasiPotential M rhoBar₁ (u T) := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  have _ : IsFiniteMeasure (volume.restrict M.domain) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hdom
  let C' : ℝ := max C 0
  let D : ℝ → ℝ := fun t ↦ ∫ x in M.domain,
    (freeEnergyDeriv M (u t x) - freeEnergyDeriv M (rhoBar₁ x)) *
      (-divergence (current M E₁ (u t)) x)
  have hD_eq : ∀ t ∈ Set.Icc 0 T,
      (∫ x in M.domain, ⟪current M E₁ (u t) x,
          Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M E₁ (u t) x)⟫_ℝ) +
        (∫ y, bdTaylorFunctional M y (lam₁ y) (u t y) (freeEnergyDeriv M (u t y) - lam₁ y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) = -D t := fun t ht ↦ by
    dsimp only [D]
    rw [relaxation_dissipation_eq_div_current hM hbd hU hΩU heq₁ hE₁ hlam₁ hrhoBar₁ hmapsBar₁
      hu_sol ht (hu_reg t ht).1 (hu_reg t ht).2, ← integral_neg]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by ring
  have hsum_eq : (∫ t in Set.Icc 0 T, ∫ x in M.domain, ⟪current M E₁ (u t) x,
        Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M E₁ (u t) x)⟫_ℝ) +
      (∫ t in Set.Icc 0 T, ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y)
        (freeEnergyDeriv M (u t y) - lam₁ y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      -(∫ t in Set.Icc 0 T, D t) := by
    rw [← integral_add hb_int hbd_int, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc hD_eq
  rw [hsum_eq]
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · rw [integral_Icc_eq_integral_Ioc, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure,
      neg_zero, hu_init, sub_self]
  · let Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ x ↦
      M.freeEnergy (u τ x) - M.freeEnergy (rhoBar₁ x) -
        freeEnergyDeriv M (rhoBar₁ x) * (u τ x - rhoBar₁ x)
    have hdf := contDiffOn_freeEnergyDeriv_local hM
    have hΦ_cont : ∀ τ ∈ Set.Icc 0 T, ContinuousOn (Φ τ) U := fun τ hτ ↦
      ((hM.contDiffOn_freeEnergy.continuousOn.comp (hu_reg τ hτ).1.continuousOn (hu_reg τ hτ).2).sub
        (hM.contDiffOn_freeEnergy.continuousOn.comp hrhoBar₁.continuousOn hmapsBar₁)).sub
        ((hdf.continuousOn.comp hrhoBar₁.continuousOn hmapsBar₁).mul
          ((hu_reg τ hτ).1.continuousOn.sub hrhoBar₁.continuousOn))
    have hpt_deriv : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
        HasDerivAt (fun τ ↦ Φ τ x) ((freeEnergyDeriv M (u t x) - freeEnergyDeriv M (rhoBar₁ x)) *
          (-divergence (current M E₁ (u t)) x)) t := fun t ht x hx ↦ by
      have hr : u t x ∈ M.densityRange := (hu_reg t ht).2 (hΩU (subset_closure hx))
      have hf_at : HasDerivAt M.freeEnergy (freeEnergyDeriv M (u t x)) (u t x) := by
        rw [freeEnergyDeriv_def]
        exact ((hM.contDiffOn_freeEnergy.differentiableOn (by norm_num) _ hr).differentiableAt
          (hM.isOpen_densityRange.mem_nhds hr)).hasDerivAt
      have hu_at := (solvesHydrodynamicEq_iff.mp hu_sol).1 t ht x hx
      exact (((hf_at.comp t hu_at).sub_const (M.freeEnergy (rhoBar₁ x))).sub
        ((hu_at.sub_const (rhoBar₁ x)).const_mul (freeEnergyDeriv M (rhoBar₁ x)))).congr_deriv
        (by ring)
    have hV_cont : ContinuousOn (fun τ ↦ eqQuasiPotential M rhoBar₁ (u τ)) (Set.Icc 0 T) := by
      rw [Metric.continuousOn_iff]; intro s₁ hs₁ ε hε
      let L : ℝ := C' * volume.real M.domain + 1
      have hL : 0 < L := by have : 0 ≤ volume.real M.domain := ENNReal.toReal_nonneg; positivity
      refine ⟨ε / L, div_pos hε hL, fun s₂ hs₂ hdist ↦ ?_⟩
      have hint : ∀ s ∈ Set.Icc 0 T, IntegrableOn (Φ s) M.domain := fun s hs ↦
        (((hΦ_cont s hs).mono hΩU).integrableOn_compact hKc).mono_set subset_closure
      rw [Real.dist_eq, eqQuasiPotential_def, eqQuasiPotential_def]
      change |(∫ x in M.domain, Φ s₂ x) - ∫ x in M.domain, Φ s₁ x| < ε
      rw [← integral_sub (hint s₂ hs₂) (hint s₁ hs₁), ← Real.norm_eq_abs]
      have hle1 : ‖∫ x in M.domain, (Φ s₂ x - Φ s₁ x)‖ ≤ ∫ _ in M.domain, C' * ‖s₂ - s₁‖ := by
        refine norm_integral_le_of_norm_le (integrable_const _) ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
        exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht ↦ (hpt_deriv t ht x hx).hasDerivWithinAt)
          (fun t ht ↦ by
            rw [Real.norm_eq_abs, mul_neg, abs_neg]; exact (hC t ht x hx).trans (le_max_left _ _))
          (convex_Icc 0 T) hs₁ hs₂
      rw [setIntegral_const, smul_eq_mul] at hle1; rw [Real.dist_eq, ← Real.norm_eq_abs] at hdist
      calc ‖∫ x in M.domain, (Φ s₂ x - Φ s₁ x)‖ ≤ volume.real M.domain * (C' * ‖s₂ - s₁‖) := hle1
        _ ≤ L * ‖s₂ - s₁‖ := by dsimp only [L]; nlinarith [norm_nonneg (s₂ - s₁)]
        _ < ε := (lt_div_iff₀' hL).mp hdist
    have hV_deriv : ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (fun τ ↦ eqQuasiPotential M rhoBar₁ (u τ)) (D t) t := fun t ht ↦ by
      have hs : Set.Icc 0 T ∈ 𝓝 t :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
      have ht_cc : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht
      have hφ_cd := contDiffOn_current_local hM hU hE₁ (hu_reg t ht_cc).1 (hu_reg t ht_cc).2
      have hdiv_c : ContinuousOn (divergence (current M E₁ (u t))) U := by
        let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
        have hfd : ContinuousOn (fderiv ℝ (current M E₁ (u t))) U := fun _ hx ↦
          ((hφ_cd.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
        rw [show divergence (current M E₁ (u t)) =
          fun x ↦ ∑ i, ⟪b i, (fderiv ℝ (current M E₁ (u t)) x) (b i)⟫_ℝ from funext fun x ↦ by
            rw [divergence_def]; exact LinearMap.trace_eq_sum_inner _ b]
        exact continuousOn_finsetSum _ fun i _ ↦ continuous_inner.comp_continuousOn
          (continuousOn_const.prodMk (hfd.clm_apply continuousOn_const))
      let Φ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ x ↦
        (freeEnergyDeriv M (u τ x) - freeEnergyDeriv M (rhoBar₁ x)) *
          (-divergence (current M E₁ (u τ)) x)
      have hΦ_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (Φ τ) (volume.restrict M.domain) := by
        filter_upwards [hs] with τ hτ
        exact ((hΦ_cont τ hτ).mono (subset_closure.trans hΩU)).aestronglyMeasurable
          hΩ.isOpen.measurableSet
      have hΦ_int : IntegrableOn (Φ t) M.domain :=
        (((hΦ_cont t ht_cc).mono hΩU).integrableOn_compact hKc).mono_set subset_closure
      have hD_meas : AEStronglyMeasurable (Φ' t) (volume.restrict M.domain) :=
        ((((hdf.continuousOn.comp (hu_reg t ht_cc).1.continuousOn (hu_reg t ht_cc).2).sub
            (hdf.continuousOn.comp hrhoBar₁.continuousOn hmapsBar₁)).mul hdiv_c.neg).mono
          (subset_closure.trans hΩU)).aestronglyMeasurable hΩ.isOpen.measurableSet
      have hΦ'_bd : ∀ᵐ x ∂(volume.restrict M.domain), ∀ τ ∈ Set.Icc 0 T, ‖Φ' τ x‖ ≤ C := by
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx τ hτ
        dsimp only [Φ']; rw [Real.norm_eq_abs, mul_neg, abs_neg]; exact hC τ hτ x hx
      have hΦ'_diff : ∀ᵐ x ∂(volume.restrict M.domain), ∀ τ ∈ Set.Icc 0 T,
          HasDerivAt (fun s ↦ Φ s x) (Φ' τ x) τ := by
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx τ hτ
        exact hpt_deriv τ hτ x hx
      rw [show (fun τ ↦ eqQuasiPotential M rhoBar₁ (u τ)) = fun τ ↦ ∫ x in M.domain, Φ τ x from
        funext fun τ ↦ eqQuasiPotential_def M rhoBar₁ (u τ)]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hΦ_meas hΦ_int hD_meas hΦ'_bd
        (integrable_const C) hΦ'_diff).2
    have hD_int : IntegrableOn D (Set.Icc 0 T) :=
      (hb_int.add hbd_int).neg.congr_fun
        (fun t ht ↦ by dsimp only [Pi.neg_apply, Pi.add_apply]; rw [hD_eq t ht, neg_neg])
        measurableSet_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hV_cont hV_deriv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hD_int)
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, hu_init] at hftc
    linarith

/-- Excess work along a relaxation path equals the equilibrium quasi-potential: when a diffusive
medium starting from `rhoBar₀` evolves under constant equilibrium parameters `(E₁, lam₁, rhoBar₁)`
and relaxes as `T → +∞` (`F(u(T)) → F(rhoBar₁)` and `V_{E₁, λ₁}(u(T)) → 0`),
`excessWork M (fun _ ↦ lam₁) (fun _ ↦ E₁) rhoBar₁ rhoBar₀ u` equals
`eqQuasiPotential M rhoBar₁ rhoBar₀`. -/
theorem excessWork_relaxation_eq_eqQuasiPotential {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {E₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam₁ rhoBar₁ rhoBar₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq₁ : IsEquilibriumState M E₁ lam₁ rhoBar₁) (hE₁ : ContDiffOn ℝ 1 E₁ U)
    (hlam₁_cont : ContinuousOn lam₁ (frontier M.domain))
    (hlam₁ : MapsTo lam₁ (frontier M.domain) M.potentialRange)
    (hrhoBar₁ : ContDiffOn ℝ 1 rhoBar₁ U) (hmapsBar₁ : MapsTo rhoBar₁ U M.densityRange)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_init : u 0 = rhoBar₀)
    (hu_sol : SolvesHydrodynamicEq M (fun _ ↦ E₁) (fun _ ↦ lam₁) (Set.Ici 0) u)
    (hu_reg : ∀ t ∈ Set.Ici 0, ContDiffOn ℝ 2 (u t) U ∧ MapsTo (u t) U M.densityRange)
    (hdom : ∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ M.domain,
      |divergence (current M E₁ (u t)) x| ≤ C ∧
      |freeEnergyDeriv M (u t x) * divergence (current M E₁ (u t)) x| ≤ C)
    (hF_lim : Tendsto (fun T ↦ freeEnergyFunctional M (u T)) atTop
      (𝓝 (freeEnergyFunctional M rhoBar₁)))
    (hV_lim : Tendsto (fun T ↦ eqQuasiPotential M rhoBar₁ (u T)) atTop (𝓝 0))
    (hp_int : IntegrableOn (fun t ↦ instantaneousPower M lam₁ E₁ (u t)) (Set.Ici 0))
    (hb_int : IntegrableOn (fun t ↦ ∫ x in M.domain, ⟪current M E₁ (u t) x,
      Matrix.toEuclideanLin (M.mobility (u t x))⁻¹ (current M E₁ (u t) x)⟫_ℝ) (Set.Ici 0))
    (hbd_int : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional M y (lam₁ y) (u t y)
      (freeEnergyDeriv M (u t y) - lam₁ y) ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain)
      (Set.Ici 0)) :
    excessWork M (fun _ ↦ lam₁) (fun _ ↦ E₁) rhoBar₁ rhoBar₀ u =
      eqQuasiPotential M rhoBar₁ rhoBar₀ := by
  obtain ⟨Mbar, hMbar⟩ := hM.isCompact_closure_domain.exists_bound_of_continuousOn
    (((contDiffOn_freeEnergyDeriv_local hM).continuousOn.comp hrhoBar₁.continuousOn hmapsBar₁).mono
      hΩU)
  rw [excessWork_eq_dissipation hM hbd hU hΩU hu_init hu_sol hu_reg (fun _ _ ↦ hE₁)
    (fun _ _ ↦ ⟨hlam₁_cont, hlam₁⟩)
    (fun T hT ↦ ⟨(hdom T hT).choose, fun t ht x hx ↦ ((hdom T hT).choose_spec t ht x hx).2⟩)
    hF_lim hp_int hb_int hbd_int]
  have h_lhs := (tendsto_setIntegral_Icc_atTop hb_int).add (tendsto_setIntegral_Icc_atTop hbd_int)
  have h_rhs : Tendsto
      (fun T ↦ eqQuasiPotential M rhoBar₁ rhoBar₀ - eqQuasiPotential M rhoBar₁ (u T))
      atTop (𝓝 (eqQuasiPotential M rhoBar₁ rhoBar₀)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hV_lim
  refine tendsto_nhds_unique (h_lhs.congr' ?_) h_rhs
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  obtain ⟨C, hC⟩ := hdom T hT
  have hu_sol_T : SolvesHydrodynamicEq M (fun _ ↦ E₁) (fun _ ↦ lam₁) (Set.Icc 0 T) u := by
    rw [solvesHydrodynamicEq_iff]
    exact ⟨fun t ht ↦ (solvesHydrodynamicEq_iff.mp hu_sol).1 t (Icc_subset_Ici_self ht),
      fun t ht ↦ (solvesHydrodynamicEq_iff.mp hu_sol).2 t (Icc_subset_Ici_self ht)⟩
  refine relaxation_dissipation_Icc_eq_eqQuasiPotential_diff hM hbd hU hΩU hT heq₁ hE₁ hlam₁
    hrhoBar₁ hmapsBar₁ hu_init hu_sol_T (fun t ht ↦ hu_reg t (Icc_subset_Ici_self ht))
    ⟨C + max Mbar 0 * max C 0, fun t ht x hx ↦ ?_⟩
    (hb_int.mono_set Icc_subset_Ici_self) (hbd_int.mono_set Icc_subset_Ici_self)
  have hbar_le : |freeEnergyDeriv M (rhoBar₁ x)| ≤ max Mbar 0 := by
    have h := hMbar x (subset_closure hx); rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  calc |(freeEnergyDeriv M (u t x) - freeEnergyDeriv M (rhoBar₁ x)) *
        divergence (current M E₁ (u t)) x|
      = |freeEnergyDeriv M (u t x) * divergence (current M E₁ (u t)) x -
          freeEnergyDeriv M (rhoBar₁ x) * divergence (current M E₁ (u t)) x| := by ring_nf
    _ ≤ |freeEnergyDeriv M (u t x) * divergence (current M E₁ (u t)) x| +
        |freeEnergyDeriv M (rhoBar₁ x) * divergence (current M E₁ (u t)) x| := abs_sub _ _
    _ = |freeEnergyDeriv M (u t x) * divergence (current M E₁ (u t)) x| +
        |freeEnergyDeriv M (rhoBar₁ x)| * |divergence (current M E₁ (u t)) x| := by
          rw [abs_mul (freeEnergyDeriv M (rhoBar₁ x))]
    _ ≤ C + max Mbar 0 * max C 0 := add_le_add (hC t ht x hx).2
        (mul_le_mul hbar_le ((hC t ht x hx).1.trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))

end ExcessWorkAndRelaxation

end Papers.arxiv_2112_01091

end
