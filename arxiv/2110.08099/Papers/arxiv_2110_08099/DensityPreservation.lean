module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Regular
public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import Papers.arxiv_2110_08099.Model

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Quantile

/-!
# Density Preservation and Euler-Splitting Flow for Topological Cucker–Smale Dynamics

This module develops the measure-density stability, radial probability integral transform, and
Euler-splitting ODE infrastructure underlying Section 4 of Benedetto–Caglioti–Rossi
(arXiv:2110.08099v2):

1. **Measure-inequality characterization and weak-limit stability of `HasBoundedDensity`**:
   characterizing `HasBoundedDensity μ M` for finite measures via
   `μ s ≤ ENNReal.ofReal M * volume s`, and proving stability under weak convergence of
   `ProbabilityMeasure`s via Portmanteau's open-set bound and outer regularity of `volume`.
2. **Radial probability integral transform and shear-damping splitting**:
   proving that when spheres carry zero `ρ`-mass, `y ↦ rankMass ρ x (dist x y)` pushes `ρ` forward
   to `volume.restrict (Ioc 0 1)`, so `∫ y, K (rankMass ρ x (dist x y)) ∂ρ = ∫ z in (0 : ℝ)..1, K z`
   and `topCuckerSmaleField` splits into `topAvgVelocityField` minus linear damping `γ • v`.
3. **Euler-splitting density bound and convergence to `ODE.nonautonomousFlow`**:
   proving exact Haar pushforward bounds for `shearDrift` and `dampedKick` on `E × E`, deducing the
   `M₀ * exp (d * γ * t)` bound for `splitFlow`, proving convergence `splitFlow → nonautonomousFlow`
   via discrete Grönwall, and concluding `HasBoundedDensity` preservation along the exact flow.

## Main declarations

* Bounded-density characterizations and weak limits:
  `HasBoundedDensity.nonneg`, `hasBoundedDensity_iff_measure_le_of_isFiniteMeasure`,
  `tendsto_probabilityMeasure_map_of_tendsto_ae`, `hasBoundedDensity_tendsto`.
* Radial probability integral transform and interaction splitting:
  `HasBoundedDensity.measure_sphere_eq_zero`, `rankMass_map_dist_eq_uniform`,
  `rankMass_map_dist_eq_uniform_of_hasBoundedDensity`, `integral_topCommWeight_eq_integral_Icc`,
  `integral_topCommWeight_eq_integral_Icc_of_continuousOn`, `topAvgVelocityField`,
  `topCuckerSmaleField_eq_topAvgVelocityField_sub`,
  `topCuckerSmaleField_eq_topAvgVelocityField_sub_smul`,
  `topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn`.
* One-step Haar pushforwards and Euler-splitting flow:
  `shearDrift`, `measurePreserving_shearDrift`, `hasBoundedDensity_map_shearDrift`, `dampedKick`,
  `volume_map_dampedKick`, `hasBoundedDensity_map_dampedKick`, `splitOneStep`, `splitIter`,
  `splitFlow`, `hasBoundedDensity_map_splitFlow`.
* Shear-damped nonautonomous ODE flow and $L^\infty$ density preservation:
  `shearDampedField`, `continuous_uncurry_shearDampedField`, `lipschitzWith_shearDampedField`,
  `exists_norm_zero_le_shearDampedField`, `tendsto_splitFlow`,
  `hasBoundedDensity_map_shearDampedFlow`, `eq_nonautonomousFlow_of_hasDerivAt_Ioo`.

## Source correspondence

* Section 1 (``, ``, ``):
  `Papers.arxiv_2110_08099.rankMass_map_dist_eq_uniform`,
  `Papers.arxiv_2110_08099.integral_topCommWeight_eq_integral_Icc`,
  `Papers.arxiv_2110_08099.topAvgVelocityField`,
  `Papers.arxiv_2110_08099.topCuckerSmaleField_eq_topAvgVelocityField_sub_smul`.
* Section 4 (``, ``, ``):
  `Papers.arxiv_2110_08099.hasBoundedDensity_iff_measure_le_of_isFiniteMeasure`,
  `Papers.arxiv_2110_08099.hasBoundedDensity_tendsto`,
  `Papers.arxiv_2110_08099.hasBoundedDensity_map_splitFlow`,
  `Papers.arxiv_2110_08099.tendsto_splitFlow`,
  `Papers.arxiv_2110_08099.hasBoundedDensity_map_shearDampedFlow`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2110_08099

/-! ### 1. Measure-Inequality Characterization and Weak-Limit Stability of `HasBoundedDensity` -/
section BoundedDensityWeakLimit

/-- Any nonzero measure with `HasBoundedDensity μ M` on a $\sigma$-finite `volume` space has
nonnegative density bound `0 ≤ M`. -/
theorem HasBoundedDensity.nonneg {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    {μ : Measure E} [Measure.HaveLebesgueDecomposition μ volume] [NeZero μ] {M : ℝ}
    (h : HasBoundedDensity μ M) : 0 ≤ M := by
  by_contra hlt
  have h0 : μ univ ≤ 0 := by
    simpa [ENNReal.ofReal_eq_zero.mpr (not_le.mp hlt).le] using h.measure_le univ
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp (le_antisymm h0 bot_le))

/-- For a finite measure `μ` on a space with $\sigma$-finite `volume`, `HasBoundedDensity μ M`
holds if and only if `μ s ≤ ENNReal.ofReal M * volume s` for every measurable set `s`. -/
theorem hasBoundedDensity_iff_measure_le_of_isFiniteMeasure {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (μ : Measure E) [IsFiniteMeasure μ] (M : ℝ) :
    HasBoundedDensity μ M ↔
      ∀ s : Set E, MeasurableSet s → μ s ≤ ENNReal.ofReal M * volume s := by
  constructor
  · exact fun h s _ ↦ h.measure_le s
  · intro hle
    have hac : μ ≪ volume := Measure.AbsolutelyContinuous.mk fun s hs hvol ↦
      le_antisymm ((hle s hs).trans_eq (by rw [hvol, mul_zero])) bot_le
    rw [hasBoundedDensity_iff]
    refine ⟨hac, ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv μ volume) fun s hs _ ↦ ?_⟩
    rw [Measure.setLIntegral_rnDeriv hac s, setLIntegral_const]; exact hle s hs

/-- Dominated convergence for pushforwards of a `ProbabilityMeasure`: if `Φs i → Φ` almost
everywhere along a countably generated filter `L`, then `μ.map (Φs i) → μ.map Φ` weakly. -/
theorem tendsto_probabilityMeasure_map_of_tendsto_ae {X Y ι : Type*} {L : Filter ι}
    [L.IsCountablyGenerated] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : ProbabilityMeasure X) {Φs : ι → X → Y} {Φ : X → Y}
    (hΦs : ∀ i, AEMeasurable (Φs i) (μ : Measure X)) (hΦ : AEMeasurable Φ (μ : Measure X))
    (htend : ∀ᵐ x ∂(μ : Measure X), Tendsto (fun i ↦ Φs i x) L (𝓝 (Φ x))) :
    Tendsto (fun i ↦ μ.map (Φs i)) L (𝓝 (μ.map Φ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
  have hint_eq (i : ι) :
      ∫ y, g y ∂(μ.map (Φs i) : Measure Y) = ∫ x, g (Φs i x) ∂(μ : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map (hΦs i) g.continuous.aestronglyMeasurable]
  have hint_lim : ∫ y, g y ∂(μ.map Φ : Measure Y) = ∫ x, g (Φ x) ∂(μ : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hΦ g.continuous.aestronglyMeasurable]
  simp_rw [hint_eq, hint_lim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖g‖)
    (.of_forall fun i ↦ g.continuous.aestronglyMeasurable.comp_aemeasurable (hΦs i))
    (.of_forall fun i ↦ .of_forall fun x ↦ g.norm_coe_le_norm (Φs i x)) (integrable_const ‖g‖) ?_
  filter_upwards [htend] with x hx using (g.continuous.tendsto (Φ x)).comp hx

/-- Weak limits of `ProbabilityMeasure`s preserve `HasBoundedDensity` with the same bound `M`
whenever `volume` is $\sigma$-finite and outer regular. -/
theorem hasBoundedDensity_tendsto {X ι : Type*} {L : Filter ι} [L.NeBot]
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasureSpace X] [OpensMeasurableSpace X]
    [SigmaFinite (volume : Measure X)] [(volume : Measure X).OuterRegular]
    {μ : ProbabilityMeasure X} {μs : ι → ProbabilityMeasure X}
    (hlim : Tendsto μs L (𝓝 μ)) {M : ℝ}
    (hM : ∀ i, HasBoundedDensity (μs i : Measure X) M) :
    HasBoundedDensity (μ : Measure X) M := by
  obtain ⟨i₀⟩ := L.nonempty_of_neBot
  rw [hasBoundedDensity_iff_measure_le_of_isFiniteMeasure]; intro s _
  set c : ℝ≥0∞ := ENNReal.ofReal M
  have hc_top : c ≠ ∞ := ENNReal.ofReal_ne_top
  by_cases hc0 : c = 0
  · have hμ0 : (μs i₀ : Measure X) univ ≤ 0 := by simpa [c, hc0] using (hM i₀).measure_le univ
    exact absurd (le_antisymm hμ0 bot_le) (by simp)
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨U, hsU, hU_open, hU_vol⟩ := Set.exists_isOpen_le_add s (volume : Measure X)
      (ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr hδ.ne', hc_top⟩)
    have hliminf_le : (L.liminf fun i ↦ (μs i : Measure X) U) ≤ c * volume U :=
      (Filter.liminf_le_liminf (.of_forall fun i ↦ (hM i).measure_le U)).trans_eq
        (liminf_const (c * volume U))
    calc (μ : Measure X) s ≤ (μ : Measure X) U := measure_mono hsU
      _ ≤ L.liminf fun i ↦ (μs i : Measure X) U :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU_open
      _ ≤ c * (volume s + (δ : ℝ≥0∞) / c) := hliminf_le.trans (by gcongr)
      _ = c * volume s + δ := by rw [mul_add, ENNReal.mul_div_cancel hc0 hc_top]
end BoundedDensityWeakLimit

/-! ### 2. Radial Probability Integral Transform and Shear-Damping Splitting -/
section RadialPIT

/-- Any measure with `HasBoundedDensity` on a nontrivial finite-dimensional real normed Haar space
assigns zero measure to every metric sphere. -/
theorem HasBoundedDensity.measure_sphere_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {ρ : Measure E} {M : ℝ}
    (hρ : HasBoundedDensity ρ M) (x : E) (r : ℝ) : ρ (Metric.sphere x r) = 0 :=
  ((hasBoundedDensity_iff ρ M).mp hρ).1 (Measure.addHaar_sphere volume x r)

/-- **Radial probability integral transform for `rankMass`.** If a Borel probability measure `ρ`
assigns zero mass to every sphere centered at `x`, then `y ↦ rankMass ρ x (dist x y)` pushes `ρ`
forward to `volume.restrict (Ioc 0 1)`. -/
theorem rankMass_map_dist_eq_uniform {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ] (x : E)
    (hsphere : ∀ r : ℝ, ρ (Metric.sphere x r) = 0) :
    ρ.map (fun y ↦ rankMass ρ x (dist x y)) = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have hdist_meas : Measurable fun y : E ↦ dist x y :=
    (continuous_const.dist continuous_id).measurable
  let ν : Measure ℝ := ρ.map fun y ↦ dist x y
  have hν_atom : NullSingletonClass ν := ⟨fun r ↦ by
    rw [Measure.map_apply hdist_meas (measurableSet_singleton r),
      show (fun y : E ↦ dist x y) ⁻¹' {r} = Metric.sphere x r by
        ext y; simp [Metric.mem_sphere, dist_comm]]
    exact hsphere r⟩
  have hcdf_eq (r : ℝ) : ProbabilityTheory.cdf ν r = rankMass ρ x r := by
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def,
      Measure.map_apply hdist_meas measurableSet_Iic, rankMass_def,
      show (fun y : E ↦ dist x y) ⁻¹' Set.Iic r = Metric.closedBall x r by
        ext y; simp [Metric.mem_closedBall, dist_comm]]
  rw [show (fun y : E ↦ rankMass ρ x (dist x y)) = ProbabilityTheory.cdf ν ∘ fun y ↦ dist x y from
      funext fun y ↦ (hcdf_eq (dist x y)).symm,
    ← Measure.map_map (ProbabilityTheory.cdf ν).mono.measurable hdist_meas,
    Measure.cdf_map_eq_volume_restrict ν, restrict_Ioc_eq_restrict_Icc]

/-- For a bounded-density probability measure `ρ` on a nontrivial finite-dimensional real normed
Haar space (such as `EuclideanSpace ℝ (Fin d)` with `[NeZero d]`), `y ↦ rankMass ρ x (dist x y)`
pushes `ρ` forward to `volume.restrict (Ioc 0 1)`. -/
theorem rankMass_map_dist_eq_uniform_of_hasBoundedDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {M : ℝ} (hρ : HasBoundedDensity ρ M) (x : E) :
    ρ.map (fun y ↦ rankMass ρ x (dist x y)) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
  rankMass_map_dist_eq_uniform ρ x (hρ.measure_sphere_eq_zero x)

private theorem measurable_rankMass_dist {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ρ : Measure E) [IsFiniteMeasure ρ] (x : E) :
    Measurable fun y : E ↦ rankMass ρ x (dist x y) :=
  (Monotone.measurable fun _ _ hr ↦ rankMass_mono ρ x hr).comp
    (continuous_const.dist continuous_id).measurable

/-- **Exact radial-rank integral identity.** For any bounded-density probability measure `ρ` on
`EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) and any interval-integrable kernel `K : ℝ → ℝ` on
`[0, 1]`, `∫ y, K (rankMass ρ x (dist x y)) ∂ρ = ∫ z in (0 : ℝ)..1, K z` independently of `x`. -/
theorem integral_topCommWeight_eq_integral_Icc {d : ℕ} [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] {M : ℝ}
    (hρ : HasBoundedDensity ρ M) {K : ℝ → ℝ} (hK : IntervalIntegrable K volume 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, K (rankMass ρ x (dist x y)) ∂ρ = ∫ z in (0 : ℝ)..1, K z := by
  have hmap := rankMass_map_dist_eq_uniform_of_hasBoundedDensity hρ x
  have hK_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hK
  rw [intervalIntegral.integral_of_le zero_le_one, ← hmap,
    integral_map (measurable_rankMass_dist ρ x).aemeasurable (hmap ▸ hK_int.aestronglyMeasurable)]

/-- Specialization of `integral_topCommWeight_eq_integral_Icc` to kernels continuous on `[0, 1]`. -/
theorem integral_topCommWeight_eq_integral_Icc_of_continuousOn {d : ℕ} [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] {M : ℝ}
    (hρ : HasBoundedDensity ρ M) {K : ℝ → ℝ} (hK : ContinuousOn K (Set.Icc 0 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, K (rankMass ρ x (dist x y)) ∂ρ = ∫ z in (0 : ℝ)..1, K z :=
  integral_topCommWeight_eq_integral_Icc hρ (hK.intervalIntegrable_of_Icc zero_le_one) x

/-- The velocity-weighted topological interaction average
$A[\rho, f](x) := \int K(M[\rho](x, \mathrm{dist}(x, y))) w \, df(y, w)$. -/
def topAvgVelocityField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (K : ℝ → ℝ) (ρ : Measure E) (f : Measure (E × E)) (x : E) : E :=
  ∫ p : E × E, K (rankMass ρ x (dist x p.1)) • p.2 ∂f

theorem topAvgVelocityField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (K : ℝ → ℝ) (ρ : Measure E) (f : Measure (E × E)) (x : E) :
    topAvgVelocityField K ρ f x = ∫ p : E × E, K (rankMass ρ x (dist x p.1)) • p.2 ∂f := rfl

/-- General decomposition of `topCuckerSmaleField` into `topAvgVelocityField` minus linear velocity
damping weighted by the `spatialMarginal f`-integral of the communication kernel. -/
theorem topCuckerSmaleField_eq_topAvgVelocityField_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {K : ℝ → ℝ} {ρ : Measure E} [IsProbabilityMeasure ρ] {f : Measure (E × E)}
    [IsProbabilityMeasure f] (hf_vel : Integrable Prod.snd f)
    (hK_meas : Measurable ((Set.Icc (0 : ℝ) 1).domRestrict K))
    (hK_bdd : ∃ C, ∀ z ∈ Set.Icc (0 : ℝ) 1, |K z| ≤ C) (x v : E) :
    topCuckerSmaleField K ρ f x v =
      topAvgVelocityField K ρ f x - (∫ y, K (rankMass ρ x (dist x y)) ∂spatialMarginal f) • v := by
  obtain ⟨C, hC⟩ := hK_bdd
  let w : E → ℝ := fun y ↦ K (rankMass ρ x (dist x y))
  have hw_meas : Measurable w := hK_meas.comp ((measurable_rankMass_dist ρ x).subtype_mk
    (h := fun y ↦ rankMass_mem_Icc ρ x (dist x y)))
  have hw_bdd (y : E) : ‖w y‖ ≤ max C 0 :=
    (Real.norm_eq_abs _ ▸ hC _ (rankMass_mem_Icc ρ x (dist x y))).trans (le_max_left C 0)
  have hint1 : Integrable (fun p : E × E ↦ w p.1 • p.2) f :=
    hf_vel.bdd_smul (max C 0) (hw_meas.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p ↦ hw_bdd p.1)
  have hint2 : Integrable (fun p : E × E ↦ w p.1 • v) f :=
    (Integrable.of_bound (μ := f) (hw_meas.comp measurable_fst).aestronglyMeasurable (max C 0)
      (.of_forall fun p : E × E ↦ hw_bdd p.1)).smul_const v
  rw [topCuckerSmaleField_def, topAvgVelocityField_def]
  change (∫ p, w p.1 • (p.2 - v) ∂f) = (∫ p, w p.1 • p.2 ∂f) - (∫ y, w y ∂spatialMarginal f) • v
  simp_rw [smul_sub]
  rw [integral_sub hint1 hint2, integral_smul_const, spatialMarginal_def,
    integral_map measurable_fst.aemeasurable hw_meas.aestronglyMeasurable]

/-- **Exact shear-damping splitting of `topCuckerSmaleField`.** When `spatialMarginal f` has bounded
density on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), `f` has integrable velocity projection, and
`K` is bounded and measurable, the self-consistent topological Cucker–Smale field splits into
`topAvgVelocityField` minus constant linear damping `(∫ z in 0..1, K z) • v`. -/
theorem topCuckerSmaleField_eq_topAvgVelocityField_sub_smul {d : ℕ} [NeZero d] {K : ℝ → ℝ}
    {f : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure f]
    {M_ρ : ℝ} (hρ : HasBoundedDensity (spatialMarginal f) M_ρ) (hf_vel : Integrable Prod.snd f)
    (hK_meas : Measurable K) (hK_bdd : ∃ C, ∀ z ∈ Set.Icc (0 : ℝ) 1, |K z| ≤ C)
    (x v : EuclideanSpace ℝ (Fin d)) :
    topCuckerSmaleField K (spatialMarginal f) f x v =
      topAvgVelocityField K (spatialMarginal f) f x - (∫ z in (0 : ℝ)..1, K z) • v := by
  obtain ⟨C, hC⟩ := hK_bdd
  have hK_int : IntervalIntegrable K volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (Integrable.of_bound hK_meas.aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (.of_forall fun z hz ↦ Real.norm_eq_abs _ ▸ hC z ⟨hz.1.le, hz.2⟩)))
  rw [topCuckerSmaleField_eq_topAvgVelocityField_sub hf_vel (hK_meas.comp measurable_subtype_coe)
    ⟨C, hC⟩, integral_topCommWeight_eq_integral_Icc hρ hK_int x]

/-- Continuous-kernel version of `topCuckerSmaleField_eq_topAvgVelocityField_sub_smul`. -/
theorem topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {f : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure f] {M_ρ : ℝ} (hρ : HasBoundedDensity (spatialMarginal f) M_ρ)
    (hf_vel : Integrable Prod.snd f) (hK : ContinuousOn K (Set.Icc 0 1))
    (x v : EuclideanSpace ℝ (Fin d)) :
    topCuckerSmaleField K (spatialMarginal f) f x v =
      topAvgVelocityField K (spatialMarginal f) f x - (∫ z in (0 : ℝ)..1, K z) • v := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  rw [topCuckerSmaleField_eq_topAvgVelocityField_sub hf_vel
    (continuousOn_iff_continuous_domRestrict.mp hK).measurable
    ⟨C, fun z hz ↦ Real.norm_eq_abs _ ▸ hC z hz⟩,
    integral_topCommWeight_eq_integral_Icc_of_continuousOn hρ hK x]
end RadialPIT

/-! ### 3. One-Step Haar Pushforwards and Euler-Splitting Flow -/
section OneStepMaps
section Defs
variable {E : Type*} [AddGroup E] [SMul ℝ E]

/-- One-step spatial shear drift `(x, v) ↦ (x + h • v, v)` on phase space `E × E`. -/
def shearDrift (h : ℝ) (p : E × E) : E × E := (p.1 + h • p.2, p.2)
theorem shearDrift_def (h : ℝ) (p : E × E) : shearDrift h p = (p.1 + h • p.2, p.2) := rfl
@[simp, grind =]
theorem shearDrift_apply (h : ℝ) (x v : E) : shearDrift h (x, v) = (x + h • v, v) := rfl

/-- One-step damped velocity kick `(x, v) ↦ (x, exp (-γ * h) • v + h • A x)` on `E × E`. -/
def dampedKick (γ h : ℝ) (A : E → E) (p : E × E) : E × E :=
  (p.1, Real.exp (-γ * h) • p.2 + h • A p.1)
theorem dampedKick_def (γ h : ℝ) (A : E → E) (p : E × E) :
    dampedKick γ h A p = (p.1, Real.exp (-γ * h) • p.2 + h • A p.1) := rfl
@[simp, grind =]
theorem dampedKick_apply (γ h : ℝ) (A : E → E) (x v : E) :
    dampedKick γ h A (x, v) = (x, Real.exp (-γ * h) • v + h • A x) := rfl

/-- Single Lie–Trotter/Euler splitting step at time `s` with step size `h`. -/
def splitOneStep (A : ℝ → E → E) (γ s h : ℝ) (p : E × E) : E × E :=
  dampedKick γ h (A s) (shearDrift h p)
theorem splitOneStep_def (A : ℝ → E → E) (γ s h : ℝ) (p : E × E) :
    splitOneStep A γ s h p = dampedKick γ h (A s) (shearDrift h p) := rfl
@[simp, grind =]
theorem splitOneStep_apply (A : ℝ → E → E) (γ s h : ℝ) (x v : E) :
    splitOneStep A γ s h (x, v) = (x + h • v, Real.exp (-γ * h) • v + h • A s (x + h • v)) := rfl

/-- Iteration of `k` Euler-splitting steps of step size `h` starting at time `0`. -/
def splitIter (A : ℝ → E → E) (γ h : ℝ) : ℕ → E × E → E × E
  | 0, p => p
  | k + 1, p => splitOneStep A γ ((k : ℝ) * h) h (splitIter A γ h k p)
@[simp, grind =]
theorem splitIter_zero (A : ℝ → E → E) (γ h : ℝ) (p : E × E) : splitIter A γ h 0 p = p := rfl
@[simp, grind =]
theorem splitIter_succ (A : ℝ → E → E) (γ h : ℝ) (k : ℕ) (p : E × E) :
    splitIter A γ h (k + 1) p = splitOneStep A γ ((k : ℝ) * h) h (splitIter A γ h k p) := rfl

/-- The `(n + 1)`-step Euler-splitting map on `[0, t]` with step size `h = t / (n + 1)`. -/
def splitFlow (A : ℝ → E → E) (γ t : ℝ) (n : ℕ) (p : E × E) : E × E :=
  splitIter A γ (t / ((n : ℝ) + 1)) (n + 1) p
theorem splitFlow_def (A : ℝ → E → E) (γ t : ℝ) (n : ℕ) (p : E × E) :
    splitFlow A γ t n p = splitIter A γ (t / ((n : ℝ) + 1)) (n + 1) p := rfl
theorem splitFlow_eq (A : ℝ → E → E) (γ t : ℝ) (n : ℕ) :
    splitFlow A γ t n = splitIter A γ (t / ((n : ℝ) + 1)) (n + 1) := rfl

end Defs

section ZeroAndMeasurable

@[simp] theorem shearDrift_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E × E) :
    shearDrift 0 p = p := by rcases p with ⟨x, v⟩; simp [shearDrift]

@[simp] theorem dampedKick_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : ℝ) (A : E → E)
    (p : E × E) : dampedKick γ 0 A p = p := by rcases p with ⟨x, v⟩; simp [dampedKick]

@[simp] theorem splitFlow_zero_time {E : Type*} [AddCommGroup E] [Module ℝ E] (A : ℝ → E → E)
    (γ : ℝ) (n : ℕ) (p : E × E) : splitFlow A γ 0 n p = p := by
  rw [splitFlow_def, zero_div]
  suffices ∀ k, splitIter A γ 0 k p = p from this (n + 1)
  intro k; induction k with
  | zero => rfl
  | succ k ih => rw [splitIter_succ, ih, splitOneStep_def, shearDrift_zero, dampedKick_zero]

/-- Spatial shear drift is continuous (hence measurable). -/
theorem continuous_shearDrift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℝ) :
    Continuous (shearDrift (E := E) h) := by unfold shearDrift; fun_prop

/-- `dampedKick γ h A` is measurable whenever `A : E → E` is measurable. -/
theorem measurable_dampedKick {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (γ h : ℝ) {A : E → E}
    (hA : Measurable A) : Measurable (dampedKick γ h A) :=
  measurable_fst.prodMk
    ((measurable_snd.const_smul (Real.exp (-γ * h))).add ((hA.comp measurable_fst).const_smul h))

private theorem measurable_splitIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A : ℝ → E → E}
    (hA : ∀ s, Measurable (A s)) (γ h : ℝ) : ∀ k : ℕ, Measurable (splitIter A γ h k)
  | 0 => measurable_id
  | k + 1 => ((measurable_dampedKick γ h (hA ((k : ℝ) * h))).comp
      (continuous_shearDrift h).measurable).comp (measurable_splitIter hA γ h k)

/-- `splitFlow A γ t n` is measurable whenever `A s` is measurable for every `s`. -/
theorem measurable_splitFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A : ℝ → E → E}
    (hA : ∀ s, Measurable (A s)) (γ t : ℝ) (n : ℕ) : Measurable (splitFlow A γ t n) :=
  measurable_splitIter hA γ (t / ((n : ℝ) + 1)) (n + 1)

end ZeroAndMeasurable

section HaarPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Spatial shear drift `(x, v) ↦ (x + h • v, v)` preserves product Haar `volume` on `E × E`. -/
theorem measurePreserving_shearDrift (h : ℝ) :
    MeasurePreserving (shearDrift (E := E) h) volume volume := by
  have hmeas : Measurable (shearDrift (E := E) h) := (continuous_shearDrift h).measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas hs),
    Measure.prod_apply_symm hs]
  exact lintegral_congr fun v ↦ measure_preimage_add_right volume (h • v)
    ((fun x : E ↦ (x, v)) ⁻¹' s)

/-- Spatial shear drift preserves `HasBoundedDensity` with the exact same density bound `M`. -/
theorem hasBoundedDensity_map_shearDrift {μ : Measure (E × E)} [IsFiniteMeasure μ] {M : ℝ}
    (hμ : HasBoundedDensity μ M) (h : ℝ) : HasBoundedDensity (μ.map (shearDrift h)) M := by
  have hmeas : Measurable (shearDrift (E := E) h) := (continuous_shearDrift h).measurable
  have _ : IsFiniteMeasure (μ.map (shearDrift h)) := Measure.isFiniteMeasure_map μ (shearDrift h)
  rw [hasBoundedDensity_iff_measure_le_of_isFiniteMeasure]; intro s hs
  rw [Measure.map_apply hmeas hs]
  exact (hμ.measure_le _).trans_eq (by
    rw [← Measure.map_apply hmeas hs, (measurePreserving_shearDrift h).map_eq])

/-- Exact Jacobian pushforward of `volume` on `E × E` under `dampedKick γ h A`: velocities contract
by `exp (-γ * h)` in each of the `finrank ℝ E` directions. -/
theorem volume_map_dampedKick (γ h : ℝ) {A : E → E} (hA : Measurable A) :
    (volume : Measure (E × E)).map (dampedKick γ h A) =
      ENNReal.ofReal (Real.exp ((Module.finrank ℝ E : ℝ) * γ * h)) • volume := by
  have hmeas : Measurable (dampedKick γ h A) := measurable_dampedKick γ h hA
  ext s hs
  rw [Measure.map_apply hmeas hs, smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_apply (hmeas hs), Measure.prod_apply hs, ← lintegral_const_mul _
      (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (dampedKick γ h A ⁻¹' s) =
      (Real.exp (-γ * h) • ·) ⁻¹' ((· + h • A x) ⁻¹' (Prod.mk x ⁻¹' s)) := rfl
  rw [hpre, Measure.addHaar_preimage_smul volume (Real.exp_ne_zero _), measure_preimage_add_right]
  congr 2; rw [← Real.exp_nat_mul, ← Real.exp_neg, abs_of_pos (Real.exp_pos _)]; congr 1; ring

/-- Pushing forward a finite measure with `HasBoundedDensity μ M` along `dampedKick γ h A` yields
`HasBoundedDensity` with bound `M * exp (finrank ℝ E * γ * h)`. -/
theorem hasBoundedDensity_map_dampedKick_finrank {μ : Measure (E × E)} [IsFiniteMeasure μ] {M : ℝ}
    (hμ : HasBoundedDensity μ M) (γ h : ℝ) {A : E → E} (hA : Measurable A) :
    HasBoundedDensity (μ.map (dampedKick γ h A))
      (M * Real.exp ((Module.finrank ℝ E : ℝ) * γ * h)) := by
  have hmeas : Measurable (dampedKick γ h A) := measurable_dampedKick γ h hA
  have _ : IsFiniteMeasure (μ.map (dampedKick γ h A)) :=
    Measure.isFiniteMeasure_map μ (dampedKick γ h A)
  rw [hasBoundedDensity_iff_measure_le_of_isFiniteMeasure]; intro s hs
  rw [Measure.map_apply hmeas hs]
  exact (hμ.measure_le _).trans_eq (by
    rw [← Measure.map_apply hmeas hs, volume_map_dampedKick γ h hA, smul_apply, smul_eq_mul,
      ← mul_assoc, ENNReal.ofReal_mul' (Real.exp_pos _).le])

end HaarPushforward

section EuclideanSplittingDensity

/-- On `EuclideanSpace ℝ (Fin d)`, `dampedKick γ h A` multiplies a `HasBoundedDensity` bound `M` by
`exp (d * γ * h)`. -/
theorem hasBoundedDensity_map_dampedKick {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] {M : ℝ}
    (hμ : HasBoundedDensity μ M) (γ h : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : Measurable A) :
    HasBoundedDensity (μ.map (dampedKick γ h A)) (M * Real.exp ((d : ℝ) * γ * h)) := by
  simpa [finrank_euclideanSpace_fin] using hasBoundedDensity_map_dampedKick_finrank hμ γ h hA

private theorem hasBoundedDensity_map_splitIter {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ∀ s, Measurable (A s))
    {f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure f₀]
    {M₀ : ℝ} (hf₀ : HasBoundedDensity f₀ M₀) (γ h : ℝ) :
    ∀ k : ℕ, HasBoundedDensity (f₀.map (splitIter A γ h k))
      (M₀ * Real.exp ((k : ℝ) * ((d : ℝ) * γ * h)))
  | 0 => by simpa [splitIter] using hf₀
  | k + 1 => by
      have ih := hasBoundedDensity_map_splitIter hA hf₀ γ h k
      have hk_meas := measurable_splitIter hA γ h k
      have hs_meas := (continuous_shearDrift (E := EuclideanSpace ℝ (Fin d)) h).measurable
      have hd_meas := measurable_dampedKick γ h (hA ((k : ℝ) * h))
      have _ : IsFiniteMeasure (f₀.map (splitIter A γ h k)) := Measure.isFiniteMeasure_map _ _
      have _ : IsFiniteMeasure ((f₀.map (splitIter A γ h k)).map (shearDrift h)) :=
        Measure.isFiniteMeasure_map _ _
      have hstep := hasBoundedDensity_map_dampedKick
        (hasBoundedDensity_map_shearDrift ih h) γ h (hA ((k : ℝ) * h))
      rw [Measure.map_map hd_meas hs_meas, Measure.map_map (hd_meas.comp hs_meas) hk_meas] at hstep
      rwa [show M₀ * Real.exp ((k : ℝ) * ((d : ℝ) * γ * h)) * Real.exp ((d : ℝ) * γ * h) =
        M₀ * Real.exp (((k + 1 : ℕ) : ℝ) * ((d : ℝ) * γ * h)) by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring] at hstep

/-- **Exact `n`-step Euler-splitting density bound.** Pushing forward a finite measure `f₀` with
`HasBoundedDensity f₀ M₀` along `splitFlow A γ t n` preserves `HasBoundedDensity` with bound
`M₀ * exp (d * γ * t)`. -/
theorem hasBoundedDensity_map_splitFlow {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ∀ s, Measurable (A s))
    {f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure f₀]
    {M₀ : ℝ} (hf₀ : HasBoundedDensity f₀ M₀) (γ t : ℝ) (n : ℕ) :
    HasBoundedDensity (f₀.map (splitFlow A γ t n)) (M₀ * Real.exp ((d : ℝ) * γ * t)) := by
  have h := hasBoundedDensity_map_splitIter hA hf₀ γ (t / ((n : ℝ) + 1)) (n + 1)
  have h_eq : ((↑(n + 1) : ℝ) * ((d : ℝ) * γ * (t / ((n : ℝ) + 1)))) = (d : ℝ) * γ * t := by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  rw [splitFlow_eq, ← h_eq]; exact h

end EuclideanSplittingDensity
end OneStepMaps

/-! ### 4. Convergence to `ODE.nonautonomousFlow` and Exact Shear-Damped Density Bound -/
section ShearDampedODE
section VectorField

/-- Phase-space vector field `(x, v) ↦ (v, A s x - γ • v)` of `X' = V, V' = A(s, X) - γ V`. -/
def shearDampedField {E : Type*} [AddGroup E] [SMul ℝ E]
    (A : ℝ → E → E) (γ : ℝ) (s : ℝ) (p : E × E) : E × E := (p.2, A s p.1 - γ • p.2)
theorem shearDampedField_def {E : Type*} [AddGroup E] [SMul ℝ E]
    (A : ℝ → E → E) (γ : ℝ) (s : ℝ) (p : E × E) :
    shearDampedField A γ s p = (p.2, A s p.1 - γ • p.2) := rfl
@[simp, grind =]
theorem shearDampedField_apply {E : Type*} [AddGroup E] [SMul ℝ E]
    (A : ℝ → E → E) (γ : ℝ) (s : ℝ) (x v : E) :
    shearDampedField A γ s (x, v) = (v, A s x - γ • v) := rfl

/-- Joint continuity of `shearDampedField A γ` from joint continuity of `A`. -/
theorem continuous_uncurry_shearDampedField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E → E} (hA_cont : Continuous (uncurry A)) (γ : ℝ) :
    Continuous (uncurry (shearDampedField A γ)) := by
  have hA' : Continuous fun q : ℝ × (E × E) ↦ A q.1 q.2.1 :=
    hA_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  rw [show uncurry (shearDampedField A γ) = fun q : ℝ × (E × E) ↦ (q.2.2, A q.1 q.2.1 - γ • q.2.2)
    by ext ⟨s, ⟨x, v⟩⟩ <;> rfl]
  fun_prop

/-- Global spatial Lipschitz bound for `shearDampedField A γ s`: no velocity truncation is needed
because `(x, v) ↦ v` and `(x, v) ↦ γ • v` are globally linear. -/
theorem lipschitzWith_shearDampedField {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E → E} {L_A : ℝ≥0} (γ : ℝ) (hA_lip : ∀ s, LipschitzWith L_A (A s)) (s : ℝ) :
    LipschitzWith (max 1 (L_A + ‖γ‖₊)) (shearDampedField A γ s) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Prod.dist_eq, shearDampedField_def, shearDampedField_def]
  refine max_le ?_ ?_
  · calc dist p.2 q.2 ≤ 1 * dist p q := by rw [one_mul]; exact le_max_right _ _
      _ ≤ (↑(max (1 : ℝ≥0) (L_A + ‖γ‖₊)) : ℝ) * dist p q := by
          gcongr; exact_mod_cast le_max_left 1 (L_A + ‖γ‖₊)
  · rw [dist_eq_norm, show (A s p.1 - γ • p.2) - (A s q.1 - γ • q.2) =
        (A s p.1 - A s q.1) - γ • (p.2 - q.2) by rw [smul_sub]; abel]
    calc ‖(A s p.1 - A s q.1) - γ • (p.2 - q.2)‖
        ≤ (L_A : ℝ) * dist p.1 q.1 + ‖γ‖ * dist p.2 q.2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, dist_eq_norm, dist_eq_norm]
          exact add_le_add ((hA_lip s).norm_sub_le p.1 q.1) le_rfl
      _ ≤ ((L_A + ‖γ‖₊ : ℝ≥0) : ℝ) * dist p q := by
          push_cast; rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) L_A.coe_nonneg)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg γ))
      _ ≤ (↑(max (1 : ℝ≥0) (L_A + ‖γ‖₊)) : ℝ) * dist p q := by
          gcongr; exact_mod_cast le_max_right 1 (L_A + ‖γ‖₊)

/-- Reference-point bound at `0 : E × E` for `shearDampedField A γ` from a bound on
`s ↦ ‖A s 0‖`. -/
theorem exists_norm_zero_le_shearDampedField {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] {A : ℝ → E → E} (γ : ℝ) (hA_bound : ∃ B_A, ∀ s, ‖A s 0‖ ≤ B_A) :
    ∃ M, ∀ s, ‖shearDampedField A γ s 0‖ ≤ M := by
  obtain ⟨B_A, hB⟩ := hA_bound
  refine ⟨max B_A 0, fun s ↦ ?_⟩
  rw [show shearDampedField A γ s 0 = (0, A s 0) by simp [shearDampedField_def], Prod.norm_mk,
    norm_zero]
  exact max_le (le_max_right B_A 0) ((hB s).trans (le_max_left B_A 0))

end VectorField

section EulerSplittingConvergence

private theorem exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith

private theorem abs_exp_sub_one_le (s : ℝ) : |Real.exp s - 1| ≤ |s| * Real.exp |s| := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hs)), abs_of_nonneg hs]
    exact exp_sub_one_le_mul_exp s
  · have hle : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs.le
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_of_neg hs,
      show 1 - Real.exp s = Real.exp s * (Real.exp (-s) - 1) by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]]
    exact (mul_le_mul hle (exp_sub_one_le_mul_exp (-s))
      (sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hs.le))) zero_le_one).trans_eq (one_mul _)

private theorem abs_exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have hderiv (s : ℝ) : HasDerivAt (fun r ↦ Real.exp r - 1 - r) (Real.exp s - 1) s :=
    (((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hint_eq : ∫ s in (0 : ℝ)..u, (Real.exp s - 1) = Real.exp u - 1 - u := by
    simpa only [Real.exp_zero, sub_self, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 u)
  rw [← Real.norm_eq_abs, ← hint_eq]
  have hbound : ∀ s ∈ Set.uIoc 0 u, ‖Real.exp s - 1‖ ≤ |u| * Real.exp |u| := fun s hs ↦ by
    have hsa : |s| ≤ |u| := by
      rcases le_total 0 u with hu | hu
      · rw [Set.uIoc_of_le hu] at hs; rw [abs_of_nonneg hs.1.le, abs_of_nonneg hu]; exact hs.2
      · rw [Set.uIoc_of_ge hu] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hu]; linarith [hs.1]
    rw [Real.norm_eq_abs]; exact (abs_exp_sub_one_le s).trans (by gcongr)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq
    (by rw [sub_zero, ← sq_abs]; ring)

private theorem dist_splitOneStep_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E → E} {L_A : ℝ≥0} (hA_lip : ∀ s, LipschitzWith L_A (A s)) (γ s : ℝ)
    {h t : ℝ} (hh0 : 0 ≤ h) (hht : h ≤ t) (p q : E × E) :
    dist (splitOneStep A γ s h p) (splitOneStep A γ s h q) ≤
      (1 + (1 + |γ| * Real.exp (|γ| * t) + (L_A : ℝ) * (1 + t)) * h) * dist p q := by
  set C₁ : ℝ := 1 + |γ| * Real.exp (|γ| * t) + (L_A : ℝ) * (1 + t)
  have ht0 : 0 ≤ t := hh0.trans hht
  have hdx : ‖(p.1 + h • p.2) - (q.1 + h • q.2)‖ ≤ (1 + h) * dist p q := by
    rw [show (p.1 + h • p.2) - (q.1 + h • q.2) = (p.1 - q.1) + h • (p.2 - q.2) by
      rw [smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh0, ← dist_eq_norm, ← dist_eq_norm, add_mul, one_mul]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hh0)
  rw [Prod.dist_eq, splitOneStep_def, splitOneStep_def, dampedKick_def, dampedKick_def,
    shearDrift_def, shearDrift_def]
  refine max_le ?_ ?_
  · rw [dist_eq_norm]
    have hC1 : 1 ≤ C₁ := by
      dsimp only [C₁]; linarith [mul_nonneg (abs_nonneg γ) (Real.exp_pos (|γ| * t)).le,
        mul_nonneg L_A.coe_nonneg (show 0 ≤ 1 + t by linarith)]
    exact hdx.trans (by gcongr; nlinarith)
  · rw [dist_eq_norm, show (Real.exp (-γ * h) • p.2 + h • A s (p.1 + h • p.2)) -
        (Real.exp (-γ * h) • q.2 + h • A s (q.1 + h • q.2)) =
        Real.exp (-γ * h) • (p.2 - q.2) + h • (A s (p.1 + h • p.2) - A s (q.1 + h • q.2)) by
      rw [smul_sub, smul_sub]; abel]
    have hexp_le : Real.exp (-γ * h) ≤ 1 + |γ| * Real.exp (|γ| * t) * h := by
      have hle2 : Real.exp (-γ * h) ≤ Real.exp (|γ| * h) :=
        Real.exp_le_exp.mpr (by simpa [abs_mul, abs_of_nonneg hh0] using neg_le_abs (γ * h))
      have hle4 : Real.exp (|γ| * h) ≤ Real.exp (|γ| * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hht (abs_nonneg γ))
      linarith [exp_sub_one_le_mul_exp (|γ| * h),
        mul_le_mul_of_nonneg_left hle4 (mul_nonneg (abs_nonneg γ) hh0)]
    calc ‖Real.exp (-γ * h) • (p.2 - q.2) + h • (A s (p.1 + h • p.2) - A s (q.1 + h • q.2))‖
        ≤ Real.exp (-γ * h) * dist p.2 q.2 +
            h * ((L_A : ℝ) * ‖(p.1 + h • p.2) - (q.1 + h • q.2)‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm]
          · rw [norm_smul, Real.norm_of_nonneg hh0]
            exact mul_le_mul_of_nonneg_left ((hA_lip s).norm_sub_le _ _) hh0
      _ ≤ (1 + |γ| * Real.exp (|γ| * t) * h) * dist p q +
            h * ((L_A : ℝ) * ((1 + t) * dist p q)) :=
          add_le_add (mul_le_mul hexp_le (le_max_right _ _) dist_nonneg (by positivity))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hdx.trans (by gcongr)) L_A.coe_nonneg) hh0)
      _ ≤ (1 + C₁ * h) * dist p q := by dsimp only [C₁]; nlinarith [dist_nonneg (x := p) (y := q)]

private theorem dist_splitOneStep_curve_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : ℝ → E → E} {L_A : ℝ≥0} {γ : ℝ} (hA_cont : Continuous (uncurry A))
    (hA_lip : ∀ s, LipschitzWith L_A (A s)) {z : ℝ → E × E} (hz_cont : Continuous z)
    (hF_cont : Continuous fun s ↦ shearDampedField A γ s (z s))
    {t R_z M_F a h η : ℝ} (ha0 : 0 ≤ a) (hh0 : 0 ≤ h) (haht : a + h ≤ t)
    (hz_step : ∀ s, z s = z a + ∫ r in a..s, shearDampedField A γ r (z r))
    (hR_z : ∀ s ∈ Icc 0 t, ‖z s‖ ≤ R_z)
    (hM_F : ∀ s ∈ Icc 0 t, ‖shearDampedField A γ s (z s)‖ ≤ M_F) (hη0 : 0 ≤ η)
    (hA_mod : ∀ s ∈ Icc a (a + h), ‖A s (z s).1 - A a (z s).1‖ ≤ η) :
    let C₂ := M_F + γ ^ 2 * Real.exp (|γ| * t) * max R_z 0 +
      (L_A : ℝ) * (max M_F 0 + max R_z 0) + |γ| * max M_F 0
    dist (splitOneStep A γ a h (z a)) (z (a + h)) ≤ (η + C₂ * h) * h := by
  intro C₂
  have ht0 : 0 ≤ t := by linarith
  have hz_lip : ∀ s ∈ Icc a (a + h), ‖z s - z a‖ ≤ max M_F 0 * h := fun s hs ↦ by
    rw [hz_step s, add_sub_cancel_left]
    have hb : ∀ r ∈ Set.uIoc a s, ‖shearDampedField A γ r (z r)‖ ≤ max M_F 0 := fun r hr ↦ by
      rw [Set.uIoc_of_le hs.1] at hr
      exact (hM_F r ⟨ha0.trans hr.1.le, hr.2.trans (hs.2.trans haht)⟩).trans (le_max_left _ _)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
          exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) (le_max_right _ _))
  have hza_norm : ‖z a‖ ≤ max R_z 0 := (hR_z a ⟨ha0, by linarith⟩).trans (le_max_left _ _)
  have hM_F_nonneg : 0 ≤ M_F := (norm_nonneg _).trans (hM_F 0 ⟨le_rfl, ht0⟩)
  have hf_int : IntervalIntegrable (fun r ↦ shearDampedField A γ r (z r)) volume a (a + h) :=
    hF_cont.intervalIntegrable a (a + h)
  have hz1 : (z (a + h)).1 = (z a).1 + ∫ r in a..(a + h), (z r).2 := by
    have hp := congrArg Prod.fst (hz_step (a + h)); simp only [Prod.fst_add] at hp; rw [hp]
    change (z a).1 + ContinuousLinearMap.fst ℝ E E (∫ r in a..(a + h), _) = _
    rw [← (ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm hf_int]; rfl
  have hz2 : (z (a + h)).2 = (z a).2 + ∫ r in a..(a + h), (A r (z r).1 - γ • (z r).2) := by
    have hp := congrArg Prod.snd (hz_step (a + h)); simp only [Prod.snd_add] at hp; rw [hp]
    change (z a).2 + ContinuousLinearMap.snd ℝ E E (∫ r in a..(a + h), _) = _
    rw [← (ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm hf_int]; rfl
  rw [Prod.dist_eq, splitOneStep_def, dampedKick_def, shearDrift_def]
  refine max_le ?_ ?_
  · have hconst_int : ∫ _ in a..(a + h), (z a).2 = h • (z a).2 := by
      simp [intervalIntegral.integral_const, add_sub_cancel_left]
    have hv_int : IntervalIntegrable (fun r ↦ (z r).2) volume a (a + h) :=
      (continuous_snd.comp hz_cont).intervalIntegrable a (a + h)
    rw [dist_eq_norm, show ((z a).1 + h • (z a).2) - (z (a + h)).1 =
        -(∫ r in a..(a + h), ((z r).2 - (z a).2)) by
      rw [hz1, ← hconst_int, intervalIntegral.integral_sub hv_int intervalIntegrable_const]; abel,
      norm_neg]
    have hb : ∀ r ∈ Set.uIoc a (a + h), ‖(z r).2 - (z a).2‖ ≤ M_F * h := fun r hr ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hr
      exact (le_max_right _ _).trans
        ((hz_lip r ⟨hr.1.le, hr.2⟩).trans_eq (by rw [max_eq_left hM_F_nonneg]))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg hh0]
    refine mul_le_mul_of_nonneg_right ?_ hh0
    have h1 : 0 ≤ γ ^ 2 * Real.exp (|γ| * t) * max R_z 0 := by positivity
    have h2 : 0 ≤ (L_A : ℝ) * (max M_F 0 + max R_z 0) := by positivity
    have h3 : 0 ≤ |γ| * max M_F 0 := by positivity
    dsimp only [C₂]; nlinarith
  · have hconst_int : ∫ _ in a..(a + h), (A a ((z a).1 + h • (z a).2) - γ • (z a).2) =
        h • A a ((z a).1 + h • (z a).2) - (γ * h) • (z a).2 := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_sub, smul_smul, mul_comm h γ]
    have hA_int : IntervalIntegrable (fun r ↦ A r (z r).1 - γ • (z r).2) volume a (a + h) :=
      ((hA_cont.comp (continuous_id.prodMk (continuous_fst.comp hz_cont))).sub
        ((continuous_snd.comp hz_cont).const_smul γ)).intervalIntegrable a (a + h)
    have hdiff_eq :
        (Real.exp (-γ * h) • (z a).2 + h • A a ((z a).1 + h • (z a).2)) - (z (a + h)).2 =
          (Real.exp (-γ * h) - 1 - (-γ * h)) • (z a).2 - ∫ r in a..(a + h),
            ((A r (z r).1 - A a ((z a).1 + h • (z a).2)) - γ • ((z r).2 - (z a).2)) := by
      have hcongr :
          (fun r ↦ (A r (z r).1 - A a ((z a).1 + h • (z a).2)) - γ • ((z r).2 - (z a).2)) =
            fun r ↦ (A r (z r).1 - γ • (z r).2) -
              (A a ((z a).1 + h • (z a).2) - γ • (z a).2) := by ext r; rw [smul_sub]; abel
      rw [hcongr, intervalIntegral.integral_sub hA_int intervalIntegrable_const, hconst_int, hz2,
        sub_sub, sub_smul, add_smul, one_smul, neg_mul, neg_smul]; abel
    rw [dist_eq_norm, hdiff_eq]
    have hterm1 : ‖(Real.exp (-γ * h) - 1 - (-γ * h)) • (z a).2‖ ≤
        (γ ^ 2 * Real.exp (|γ| * t) * max R_z 0) * h ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |-γ * h| ≤ |γ| * t := by
        rw [abs_mul, abs_neg, abs_of_nonneg hh0]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg γ)
      exact (mul_le_mul (abs_exp_sub_one_sub_le (-γ * h)) ((le_max_right _ _).trans hza_norm)
        (norm_nonneg _) (by positivity)).trans
          ((by gcongr : ((-γ * h) ^ 2 * Real.exp |-γ * h|) * max R_z 0 ≤
            ((-γ * h) ^ 2 * Real.exp (|γ| * t)) * max R_z 0).trans_eq (by ring))
    have hterm2 : ‖∫ r in a..(a + h),
          ((A r (z r).1 - A a ((z a).1 + h • (z a).2)) - γ • ((z r).2 - (z a).2))‖ ≤
        (η + ((L_A : ℝ) * (max M_F 0 + max R_z 0) + |γ| * max M_F 0) * h) * h := by
      have hb : ∀ r ∈ Set.uIoc a (a + h),
          ‖(A r (z r).1 - A a ((z a).1 + h • (z a).2)) - γ • ((z r).2 - (z a).2)‖ ≤
            η + ((L_A : ℝ) * (max M_F 0 + max R_z 0) + |γ| * max M_F 0) * h := by
        intro r hr; rw [Set.uIoc_of_le (by linarith)] at hr
        have hzr_za : ‖z r - z a‖ ≤ max M_F 0 * h := hz_lip r ⟨hr.1.le, hr.2⟩
        have h1 : ‖A r (z r).1 - A a ((z a).1 + h • (z a).2)‖ ≤
            η + (L_A : ℝ) * (max M_F 0 + max R_z 0) * h := by
          rw [show A r (z r).1 - A a ((z a).1 + h • (z a).2) =
              (A r (z r).1 - A a (z r).1) + (A a (z r).1 - A a ((z a).1 + h • (z a).2)) by abel]
          refine (norm_add_le _ _).trans (add_le_add (hA_mod r ⟨hr.1.le, hr.2⟩) ?_)
          refine ((hA_lip a).norm_sub_le _ _).trans (by
            rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ L_A.coe_nonneg
            rw [show (z r).1 - ((z a).1 + h • (z a).2) = ((z r).1 - (z a).1) - h • (z a).2 by abel]
            have hx_le : ‖(z r).1 - (z a).1‖ ≤ max M_F 0 * h := (le_max_left _ _).trans hzr_za
            have hv_le : ‖(z a).2‖ ≤ max R_z 0 := (le_max_right _ _).trans hza_norm
            refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hh0]
            linarith [mul_le_mul_of_nonneg_left hv_le hh0])
        have h2 : ‖γ • ((z r).2 - (z a).2)‖ ≤ |γ| * max M_F 0 * h := by
          rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hzr_za) (abs_nonneg γ)
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq
        (by rw [add_sub_cancel_left, abs_of_nonneg hh0])
    exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans (by
      dsimp only [C₂]; nlinarith [hM_F_nonneg]))

private theorem discrete_gronwall_upto {u : ℕ → ℝ} {c b : ℝ} {N : ℕ}
    (hu0 : u 0 = 0) (hu_nn : ∀ k, 0 ≤ u k) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hstep : ∀ k < N, u (k + 1) ≤ (1 + c) * u k + b) :
    u N ≤ (N : ℝ) * b * Real.exp ((N : ℝ) * c) := by
  let v : ℕ → ℝ := fun k ↦ u (min k N)
  have hv_step : ∀ k ≥ 0, v (k + 1) ≤ (1 + c) * v k + b := fun k _ ↦ by
    rcases lt_or_ge k N with hk | hk
    · simpa only [v, Nat.min_eq_left (Nat.succ_le_of_lt hk), Nat.min_eq_left hk.le] using hstep k hk
    · simp only [v, Nat.min_eq_right (hk.trans (Nat.le_succ k)), Nat.min_eq_right hk]
      nlinarith [hu_nn N]
  simpa [v, hu0] using discrete_gronwall (u := v) (c := fun _ ↦ c) (b := fun _ ↦ b) (n₀ := 0)
    (by simp [v, hu0]) hv_step (fun _ _ ↦ hc) (fun _ _ ↦ hb) (Nat.zero_le N)

/-- **Pointwise convergence of Euler splitting to `ODE.nonautonomousFlow`.** -/
theorem tendsto_splitFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E → E} {L_A L : ℝ≥0} {γ : ℝ}
    (hA_cont : Continuous (uncurry A)) (hA_lip : ∀ s, LipschitzWith L_A (A s))
    (hv_cont : Continuous (uncurry (shearDampedField A γ)))
    (hv_lip : ∀ s, LipschitzWith L (shearDampedField A γ s))
    (hv_bound : ∃ M, ∀ s, ‖shearDampedField A γ s 0‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (z₀ : E × E) :
    Tendsto (fun n ↦ splitFlow A γ t n z₀) atTop
      (𝓝 (ODE.nonautonomousFlow (shearDampedField A γ) hv_cont hv_lip hv_bound 0 t z₀)) := by
  let z : ℝ → E × E :=
    fun s ↦ ODE.nonautonomousFlow (shearDampedField A γ) hv_cont hv_lip hv_bound 0 s z₀
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [splitFlow_zero_time, ODE.nonautonomousFlow_self]; exact tendsto_const_nhds
  have hz_cont : Continuous z :=
    ODE.continuous_nonautonomousFlow_right (shearDampedField A γ) hv_cont hv_lip hv_bound 0 z₀
  have hF_cont : Continuous fun s ↦ shearDampedField A γ s (z s) :=
    hv_cont.comp (continuous_id.prodMk hz_cont)
  obtain ⟨R_z, hR_z⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t)
    hz_cont.continuousOn
  obtain ⟨M_F, hM_F⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t)
    hF_cont.continuousOn
  set C₁ : ℝ := 1 + |γ| * Real.exp (|γ| * t) + (L_A : ℝ) * (1 + t)
  set C₂ : ℝ := M_F + γ ^ 2 * Real.exp (|γ| * t) * max R_z 0 +
    (L_A : ℝ) * (max M_F 0 + max R_z 0) + |γ| * max M_F 0
  have hM_F_nn : 0 ≤ M_F := (norm_nonneg _).trans (hM_F 0 ⟨le_rfl, ht⟩)
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]; linarith [mul_nonneg (abs_nonneg γ) (Real.exp_pos (|γ| * t)).le,
      mul_nonneg L_A.coe_nonneg (show 0 ≤ 1 + t by linarith)]
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hG_cont : Continuous fun q : ℝ × ℝ ↦ A q.1 (z q.2).1 :=
    hA_cont.comp (continuous_fst.prodMk (continuous_fst.comp (hz_cont.comp continuous_snd)))
  have hG_ucont := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := Icc 0 t ×ˢ Icc 0 t) hG_cont.continuousOn)
  rw [Metric.tendsto_atTop]; intro ε hε
  set K_exp : ℝ := t * Real.exp (C₁ * t)
  have hK_pos : 0 < K_exp := mul_pos ht_pos (Real.exp_pos _)
  set η : ℝ := ε / (4 * K_exp)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := hG_ucont η hη_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (t / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((C₂ + 1) * t / η)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  set h : ℝ := t / ((n : ℝ) + 1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh_pos : 0 < h := div_pos ht_pos hn1_pos
  have hht : h ≤ t := div_le_self ht (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hh_lt_δ : h < δ := (div_lt_iff₀ hn1_pos).mpr ((div_lt_iff₀ hδ_pos).mp
    (hN₁.trans (by linarith [Nat.cast_le (α := ℝ).mpr ((le_max_left N₁ N₂).trans hn)])) |>.trans_eq
      (mul_comm _ _))
  have hC₂h_lt_η : C₂ * h < η := by
    have h2 : (C₂ + 1) * t / η < (n : ℝ) + 1 :=
      hN₂.trans (by linarith [Nat.cast_le (α := ℝ).mpr ((le_max_right N₁ N₂).trans hn)])
    dsimp only [h]; rw [mul_div_assoc', div_lt_iff₀ hn1_pos]; linarith [(div_lt_iff₀ hη_pos).mp h2]
  let u : ℕ → ℝ := fun k ↦ dist (splitIter A γ h k z₀) (z ((k : ℝ) * h))
  have hu_step : ∀ k < n + 1, u (k + 1) ≤ (1 + C₁ * h) * u k + (η + C₂ * h) * h := fun k hk ↦ by
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt hk
    have ha0 : 0 ≤ (k : ℝ) * h := by positivity
    have haht : (k : ℝ) * h + h ≤ t := by
      calc (k : ℝ) * h + h = ((k : ℝ) + 1) * h := by ring
        _ ≤ ((n : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
        _ = t := mul_div_cancel₀ t hn1_pos.ne'
    have hmod : ∀ s ∈ Icc ((k : ℝ) * h) ((k : ℝ) * h + h),
        ‖A s (z s).1 - A ((k : ℝ) * h) (z s).1‖ ≤ η := fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 t := ⟨ha0.trans hs.1, hs.2.trans haht⟩
      have hdist_lt : dist (s, s) ((k : ℝ) * h, s) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1),
          max_eq_left (sub_nonneg.mpr hs.1)]
        exact (by linarith [hs.2] : s - (k : ℝ) * h ≤ h).trans_lt hh_lt_δ
      rw [← dist_eq_norm]
      exact (hδ (s, s) ⟨hsIcc, hsIcc⟩ ((k : ℝ) * h, s) ⟨⟨ha0, by linarith⟩, hsIcc⟩ hdist_lt).le
    have hz_step (s : ℝ) : z s = z ((k : ℝ) * h) +
        ∫ r in ((k : ℝ) * h)..s, shearDampedField A γ r (z r) := by
      dsimp only [z]; simpa only [ODE.nonautonomousFlow_trans] using
        ODE.nonautonomousFlow_eq_integral (shearDampedField A γ) hv_cont hv_lip hv_bound
          ((k : ℝ) * h) s
          (ODE.nonautonomousFlow (shearDampedField A γ) hv_cont hv_lip hv_bound 0 ((k : ℝ) * h) z₀)
    dsimp only [u]; rw [splitIter_succ, show (((k + 1 : ℕ) : ℝ) * h) = (k : ℝ) * h + h by
      push_cast; ring]
    exact (dist_triangle _ (splitOneStep A γ ((k : ℝ) * h) h (z ((k : ℝ) * h))) _).trans
      (add_le_add (dist_splitOneStep_le hA_lip γ ((k : ℝ) * h) hh_pos.le hht _ _)
        (dist_splitOneStep_curve_le hA_cont hA_lip hz_cont hF_cont ha0 hh_pos.le haht hz_step
          hR_z hM_F hη_pos.le hmod))
  have hgron := discrete_gronwall_upto (u := u) (c := C₁ * h) (b := (η + C₂ * h) * h)
    (N := n + 1) (by simp [u, z]) (fun _ ↦ dist_nonneg) (by positivity) (by positivity) hu_step
  have hnh : (((n + 1 : ℕ) : ℝ) * h) = t := by
    dsimp only [h]; push_cast; exact mul_div_cancel₀ t hn1_pos.ne'
  have hRHS : ((n + 1 : ℕ) : ℝ) * ((η + C₂ * h) * h) *
      Real.exp (((n + 1 : ℕ) : ℝ) * (C₁ * h)) = (η + C₂ * h) * K_exp := by
    rw [show ((n + 1 : ℕ) : ℝ) * ((η + C₂ * h) * h) = (η + C₂ * h) * (((n + 1 : ℕ) : ℝ) * h) by
      ring, show ((n + 1 : ℕ) : ℝ) * (C₁ * h) = C₁ * (((n + 1 : ℕ) : ℝ) * h) by ring, hnh]
    dsimp only [K_exp]; ring
  change dist (splitFlow A γ t n z₀) (z t) < ε
  rw [show dist (splitFlow A γ t n z₀) (z t) = u (n + 1) by
    dsimp only [u]; rw [← splitFlow_def, hnh]]
  calc u (n + 1) ≤ (η + C₂ * h) * K_exp := hgron.trans_eq hRHS
    _ < (η + η) * K_exp := mul_lt_mul_of_pos_right (by linarith) hK_pos
    _ = ε / 2 := by dsimp only [η]; field_simp [hK_pos.ne']; ring
    _ < ε := half_lt_self hε

/-- **Exact $L^\infty$ density bound along `ODE.nonautonomousFlow` of `shearDampedField`.** -/
theorem hasBoundedDensity_map_shearDampedFlow {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_A L : ℝ≥0} {γ : ℝ}
    (hA_cont : Continuous (uncurry A)) (hA_lip : ∀ s, LipschitzWith L_A (A s))
    (hv_cont : Continuous (uncurry (shearDampedField A γ)))
    (hv_lip : ∀ s, LipschitzWith L (shearDampedField A γ s))
    (hv_bound : ∃ M, ∀ s, ‖shearDampedField A γ s 0‖ ≤ M)
    {f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {M₀ : ℝ}
    (hf₀ : HasBoundedDensity
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀)
    {t : ℝ} (ht : 0 ≤ t) :
    HasBoundedDensity ((f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map
      (ODE.nonautonomousFlow (shearDampedField A γ) hv_cont hv_lip hv_bound 0 t))
      (M₀ * Real.exp ((d : ℝ) * γ * t)) := by
  have hA_meas (s : ℝ) : Measurable (A s) := (hA_lip s).continuous.measurable
  have hsplit_meas (n : ℕ) : Measurable (splitFlow A γ t n) := measurable_splitFlow hA_meas γ t n
  have hflow_meas := (ODE.lipschitzWith_nonautonomousFlow (shearDampedField A γ)
    hv_cont hv_lip hv_bound 0 t).continuous.measurable
  have hweak := tendsto_probabilityMeasure_map_of_tendsto_ae f₀
    (fun n ↦ (hsplit_meas n).aemeasurable) hflow_meas.aemeasurable
    (.of_forall fun z ↦ tendsto_splitFlow hA_cont hA_lip hv_cont hv_lip hv_bound ht z)
  have hbd := hasBoundedDensity_tendsto hweak fun n ↦ by
    rw [ProbabilityMeasure.toMeasure_map]; exact hasBoundedDensity_map_splitFlow hA_meas hf₀ γ t n
  rwa [ProbabilityMeasure.toMeasure_map] at hbd

/-- Uniqueness on `[0, T]` for curves continuous on `Icc 0 T` solving `ζ' = v` on `Ioo 0 T`. -/
theorem eq_nonautonomousFlow_of_hasDerivAt_Ioo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (v : ℝ → F → F) {L : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ s, LipschitzWith L (v s))
    (hv_bound : ∃ M, ∀ s, ‖v s 0‖ ≤ M) {T : ℝ} {ζ : ℝ → F}
    (hζ_cont : ContinuousOn ζ (Icc 0 T)) (hζ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt ζ (v s (ζ s)) s) :
    ∀ t ∈ Icc 0 T, ζ t = ODE.nonautonomousFlow v hv_cont hv_lip hv_bound 0 t (ζ 0) := by
  intro t ht; set g : ℝ → F := fun s ↦ ODE.nonautonomousFlow v hv_cont hv_lip hv_bound 0 s (ζ 0)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [ODE.nonautonomousFlow_self]
  have hg_cont := ODE.continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound 0 (ζ 0)
  have hle_δ : ∀ δ ∈ Ioo 0 t, dist (ζ t) (g t) ≤ Real.exp (L * (t - δ)) * dist (ζ δ) (g δ) := by
    rintro δ ⟨hδ0, hδt⟩
    have happrox := dist_le_of_approx_trajectories_ODE (v := v) (K := L) (a := δ) (b := t)
      (f := ζ) (g := g) (f' := fun s ↦ v s (ζ s)) (g' := fun s ↦ v s (g s))
      (εf := 0) (εg := 0) (δ := dist (ζ δ) (g δ)) hv_lip (hζ_cont.mono (Icc_subset_Icc hδ0.le ht.2))
      (fun s hs ↦ (hζ_deriv s ⟨hδ0.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
      (fun _ _ ↦ by simp) hg_cont.continuousOn
      (fun s _ ↦ (ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound 0 s
        (ζ 0)).hasDerivWithinAt) (fun _ _ ↦ by simp) le_rfl t ⟨hδt.le, le_rfl⟩
    rw [mul_comm]; simpa [gronwallBound_ε0] using happrox
  have hne : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT ht_pos]; infer_instance
  have hζ0 := (hζ_cont 0 ⟨le_rfl, ht.1.trans ht.2⟩).mono_left
    (nhdsWithin_mono 0 fun s (hs : s ∈ Ioo 0 t) ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hg0 : Tendsto g (𝓝[Ioo 0 t] 0) (𝓝 (ζ 0)) := by
    simpa [g] using hg_cont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hexp0 : Tendsto (fun δ : ℝ ↦ Real.exp (L * (t - δ))) (𝓝[Ioo 0 t] 0)
      (𝓝 (Real.exp (L * (t - 0)))) := (Continuous.tendsto (by fun_prop) 0).mono_left
        nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun δ ↦ Real.exp (L * (t - δ)) * dist (ζ δ) (g δ))
      (𝓝[Ioo 0 t] 0) (𝓝 0) := by simpa only [mul_zero, dist_self] using hexp0.mul (hζ0.dist hg0)
  exact dist_le_zero.mp (ge_of_tendsto hlim_rhs (eventually_nhdsWithin_iff.mpr (.of_forall hle_δ)))

end EulerSplittingConvergence
end ShearDampedODE
end Papers.arxiv_2110_08099
end
