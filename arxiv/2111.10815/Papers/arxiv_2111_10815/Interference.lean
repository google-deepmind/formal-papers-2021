module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Baccelli, B. Liu, L. Decreusefond, R.
   Song, "A User Centric Blockage Model for Wireless Networks", arXiv:2111.10815 (v2),
   https://arxiv.org/abs/2111.10815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10815.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Laplace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Omnidirectional Cascade Interference and Laplace Functional Equations

Formalizes Sections II.B and III.A of Baccelli–Liu–Decreusefond–Song (`arXiv:2111.10815v2`):
unit-mean Rayleigh fading, `θ`-coverage probability (Eq. (8)), compound-Poisson box interference
and spatial PPP realization (Eq. (3)), stochastic cascade recursion and `N`-stage realization
(Eqs. (4)–(5) and (7)), iterative convergence and fixed-point theorem for `Q^{(n)}` (Eq. (6)), and
the `p > 1 / 2` LOS finiteness threshold.

## Source correspondence

- `cas_model_final_V6.tex`:
  - Section II.B (lines 303–319): `measureReal_losBox`, `expected_losBoxes_halfPlane`,
    `summable_expected_losArea_iff`, `tsum_expected_losArea_of_one_half_lt`.
  - Section III.A, Eq. (3) (lines 342–347): `hasSum_boxLaplace`, `tsum_boxLaplace`,
    `compoundPoissonBoxMeasure`, `compoundPoissonBox`, `integral_exp_neg_mul_compoundPoissonBox`,
    `intensity_cascadeBox_eq`, `hasLaw_sum_cascadeBox_ppp`,
    `laplaceFunctional_marked_ppp_cascadeBox`.
  - Section III.A, Eqs. (4)–(7) (lines 362–397): `integral_exp_neg_cascadeStep`,
    `integral_exp_neg_omnidirectional_sum`, `CascadeOmega`, `cascadeProductMeasure`,
    `finiteStageInterference`, `integral_exp_neg_finiteStageInterference`,
    `integral_exp_neg_omnidirectionalFiniteInterference`, `cascadeIter_antitone`,
    `tendsto_cascadeIter`, `cascadeLimit_fixedPoint`, `cascadeLimit_antitoneOn`.
  - Section III.A, Eq. (8) (lines 431–436): `integral_exp_neg_mul_expMeasure_one`,
    `measureReal_Ioi_expMeasure_one`, `measureReal_Ici_expMeasure_one`, `prob_coverage_mul_le`,
    `prob_coverage_mul_lt`, `prob_coverage_mul_le_eq_rayleighCoverage`, `prob_coverage_div_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_10815

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Unit-Mean Rayleigh Fading and Coverage Probability (Eq. (8)) -/

theorem integrable_exp_neg_mul_expMeasure_one {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x ↦ Real.exp (-s * x)) (expMeasure 1) := by
  have h := (TauCeti.Probability.integrable_exp_mul_expMeasure_iff (r := 1) (t := -s)
    one_pos).mpr (by linarith)
  simpa [neg_mul] using h

/-- Laplace transform of unit-mean Rayleigh fading `Exp(1)`:
`E[exp (-s * h)] = 1 / (1 + s) = rayleighLaplace s` for `0 ≤ s`. -/
theorem integral_exp_neg_mul_expMeasure_one {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-s * x) ∂expMeasure 1 = rayleighLaplace s := by
  have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -s) one_pos (by linarith)
  simp only [mgf, id_eq] at h
  rw [h, rayleighLaplace_def]; ring

theorem measureReal_Ioi_expMeasure_one {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ioi t) = Real.exp (-t) := by
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos t, ite_eq_left ht, one_mul]

theorem measureReal_Ici_expMeasure_one {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ici t) = Real.exp (-t) := by
  have hnull : NullSingletonClass (expMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hEq : Ici t = Ioi t ∪ {t} := by ext x; simp [le_iff_lt_or_eq, or_comm]
  rw [measureReal_def, hEq, measure_union (disjoint_singleton_right.mpr (by simp))
    (measurableSet_singleton t), measure_singleton t, add_zero, ← measureReal_def,
    measureReal_Ioi_expMeasure_one ht]

private lemma integrable_exp_neg_mul_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) (hX : AEMeasurable X μ)
    (hX_nn : 0 ≤ᵐ[μ] X) : Integrable (fun ω ↦ Real.exp (-t * X ω)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((continuous_exp.comp (continuous_const_mul _)).measurable.comp_aemeasurable
      hX).aestronglyMeasurable ?_
  filter_upwards [hX_nn] with ω hω
  simp only [Pi.zero_apply] at hω
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]; nlinarith

private lemma prob_coverage_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h I : Ω → ℝ} (hh : HasLaw h (expMeasure 1) μ)
    (hI_meas : AEMeasurable I μ) (h_indep : IndepFun h I μ) (hI_nn : 0 ≤ᵐ[μ] I)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (h_slice : ∀ y : ℝ, 0 ≤ y →
      (expMeasure 1).real {x | (x, y) ∈ S} = Real.exp (-(theta / G) * y)) :
    μ.real {ω | (h ω, I ω) ∈ S} = ∫ ω, Real.exp (-(theta / G) * I ω) ∂μ := by
  have hExpProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hI_law : HasLaw I (μ.map I) μ := hasLaw_map hI_meas
  have hMapProb : IsProbabilityMeasure (μ.map I) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hI_meas .univ, preimage_univ, measure_univ]⟩
  have h_prod := h_indep.hasLaw_prod hh hI_law
  have hy_nn : ∀ᵐ y ∂(μ.map I), 0 ≤ y := (ae_map_iff hI_meas measurableSet_Ici).mpr hI_nn
  have h_lint : ((expMeasure 1).prod (μ.map I)) S =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(theta / G) * I ω)) ∂μ := by
    rw [Measure.prod_apply_symm hS]
    have h_ae : (fun y ↦ (expMeasure 1) ((fun x ↦ (x, y)) ⁻¹' S)) =ᵐ[μ.map I]
        fun y ↦ ENNReal.ofReal (Real.exp (-(theta / G) * y)) := by
      filter_upwards [hy_nn] with y hy
      change (expMeasure 1) {x | (x, y) ∈ S} = _
      rw [← ofReal_measureReal (s := {x | (x, y) ∈ S}) (measure_ne_top _ _), h_slice y hy]
    rw [lintegral_congr_ae h_ae, ← hI_law.lintegral_comp (by fun_prop)]
  have h_int := integrable_exp_neg_mul_of_ae_nonneg (div_nonneg htheta hG.le) hI_meas hI_nn
  have h_eq := h_prod.measureReal_eq (p := (· ∈ S)) hS
  change μ.real {ω | (h ω, I ω) ∈ S} = ((expMeasure 1).prod (μ.map I)).real S at h_eq
  rw [h_eq, measureReal_def, h_lint,
    ← ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun _ ↦ (exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (exp_pos _).le)]

/-- Downlink `θ`-coverage probability `P(θ * I ≤ G * h) = E[exp (-θ I / G)]` (Eq. (8)). -/
theorem prob_coverage_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h I : Ω → ℝ} (hh : HasLaw h (expMeasure 1) μ)
    (hI_meas : AEMeasurable I μ) (h_indep : IndepFun h I μ) (hI_nn : 0 ≤ᵐ[μ] I)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    μ.real {ω | theta * I ω ≤ G * h ω} = ∫ ω, Real.exp (-(theta / G) * I ω) ∂μ := by
  let S : Set (ℝ × ℝ) := {p | theta * p.2 ≤ G * p.1}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)
  refine prob_coverage_aux hh hI_meas h_indep hI_nn htheta hG hS fun y hy ↦ ?_
  have hset : {x : ℝ | (x, y) ∈ S} = Ici (theta / G * y) := by
    ext x; simp only [S, mem_ofPred_eq, mem_Ici]
    rw [div_mul_eq_mul_div, div_le_iff₀ hG, mul_comm x G]
  rw [hset, measureReal_Ici_expMeasure_one (mul_nonneg (div_nonneg htheta hG.le) hy)]
  congr 1; ring

/-- Strict downlink `θ`-coverage probability `P(θ * I < G * h) = E[exp (-θ I / G)]` (Eq. (8)). -/
theorem prob_coverage_mul_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h I : Ω → ℝ} (hh : HasLaw h (expMeasure 1) μ)
    (hI_meas : AEMeasurable I μ) (h_indep : IndepFun h I μ) (hI_nn : 0 ≤ᵐ[μ] I)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    μ.real {ω | theta * I ω < G * h ω} = ∫ ω, Real.exp (-(theta / G) * I ω) ∂μ := by
  let S : Set (ℝ × ℝ) := {p | theta * p.2 < G * p.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)
  refine prob_coverage_aux hh hI_meas h_indep hI_nn htheta hG hS fun y hy ↦ ?_
  have hset : {x : ℝ | (x, y) ∈ S} = Ioi (theta / G * y) := by
    ext x; simp only [S, mem_ofPred_eq, mem_Ioi]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hG, mul_comm x G]
  rw [hset, measureReal_Ioi_expMeasure_one (mul_nonneg (div_nonneg htheta hG.le) hy)]
  congr 1; ring

/-- Coverage probability expressed directly via `rayleighCoverage` (Eq. (8)). -/
theorem prob_coverage_mul_le_eq_rayleighCoverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h I : Ω → ℝ} (hh : HasLaw h (expMeasure 1) μ)
    (hI_meas : AEMeasurable I μ) (h_indep : IndepFun h I μ) (hI_nn : 0 ≤ᵐ[μ] I)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    μ.real {ω | theta * I ω ≤ G * h ω} =
      rayleighCoverage (fun s ↦ ∫ ω, Real.exp (-s * I ω) ∂μ) theta G := by
  rw [prob_coverage_mul_le hh hI_meas h_indep hI_nn htheta hG, rayleighCoverage_def]

/-- Quotient form of Eq. (8): when `I > 0` a.e.,
`P(θ ≤ G h / I) = rayleighCoverage (fun s ↦ E[exp (-s I)]) θ G`. -/
theorem prob_coverage_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h I : Ω → ℝ} (hh : HasLaw h (expMeasure 1) μ)
    (hI_meas : AEMeasurable I μ) (h_indep : IndepFun h I μ) (hI_pos : ∀ᵐ ω ∂μ, 0 < I ω)
    {theta G : ℝ} (htheta : 0 ≤ theta) (hG : 0 < G) :
    μ.real {ω | theta ≤ G * h ω / I ω} =
      rayleighCoverage (fun s ↦ ∫ ω, Real.exp (-s * I ω) ∂μ) theta G := by
  have h_ae : ({ω | theta ≤ G * h ω / I ω} : Set Ω) =ᵐ[μ] {ω | theta * I ω ≤ G * h ω} := by
    filter_upwards [hI_pos] with ω hω; exact le_div_iff₀ hω
  rw [measureReal_congr h_ae, prob_coverage_mul_le_eq_rayleighCoverage hh hI_meas h_indep
    (hI_pos.mono fun _ hω ↦ hω.le) htheta hG]

/-! ### Compound-Poisson Local Box Interference `A(V)` (Eq. (3)) -/

/-- Exact Poisson-weighted series expansion for the local box Laplace transform (Eq. (3)). -/
theorem hasSum_boxLaplace (lam V s : ℝ) :
    HasSum (fun k : ℕ ↦ (lam * V) ^ k * Real.exp (-(lam * V)) * (rayleighLaplace s) ^ k /
      (k.factorial : ℝ)) (boxLaplace lam V s) := by
  have hexp := (NormedSpace.expSeries_div_hasSum_exp (lam * V * rayleighLaplace s)).mul_left
    (Real.exp (-(lam * V)))
  simp_rw [← Real.exp_eq_exp_ℝ] at hexp
  have hfun : (fun k : ℕ ↦ Real.exp (-(lam * V)) *
      ((lam * V * rayleighLaplace s) ^ k / (k.factorial : ℝ))) = fun k : ℕ ↦
      (lam * V) ^ k * Real.exp (-(lam * V)) * (rayleighLaplace s) ^ k / (k.factorial : ℝ) := by
    ext k; rw [mul_pow]; ring
  have hlim : Real.exp (-(lam * V)) * Real.exp (lam * V * rayleighLaplace s) =
      boxLaplace lam V s := by rw [← Real.exp_add, boxLaplace_def]; congr 1; ring
  rwa [hfun, hlim] at hexp

theorem tsum_boxLaplace (lam V s : ℝ) :
    ∑' k : ℕ, (lam * V) ^ k * Real.exp (-(lam * V)) * (rayleighLaplace s) ^ k /
      (k.factorial : ℝ) = boxLaplace lam V s :=
  (hasSum_boxLaplace lam V s).tsum_eq

/-- Canonical product measure on `ℕ × (ℕ → ℝ)` generating a compound-Poisson sum of i.i.d.
`Exp(1)` Rayleigh fades with Poisson rate `r : ℝ≥0`. -/
def compoundPoissonBoxMeasure (r : ℝ≥0) : Measure (ℕ × (ℕ → ℝ)) :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)

theorem compoundPoissonBoxMeasure_def (r : ℝ≥0) :
    compoundPoissonBoxMeasure r =
      (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
  rfl

instance instIsProbabilityMeasureCompoundPoissonBoxMeasure (r : ℝ≥0) :
    IsProbabilityMeasure (compoundPoissonBoxMeasure r) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [compoundPoissonBoxMeasure_def]; infer_instance

/-- Local box interference random variable `A(V) = ∑_{i=0}^{N-1} h_i` on `ℕ × (ℕ → ℝ)`. -/
def compoundPoissonBox (ω : ℕ × (ℕ → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range ω.1, ω.2 i

theorem compoundPoissonBox_def (ω : ℕ × (ℕ → ℝ)) :
    compoundPoissonBox ω = ∑ i ∈ Finset.range ω.1, ω.2 i := by
  rfl

@[fun_prop]
theorem measurable_compoundPoissonBox : Measurable compoundPoissonBox := by
  intro s hs
  have hpre : compoundPoissonBox ⁻¹' s = ⋃ n : ℕ, (Prod.fst ⁻¹' {n}) ∩
      (Prod.snd ⁻¹' ((fun x : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, x i) ⁻¹' s)) := by
    ext ⟨n, x⟩; simp [compoundPoissonBox_def]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (measurable_fst (measurableSet_singleton n)).inter
    (measurable_snd ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) hs))

theorem ae_nonneg_compoundPoissonBox (r : ℝ≥0) :
    0 ≤ᵐ[compoundPoissonBoxMeasure r] compoundPoissonBox := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h_pos_pi : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ expMeasure 1), ∀ i : ℕ, 0 < x i := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have h_snd : ∀ᵐ ω ∂compoundPoissonBoxMeasure r, ∀ i : ℕ, 0 < ω.2 i :=
    (Measure.quasiMeasurePreserving_snd (μ := poissonMeasure r)
      (ν := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).ae h_pos_pi
  filter_upwards [h_snd] with ω hω; exact Finset.sum_nonneg fun i _ ↦ (hω i).le

theorem hasLaw_compoundPoissonBox (r : ℝ≥0) :
    HasLaw compoundPoissonBox (TauCeti.Probability.compoundPoissonMeasure r (expMeasure 1))
      (compoundPoissonBoxMeasure r) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨measurable_compoundPoissonBox.aemeasurable,
    TauCeti.Probability.map_sum_range_prod_poissonMeasure r (expMeasure 1)⟩

private lemma integral_exp_neg_mul_of_hasLaw_compoundPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0} {lam V s : ℝ} (hs : 0 ≤ s) (hr : (r : ℝ) = lam * V)
    (h_law : HasLaw X (TauCeti.Probability.compoundPoissonMeasure r (expMeasure 1)) P) :
    ∫ ω, Real.exp (-s * X ω) ∂P = boxLaplace lam V s := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let idHom : ℝ →+ ℝ := AddMonoidHom.id ℝ
  have h_mem : (-s) ∈ integrableExpSet idHom
      (TauCeti.Probability.compoundPoissonMeasure r (expMeasure 1)) := by
    simpa [integrableExpSet] using TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure
      (f := idHom) r measurable_id (integrable_exp_neg_mul_expMeasure_one hs)
  change ∫ ω, ((fun x : ℝ ↦ Real.exp (-s * x)) ∘ X) ω ∂P = _
  rw [h_law.integral_comp (by fun_prop)]
  have h_mgf := TauCeti.Probability.mgf_compoundPoissonMeasure (μ := expMeasure 1)
    (f := idHom) r measurable_id h_mem
  simp only [mgf, idHom, AddMonoidHom.id_apply] at h_mgf
  rw [h_mgf, integral_exp_neg_mul_expMeasure_one hs, hr, boxLaplace_def]; congr 1; ring

theorem integrable_exp_neg_mul_compoundPoissonBox (r : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * compoundPoissonBox ω)) (compoundPoissonBoxMeasure r) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (hasLaw_compoundPoissonBox r).integrable_comp
    (TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure (f := AddMonoidHom.id ℝ) r
      measurable_id (integrable_exp_neg_mul_expMeasure_one hs))

/-- Expectation identity for Eq. (3): `E[exp (-s * A(V))] = boxLaplace lam V s`. -/
theorem integral_exp_neg_mul_compoundPoissonBox {lam V s : ℝ} (hs : 0 ≤ s) {r : ℝ≥0}
    (hr : (r : ℝ) = lam * V) :
    ∫ ω, Real.exp (-s * compoundPoissonBox ω) ∂(compoundPoissonBoxMeasure r) =
      boxLaplace lam V s :=
  integral_exp_neg_mul_of_hasLaw_compoundPoisson hs hr (hasLaw_compoundPoissonBox r)

theorem measurableSet_cascadeBox {R : ℝ} (hR : 0 ≤ R) {n l : ℕ} (hl : l < 2 ^ n) :
    MeasurableSet (cascadeBox R n l) := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hl_le : (l : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hl
  have hθ₁ : -Real.pi ≤ -Real.pi + 2 * Real.pi * (l : ℝ) / (2 : ℝ) ^ n := by
    have : 0 ≤ 2 * Real.pi * (l : ℝ) / (2 : ℝ) ^ n := by positivity
    linarith
  have hθ₂ : -Real.pi + 2 * Real.pi * ((l : ℝ) + 1) / (2 : ℝ) ^ n ≤ Real.pi := by
    have hdiv : 2 * Real.pi * ((l : ℝ) + 1) / (2 : ℝ) ^ n ≤ 2 * Real.pi := by
      rw [div_le_iff₀ h2n_pos]; nlinarith [Real.pi_pos]
    linarith
  rw [cascadeBox_def]
  exact measurableSet_annularSector (cascadeRadius_nonneg hR _) hθ₁ hθ₂

theorem intensity_cascadeBox_eq {R lam : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam) {n l : ℕ}
    (hn : 1 ≤ n) (hl : l < 2 ^ n) :
    (ENNReal.ofReal lam • (volume : Measure (ℝ × ℝ))) (cascadeBox R n l) =
      ENNReal.ofReal (lam * boxArea R) := by
  rw [smul_apply, smul_eq_mul, volume_cascadeBox hR hn hl, ENNReal.ofReal_mul hlam]

/-- For a homogeneous PPP `N` of rate `lam` and i.i.d. `Exp(1)` fades `h`, the total interference
from `cascadeBox R n l` has law `compoundPoissonMeasure (lam * boxArea R) (expMeasure 1)`. -/
theorem hasLaw_sum_cascadeBox_ppp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} {h : ℕ → Ω → ℝ} {R lam : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam)
    {n l : ℕ} (hn : 1 ≤ n) (hl : l < 2 ^ n)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • volume))
    (hh_indep : iIndepFun h P) (hh_law : ∀ i, HasLaw (h i) (expMeasure 1) P)
    (hNh : IndepFun (fun ω ↦ ⌊(N ω (cascadeBox R n l)).toNNReal⌋₊) (fun ω i ↦ h i ω) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range ⌊(N ω (cascadeBox R n l)).toNNReal⌋₊, h i ω)
      (TauCeti.Probability.compoundPoissonMeasure
        ⟨lam * boxArea R, mul_nonneg hlam (boxArea_nonneg R)⟩ (expMeasure 1)) P := by
  have hint := intensity_cascadeBox_eq hR hlam hn hl
  have hfin : (ENNReal.ofReal lam • (volume : Measure (ℝ × ℝ))) (cascadeBox R n l) < ∞ := by
    rw [hint]; exact ENNReal.ofReal_lt_top
  have h_cnt := hN.hasLaw_natFloor (measurableSet_cascadeBox hR.le hl) hfin
  have hr_eq : ((ENNReal.ofReal lam • (volume : Measure (ℝ × ℝ))) (cascadeBox R n l)).toNNReal =
      ⟨lam * boxArea R, mul_nonneg hlam (boxArea_nonneg R)⟩ := by
    refine NNReal.eq ?_
    change (((ENNReal.ofReal lam • (volume : Measure (ℝ × ℝ)))
      (cascadeBox R n l)).toNNReal : ℝ) = lam * boxArea R
    rw [hint, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hlam (boxArea_nonneg R)),
      ENNReal.toNNReal_coe]; rfl
  rw [hr_eq] at h_cnt
  exact hh_indep.hasLaw_sum_range_compoundPoissonMeasure hh_law h_cnt hNh

theorem integral_exp_neg_cascadeBox_ppp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} {h : ℕ → Ω → ℝ} {R lam s : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam)
    (hs : 0 ≤ s) {n l : ℕ} (hn : 1 ≤ n) (hl : l < 2 ^ n)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • volume))
    (hh_indep : iIndepFun h P) (hh_law : ∀ i, HasLaw (h i) (expMeasure 1) P)
    (hNh : IndepFun (fun ω ↦ ⌊(N ω (cascadeBox R n l)).toNNReal⌋₊) (fun ω i ↦ h i ω) P) :
    ∫ ω, Real.exp (-s * ∑ i ∈ Finset.range ⌊(N ω (cascadeBox R n l)).toNNReal⌋₊, h i ω) ∂P =
      boxLaplace lam (boxArea R) s :=
  integral_exp_neg_mul_of_hasLaw_compoundPoisson hs rfl
    (hasLaw_sum_cascadeBox_ppp hR hlam hn hl hN hh_indep hh_law hNh)

/-- Shot-noise Laplace functional on a marked homogeneous PPP `M` restricted to `cascadeBox R n l`
equals `ENNReal.ofReal (boxLaplace lam (boxArea R) s)` (Eq. (3)). -/
theorem laplaceFunctional_marked_ppp_cascadeBox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ((ℝ × ℝ) × ℝ)} {R lam s : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    {n l : ℕ} (hn : 1 ≤ n) (hl : l < 2 ^ n)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (ℝ × ℝ))).prod (expMeasure 1))) :
    P.laplaceFunctional M
        (fun p ↦ (cascadeBox R n l).indicator (fun _ ↦ ENNReal.ofReal (s * max p.2 0)) p.1) =
      ENNReal.ofReal (boxLaplace lam (boxArea R) s) := by
  have hExpProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hBoxMeas : MeasurableSet (cascadeBox R n l) := measurableSet_cascadeBox hR.le hl
  let f : (ℝ × ℝ) × ℝ → ℝ≥0∞ :=
    fun p ↦ (cascadeBox R n l).indicator (fun _ ↦ ENNReal.ofReal (s * max p.2 0)) p.1
  have hfMeas : Measurable f := by
    have : f = (Prod.fst ⁻¹' cascadeBox R n l).indicator
        (fun p : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (s * max p.2 0)) := by
      ext ⟨x, y⟩; by_cases hx : x ∈ cascadeBox R n l <;> simp [f, hx]
    rw [this]; exact Measurable.indicator (by fun_prop) (measurable_fst hBoxMeas)
  rw [show P.laplaceFunctional M f = _ from hM.laplaceFunctional_eq_expNeg hfMeas]
  have h_sep : (fun p : (ℝ × ℝ) × ℝ ↦ 1 - (ENNReal.expNeg (f p) : ℝ≥0∞)) =
      fun p ↦ (cascadeBox R n l).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        (1 - (ENNReal.expNeg (ENNReal.ofReal (s * max p.2 0)) : ℝ≥0∞)) := by
    ext ⟨x, y⟩; by_cases hx : x ∈ cascadeBox R n l <;> simp [f, hx]
  have h_ae : (fun y : ℝ ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (s * max y 0)) : ℝ≥0∞)) =ᵐ[
      expMeasure 1] fun y ↦ ENNReal.ofReal (1 - Real.exp (-s * y)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
    have hsy : 0 ≤ s * y := mul_nonneg hs hy.le
    rw [max_eq_left hy.le, ENNReal.ofReal_eq_coe_nnreal hsy, ENNReal.expNeg_coe,
      ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (exp_pos _).le, ENNReal.ofReal_sub _
      (exp_pos _).le, ENNReal.ofReal_one]
    simp only [NNReal.coe_mk, neg_mul]
  have h_ray : ∫⁻ y : ℝ, (1 - (ENNReal.expNeg (ENNReal.ofReal (s * max y 0)) : ℝ≥0∞))
      ∂expMeasure 1 = ENNReal.ofReal (1 - rayleighLaplace s) := by
    have h_int_sub : Integrable (fun y : ℝ ↦ 1 - Real.exp (-s * y)) (expMeasure 1) :=
      (integrable_const 1).sub (integrable_exp_neg_mul_expMeasure_one hs)
    have h_nn : ∀ᵐ y ∂expMeasure 1, 0 ≤ 1 - Real.exp (-s * y) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
      linarith [Real.exp_le_one_iff.mpr (show -s * y ≤ 0 by nlinarith)]
    rw [lintegral_congr_ae h_ae, ← ofReal_integral_eq_lintegral_ofReal h_int_sub h_nn,
      integral_sub (integrable_const 1) (integrable_exp_neg_mul_expMeasure_one hs),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
      integral_exp_neg_mul_expMeasure_one hs]
  have hm1 : AEMeasurable (fun x : ℝ × ℝ ↦ (cascadeBox R n l).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
      (ENNReal.ofReal lam • (volume : Measure (ℝ × ℝ))) :=
    (measurable_const.indicator hBoxMeas).aemeasurable
  have hm2 : AEMeasurable
      (fun y : ℝ ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (s * max y 0)) : ℝ≥0∞)) (expMeasure 1) :=
    (by fun_prop : Measurable fun y : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-s * y))).aemeasurable.congr
      h_ae.symm
  rw [h_sep, lintegral_prod_mul hm1 hm2, lintegral_indicator hBoxMeas, lintegral_const,
    Measure.restrict_apply .univ, univ_inter, one_mul, intensity_cascadeBox_eq hR hlam hn hl, h_ray,
    ← ENNReal.ofReal_mul (mul_nonneg hlam (boxArea_nonneg R))]
  have h_nn : 0 ≤ lam * boxArea R * (1 - rayleighLaplace s) :=
    mul_nonneg (mul_nonneg hlam (boxArea_nonneg R)) (sub_nonneg.mpr (rayleighLaplace_le_one hs))
  rw [ENNReal.ofReal_eq_coe_nnreal h_nn, ENNReal.expNeg_coe, ENNReal.coe_nnreal_eq,
    Real.coe_toNNReal _ (exp_pos _).le, boxLaplace_def]
  simp only [NNReal.coe_mk]; congr 2; ring

/-! ### Stochastic Cascade Recursion and `N`-Stage Realization (Eqs. (4)–(5) and (7)) -/

/-- One-step stochastic cascade Laplace recursion (Eq. (5), `\label{Lap}`). -/
theorem integral_exp_neg_cascadeStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I₂ I₂' A₁ : Ω → ℝ} {b₁ : Ω → Bool} {p K lam V s : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hI₂_meas : AEMeasurable I₂ μ) (hI₂'_meas : AEMeasurable I₂' μ) (hA₁_meas : AEMeasurable A₁ μ)
    (hb₁_law : HasLaw b₁ (bernoulliMeasure true false ⟨p, hp₀, hp₁⟩) μ)
    (h_ind₂ : IndepFun I₂ I₂' μ) (h_ind_b : IndepFun (fun ω ↦ (I₂ ω, I₂' ω)) b₁ μ)
    (h_ind_A : IndepFun (fun ω ↦ ((I₂ ω, I₂' ω), b₁ ω)) A₁ μ)
    (hI₂_nn : 0 ≤ᵐ[μ] I₂) (hI₂'_nn : 0 ≤ᵐ[μ] I₂')
    (h_eq_s : ∫ ω, Real.exp (-s * I₂' ω) ∂μ = ∫ ω, Real.exp (-s * I₂ ω) ∂μ)
    (h_eq_Ks : ∫ ω, Real.exp (-(K * s) * I₂' ω) ∂μ = ∫ ω, Real.exp (-(K * s) * I₂ ω) ∂μ)
    (hA₁_lap : ∫ ω, Real.exp (-s * A₁ ω) ∂μ = boxLaplace lam V s) :
    ∫ ω, Real.exp (-s * ((I₂ ω + I₂' ω) * K ^ (if b₁ ω then 1 else 0) + A₁ ω)) ∂μ =
      cascadeStepOp p K lam V (fun t ↦ ∫ ω, Real.exp (-t * I₂ ω) ∂μ) s := by
  let X₁ : Ω → ℝ := fun ω ↦ (I₂ ω + I₂' ω) * K ^ (if b₁ ω then 1 else 0)
  have hb₁_meas : AEMeasurable b₁ μ := hb₁_law.aemeasurable
  have hφ_meas : Measurable (fun z : (ℝ × ℝ) × Bool ↦
      (z.1.1 + z.1.2) * K ^ (if z.2 then 1 else 0)) :=
    (measurable_fst.fst.add measurable_fst.snd).mul
      ((measurable_of_countable (fun b : Bool ↦ K ^ (if b then (1 : ℕ) else 0))).comp
        measurable_snd)
  have hX₁_meas : AEMeasurable X₁ μ :=
    hφ_meas.comp_aemeasurable ((hI₂_meas.prodMk hI₂'_meas).prodMk hb₁_meas)
  have h_prod_X₁A : ∫ ω, Real.exp (-s * (X₁ ω + A₁ ω)) ∂μ =
      (∫ ω, Real.exp (-s * X₁ ω) ∂μ) * (∫ ω, Real.exp (-s * A₁ ω) ∂μ) := by
    have h_split : (fun ω ↦ Real.exp (-s * (X₁ ω + A₁ ω))) =
        fun ω ↦ Real.exp (-s * X₁ ω) * Real.exp (-s * A₁ ω) := by ext ω; rw [mul_add, Real.exp_add]
    have h_ind : IndepFun (fun ω ↦ Real.exp (-s * X₁ ω)) (fun ω ↦ Real.exp (-s * A₁ ω)) μ :=
      (h_ind_A.comp₀ ((hI₂_meas.prodMk hI₂'_meas).prodMk hb₁_meas) hA₁_meas
        hφ_meas.aemeasurable measurable_id.aemeasurable).comp₀ hX₁_meas hA₁_meas
        (continuous_exp.comp (continuous_const_mul (-s))).measurable.aemeasurable
        (continuous_exp.comp (continuous_const_mul (-s))).measurable.aemeasurable
    rw [h_split]
    exact h_ind.integral_fun_mul_eq_mul_integral
      ((continuous_exp.comp (continuous_const_mul (-s))).measurable.comp_aemeasurable
        hX₁_meas).aestronglyMeasurable
      ((continuous_exp.comp (continuous_const_mul (-s))).measurable.comp_aemeasurable
        hA₁_meas).aestronglyMeasurable
  let f₁ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let f₂ : Bool → ℝ := fun b ↦ if !b then 1 else 0
  have hX₁_decomp : (fun ω ↦ Real.exp (-s * X₁ ω)) =
      fun ω ↦ f₁ (b₁ ω) * Real.exp (-(K * s) * (I₂ ω + I₂' ω)) +
        f₂ (b₁ ω) * Real.exp (-s * (I₂ ω + I₂' ω)) := by
    ext ω; cases hb : b₁ ω
    · simp [X₁, f₁, f₂, hb]
    · simp [X₁, f₁, f₂, hb]; ring
  have h_sum_nn : 0 ≤ᵐ[μ] fun ω ↦ I₂ ω + I₂' ω := by
    filter_upwards [hI₂_nn, hI₂'_nn] with ω h1 h2; exact add_nonneg h1 h2
  have h_term (f : Bool → ℝ) (hf_bd : ∀ b, ‖f b‖ ≤ (1 : ℝ)) (t : ℝ) (ht : 0 ≤ t)
      (h_eq : ∫ ω, Real.exp (-t * I₂' ω) ∂μ = ∫ ω, Real.exp (-t * I₂ ω) ∂μ) :
      Integrable (fun ω ↦ f (b₁ ω) * Real.exp (-t * (I₂ ω + I₂' ω))) μ ∧
      ∫ ω, f (b₁ ω) * Real.exp (-t * (I₂ ω + I₂' ω)) ∂μ =
        ((p : ℝ) * f true + (1 - p) * f false) * (∫ ω, Real.exp (-t * I₂ ω) ∂μ) ^ 2 := by
    have ht_int := integrable_exp_neg_mul_of_ae_nonneg ht (hI₂_meas.add hI₂'_meas) h_sum_nn
    refine ⟨ht_int.bdd_mul
      ((measurable_of_countable f).comp_aemeasurable hb₁_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hf_bd (b₁ ω)), ?_⟩
    have hind : IndepFun (fun ω ↦ f (b₁ ω)) (fun ω ↦ Real.exp (-t * (I₂ ω + I₂' ω))) μ := by
      change (f ∘ b₁) ⟂ᵢ[μ]
        ((fun z : ℝ × ℝ ↦ Real.exp (-t * (z.1 + z.2))) ∘ fun ω ↦ (I₂ ω, I₂' ω))
      exact h_ind_b.symm.comp₀ hb₁_meas (hI₂_meas.prodMk hI₂'_meas)
        (measurable_of_countable _).aemeasurable
        ((continuous_exp.comp (continuous_const_mul (-t))).measurable.comp
          (measurable_fst.add measurable_snd)).aemeasurable
    have hsplit_sum : (fun ω ↦ Real.exp (-t * (I₂ ω + I₂' ω))) =
        fun ω ↦ Real.exp (-t * I₂ ω) * Real.exp (-t * I₂' ω) := by ext ω; rw [mul_add, Real.exp_add]
    have hind2 : IndepFun (fun ω ↦ Real.exp (-t * I₂ ω)) (fun ω ↦ Real.exp (-t * I₂' ω)) μ :=
      h_ind₂.comp₀ hI₂_meas hI₂'_meas
        (continuous_exp.comp (continuous_const_mul (-t))).measurable.aemeasurable
        (continuous_exp.comp (continuous_const_mul (-t))).measurable.aemeasurable
    rw [hind.integral_fun_mul_eq_mul_integral
      ((measurable_of_countable f).comp_aemeasurable hb₁_meas).aestronglyMeasurable ht_int.1]
    change (∫ ω, (f ∘ b₁) ω ∂μ) * (∫ ω, Real.exp (-t * (I₂ ω + I₂' ω)) ∂μ) = _
    rw [hb₁_law.integral_comp (measurable_of_countable f).aestronglyMeasurable,
      integral_bernoulliMeasure, hsplit_sum, hind2.integral_fun_mul_eq_mul_integral
      ((continuous_exp.comp (continuous_const_mul (-t))).measurable.comp_aemeasurable
        hI₂_meas).aestronglyMeasurable
      ((continuous_exp.comp (continuous_const_mul (-t))).measurable.comp_aemeasurable
        hI₂'_meas).aestronglyMeasurable]
    change (((⟨p, hp₀, hp₁⟩ : unitInterval) : ℝ) • f true +
      (1 - ((⟨p, hp₀, hp₁⟩ : unitInterval) : ℝ)) • f false) *
      ((∫ ω, Real.exp (-t * I₂ ω) ∂μ) * (∫ ω, Real.exp (-t * I₂' ω) ∂μ)) = _
    simp only [smul_eq_mul, h_eq, sq]
  rcases h_term f₁ (fun b ↦ by cases b <;> norm_num [f₁]) (K * s) (mul_nonneg hK hs) h_eq_Ks with
    ⟨h_int1, h_eq1⟩
  rcases h_term f₂ (fun b ↦ by cases b <;> norm_num [f₂]) s hs h_eq_s with ⟨h_int2, h_eq2⟩
  have h_EX₁ : ∫ ω, Real.exp (-s * X₁ ω) ∂μ =
      p * (∫ ω, Real.exp (-(K * s) * I₂ ω) ∂μ) ^ 2 +
        (1 - p) * (∫ ω, Real.exp (-s * I₂ ω) ∂μ) ^ 2 := by
    rw [hX₁_decomp, integral_add h_int1 h_int2, h_eq1, h_eq2]; simp [f₁, f₂]
  change ∫ ω, Real.exp (-s * (X₁ ω + A₁ ω)) ∂μ = _
  rw [h_prod_X₁A, h_EX₁, hA₁_lap, cascadeStepOp_def]

/-- Full-plane omnidirectional Laplace transform relation `ℒ_J(s) = ℒ_I(s)^2`. -/
theorem integral_exp_neg_omnidirectional_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {I_north I_south : Ω → ℝ} {L : ℝ → ℝ} {s : ℝ}
    (hN_meas : AEMeasurable I_north μ) (hS_meas : AEMeasurable I_south μ)
    (h_ind : IndepFun I_north I_south μ)
    (hN_lap : ∫ ω, Real.exp (-s * I_north ω) ∂μ = L s)
    (hS_lap : ∫ ω, Real.exp (-s * I_south ω) ∂μ = L s) :
    ∫ ω, Real.exp (-s * (I_north ω + I_south ω)) ∂μ = (L s) ^ 2 := by
  have hsplit : (fun ω ↦ Real.exp (-s * (I_north ω + I_south ω))) =
      fun ω ↦ Real.exp (-s * I_north ω) * Real.exp (-s * I_south ω) := by
    ext ω; rw [mul_add, Real.exp_add]
  have hind : IndepFun (fun ω ↦ Real.exp (-s * I_north ω))
      (fun ω ↦ Real.exp (-s * I_south ω)) μ :=
    h_ind.comp₀ hN_meas hS_meas
      (continuous_exp.comp (continuous_const_mul (-s))).measurable.aemeasurable
      (continuous_exp.comp (continuous_const_mul (-s))).measurable.aemeasurable
  rw [hsplit, hind.integral_fun_mul_eq_mul_integral
    ((continuous_exp.comp (continuous_const_mul (-s))).measurable.comp_aemeasurable
      hN_meas).aestronglyMeasurable
    ((continuous_exp.comp (continuous_const_mul (-s))).measurable.comp_aemeasurable
      hS_meas).aestronglyMeasurable]
  change (∫ ω, Real.exp (-s * I_north ω) ∂μ) * (∫ ω, Real.exp (-s * I_south ω) ∂μ) = _
  rw [hN_lap, hS_lap, sq]

/-- Canonical product sample space for the infinite binary cascade of arc blockages and
compound-Poisson local box interferences. -/
abbrev CascadeOmega := CascadeNode → Bool × (ℕ × (ℕ → ℝ))

/-- Product probability measure on `CascadeOmega` assigning independent `Bernoulli(p)` arc
blockages and independent `compoundPoissonBoxMeasure r` local interferences to each node. -/
def cascadeProductMeasure (p : unitInterval) (r : ℝ≥0) : Measure CascadeOmega :=
  Measure.infinitePi fun _ : CascadeNode ↦
    (bernoulliMeasure true false p).prod (compoundPoissonBoxMeasure r)

theorem cascadeProductMeasure_def (p : unitInterval) (r : ℝ≥0) :
    cascadeProductMeasure p r = Measure.infinitePi fun _ : CascadeNode ↦
      (bernoulliMeasure true false p).prod (compoundPoissonBoxMeasure r) := by
  rfl

instance instIsProbabilityMeasureCascadeProductMeasure (p : unitInterval) (r : ℝ≥0) :
    IsProbabilityMeasure (cascadeProductMeasure p r) := by
  rw [cascadeProductMeasure_def]; infer_instance

private def stageNode (n l : ℕ) (hn : 1 ≤ n) (hl : l < 2 ^ n) : CascadeNode :=
  ⟨n - 1, ⟨l, by rwa [Nat.sub_add_cancel hn]⟩⟩

private def stageInterferenceAux (K : ℝ) (ω : CascadeOmega) :
    (d n l : ℕ) → 1 ≤ n → l < 2 ^ n → ℝ
  | 0, n, l, hn, hl => compoundPoissonBox (ω (stageNode n l hn hl)).2
  | d + 1, n, l, hn, hl =>
      (stageInterferenceAux K ω d (n + 1) (2 * l) (by omega) (by rw [pow_succ']; omega) +
        stageInterferenceAux K ω d (n + 1) (2 * l + 1) (by omega) (by rw [pow_succ']; omega)) *
        K ^ (if (ω (stageNode n l hn hl)).1 then 1 else 0) +
      compoundPoissonBox (ω (stageNode n l hn hl)).2

/-- Genuine `N`-stage stochastic cascade interference `I_n` in stage `n` (`1 ≤ n ≤ N`),
sector `l` (`l < 2^n`) realized on `CascadeOmega` (returns `0` when `n = 0`). -/
def finiteStageInterference (K : ℝ) (N n l : ℕ) (hl : l < 2 ^ n) : CascadeOmega → ℝ :=
  if hn : 1 ≤ n then fun ω ↦ stageInterferenceAux K ω (N - n) n l hn hl else 0

theorem finiteStageInterference_self (K : ℝ) {N l : ℕ} (hN : 1 ≤ N) (hl : l < 2 ^ N)
    (ω : CascadeOmega) :
    finiteStageInterference K N N l hl ω =
      compoundPoissonBox (ω ⟨N - 1, ⟨l, by rwa [Nat.sub_add_cancel hN]⟩⟩).2 := by
  simp only [finiteStageInterference, dite_eq_left hN, Nat.sub_self, stageInterferenceAux,
    stageNode]

theorem finiteStageInterference_step (K : ℝ) {N n l : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    (hl : l < 2 ^ n) (ω : CascadeOmega) :
    finiteStageInterference K N n l hl ω =
      (finiteStageInterference K N (n + 1) (2 * l) (by rw [pow_succ']; omega) ω +
        finiteStageInterference K N (n + 1) (2 * l + 1) (by rw [pow_succ']; omega) ω) *
        K ^ (if (ω ⟨n - 1, ⟨l, by rwa [Nat.sub_add_cancel hn]⟩⟩).1 then 1 else 0) +
      compoundPoissonBox (ω ⟨n - 1, ⟨l, by rwa [Nat.sub_add_cancel hn]⟩⟩).2 := by
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  simp only [finiteStageInterference, dite_eq_left hn, dite_eq_left (show 1 ≤ n + 1 by omega)]
  rw [hsub]; rfl

private lemma indepFun_prod_assoc {Ω α β₁ β₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {X : Ω → α} {Y : Ω → β₁ × β₂} (hX : Measurable X) (hY_meas : Measurable Y)
    (hY : HasLaw Y (ν₁.prod ν₂) μ) (hXY : IndepFun X Y μ) :
    IndepFun (fun ω ↦ (X ω, (Y ω).1)) (fun ω ↦ (Y ω).2) μ := by
  have hX_prob : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX .univ, preimage_univ, measure_univ]⟩
  let e : (α × β₁) × β₂ ≃ᵐ α × (β₁ × β₂) := MeasurableEquiv.prodAssoc
  have h_joint : μ.map (fun ω ↦ ((X ω, (Y ω).1), (Y ω).2)) = ((μ.map X).prod ν₁).prod ν₂ := by
    have h1 : (fun ω ↦ ((X ω, (Y ω).1), (Y ω).2)) = e.symm ∘ fun ω ↦ (X ω, Y ω) := rfl
    have h2 : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (ν₁.prod ν₂) := by
      rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY_meas.aemeasurable, hY.map_eq]
    rw [h1, ← Measure.map_map e.symm.measurable (hX.prodMk hY_meas), h2, ← Measure.prodAssoc_prod,
      Measure.map_map e.symm.measurable e.measurable]
    simp [e]
  have h_fst : μ.map (fun ω ↦ (X ω, (Y ω).1)) = (μ.map X).prod ν₁ := by
    have h1 : (fun ω ↦ (X ω, (Y ω).1)) = Prod.fst ∘ fun ω ↦ ((X ω, (Y ω).1), (Y ω).2) := rfl
    have hm : Measurable (fun ω ↦ ((X ω, (Y ω).1), (Y ω).2)) := by fun_prop
    rw [h1, ← Measure.map_map measurable_fst hm, h_joint]; simp
  have h_snd : μ.map (fun ω ↦ (Y ω).2) = ν₂ := by
    change μ.map (Prod.snd ∘ Y) = ν₂
    rw [← Measure.map_map measurable_snd hY_meas, hY.map_eq]; simp
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), h_joint, h_fst, h_snd]

private lemma cascade_indep_set {p : unitInterval} {r : ℝ≥0} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (S T : Set CascadeNode) (hST : Disjoint S T)
    {f : (S → Bool × (ℕ × (ℕ → ℝ))) → α} {g : (T → Bool × (ℕ × (ℕ → ℝ))) → β}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f fun v ↦ ω v.1) (fun ω ↦ g fun v ↦ ω v.1)
      (cascadeProductMeasure p r) :=
  ((iIndepFun_infinitePi (X := fun (_ : CascadeNode) x ↦ x) fun _ ↦ measurable_id).indepFun_set
    S T hST fun _ ↦ measurable_pi_apply _).comp hf hg

private lemma hasLaw_cascadeEval (p : unitInterval) (r : ℝ≥0) (v : CascadeNode) :
    HasLaw (fun ω : CascadeOmega ↦ ω v)
      ((bernoulliMeasure true false p).prod (compoundPoissonBoxMeasure r))
      (cascadeProductMeasure p r) := by
  rw [cascadeProductMeasure_def]
  exact (measurePreserving_eval_infinitePi (fun _ : CascadeNode ↦
    (bernoulliMeasure true false p).prod (compoundPoissonBoxMeasure r)) v).hasLaw

private def subtreeNodes (n l : ℕ) : Set CascadeNode :=
  {v : CascadeNode | n - 1 ≤ v.1 ∧ ancestorArc n (v.1 + 1) v.2.1 = l}

private lemma stageNode_mem_subtreeNodes (n l : ℕ) (hn : 1 ≤ n) (hl : l < 2 ^ n) :
    stageNode n l hn hl ∈ subtreeNodes n l := by
  refine ⟨le_rfl, ?_⟩
  simp only [stageNode, ancestorArc_def, Nat.sub_add_cancel hn, Nat.sub_self, pow_zero, Nat.div_one]

private lemma stageNode_notMem_subtreeNodes_succ (n l k : ℕ) (hn : 1 ≤ n) (hl : l < 2 ^ n) :
    stageNode n l hn hl ∉ subtreeNodes (n + 1) k := by
  intro ⟨h1, _⟩; simp only [stageNode] at h1; omega

private lemma subtreeNodes_disjoint_children (n l : ℕ) :
    Disjoint (subtreeNodes (n + 1) (2 * l)) (subtreeNodes (n + 1) (2 * l + 1)) := by
  rw [Set.disjoint_left]; rintro v ⟨_, h1⟩ ⟨_, h2⟩; omega

private lemma subtreeNodes_child_subset (n l c : ℕ) (hc : c < 2) :
    subtreeNodes (n + 1) (2 * l + c) ⊆ subtreeNodes n l := by
  intro v ⟨hv1, hv2⟩; refine ⟨by omega, ?_⟩
  have hpow : 2 ^ (v.1 + 1 - n) = 2 ^ (v.1 + 1 - (n + 1)) * 2 := by
    rw [show v.1 + 1 - n = (v.1 + 1 - (n + 1)) + 1 by omega, pow_succ]
  rw [ancestorArc_def, hpow, ← Nat.div_div_eq_div_mul]
  rw [ancestorArc_def] at hv2; rw [hv2]; omega

private lemma measurable_factor_stageInterferenceAux (K : ℝ) (d : ℕ) :
    ∀ (n l : ℕ) (hn : 1 ≤ n) (hl : l < 2 ^ n),
      ∃ g : (subtreeNodes n l → Bool × (ℕ × (ℕ → ℝ))) → ℝ, Measurable g ∧
        ∀ ω : CascadeOmega, stageInterferenceAux K ω d n l hn hl = g fun v ↦ ω v.1 := by
  induction d with
  | zero =>
    intro n l hn hl
    refine ⟨fun x ↦ compoundPoissonBox (x ⟨stageNode n l hn hl,
      stageNode_mem_subtreeNodes n l hn hl⟩).2, ?_, fun _ ↦ rfl⟩
    exact measurable_compoundPoissonBox.comp (measurable_snd.comp (measurable_pi_apply _))
  | succ d ih =>
    intro n l hn hl
    have hn1 : 1 ≤ n + 1 := by omega
    have hlL : 2 * l < 2 ^ (n + 1) := by rw [pow_succ']; omega
    have hlR : 2 * l + 1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
    rcases ih (n + 1) (2 * l) hn1 hlL with ⟨gL, hgL_meas, hgL_eq⟩
    rcases ih (n + 1) (2 * l + 1) hn1 hlR with ⟨gR, hgR_meas, hgR_eq⟩
    let v₀ : subtreeNodes n l := ⟨stageNode n l hn hl, stageNode_mem_subtreeNodes n l hn hl⟩
    let rL : (subtreeNodes n l → Bool × (ℕ × (ℕ → ℝ))) →
        (subtreeNodes (n + 1) (2 * l) → Bool × (ℕ × (ℕ → ℝ))) :=
      fun x v ↦ x ⟨v.1, subtreeNodes_child_subset n l 0 (by omega) v.2⟩
    let rR : (subtreeNodes n l → Bool × (ℕ × (ℕ → ℝ))) →
        (subtreeNodes (n + 1) (2 * l + 1) → Bool × (ℕ × (ℕ → ℝ))) :=
      fun x v ↦ x ⟨v.1, subtreeNodes_child_subset n l 1 (by omega) v.2⟩
    have hrL : Measurable rL := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hrR : Measurable rR := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hpow : Measurable (fun b : Bool ↦ K ^ (if b then (1 : ℕ) else 0)) :=
      measurable_of_countable _
    refine ⟨fun x ↦ (gL (rL x) + gR (rR x)) * K ^ (if (x v₀).1 then 1 else 0) +
        compoundPoissonBox (x v₀).2,
      ((hgL_meas.comp hrL).add (hgR_meas.comp hrR)).mul
        (hpow.comp (measurable_fst.comp (measurable_pi_apply v₀))) |>.add
        (measurable_compoundPoissonBox.comp (measurable_snd.comp (measurable_pi_apply v₀))),
      fun ω ↦ ?_⟩
    change (stageInterferenceAux K ω d (n + 1) (2 * l) hn1 hlL +
        stageInterferenceAux K ω d (n + 1) (2 * l + 1) hn1 hlR) *
        K ^ (if (ω (stageNode n l hn hl)).1 then 1 else 0) +
        compoundPoissonBox (ω (stageNode n l hn hl)).2 = _
    rw [hgL_eq ω, hgR_eq ω]

private lemma measurable_stageInterferenceAux (K : ℝ) (d n l : ℕ) (hn : 1 ≤ n)
    (hl : l < 2 ^ n) : Measurable (fun ω ↦ stageInterferenceAux K ω d n l hn hl) := by
  rcases measurable_factor_stageInterferenceAux K d n l hn hl with ⟨g, hg_meas, hg_eq⟩
  rw [show (fun ω ↦ stageInterferenceAux K ω d n l hn hl) = g ∘ fun ω v ↦ ω v.1 from
    funext hg_eq]
  exact hg_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

private lemma ae_nonneg_of_hasLaw_compoundPoissonBox {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {r : ℝ≥0}
    (hlaw : HasLaw X (TauCeti.Probability.compoundPoissonMeasure r (expMeasure 1)) μ) :
    0 ≤ᵐ[μ] X := by
  have hcp : ∀ᵐ x ∂(TauCeti.Probability.compoundPoissonMeasure r (expMeasure 1)), 0 ≤ x := by
    rw [← (hasLaw_compoundPoissonBox r).map_eq,
      ae_map_iff (hasLaw_compoundPoissonBox r).aemeasurable measurableSet_Ici]
    exact ae_nonneg_compoundPoissonBox r
  rwa [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable measurableSet_Ici] at hcp

private lemma stageInterferenceAux_props {p K lam V : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hK : 0 ≤ K) {r : ℝ≥0} (hr : (r : ℝ) = lam * V) (d : ℕ) :
    ∀ (n l : ℕ) (hn : 1 ≤ n) (hl : l < 2 ^ n),
      (0 ≤ᵐ[cascadeProductMeasure ⟨p, hp₀, hp₁⟩ r]
        fun ω ↦ stageInterferenceAux K ω d n l hn hl) ∧
      (∀ {s : ℝ}, 0 ≤ s →
        ∫ ω, Real.exp (-s * stageInterferenceAux K ω d n l hn hl)
          ∂(cascadeProductMeasure ⟨p, hp₀, hp₁⟩ r) = cascadeIter p K lam V d s) := by
  let μ := cascadeProductMeasure ⟨p, hp₀, hp₁⟩ r
  induction d with
  | zero =>
    intro n l hn hl
    have hlaw : HasLaw (fun ω : CascadeOmega ↦ compoundPoissonBox (ω (stageNode n l hn hl)).2)
        (TauCeti.Probability.compoundPoissonMeasure r (expMeasure 1)) μ :=
      (hasLaw_compoundPoissonBox r).comp
        (measurePreserving_snd.hasLaw.comp (hasLaw_cascadeEval ⟨p, hp₀, hp₁⟩ r _))
    refine ⟨ae_nonneg_of_hasLaw_compoundPoissonBox hlaw, fun {s} hs ↦ ?_⟩
    rw [cascadeIter_zero]; exact integral_exp_neg_mul_of_hasLaw_compoundPoisson hs hr hlaw
  | succ d ih =>
    intro n l hn hl
    have hn1 : 1 ≤ n + 1 := by omega
    have hlL : 2 * l < 2 ^ (n + 1) := by rw [pow_succ']; omega
    have hlR : 2 * l + 1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
    rcases ih (n + 1) (2 * l) hn1 hlL with ⟨hL_nn, hL_lap⟩
    rcases ih (n + 1) (2 * l + 1) hn1 hlR with ⟨hR_nn, hR_lap⟩
    let v₀ := stageNode n l hn hl
    let I₂ : CascadeOmega → ℝ := fun ω ↦ stageInterferenceAux K ω d (n + 1) (2 * l) hn1 hlL
    let I₂' : CascadeOmega → ℝ := fun ω ↦ stageInterferenceAux K ω d (n + 1) (2 * l + 1) hn1 hlR
    let b₁ : CascadeOmega → Bool := fun ω ↦ (ω v₀).1
    let A₁ : CascadeOmega → ℝ := fun ω ↦ compoundPoissonBox (ω v₀).2
    have hL_meas := measurable_stageInterferenceAux K d (n + 1) (2 * l) hn1 hlL
    have hR_meas := measurable_stageInterferenceAux K d (n + 1) (2 * l + 1) hn1 hlR
    have hv₀_law := hasLaw_cascadeEval ⟨p, hp₀, hp₁⟩ r v₀
    have hb₁_law : HasLaw b₁ (bernoulliMeasure true false ⟨p, hp₀, hp₁⟩) μ :=
      measurePreserving_fst.hasLaw.comp hv₀_law
    have hA₁_law : HasLaw A₁ (TauCeti.Probability.compoundPoissonMeasure r (expMeasure 1)) μ :=
      (hasLaw_compoundPoissonBox r).comp (measurePreserving_snd.hasLaw.comp hv₀_law)
    have hA₁_meas : Measurable A₁ :=
      measurable_compoundPoissonBox.comp (measurable_snd.comp (measurable_pi_apply v₀))
    refine ⟨?_, fun {s} hs ↦ ?_⟩
    · filter_upwards [hL_nn, hR_nn, ae_nonneg_of_hasLaw_compoundPoissonBox hA₁_law] with ω h1 h2 h3
      exact add_nonneg (mul_nonneg (add_nonneg h1 h2) (pow_nonneg hK _)) h3
    · rcases measurable_factor_stageInterferenceAux K d (n + 1) (2 * l) hn1 hlL with
        ⟨gL, hgL_meas, hgL_eq⟩
      rcases measurable_factor_stageInterferenceAux K d (n + 1) (2 * l + 1) hn1 hlR with
        ⟨gR, hgR_meas, hgR_eq⟩
      let TL := subtreeNodes (n + 1) (2 * l)
      let TR := subtreeNodes (n + 1) (2 * l + 1)
      have h_ind₂ : IndepFun I₂ I₂' μ := by
        rw [show I₂ = fun ω ↦ gL fun v ↦ ω v.1 from funext hgL_eq,
          show I₂' = fun ω ↦ gR fun v ↦ ω v.1 from funext hgR_eq]
        exact cascade_indep_set TL TR (subtreeNodes_disjoint_children n l) hgL_meas hgR_meas
      have h_disj : Disjoint (TL ∪ TR) {v₀} := by
        rw [Set.disjoint_singleton_right]; rintro (hm | hm)
        · exact stageNode_notMem_subtreeNodes_succ n l (2 * l) hn hl hm
        · exact stageNode_notMem_subtreeNodes_succ n l (2 * l + 1) hn hl hm
      have h_ind_LR_v₀ : IndepFun (fun ω ↦ (I₂ ω, I₂' ω)) (fun ω ↦ ω v₀) μ := by
        let φ : ((TL ∪ TR : Set CascadeNode) → Bool × (ℕ × (ℕ → ℝ))) → ℝ × ℝ := fun x ↦
          (gL fun v ↦ x ⟨v.1, Or.inl v.2⟩, gR fun v ↦ x ⟨v.1, Or.inr v.2⟩)
        have hφ : Measurable φ :=
          (hgL_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).prodMk
            (hgR_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
        have h1 : (fun ω ↦ (I₂ ω, I₂' ω)) = fun ω ↦ φ fun v ↦ ω v.1 := by
          ext ω <;> [exact hgL_eq ω; exact hgR_eq ω]
        rw [h1]
        exact cascade_indep_set (TL ∪ TR) {v₀} h_disj hφ (measurable_pi_apply ⟨v₀, rfl⟩)
      have h_ind_b := h_ind_LR_v₀.comp measurable_id measurable_fst
      have h_ind_A := (indepFun_prod_assoc (hL_meas.prodMk hR_meas) (measurable_pi_apply v₀)
        hv₀_law h_ind_LR_v₀).comp measurable_id measurable_compoundPoissonBox
      have hstep := integral_exp_neg_cascadeStep hp₀ hp₁ hK hs hL_meas.aemeasurable
        hR_meas.aemeasurable hA₁_meas.aemeasurable hb₁_law h_ind₂ h_ind_b h_ind_A hL_nn hR_nn
        (by rw [hL_lap hs, hR_lap hs])
        (by rw [hL_lap (mul_nonneg hK hs), hR_lap (mul_nonneg hK hs)])
        (integral_exp_neg_mul_of_hasLaw_compoundPoisson hs hr hA₁_law)
      rw [cascadeIter_succ]; refine hstep.trans ?_
      simp only [cascadeStepOp_def]; rw [hL_lap hs, hL_lap (mul_nonneg hK hs)]

@[fun_prop]
theorem measurable_finiteStageInterference (K : ℝ) (N n l : ℕ) (hl : l < 2 ^ n) :
    Measurable (finiteStageInterference K N n l hl) := by
  by_cases hn : 1 ≤ n
  · simp only [finiteStageInterference, dite_eq_left hn]
    exact measurable_stageInterferenceAux K (N - n) n l hn hl
  · simp only [finiteStageInterference, dite_eq_right hn]; exact measurable_const

theorem ae_nonneg_finiteStageInterference {p K : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K)
    (r : ℝ≥0) (N n l : ℕ) (hl : l < 2 ^ n) :
    0 ≤ᵐ[cascadeProductMeasure ⟨p, hp₀, hp₁⟩ r] finiteStageInterference K N n l hl := by
  by_cases hn : 1 ≤ n
  · simp only [finiteStageInterference, dite_eq_left hn]
    exact (stageInterferenceAux_props hp₀ hp₁ hK (lam := (r : ℝ)) (V := 1) (by ring)
      (N - n) n l hn hl).1
  · simp only [finiteStageInterference, dite_eq_right hn]; exact ae_of_all _ fun _ ↦ le_rfl

/-- Exact Laplace transform of the genuine `N`-stage cascade interference (Eq. (7),
`\label{Lapbis}`): `E[exp (-s I_n)] = finiteCascadeLaplace p K lam V N n s`. -/
theorem integral_exp_neg_finiteStageInterference {p K lam V s : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hK : 0 ≤ K) (hs : 0 ≤ s) {r : ℝ≥0} (hr : (r : ℝ) = lam * V) {N n l : ℕ}
    (hn : 1 ≤ n) (hl : l < 2 ^ n) :
    ∫ ω, Real.exp (-s * finiteStageInterference K N n l hl ω)
        ∂(cascadeProductMeasure ⟨p, hp₀, hp₁⟩ r) =
      finiteCascadeLaplace p K lam V N n s := by
  simp only [finiteStageInterference, dite_eq_left hn, finiteCascadeLaplace_def]
  exact (stageInterferenceAux_props hp₀ hp₁ hK hr (N - n) n l hn hl).2 hs

/-- Full-plane `N`-stage omnidirectional interference `J^{(N)} = I_{1,0} + I_{1,1}` has Laplace
transform `M^{(1)}(s)^2` (Eqs. (5) & (7)). -/
theorem integral_exp_neg_omnidirectionalFiniteInterference {p K lam V s : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (hK : 0 ≤ K) (hs : 0 ≤ s) {r : ℝ≥0} (hr : (r : ℝ) = lam * V) (N : ℕ) :
    ∫ ω, Real.exp (-s * (finiteStageInterference K N 1 0 (by norm_num) ω +
        finiteStageInterference K N 1 1 (by norm_num) ω))
        ∂(cascadeProductMeasure ⟨p, hp₀, hp₁⟩ r) =
      (finiteCascadeLaplace p K lam V N 1 s) ^ 2 := by
  rcases measurable_factor_stageInterferenceAux K (N - 1) 1 0 le_rfl (by norm_num) with
    ⟨gN, hgN_meas, hgN_eq⟩
  rcases measurable_factor_stageInterferenceAux K (N - 1) 1 1 le_rfl (by norm_num) with
    ⟨gS, hgS_meas, hgS_eq⟩
  have hind : IndepFun (finiteStageInterference K N 1 0 (by norm_num))
      (finiteStageInterference K N 1 1 (by norm_num)) (cascadeProductMeasure ⟨p, hp₀, hp₁⟩ r) := by
    have h1 : finiteStageInterference K N 1 0 (by norm_num) = fun ω ↦ gN fun v ↦ ω v.1 := by
      ext ω; simp only [finiteStageInterference, dite_eq_left le_rfl]; exact hgN_eq ω
    have h2 : finiteStageInterference K N 1 1 (by norm_num) = fun ω ↦ gS fun v ↦ ω v.1 := by
      ext ω; simp only [finiteStageInterference, dite_eq_left le_rfl]; exact hgS_eq ω
    rw [h1, h2]
    exact cascade_indep_set (subtreeNodes 1 0) (subtreeNodes 1 1)
      (subtreeNodes_disjoint_children 0 0) hgN_meas hgS_meas
  exact integral_exp_neg_omnidirectional_sum
    (measurable_finiteStageInterference K N 1 0 (by norm_num)).aemeasurable
    (measurable_finiteStageInterference K N 1 1 (by norm_num)).aemeasurable
    hind (integral_exp_neg_finiteStageInterference hp₀ hp₁ hK hs hr le_rfl (by norm_num))
    (integral_exp_neg_finiteStageInterference hp₀ hp₁ hK hs hr le_rfl (by norm_num))

/-! ### Convergence of `Q^{(n)}`, Fixed-Point Theorem, and LOS Threshold `p > 1 / 2` -/

theorem cascadeIter_pos {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (K lam V : ℝ) (n : ℕ) (s : ℝ) :
    0 < cascadeIter p K lam V n s := by
  induction n generalizing s with
  | zero => rw [cascadeIter_zero]; exact boxLaplace_pos lam V s
  | succ n ih =>
    rw [cascadeIter_succ, cascadeStepOp_def]
    refine mul_pos ?_ (boxLaplace_pos lam V s)
    have h1 : 0 < (cascadeIter p K lam V n (K * s)) ^ 2 := sq_pos_of_pos (ih (K * s))
    have h2 : 0 < (cascadeIter p K lam V n s) ^ 2 := sq_pos_of_pos (ih s)
    rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
    · simp [h2]
    · exact add_pos_of_pos_of_nonneg (mul_pos hp_pos h1) (mul_nonneg (sub_nonneg.mpr hp₁) h2.le)

theorem cascadeIter_le_one {p K lam V : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    cascadeIter p K lam V n s ≤ 1 := by
  induction n generalizing s with
  | zero => rw [cascadeIter_zero]; exact boxLaplace_le_one hlam hV hs
  | succ n ih =>
    rw [cascadeIter_succ, cascadeStepOp_def]
    have ha_nn := (cascadeIter_pos hp₀ hp₁ K lam V n (K * s)).le
    have hb_nn := (cascadeIter_pos hp₀ hp₁ K lam V n s).le
    have ha_le : (cascadeIter p K lam V n (K * s)) ^ 2 ≤ 1 := by nlinarith [ih (mul_nonneg hK hs)]
    have hb_le : (cascadeIter p K lam V n s) ^ 2 ≤ 1 := by nlinarith [ih hs]
    have hmix : p * (cascadeIter p K lam V n (K * s)) ^ 2 +
        (1 - p) * (cascadeIter p K lam V n s) ^ 2 ≤ 1 := by nlinarith
    calc _ ≤ 1 * boxLaplace lam V s := mul_le_mul_of_nonneg_right hmix (boxLaplace_pos _ _ _).le
      _ ≤ 1 := by simpa using boxLaplace_le_one hlam hV hs

@[simp]
theorem cascadeIter_zero_arg (p K lam V : ℝ) (n : ℕ) : cascadeIter p K lam V n 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [cascadeIter_succ, cascadeStepOp_def, ih]

@[simp]
theorem cascadeLimit_zero_arg (p K lam V : ℝ) : cascadeLimit p K lam V 0 = 1 := by
  simp [cascadeLimit_def]

theorem cascadeStepOp_mono {p K lam V : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K)
    {f g : ℝ → ℝ} (hfg : ∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ g t) {s : ℝ} (hs : 0 ≤ s) :
    cascadeStepOp p K lam V f s ≤ cascadeStepOp p K lam V g s := by
  rw [cascadeStepOp_def, cascadeStepOp_def]
  have h1 := hfg (K * s) (mul_nonneg hK hs); have h2 := hfg s hs
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (by nlinarith) hp₀)
    (mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hp₁))) (boxLaplace_pos lam V s).le

/-- Monotonicity (`Antitone`) of `n ↦ Q^{(n)}(s)` in the iteration index `n`. -/
theorem cascadeIter_antitone {p K lam V s : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    Antitone (fun n ↦ cascadeIter p K lam V n s) := by
  suffices hstep : ∀ n : ℕ, ∀ t ≥ 0, cascadeIter p K lam V (n + 1) t ≤ cascadeIter p K lam V n t by
    exact antitone_nat_of_succ_le fun n ↦ hstep n s hs
  intro n
  induction n with
  | zero =>
    intro t ht; rw [cascadeIter_succ, cascadeStepOp_def, cascadeIter_zero, cascadeIter_zero]
    have ha : (boxLaplace lam V (K * t)) ^ 2 ≤ 1 := by
      have := (boxLaplace_pos lam V (K * t)).le
      have := boxLaplace_le_one hlam hV (mul_nonneg hK ht); nlinarith
    have hb : (boxLaplace lam V t) ^ 2 ≤ 1 := by
      have := (boxLaplace_pos lam V t).le; have := boxLaplace_le_one hlam hV ht; nlinarith
    have hmix : p * (boxLaplace lam V (K * t)) ^ 2 + (1 - p) * (boxLaplace lam V t) ^ 2 ≤ 1 := by
      nlinarith
    calc _ ≤ 1 * boxLaplace lam V t := mul_le_mul_of_nonneg_right hmix (boxLaplace_pos _ _ _).le
      _ = boxLaplace lam V t := one_mul _
  | succ n ih =>
    intro t ht; rw [cascadeIter_succ, cascadeIter_succ]
    exact cascadeStepOp_mono hp₀ hp₁ hK
      (fun u hu ↦ ⟨(cascadeIter_pos hp₀ hp₁ K lam V (n + 1) u).le, ih u hu⟩) ht

/-- Pointwise convergence `Q^{(n)}(s) → Q^{(∞)}(s) = cascadeLimit p K lam V s` (Eq. (6)). -/
theorem tendsto_cascadeIter {p K lam V s : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    Filter.Tendsto (fun n ↦ cascadeIter p K lam V n s) Filter.atTop
      (nhds (cascadeLimit p K lam V s)) := by
  rw [cascadeLimit_def]
  refine tendsto_atTop_ciInf (cascadeIter_antitone hp₀ hp₁ hK hlam hV hs) ⟨(0 : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩; exact (cascadeIter_pos hp₀ hp₁ K lam V n s).le

theorem cascadeLimit_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (K lam V s : ℝ) :
    0 ≤ cascadeLimit p K lam V s := by
  rw [cascadeLimit_def]; exact le_ciInf fun n ↦ (cascadeIter_pos hp₀ hp₁ K lam V n s).le

theorem cascadeLimit_le_boxLaplace {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (K lam V s : ℝ) :
    cascadeLimit p K lam V s ≤ boxLaplace lam V s := by
  rw [cascadeLimit_def]
  exact (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨n, rfl⟩; exact (cascadeIter_pos hp₀ hp₁ K lam V n s).le⟩
    0).trans_eq (cascadeIter_zero p K lam V s)

theorem cascadeLimit_le_one {p K lam V s : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    cascadeLimit p K lam V s ≤ 1 :=
  (cascadeLimit_le_boxLaplace hp₀ hp₁ K lam V s).trans (boxLaplace_le_one hlam hV hs)

/-- Fixed-point theorem (Eq. (5), `\label{Lap}`): `Q^{(∞)}(s)` satisfies
`Q^{(∞)}(s) = (p Q^{(∞)}(Ks)^2 + (1 - p) Q^{(∞)}(s)^2) 𝒜(s, V)`. -/
theorem cascadeLimit_fixedPoint {p K lam V s : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    cascadeLimit p K lam V s = cascadeStepOp p K lam V (cascadeLimit p K lam V) s := by
  have hlim_s := tendsto_cascadeIter hp₀ hp₁ hK hlam hV hs
  have hlim_Ks := tendsto_cascadeIter hp₀ hp₁ hK hlam hV (mul_nonneg hK hs)
  rw [cascadeStepOp_def]
  refine tendsto_nhds_unique (hlim_s.comp (Filter.tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def, cascadeIter_succ, cascadeStepOp_def]
  exact ((tendsto_const_nhds.mul (hlim_Ks.pow 2)).add
    (tendsto_const_nhds.mul (hlim_s.pow 2))).mul tendsto_const_nhds

theorem cascadeIter_antitoneOn {p K lam V : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (n : ℕ) : AntitoneOn (cascadeIter p K lam V n) (Ici 0) := by
  induction n with
  | zero =>
    intro s₁ hs₁ s₂ hs₂ hs; rw [cascadeIter_zero, cascadeIter_zero]
    exact boxLaplace_antitone hlam hV hs₁ hs
  | succ n ih =>
    intro s₁ hs₁ s₂ hs₂ hs
    rw [cascadeIter_succ, cascadeIter_succ, cascadeStepOp_def, cascadeStepOp_def]
    have hf1 := ih (mul_nonneg hK hs₁) (mul_nonneg hK hs₂) (mul_le_mul_of_nonneg_left hs hK)
    have hf2 := ih hs₁ hs₂ hs
    have hnn1 := (cascadeIter_pos hp₀ hp₁ K lam V n (K * s₂)).le
    have hnn2 := (cascadeIter_pos hp₀ hp₁ K lam V n s₂).le
    have hmix_le : p * (cascadeIter p K lam V n (K * s₂)) ^ 2 +
        (1 - p) * (cascadeIter p K lam V n s₂) ^ 2 ≤
        p * (cascadeIter p K lam V n (K * s₁)) ^ 2 +
        (1 - p) * (cascadeIter p K lam V n s₁) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (by nlinarith) hp₀)
        (mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hp₁))
    have hmix_nn : 0 ≤ p * (cascadeIter p K lam V n (K * s₂)) ^ 2 +
        (1 - p) * (cascadeIter p K lam V n s₂) ^ 2 :=
      add_nonneg (mul_nonneg hp₀ (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hp₁) (sq_nonneg _))
    exact mul_le_mul hmix_le (boxLaplace_antitone hlam hV hs₁ hs)
      (boxLaplace_pos _ _ _).le (hmix_nn.trans hmix_le)

theorem cascadeLimit_antitoneOn {p K lam V : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) : AntitoneOn (cascadeLimit p K lam V) (Ici 0) :=
  fun _ hs₁ _ hs₂ hs ↦ le_of_tendsto_of_tendsto (tendsto_cascadeIter hp₀ hp₁ hK hlam hV hs₂)
    (tendsto_cascadeIter hp₀ hp₁ hK hlam hV hs₁)
    (Filter.Eventually.of_forall fun n ↦ cascadeIter_antitoneOn hp₀ hp₁ hK hlam hV n hs₁ hs₂ hs)

/-- Probability that stage-`n` sector `l` is completely in LOS equals `(1 - p) ^ (n - 1)`
(Section II.B). -/
theorem measureReal_losBox {p : unitInterval} (r : ℝ≥0) {n l : ℕ} (hl : l < 2 ^ n) :
    (cascadeProductMeasure p r).real {ω | pathBlockageCount (fun v ↦ (ω v).1) n l hl = 0} =
      (1 - (p : ℝ)) ^ (n - 1) := by
  classical
  let f : Finset.Ico 1 n → CascadeNode := fun m ↦ ⟨m.1 - 1, ⟨ancestorArc m.1 n l, by
    have hm := Finset.mem_Ico.mp m.2
    rw [Nat.sub_add_cancel hm.1]; exact ancestorArc_lt hm.2.le hl⟩⟩
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
    have h1 : m₁.1 - 1 = m₂.1 - 1 := congrArg Sigma.fst h
    have hm1 := (Finset.mem_Ico.mp m₁.2).1; have hm2 := (Finset.mem_Ico.mp m₂.2).1
    exact Subtype.ext (by omega)
  let anc : Finset CascadeNode := (Finset.Ico 1 n).attach.image f
  have hanc_card : anc.card = n - 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, Nat.card_Ico]
  have hset : ({ω : CascadeOmega | pathBlockageCount (fun v ↦ (ω v).1) n l hl = 0} :
      Set CascadeOmega) = (anc : Set CascadeNode).pi fun _ ↦
      ({false} : Set Bool) ×ˢ (Set.univ : Set (ℕ × (ℕ → ℝ))) := by
    ext ω
    simp only [mem_ofPred_eq, pathBlockageCount_def, Finset.sum_eq_zero_iff, Finset.mem_Ico,
      mem_pi, Finset.mem_coe, mem_prod, mem_singleton_iff, mem_univ, and_true, anc,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun h v ⟨m, hm, hv⟩ ↦ ?_, fun h m hm ↦ ?_⟩
    · have h' := h m hm; rw [dite_eq_left hm] at h'
      subst hv; cases hb : (ω (f ⟨m, Finset.mem_Ico.mpr hm⟩)).1 <;> simp_all [f]
    · rw [dite_eq_left hm]
      have h' := h (f ⟨m, Finset.mem_Ico.mpr hm⟩) ⟨m, hm, rfl⟩
      simp only [f] at h'; simp [h']
  rw [hset, measureReal_def, cascadeProductMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦
      (measurableSet_singleton false).prod .univ), ENNReal.toReal_prod, Finset.prod_const,
    hanc_card, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  simp

/-- Expected number of LOS boxes in the upper half-plane at stage `n` equals
`(2 * (1 - p)) ^ (n - 1)` (Sections II.B & III.A). -/
theorem expected_losBoxes_halfPlane {p : unitInterval} (r : ℝ≥0) (n : ℕ) :
    ∑ l : Fin (2 ^ n) with ancestorArc 1 n l.1 = 0,
        (cascadeProductMeasure p r).real {ω | pathBlockageCount (fun v ↦ (ω v).1) n l.1 l.2 = 0} =
      (2 * (1 - (p : ℝ))) ^ (n - 1) := by
  classical
  rw [Finset.sum_congr rfl fun l _ ↦ measureReal_losBox r l.2, Finset.sum_const, nsmul_eq_mul]
  have hbij : (Finset.univ.filter fun l : Fin (2 ^ n) ↦ ancestorArc 1 n l.1 = 0) =
      (Finset.univ : Finset (Fin (2 ^ (n - 1)))).image (fun j : Fin (2 ^ (n - 1)) ↦
        ⟨j.1, lt_of_lt_of_le j.2 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1))⟩) := by
    ext ⟨l, hl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      ancestorArc_def, Nat.div_eq_zero_iff]
    refine ⟨?_, fun ⟨⟨j, hj⟩, hj_eq⟩ ↦ Or.inr (hj_eq ▸ hj)⟩
    rintro (h0 | hlt)
    · exact absurd h0 (pow_ne_zero _ (by norm_num))
    · exact ⟨⟨l, hlt⟩, rfl⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]

/-- Finiteness threshold for expected LOS area (lines 315–316 & 396–397):
for `p ≤ 1` and `V > 0`, `∑_{m=0}^∞ (2 (1 - p))^m V` is summable iff `p > 1 / 2`. -/
theorem summable_expected_losArea_iff {p V : ℝ} (hp₁ : p ≤ 1) (hV : 0 < V) :
    Summable (fun m : ℕ ↦ (2 * (1 - p)) ^ m * V) ↔ 1 / 2 < p := by
  rw [summable_mul_right_iff hV.ne', summable_geometric_iff_norm_lt_one,
    Real.norm_of_nonneg (by linarith)]
  constructor <;> intro h <;> linarith

theorem tsum_expected_losArea_of_one_half_lt {p : ℝ} (hp : 1 / 2 < p) (hp₁ : p ≤ 1) (V : ℝ) :
    ∑' m : ℕ, (2 * (1 - p)) ^ m * V = V / (2 * p - 1) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith) (by linarith), inv_mul_eq_div]
  congr 1; ring

end Papers.arxiv_2111_10815
