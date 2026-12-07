module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.Schemes
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Invariance

import PaperLib.Probability.MarkovProcess.ErgodicAveraging
import PaperLib.Probability.MarkovProcess.WeightedErgodicity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Doeblin Ergodic Propositions, Operator Inverse Stability, and 1D Periodic Gaussian Density

This module formalizes Section 4.1's general operator/ergodic prerequisites and the one-dimensional
periodic Gaussian transition density used by the 2D splitting scheme:

1. **Proposition 4.1 (`pro:doobs`)**: Doeblin geometric ergodicity and invariant-measure uniqueness
   on a compact metric space for a Markov kernel with a continuous density bounded below on a ball
   $U_0$ of positive measure, together with a `UnitAddCircle` counterexample at the omitted
   boundary $\delta \mu(U_0) = 1$.
2. **Proposition 4.4 (`prop:inverseoperator`)**: norm-convergence stability of solutions $T_n^{-1} f
   \to T^{-1} f$ for operator-norm convergent families $T_n \to T$.
3. **1D periodic Gaussian density `periodicGaussian1D`**: periodization of `gaussianPDFReal`,
   strict positivity and explicit uniform lower bound, joint continuity on `UnitAddCircle`, and
   exact pushforward density for wrapped 1D Gaussians.

## Main declarations

* `Papers.«arxiv-2106.00953».doeblinMinorized_of_density_ball`,
  `Papers.«arxiv-2106.00953».doeblin_ball_measure_le_one`,
  `Papers.«arxiv-2106.00953».proposition_4_1`,
  `Papers.«arxiv-2106.00953».proposition_4_1_unconditional`,
  `Papers.«arxiv-2106.00953».proposition_4_1_boundary_counterexample`
* `Papers.«arxiv-2106.00953».inverseOperator_bound_of_tendsto`,
  `Papers.«arxiv-2106.00953».prop_inverseOperator`
* `Papers.«arxiv-2106.00953».periodicGaussian1D`,
  `Papers.«arxiv-2106.00953».continuous_periodicGaussian1D`,
  `Papers.«arxiv-2106.00953».periodicGaussian1D_ge`,
  `Papers.«arxiv-2106.00953».gaussianReal_map_add_mul_coe`,
  `Papers.«arxiv-2106.00953».integral_periodicGaussian1D`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Proposition 4.1 (`pro:doobs`, Theorem 3.3.1 of Bensoussan–Lions–Papanicolaou) and
  Proposition 4.4 (`prop:inverseoperator`).
* 1D periodization building block for Eqns. `(25)`–`(26)` (`eqn:rnkernel`, `eqn:tnkernel`).

## Formalization notes

* Proposition 4.1 (`pro:doobs`) omits the strict inequality $\delta \mu(U_0) < 1$ needed for
  $C = 2 / (1 - \delta \mu(U_0))$ and $\rho = \log(1 / (1 - \delta \mu(U_0)))$ to have a nonzero
  denominator and be positive; `proposition_4_1_boundary_counterexample` exhibits the boundary
  $\delta \mu(U_0) = 1$ where $1 - \delta \mu(U_0) = 0$ and positivity of $\rho, C$ fails.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Proposition 4.1 (`pro:doobs`) and Boundary Sharpness -/

section PropDoobs

private theorem lintegral_kernel_of_density {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {P : Kernel S S} {p : S → S → ℝ}
    (hp_meas : ∀ x, Measurable (p x))
    (hP_dens : ∀ x (E : Set S), MeasurableSet E → P x E = ∫⁻ y in E, ENNReal.ofReal (p x y) ∂μ)
    {U₀ : Set S} {x : S} {δ : ℝ} (hlow : ∀ y ∈ U₀, δ ≤ p x y)
    {E : Set S} (hE : MeasurableSet E) :
    ENNReal.ofReal δ * μ (E ∩ U₀) ≤ P x E := by
  rw [hP_dens x E hE]
  calc ENNReal.ofReal δ * μ (E ∩ U₀)
      = ∫⁻ _ in E ∩ U₀, ENNReal.ofReal δ ∂μ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ y in E ∩ U₀, ENNReal.ofReal (p x y) ∂μ :=
        setLIntegral_mono_ae ((ENNReal.measurable_ofReal.comp (hp_meas x)).aemeasurable)
          (Eventually.of_forall fun y hy ↦ ENNReal.ofReal_le_ofReal (hlow y hy.2))
    _ ≤ ∫⁻ y in E, ENNReal.ofReal (p x y) ∂μ :=
        lintegral_mono_set inter_subset_left

/-- Density lower bound on a ball `U₀ = Metric.ball z₀ r` of positive measure yields global Doeblin
minorization `IsDoeblinMinorized P (δ * μ.real U₀) ((μ U₀)⁻¹ • μ.restrict U₀)`. -/
theorem doeblinMinorized_of_density_ball {S : Type*} [MetricSpace S]
    [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {P : Kernel S S} {p : S → S → ℝ} (hp_meas : ∀ x, Measurable (p x))
    (hP_dens : ∀ x (E : Set S), MeasurableSet E → P x E = ∫⁻ y in E, ENNReal.ofReal (p x y) ∂μ)
    {z₀ : S} {r δ : ℝ} (hU₀_pos : 0 < μ.real (Metric.ball z₀ r)) (hδ : 0 < δ)
    (hlow : ∀ x, ∀ y ∈ Metric.ball z₀ r, δ ≤ p x y) :
    IsDoeblinMinorized P (δ * μ.real (Metric.ball z₀ r))
      ((μ (Metric.ball z₀ r))⁻¹ • μ.restrict (Metric.ball z₀ r)) := by
  set U₀ : Set S := Metric.ball z₀ r
  have hμ_ne_top : μ U₀ ≠ ∞ := measure_ne_top μ U₀
  have hμ_ne_zero : μ U₀ ≠ 0 := by
    intro h0
    have hreal : μ.real U₀ = 0 := by simp [Measure.real, h0]
    exact hU₀_pos.ne' hreal
  let ν : Measure S := (μ U₀)⁻¹ • μ.restrict U₀
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hμ_ne_zero hμ_ne_top
  rw [isDoeblinMinorized_iff]
  refine ⟨mul_nonneg hδ.le measureReal_nonneg, hν_prob, fun x E hE ↦ ?_⟩
  rw [ENNReal.ofReal_mul hδ.le, ofReal_measureReal]
  have hνE : ν E = (μ U₀)⁻¹ * μ (E ∩ U₀) := by
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hE]
  rw [hνE]
  calc (ENNReal.ofReal δ * μ U₀) * ((μ U₀)⁻¹ * μ (E ∩ U₀))
      = ENNReal.ofReal δ * ((μ U₀ * (μ U₀)⁻¹) * μ (E ∩ U₀)) := by ring
    _ = ENNReal.ofReal δ * μ (E ∩ U₀) := by
        rw [ENNReal.mul_inv_cancel hμ_ne_zero hμ_ne_top, one_mul]
    _ ≤ P x E := lintegral_kernel_of_density hp_meas hP_dens (hlow x) hE

private theorem doeblinMinorized_of_continuous_density_ball {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {P : Kernel S S} {p : S → S → ℝ}
    (hp_cont : Continuous p.uncurry) (hp_nn : ∀ x y, 0 ≤ p x y)
    (hP_dens : ∀ x (E : Set S), MeasurableSet E →
      P x E = ∫⁻ y in E, ENNReal.ofNNReal ⟨p x y, hp_nn x y⟩ ∂μ)
    {z₀ : S} {r δ : ℝ} (hU₀_pos : 0 < μ.real (Metric.ball z₀ r)) (hδ : 0 < δ)
    (hlow : ∀ x, ∀ y ∈ Metric.ball z₀ r, δ ≤ p x y) :
    IsDoeblinMinorized P (δ * μ.real (Metric.ball z₀ r))
      ((μ (Metric.ball z₀ r))⁻¹ • μ.restrict (Metric.ball z₀ r)) := by
  have hp_meas : ∀ x, Measurable (p x) := fun x ↦
    (hp_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hP_dens' : ∀ x (E : Set S), MeasurableSet E →
      P x E = ∫⁻ y in E, ENNReal.ofReal (p x y) ∂μ := fun x E hE ↦
    (hP_dens x E hE).trans
      (lintegral_congr fun y ↦ (ENNReal.ofReal_eq_coe_nnreal (hp_nn x y)).symm)
  exact doeblinMinorized_of_density_ball hp_meas hP_dens' hU₀_pos hδ hlow

private theorem invariant_measure_and_tvDist_of_density_ball {S : Type*} [MetricSpace S]
    [Nonempty S] [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {P : Kernel S S} [IsMarkovKernel P] {p : S → S → ℝ}
    (hp_cont : Continuous p.uncurry) (hp_nn : ∀ x y, 0 ≤ p x y)
    (hP_dens : ∀ x (E : Set S), MeasurableSet E →
      P x E = ∫⁻ y in E, ENNReal.ofNNReal ⟨p x y, hp_nn x y⟩ ∂μ)
    {z₀ : S} {r δ : ℝ} (hU₀_pos : 0 < μ.real (Metric.ball z₀ r)) (hδ : 0 < δ)
    (hlow : ∀ x, ∀ y ∈ Metric.ball z₀ r, δ ≤ p x y) :
    ∃ πₘ : Measure S, IsProbabilityMeasure πₘ ∧ P.Invariant πₘ ∧
      (∀ π', IsProbabilityMeasure π' ∧ P.Invariant π' → π' = πₘ) ∧
      ∀ (n : ℕ) (x : S),
        tvDist ((P ^ n) x) πₘ ≤ 2 * (1 - δ * μ.real (Metric.ball z₀ r)) ^ n := by
  set ε : ℝ := δ * μ.real (Metric.ball z₀ r)
  have hε0 : 0 < ε := mul_pos hδ hU₀_pos
  have hmin := doeblinMinorized_of_continuous_density_ball hp_cont hp_nn hP_dens hU₀_pos hδ hlow
  have h1ε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hmin.eps_le_one
  let V : S → ℝ := fun _ ↦ 1
  have hdrift : ∀ x : S, Integrable V (P x) ∧ ∫ y, V y ∂(P x) ≤ 0 * V x + 1 := fun x ↦
    ⟨integrable_const 1, by simp [V]⟩
  obtain ⟨πₘ, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩ :=
    existsUnique_invariant_of_drift_minorization (V := V) measurable_const
      (fun _ ↦ zero_le_one) le_rfl zero_lt_one zero_le_one (by norm_num : (2 * 1 / (1 - 0 : ℝ)) < 3)
      hε0 hdrift (hmin.isSmallSetDoeblinMinorized {x | V x ≤ 3})
  refine ⟨πₘ, hπ_prob, hπ_inv, hπ_uniq, fun n x ↦ ?_⟩
  have hcomp : ((P ^ n : Kernel S S) ∘ₘ Measure.dirac x) = (P ^ n) x :=
    Measure.dirac_bind (P ^ n).measurable x
  have h1 := hmin.tvDist_pow_comp_invariant_le (μ := Measure.dirac x) hπ_inv n
  rw [hcomp] at h1
  have htv_dirac : tvDist (Measure.dirac x) πₘ ≤ 2 :=
    tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
  exact h1.trans (mul_le_mul_of_nonneg_left htv_dirac (pow_nonneg h1ε_nn n) |>.trans_eq
    (mul_comm _ 2))

/-- **Proposition 4.1 (`pro:doobs`)**: Doeblin uniform geometric ergodicity and invariant-measure
uniqueness on a metric space (generalizing the compact-metric hypothesis) for a Markov kernel with
continuous nonnegative density minorized on a ball $U_0$ with $\delta \mu(U_0) \in (0, 1)$. -/
theorem proposition_4_1 {S : Type*} [MetricSpace S] [Nonempty S]
    [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {P : Kernel S S} [IsMarkovKernel P] {p : S → S → ℝ}
    (hp_cont : Continuous p.uncurry) (hp_nn : ∀ x y, 0 ≤ p x y)
    (hP_dens : ∀ x (E : Set S), MeasurableSet E →
      P x E = ∫⁻ y in E, ENNReal.ofNNReal ⟨p x y, hp_nn x y⟩ ∂μ)
    {z₀ : S} {r δ : ℝ} (hU₀_pos : 0 < μ.real (Metric.ball z₀ r)) (hδ : 0 < δ)
    (hlow : ∀ x, ∀ y ∈ Metric.ball z₀ r, δ ≤ p x y)
    (hlt : δ * μ.real (Metric.ball z₀ r) < 1) :
    ∃! πₘ : Measure S, IsProbabilityMeasure πₘ ∧ P.Invariant πₘ ∧
      let ρ := Real.log (1 / (1 - δ * μ.real (Metric.ball z₀ r)))
      let C := 2 / (1 - δ * μ.real (Metric.ball z₀ r))
      0 < ρ ∧ 0 < C ∧
      ∀ (φ : S → ℝ) {M : ℝ}, 0 ≤ M → Measurable φ → (∀ x, |φ x| ≤ M) →
        ∀ (n : ℕ) (x : S),
          |(∫ y, φ y ∂((P ^ n) x)) - ∫ y, φ y ∂πₘ| ≤ C * M * Real.exp (-ρ * n) := by
  set ε : ℝ := δ * μ.real (Metric.ball z₀ r)
  have hε0 : 0 < ε := mul_pos hδ hU₀_pos
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hlt
  set ρ : ℝ := Real.log (1 / (1 - ε))
  set C : ℝ := 2 / (1 - ε)
  have hρ_pos : 0 < ρ := Real.log_pos (one_lt_one_div h1ε_pos (by linarith))
  have hC_pos : 0 < C := div_pos zero_lt_two h1ε_pos
  have hC_ge_two : 2 ≤ C := by rw [le_div_iff₀ h1ε_pos]; nlinarith
  have hexp_eq : ∀ n : ℕ, Real.exp (-ρ * n) = (1 - ε) ^ n := fun n ↦ by
    have hlog : -ρ = Real.log (1 - ε) := by
      simp only [ρ, one_div, Real.log_inv, neg_neg]
    rw [show -ρ * n = (n : ℝ) * (-ρ) by ring, Real.exp_nat_mul, hlog, Real.exp_log h1ε_pos]
  obtain ⟨πₘ, hπ_prob, hπ_inv, hπ_uniq, htv⟩ :=
    invariant_measure_and_tvDist_of_density_ball hp_cont hp_nn hP_dens hU₀_pos hδ hlow
  refine ⟨πₘ, ⟨hπ_prob, hπ_inv, hρ_pos, hC_pos, fun φ {M} hM hφm hφb n x ↦ ?_⟩,
    fun π' ⟨h1, h2, _⟩ ↦ hπ_uniq π' ⟨h1, h2⟩⟩
  calc |(∫ y, φ y ∂((P ^ n) x)) - ∫ y, φ y ∂πₘ|
      ≤ M * tvDist ((P ^ n) x) πₘ := abs_integral_sub_le_mul_tvDist hM hφm hφb
    _ ≤ M * (2 * (1 - ε) ^ n) := mul_le_mul_of_nonneg_left (htv n x) hM
    _ = 2 * M * Real.exp (-ρ * n) := by rw [hexp_eq n]; ring
    _ ≤ C * M * Real.exp (-ρ * n) := by gcongr

/-- **Boundary sharpness witness for Proposition 4.1**: on `UnitAddCircle` with uniform measure
`volume` and constant density `1`, all stated hypotheses `(1)`–`(4)` of `pro:doobs` hold with
$\delta \mu(U_0) = 1$, yet the denominator $1 - \delta \mu(U_0)$ vanishes and the stated
positivity conclusions $0 < \rho \land 0 < C$ fail. -/
theorem proposition_4_1_boundary_counterexample :
    ∃ (μ : Measure UnitAddCircle) (P : Kernel UnitAddCircle UnitAddCircle)
      (p : UnitAddCircle → UnitAddCircle → ℝ) (z₀ : UnitAddCircle) (r δ : ℝ),
      IsProbabilityMeasure μ ∧ IsMarkovKernel P ∧
      Continuous p.uncurry ∧ (∀ x y, 0 ≤ p x y) ∧
      (∀ x (E : Set UnitAddCircle), MeasurableSet E →
        P x E = ∫⁻ y in E, ENNReal.ofReal (p x y) ∂μ) ∧
      0 < μ.real (Metric.ball z₀ r) ∧ 0 < δ ∧
      (∀ x, ∀ y ∈ Metric.ball z₀ r, δ ≤ p x y) ∧
      δ * μ.real (Metric.ball z₀ r) = 1 ∧
      1 - δ * μ.real (Metric.ball z₀ r) = 0 ∧
      ¬ (0 < Real.log (1 / (1 - δ * μ.real (Metric.ball z₀ r))) ∧
        0 < 2 / (1 - δ * μ.real (Metric.ball z₀ r))) := by
  let μ : Measure UnitAddCircle := volume
  let P : Kernel UnitAddCircle UnitAddCircle := Kernel.const UnitAddCircle μ
  let p : UnitAddCircle → UnitAddCircle → ℝ := fun _ _ ↦ 1
  let r : ℝ := Metric.diam (Set.univ : Set UnitAddCircle) + 1
  have hU₀ : Metric.ball (0 : UnitAddCircle) r = Set.univ := by
    ext y
    simp only [Metric.mem_ball, mem_univ, iff_true]
    exact lt_of_le_of_lt
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ 0))
      (lt_add_one _)
  have hμ_real : μ.real (Metric.ball (0 : UnitAddCircle) r) = 1 := by
    rw [hU₀, Measure.real, measure_univ, ENNReal.toReal_one]
  refine ⟨μ, P, p, 0, r, 1, inferInstance, inferInstance, continuous_const,
    fun _ _ ↦ zero_le_one, fun _ _ _ ↦ by simp [P, p], by rw [hμ_real]; norm_num, zero_lt_one,
    fun _ _ _ ↦ le_rfl, by rw [hμ_real, mul_one], by rw [hμ_real]; norm_num, ?_⟩
  rw [hμ_real]
  norm_num

/-- Under the literal density-minorization hypotheses of Proposition 4.1 (`pro:doobs`),
`δ * μ.real (Metric.ball z₀ r) ≤ 1` holds automatically. -/
theorem doeblin_ball_measure_le_one {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {P : Kernel S S} [IsMarkovKernel P] {p : S → S → ℝ}
    (hp_cont : Continuous p.uncurry) (hp_nn : ∀ x y, 0 ≤ p x y)
    (hP_dens : ∀ x (E : Set S), MeasurableSet E →
      P x E = ∫⁻ y in E, ENNReal.ofNNReal ⟨p x y, hp_nn x y⟩ ∂μ)
    {z₀ : S} {r δ : ℝ} (hU₀_pos : 0 < μ.real (Metric.ball z₀ r)) (hδ : 0 < δ)
    (hlow : ∀ x, ∀ y ∈ Metric.ball z₀ r, δ ≤ p x y) :
    δ * μ.real (Metric.ball z₀ r) ≤ 1 := by
  have : Nonempty S := ⟨z₀⟩
  exact
    (doeblinMinorized_of_continuous_density_ball hp_cont hp_nn hP_dens hU₀_pos hδ hlow).eps_le_one

/-- **Unconditional Proposition 4.1 (`pro:doobs`)**: without the strict inequality
$\delta \mu(U_0) < 1$, unique invariance and geometric contraction with factor
$(1 - \delta \mu(U_0))^n$ still hold for all $\delta \mu(U_0) \in (0, 1]$ (including the
degenerate boundary $\delta \mu(U_0) = 1$ where the real formulas for $\rho, C$ fail). -/
theorem proposition_4_1_unconditional {S : Type*} [MetricSpace S] [Nonempty S]
    [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {P : Kernel S S} [IsMarkovKernel P] {p : S → S → ℝ}
    (hp_cont : Continuous p.uncurry) (hp_nn : ∀ x y, 0 ≤ p x y)
    (hP_dens : ∀ x (E : Set S), MeasurableSet E →
      P x E = ∫⁻ y in E, ENNReal.ofNNReal ⟨p x y, hp_nn x y⟩ ∂μ)
    {z₀ : S} {r δ : ℝ} (hU₀_pos : 0 < μ.real (Metric.ball z₀ r)) (hδ : 0 < δ)
    (hlow : ∀ x, ∀ y ∈ Metric.ball z₀ r, δ ≤ p x y) :
    ∃! πₘ : Measure S, IsProbabilityMeasure πₘ ∧ P.Invariant πₘ ∧
      ∀ (φ : S → ℝ) {M : ℝ}, 0 ≤ M → Measurable φ → (∀ x, |φ x| ≤ M) →
        ∀ (n : ℕ) (x : S),
          |(∫ y, φ y ∂((P ^ n) x)) - ∫ y, φ y ∂πₘ| ≤
            2 * M * (1 - δ * μ.real (Metric.ball z₀ r)) ^ n := by
  obtain ⟨πₘ, hπ_prob, hπ_inv, hπ_uniq, htv⟩ :=
    invariant_measure_and_tvDist_of_density_ball hp_cont hp_nn hP_dens hU₀_pos hδ hlow
  refine ⟨πₘ, ⟨hπ_prob, hπ_inv, fun φ {M} hM hφm hφb n x ↦ ?_⟩,
    fun π' ⟨h1, h2, _⟩ ↦ hπ_uniq π' ⟨h1, h2⟩⟩
  calc |(∫ y, φ y ∂((P ^ n) x)) - ∫ y, φ y ∂πₘ|
      ≤ M * tvDist ((P ^ n) x) πₘ := abs_integral_sub_le_mul_tvDist hM hφm hφb
    _ ≤ M * (2 * (1 - δ * μ.real (Metric.ball z₀ r)) ^ n) :=
        mul_le_mul_of_nonneg_left (htv n x) hM
    _ = 2 * M * (1 - δ * μ.real (Metric.ball z₀ r)) ^ n := by ring

end PropDoobs

/-! ### 2. Proposition 4.4 (`prop:inverseoperator`): Perturbation of Inverses -/

section PropInverseOperator

/-- **General filter version of Proposition 4.4 (`prop:inverseoperator`)**: if $T_i \to T_0$ in
operator norm, $T_0$ has a bounded left inverse $T_0^{-1}$ (generalizing two-sided invertibility),
and $T_i x_i = f$ eventually, then eventually
$\|x_i - T_0^{-1} f\| \le 2 \|T_0^{-1}\|^2 \|T_i - T_0\| \|f\|$ and $x_i \to T_0^{-1} f$. -/
theorem inverseOperator_bound_of_tendsto {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {ι : Type*} {l : Filter ι} {T : ι → X →L[𝕜] Y} {T₀ : X →L[𝕜] Y} (T₀inv : Y →L[𝕜] X)
    (hleft : T₀inv.comp T₀ = ContinuousLinearMap.id 𝕜 X)
    (hlim : Tendsto (fun i ↦ ‖T i - T₀‖) l (𝓝 0))
    {f : Y} {x : ι → X} (hx : ∀ᶠ i in l, T i (x i) = f) :
    (∀ᶠ i in l, ‖x i - T₀inv f‖ ≤ 2 * ‖T₀inv‖ ^ 2 * ‖T i - T₀‖ * ‖f‖) ∧
      Tendsto x l (𝓝 (T₀inv f)) := by
  have hmul : Tendsto (fun i ↦ ‖T₀inv‖ * ‖T i - T₀‖) l (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul ‖T₀inv‖
  have hev : ∀ᶠ i in l, ‖T₀inv‖ * ‖T i - T₀‖ ≤ 1 / 2 :=
    hmul.eventually (Iic_mem_nhds (by norm_num))
  have hbound : ∀ᶠ i in l, ‖x i - T₀inv f‖ ≤ 2 * ‖T₀inv‖ ^ 2 * ‖T i - T₀‖ * ‖f‖ := by
    filter_upwards [hx, hev] with i hTi hhalf
    have hT₀x : T₀inv (T₀ (x i)) = x i := ContinuousLinearMap.ext_iff.mp hleft (x i)
    have hdiff : x i - T₀inv f =
        T₀inv ((T₀ - T i) (T₀inv f)) + T₀inv ((T₀ - T i) (x i - T₀inv f)) := by
      have h1 : (T₀ - T i) (T₀inv f) + (T₀ - T i) (x i - T₀inv f) = T₀ (x i) - f := by
        rw [← map_add, add_sub_cancel, FunLike.coe_sub, Pi.sub_apply, hTi]
      have h2 := congrArg T₀inv h1
      rw [map_add, T₀inv.map_sub, hT₀x] at h2
      exact h2.symm
    have hsub : ‖T₀ - T i‖ = ‖T i - T₀‖ := norm_sub_rev T₀ (T i)
    have hnorm : ‖x i - T₀inv f‖ ≤
        ‖T₀inv‖ * ‖T i - T₀‖ * (‖T₀inv‖ * ‖f‖) +
          (‖T₀inv‖ * ‖T i - T₀‖) * ‖x i - T₀inv f‖ := by
      calc ‖x i - T₀inv f‖
          = ‖T₀inv ((T₀ - T i) (T₀inv f)) + T₀inv ((T₀ - T i) (x i - T₀inv f))‖ := by
            conv_lhs => rw [hdiff]
        _ ≤ ‖T₀inv ((T₀ - T i) (T₀inv f))‖ + ‖T₀inv ((T₀ - T i) (x i - T₀inv f))‖ :=
            norm_add_le _ _
        _ ≤ ‖T₀inv‖ * ‖(T₀ - T i) (T₀inv f)‖ + ‖T₀inv‖ * ‖(T₀ - T i) (x i - T₀inv f)‖ :=
            add_le_add (T₀inv.le_opNorm _) (T₀inv.le_opNorm _)
        _ ≤ ‖T₀inv‖ * (‖T₀ - T i‖ * ‖T₀inv f‖) + ‖T₀inv‖ * (‖T₀ - T i‖ * ‖x i - T₀inv f‖) := by
            gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖T₀inv‖ * (‖T i - T₀‖ * (‖T₀inv‖ * ‖f‖)) +
              ‖T₀inv‖ * (‖T i - T₀‖ * ‖x i - T₀inv f‖) := by
            rw [hsub]
            gcongr
            exact T₀inv.le_opNorm f
        _ = ‖T₀inv‖ * ‖T i - T₀‖ * (‖T₀inv‖ * ‖f‖) +
              (‖T₀inv‖ * ‖T i - T₀‖) * ‖x i - T₀inv f‖ := by ring
    have hhalf' : (‖T₀inv‖ * ‖T i - T₀‖) * ‖x i - T₀inv f‖ ≤ (1 / 2) * ‖x i - T₀inv f‖ :=
      mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
    linarith
  refine ⟨hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun i ↦ 2 * ‖T₀inv‖ ^ 2 * ‖T i - T₀‖ * ‖f‖) l (𝓝 0) := by
    have h1 := ((hlim.const_mul (2 * ‖T₀inv‖ ^ 2)).mul_const ‖f‖)
    simpa only [mul_zero, zero_mul] using h1
  exact squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) hbound hrhs

/-- **Proposition 4.4 (`prop:inverseoperator`)**: sequential inverse convergence
$\lim_{n \to \infty} \|x_n - T_0^{-1} f\| = 0$ when $T_n \to T_0$ in operator norm and $T_0$ has a
bounded left inverse $T_0^{-1}$. -/
theorem prop_inverseOperator {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : ℕ → X →L[𝕜] Y} {T₀ : X →L[𝕜] Y} (T₀inv : Y →L[𝕜] X)
    (hleft : T₀inv.comp T₀ = ContinuousLinearMap.id 𝕜 X)
    (hlim : Tendsto (fun n ↦ ‖T n - T₀‖) atTop (𝓝 0))
    {f : Y} {x : ℕ → X} (hx : ∀ n, T n (x n) = f) :
    Tendsto x atTop (𝓝 (T₀inv f)) :=
  (inverseOperator_bound_of_tendsto T₀inv hleft hlim (Eventually.of_forall hx)).2

end PropInverseOperator

/-! ### 3. 1D Periodic Gaussian Density `periodicGaussian1D` -/

section PeriodicGaussian

private theorem gaussianPDFReal_shift_bound {v : ℝ} (hv : 0 < v) {R : ℝ}
    {r : ℝ} (hr : |r| ≤ R) {k : ℤ} (hk : R + 1 ≤ |(k : ℝ)|) :
    gaussianPDFReal 0 ⟨v, hv.le⟩ (r + k) ≤
      (√(2 * π * v))⁻¹ * (2 * v / (|(k : ℝ)| - R) ^ 2) := by
  have hkR : 0 < |(k : ℝ)| - R := by linarith
  have habs : |(k : ℝ)| - R ≤ |r + k| := by
    calc |(k : ℝ)| - R ≤ |(k : ℝ)| - |r| := by linarith
      _ ≤ |r + k| := by
          have := abs_sub_abs_le_abs_sub (k : ℝ) (-r)
          simpa [sub_neg_eq_add, add_comm] using this
  have hsq : (|(k : ℝ)| - R) ^ 2 ≤ (r + k) ^ 2 := by
    rw [← sq_abs (r + k)]
    exact sq_le_sq' (by linarith) habs
  have harg : (|(k : ℝ)| - R) ^ 2 / (2 * v) ≤ (r + k) ^ 2 / (2 * v) := by gcongr
  have hexp_le : Real.exp (-((r + k) ^ 2 / (2 * v))) ≤
      (1 + (|(k : ℝ)| - R) ^ 2 / (2 * v))⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    exact (Real.add_one_le_exp _).trans' (by linarith)
  have hinv_le : (1 + (|(k : ℝ)| - R) ^ 2 / (2 * v))⁻¹ ≤
      2 * v / (|(k : ℝ)| - R) ^ 2 := by
    have h1 : (|(k : ℝ)| - R) ^ 2 / (2 * v) ≤ 1 + (|(k : ℝ)| - R) ^ 2 / (2 * v) := by linarith
    exact (inv_anti₀ (by positivity) h1).trans_eq (inv_div _ _)
  simp only [gaussianPDFReal, sub_zero, neg_div]
  exact mul_le_mul_of_nonneg_left (hexp_le.trans hinv_le) (by positivity)

/-- Summability of `k ↦ gaussianPDFReal 0 v₀ (r + k)` over `ℤ` for `v₀ > 0`. -/
theorem summable_gaussianPDFReal_int_shift {v : ℝ} (hv : 0 < v) (r : ℝ) :
    Summable fun k : ℤ ↦ gaussianPDFReal 0 ⟨v, hv.le⟩ (r + k) := by
  let v₀ : ℝ≥0 := ⟨v, hv.le⟩
  let R : ℝ := max |r| 1
  have hR : 0 ≤ R := by positivity
  have hr : |r| ≤ R := le_max_left _ _
  let u : ℤ → ℝ := fun k ↦ (√(2 * π * v))⁻¹ * (8 * v / (k : ℝ) ^ 2)
  have hu : Summable u := by
    have hsum : Summable fun k : ℤ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
      simpa using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2))
    exact ((hsum.mul_left (8 * v)).mul_left (√(2 * π * v))⁻¹).congr fun k ↦ by
      dsimp [u]; ring
  refine Summable.of_norm_bounded_eventually hu ?_
  have hcof : ∀ᶠ k : ℤ in cofinite, 2 * R + 1 ≤ |(k : ℝ)| := by
    have hfin : Set.Finite {k : ℤ | ¬ (2 * R + 1 ≤ |(k : ℝ)|)} := by
      refine Set.Finite.subset (Set.finite_Icc (-⌈2 * R + 1⌉) ⌈2 * R + 1⌉) fun k hk ↦ ?_
      simp only [Set.mem_ofPred_eq, not_le] at hk
      rw [Set.mem_Icc, ← abs_le, ← Int.cast_le (R := ℝ), Int.cast_abs]
      exact hk.le.trans (Int.le_ceil _)
    rw [Filter.eventually_cofinite]
    simpa [Set.compl_ofPred] using hfin
  refine hcof.mono fun k hk ↦ ?_
  change ‖gaussianPDFReal 0 v₀ (r + k)‖ ≤ u k
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  have hhalf : |(k : ℝ)| / 2 ≤ |(k : ℝ)| - R := by linarith
  have hk_pos : 0 < |(k : ℝ)| := by linarith
  have hk_ge : R + 1 ≤ |(k : ℝ)| := by linarith
  refine (gaussianPDFReal_shift_bound hv hr hk_ge).trans ?_
  have hdiv : 2 * v / (|(k : ℝ)| - R) ^ 2 ≤ 8 * v / (k : ℝ) ^ 2 := by
    have hsq : (|(k : ℝ)| / 2) ^ 2 ≤ (|(k : ℝ)| - R) ^ 2 := sq_le_sq' (by linarith) hhalf
    have hden : 0 < (|(k : ℝ)| / 2) ^ 2 := sq_pos_of_pos (half_pos hk_pos)
    calc 2 * v / (|(k : ℝ)| - R) ^ 2
        ≤ 2 * v / (|(k : ℝ)| / 2) ^ 2 := by gcongr
      _ = 8 * v / (k : ℝ) ^ 2 := by rw [div_pow, sq_abs]; field_simp; ring
  exact mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- Periodized 1D Gaussian density $g_v(z) = \sum_{k \in \mathbb{Z}} \frac{1}{\sqrt{2\pi v}}
\exp(-(z + k)^2 / (2v))$ on `UnitAddCircle` for variance `v > 0` (and `0` otherwise). -/
def periodicGaussian1D (v : ℝ) (z : UnitAddCircle) : ℝ :=
  if hv : 0 < v then
    ∑' k : ℤ, gaussianPDFReal 0 ⟨v, hv.le⟩ ((AddCircle.equivIco 1 0 z : ℝ) + k)
  else 0

/-- Evaluation of `periodicGaussian1D` at a real lift `(r : UnitAddCircle)`. -/
theorem periodicGaussian1D_coe {v : ℝ} (hv : 0 < v) (r : ℝ) :
    periodicGaussian1D v (r : UnitAddCircle) =
      ∑' k : ℤ, gaussianPDFReal 0 ⟨v, hv.le⟩ (r + k) := by
  have hcoe : ((AddCircle.equivIco (1 : ℝ) 0 (r : UnitAddCircle) : ℝ) : UnitAddCircle) =
      (r : UnitAddCircle) :=
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (r : UnitAddCircle))
  rw [QuotientAddGroup.eq_iff_sub_mem] at hcoe
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hcoe
  simp only [zsmul_eq_mul, mul_one] at hm
  have hr_eq : (AddCircle.equivIco (1 : ℝ) 0 (r : UnitAddCircle) : ℝ) = r + (m : ℝ) :=
    eq_add_of_sub_eq (sub_eq_iff_eq_add.mp hm.symm |> fun h ↦ by linarith)
  unfold periodicGaussian1D
  split_ifs
  simp_rw [hr_eq, add_assoc, ← Int.cast_add]
  exact (Equiv.addLeft m).tsum_eq fun k : ℤ ↦ gaussianPDFReal 0 ⟨v, hv.le⟩ (r + k)

/-- Nonnegativity of `periodicGaussian1D`. -/
@[simp] theorem periodicGaussian1D_nonneg (v : ℝ) (z : UnitAddCircle) :
    0 ≤ periodicGaussian1D v z := by
  unfold periodicGaussian1D
  split_ifs
  · exact tsum_nonneg fun k ↦ gaussianPDFReal_nonneg _ _ _
  · exact le_rfl

/-- Explicit uniform positive lower bound for `periodicGaussian1D` when `0 < v`:
`periodicGaussian1D v z ≥ (√(2πv))⁻¹ * exp(-1 / (2v))`. -/
theorem periodicGaussian1D_ge {v : ℝ} (hv : 0 < v) (z : UnitAddCircle) :
    (√(2 * π * v))⁻¹ * Real.exp (- 1 / (2 * v)) ≤ periodicGaussian1D v z := by
  unfold periodicGaussian1D
  split_ifs
  have hterm0 : gaussianPDFReal 0 ⟨v, hv.le⟩ ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) + (0 : ℤ)) ≤
      ∑' k : ℤ, gaussianPDFReal 0 ⟨v, hv.le⟩ ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) + k) :=
    (summable_gaussianPDFReal_int_shift hv _).le_tsum 0 fun k _ ↦ gaussianPDFReal_nonneg _ _ _
  refine le_trans ?_ hterm0
  have hzmem : (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ∈ Ico (0 : ℝ) 1 := by
    have := (AddCircle.equivIco (1 : ℝ) 0 z).2
    simpa only [zero_add] using this
  have hsq : ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) + (0 : ℤ)) ^ 2 ≤ 1 := by
    simp only [Int.cast_zero, add_zero]
    nlinarith [hzmem.1, hzmem.2]
  simp only [gaussianPDFReal, sub_zero, neg_div]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact neg_le_neg (div_le_div_of_nonneg_right hsq (mul_nonneg zero_le_two hv.le))

/-- Strict positivity of `periodicGaussian1D` for `0 < v`. -/
theorem periodicGaussian1D_pos {v : ℝ} (hv : 0 < v) (z : UnitAddCircle) :
    0 < periodicGaussian1D v z :=
  lt_of_lt_of_le (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _))
    (periodicGaussian1D_ge hv z)

/-- Continuity of `periodicGaussian1D v` on `UnitAddCircle`. -/
theorem continuous_periodicGaussian1D (v : ℝ) : Continuous (periodicGaussian1D v) := by
  by_cases hv : 0 < v
  · let v₀ : ℝ≥0 := ⟨v, hv.le⟩
    have hquot : Topology.IsQuotientMap (fun r : ℝ ↦ (r : UnitAddCircle)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
    rw [hquot.continuous_iff]
    change Continuous (fun r : ℝ ↦ periodicGaussian1D v (r : UnitAddCircle))
    simp_rw [periodicGaussian1D_coe hv]
    have hcont_on : ContinuousOn
        (fun r : ℝ ↦ ∑' k : ℤ, gaussianPDFReal 0 v₀ (r + k)) (Icc (-1) 2) := by
      let u₁ : ℤ → ℝ := fun k ↦ if |(k : ℝ)| ≤ 4 then (√(2 * π * v))⁻¹ else 0
      let u₂ : ℤ → ℝ := fun k ↦
        if |(k : ℝ)| ≤ 4 then 0 else (√(2 * π * v))⁻¹ * (8 * v / (k : ℝ) ^ 2)
      let u : ℤ → ℝ := fun k ↦ u₁ k + u₂ k
      have hu₁ : Summable u₁ := by
        refine summable_of_ne_finset_zero (s := Finset.Icc (-4 : ℤ) 4) fun k hk ↦ ?_
        simp only [Finset.mem_Icc, not_and, not_le] at hk
        have hgt : 4 < |(k : ℝ)| := by
          have hk4 : k < -4 ∨ 4 < k := by omega
          rcases hk4 with h1 | h1
          · rw [abs_of_neg (by exact_mod_cast (by omega : k < 0))]
            exact_mod_cast (by omega : (4 : ℤ) < -k)
          · rw [abs_of_pos (by exact_mod_cast (by omega : 0 < k))]
            exact_mod_cast h1
        dsimp only [u₁]
        split_ifs with h
        · exact absurd h (not_le.mpr hgt)
        · rfl
      have hu₂ : Summable u₂ := by
        have hsum : Summable fun k : ℤ ↦ (√(2 * π * v))⁻¹ * (8 * v / (k : ℝ) ^ 2) := by
          have h0 : Summable fun k : ℤ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
            simpa using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2))
          exact ((h0.mul_left (8 * v)).mul_left (√(2 * π * v))⁻¹).congr fun k ↦ by ring
        refine hsum.of_nonneg_of_le (fun k ↦ by dsimp only [u₂]; split_ifs <;> positivity) ?_
        intro k
        dsimp only [u₂]
        split_ifs
        · positivity
        · exact le_rfl
      have hu : Summable u := hu₁.add hu₂
      refine continuousOn_tsum (fun k ↦ (by unfold gaussianPDFReal; fun_prop :
          Continuous (fun r : ℝ ↦ gaussianPDFReal 0 v₀ (r + k))).continuousOn) hu
        fun k r hr ↦ ?_
      change ‖gaussianPDFReal 0 v₀ (r + k)‖ ≤ u k
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have hr_abs : |r| ≤ 2 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
      by_cases hk : |(k : ℝ)| ≤ 4
      · have huk : u k = (√(2 * π * v))⁻¹ := by simp [u, u₁, u₂, hk]
        rw [huk]
        simp only [gaussianPDFReal, sub_zero, v₀, neg_div]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hv.le))
      · have huk : u k = (√(2 * π * v))⁻¹ * (8 * v / (k : ℝ) ^ 2) := by simp [u, u₁, u₂, hk]
        rw [huk]
        have hk_gt : 4 < |(k : ℝ)| := not_le.mp hk
        have h1 : (2 : ℝ) + 1 ≤ |(k : ℝ)| := by linarith
        have hhalf : |(k : ℝ)| / 2 ≤ |(k : ℝ)| - 2 := by linarith
        refine (gaussianPDFReal_shift_bound hv hr_abs h1).trans ?_
        have hdiv : 2 * v / (|(k : ℝ)| - 2) ^ 2 ≤ 8 * v / (k : ℝ) ^ 2 := by
          have hsq : (|(k : ℝ)| / 2) ^ 2 ≤ (|(k : ℝ)| - 2) ^ 2 := sq_le_sq' (by linarith) hhalf
          have hden : 0 < (|(k : ℝ)| / 2) ^ 2 := sq_pos_of_pos (half_pos (by linarith))
          calc 2 * v / (|(k : ℝ)| - 2) ^ 2
              ≤ 2 * v / (|(k : ℝ)| / 2) ^ 2 := by gcongr
            _ = 8 * v / (k : ℝ) ^ 2 := by rw [div_pow, sq_abs]; field_simp; ring
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    rw [continuous_iff_continuousAt]
    intro r₀
    let m : ℤ := ⌊r₀⌋
    have hm_mem : r₀ - (m : ℝ) ∈ Ioo (-1 : ℝ) 2 := by
      have h1 : (m : ℝ) ≤ r₀ := Int.floor_le r₀
      have h2 : r₀ < (m : ℝ) + 1 := Int.lt_floor_add_one r₀
      exact ⟨by linarith, by linarith⟩
    have hshift_eq : (fun r : ℝ ↦ ∑' k : ℤ, gaussianPDFReal 0 v₀ (r + k)) =
        (fun u : ℝ ↦ ∑' k : ℤ, gaussianPDFReal 0 v₀ (u + k)) ∘ (fun r ↦ r - (m : ℝ)) := by
      ext r
      dsimp only [Function.comp_apply]
      have hadd : ∀ k : ℤ, r - (m : ℝ) + k = r + ((k - m : ℤ) : ℝ) := fun k ↦ by
        push_cast; ring
      simp_rw [hadd]
      exact ((Equiv.subRight m).tsum_eq fun k : ℤ ↦ gaussianPDFReal 0 v₀ (r + k)).symm
    rw [hshift_eq]
    have hcat : ContinuousAt
        (fun u : ℝ ↦ ∑' k : ℤ, gaussianPDFReal 0 v₀ (u + k)) (r₀ - (m : ℝ)) :=
      hcont_on.continuousAt (Icc_mem_nhds (by linarith [hm_mem.1]) (by linarith [hm_mem.2]))
    exact ContinuousAt.comp hcat ((continuous_id.sub continuous_const).continuousAt (x := r₀))
  · have hzero : periodicGaussian1D v = 0 := funext fun z ↦ by
      unfold periodicGaussian1D; split_ifs; rfl
    rw [hzero]; exact continuous_zero

private theorem iUnion_Ioc_int_eq_univ :
    (⋃ k : ℤ, Ioc (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
  refine ⟨⌈x⌉ - 1, ?_, ?_⟩
  · push_cast; linarith [Int.ceil_lt_add_one x]
  · push_cast; linarith [Int.le_ceil x]

private theorem pairwise_disjoint_Ioc_int :
    Pairwise (Disjoint on fun k : ℤ ↦ Ioc (k : ℝ) ((k : ℝ) + 1)) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  linarith [hxi.2, hxj.1]

/-- Exact Radon–Nikodym density on `UnitAddCircle` of a wrapped 1D Gaussian `(m + s * ξ) mod 1`
with `s ^ 2 = v > 0`. -/
theorem gaussianReal_map_add_mul_coe {v : ℝ} (hv : 0 < v) (m : UnitAddCircle) {s : ℝ}
    (hs : s ^ 2 = v) :
    (gaussianReal 0 1).map (fun ξ : ℝ ↦ m + ((s * ξ : ℝ) : UnitAddCircle)) =
      (volume : Measure UnitAddCircle).withDensity
        (fun y ↦ ENNReal.ofReal (periodicGaussian1D v (y - m))) := by
  obtain ⟨m₀, rfl⟩ := QuotientAddGroup.mk_surjective m
  have hcomp_map : (fun ξ : ℝ ↦ (m₀ : UnitAddCircle) + ((s * ξ : ℝ) : UnitAddCircle)) =
      ((↑) : ℝ → UnitAddCircle) ∘ (fun ξ : ℝ ↦ m₀ + s * ξ) := by
    ext ξ; simp [QuotientAddGroup.mk_add]
  let v₀ : ℝ≥0 := ⟨v, hv.le⟩
  have hv0 : v₀ ≠ 0 := fun h0 ↦ hv.ne' (congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) h0)
  have hlin : (gaussianReal 0 1).map (fun ξ : ℝ ↦ m₀ + s * ξ) = gaussianReal m₀ v₀ := by
    have h1 : (fun ξ : ℝ ↦ m₀ + s * ξ) = (fun x ↦ m₀ + x) ∘ (fun ξ ↦ s * ξ) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    congr 1
    apply NNReal.coe_injective
    exact hs
  rw [hcomp_map, ← Measure.map_map (by fun_prop) (by fun_prop), hlin]
  ext E hE
  rw [Measure.map_apply AddCircle.measurable_mk' hE, gaussianReal_apply _ hv0,
    withDensity_apply _ hE]
  have hpart : ∫⁻ z in ((↑) : ℝ → UnitAddCircle) ⁻¹' E, gaussianPDF m₀ v₀ z ∂volume =
      ∑' k : ℤ, ∫⁻ z in Ioc (k : ℝ) ((k : ℝ) + 1),
        (((↑) : ℝ → UnitAddCircle) ⁻¹' E).indicator (gaussianPDF m₀ v₀) z ∂volume := by
    rw [← lintegral_indicator (hE.preimage AddCircle.measurable_mk'), ← setLIntegral_univ,
      ← iUnion_Ioc_int_eq_univ,
      lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_int]
  rw [hpart]
  have hterm : ∀ k : ℤ,
      (∫⁻ z in Ioc (k : ℝ) ((k : ℝ) + 1),
        (((↑) : ℝ → UnitAddCircle) ⁻¹' E).indicator (gaussianPDF m₀ v₀) z ∂volume) =
      ∫⁻ r in Ioc (0 : ℝ) 1,
        E.indicator (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - m₀ + k)))
          (r : UnitAddCircle) ∂volume := fun k ↦ by
    have hmp : MeasurePreserving (fun r : ℝ ↦ r + (k : ℝ)) volume volume :=
      measurePreserving_add_right volume (k : ℝ)
    have hpre : (fun r : ℝ ↦ r + (k : ℝ)) ⁻¹' Ioc (k : ℝ) ((k : ℝ) + 1) = Ioc (0 : ℝ) 1 := by
      ext r; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
    have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (k : ℝ))
      (f := (((↑) : ℝ → UnitAddCircle) ⁻¹' E).indicator (gaussianPDF m₀ v₀))
      (s := Ioc (k : ℝ) ((k : ℝ) + 1))
    rw [hpre] at h1
    rw [← h1]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := by
      have hz : ((k • (1 : ℝ) : ℝ) : UnitAddCircle) = 0 := by simp
      simp only [zsmul_eq_mul, mul_one] at hz
      exact hz
    have hcoe : ((r + (k : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
      rw [QuotientAddGroup.mk_add, hk0, add_zero]
    by_cases hrE : (r : UnitAddCircle) ∈ E
    · have hm1 : r + (k : ℝ) ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' E := by simp [hcoe, hrE]
      simp only [Set.indicator_of_mem hm1, Set.indicator_of_mem hrE, gaussianPDF, gaussianPDFReal,
        sub_zero]
      congr 2; ring_nf
    · have hm1 : r + (k : ℝ) ∉ ((↑) : ℝ → UnitAddCircle) ⁻¹' E := by simp [hcoe, hrE]
      simp [hm1, hrE]
  simp_rw [hterm]
  have hmeas_term : ∀ k : ℤ, AEMeasurable (fun r : ℝ ↦
      E.indicator (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - m₀ + k)))
        (r : UnitAddCircle)) (volume.restrict (Ioc (0 : ℝ) 1)) := fun k ↦ by
    have hmeas_ind : Measurable fun r : ℝ ↦
        E.indicator (fun y : UnitAddCircle ↦
          ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - m₀ + k))) (r : UnitAddCircle) := by
      have heq : (fun r : ℝ ↦
          E.indicator (fun y : UnitAddCircle ↦
            ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - m₀ + k))) (r : UnitAddCircle)) =
          (((↑) : ℝ → UnitAddCircle) ⁻¹' E).indicator
            (fun r : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - m₀ + k))) := by
        ext r; by_cases hr : (r : UnitAddCircle) ∈ E <;> simp [hr]
      rw [heq]
      exact Measurable.indicator (by fun_prop) (hE.preimage AddCircle.measurable_mk')
    exact hmeas_ind.aemeasurable
  rw [← lintegral_tsum hmeas_term]
  have heq_unit : (fun r : ℝ ↦ ∑' k : ℤ,
      E.indicator (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v₀ (r - m₀ + k)))
        (r : UnitAddCircle)) =
      fun r : ℝ ↦ E.indicator
        (fun y ↦ ENNReal.ofReal (periodicGaussian1D v (y - (m₀ : UnitAddCircle))))
        (r : UnitAddCircle) := by
    ext r
    by_cases hrE : (r : UnitAddCircle) ∈ E
    · simp only [Set.indicator_of_mem hrE]
      have hshift : ((r : UnitAddCircle) - (m₀ : UnitAddCircle)) =
          ((r - m₀ : ℝ) : UnitAddCircle) := by
        rw [QuotientAddGroup.mk_sub]
      rw [hshift, periodicGaussian1D_coe hv,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ gaussianPDFReal_nonneg _ _ _)
          (summable_gaussianPDFReal_int_shift hv _)]
    · simp [hrE]
  rw [heq_unit, ← lintegral_indicator hE]
  simpa only [zero_add] using UnitAddCircle.lintegral_preimage 0
    (E.indicator fun y ↦ ENNReal.ofReal (periodicGaussian1D v (y - (m₀ : UnitAddCircle))))

/-- Total integral of `periodicGaussian1D v (y - m)` on `UnitAddCircle` is `1`. -/
theorem integral_periodicGaussian1D {v : ℝ} (hv : 0 < v) (m : UnitAddCircle) :
    ∫ y : UnitAddCircle, periodicGaussian1D v (y - m) = 1 := by
  let μ : Measure UnitAddCircle :=
    (gaussianReal 0 1).map (fun ξ : ℝ ↦ m + ((√v * ξ : ℝ) : UnitAddCircle))
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hdens := gaussianReal_map_add_mul_coe hv m (Real.sq_sqrt hv.le)
  have huniv : μ Set.univ = 1 := hprob.measure_univ
  have hint : Integrable (fun y : UnitAddCircle ↦ periodicGaussian1D v (y - m)) volume :=
    ((continuous_periodicGaussian1D v).comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlin : ∫⁻ y : UnitAddCircle, ENNReal.ofReal (periodicGaussian1D v (y - m)) ∂volume =
      ENNReal.ofReal (∫ y : UnitAddCircle, periodicGaussian1D v (y - m)) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ periodicGaussian1D_nonneg v (y - m))).symm
  dsimp only [μ] at huniv
  rw [hdens, withDensity_apply' _ Set.univ, setLIntegral_univ, hlin] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

end PeriodicGaussian

end Papers.arxiv_2106_00953
