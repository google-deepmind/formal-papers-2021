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

public import Papers.arxiv_2106_00953.StepKernelDensity
public import PaperLib.Analysis.IntegralOperator.CompactKernel
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.MarkovProcess.ErgodicAveraging
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Composition.Power

/-!
# One-Period Ergodicity, Fredholm Spectral Characterization, and Exponential Mixing

This module formalizes Lemma 4.2 (`lem:kernel`) and Theorem 4.3 (`thm:main-per`), together with
the multi-step kernel decomposition and uniform-in-`τ` mixing bounds needed for the discrete
cell problem:

1. **Multi-step semigroup & residue-period factorization**: `multiStepKernel2D_add`,
   `multiStepKernel2D_mul_N`, `multiStepKernel2D_mod_add_div`, and exponential mixing at
   arbitrary step counts `multiStepKernel2D_mixing_decay`.
2. **Lemma 4.2 (`lem:kernel`)**: Doeblin minorization (`periodKernel2D_isDoeblinMinorized`),
   uniqueness of the invariant probability measure `π_τ = volume`, exponential mixing (line 348),
   compact integral operator `periodOp2DCLM` on `C(UnitAddTorus (Fin 2), ℝ)`, Fredholm alternative
   (`1 ∈ spectrum ℝ periodOp2DCLM`, `Module.finrank ℝ ker(I - T) = 1`), and characterization of
   `ker(I - I_{τ, 1+τ})` as spatial constants on both `ℬ(𝕋²)` and `C(𝕋², ℝ)`.
3. **Theorem 4.3 (`thm:main-per`)**: parts `(a)`, `(b)`, and `(c)` (`theorem_4_1_a`,
   `theorem_4_1_b`, `theorem_4_1_c`, and `theorem_4_1`).

## Main declarations

* `Papers.«arxiv-2106.00953».periodKernel2D_isDoeblinMinorized`,
  `Papers.«arxiv-2106.00953».multiStepKernel2D_add`,
  `Papers.«arxiv-2106.00953».multiStepKernel2D_mul_N`,
  `Papers.«arxiv-2106.00953».multiStepKernel2D_mixing_decay`
* `Papers.«arxiv-2106.00953».periodOp2DCLM`,
  `Papers.«arxiv-2106.00953».isCompactOperator_periodOp2DCLM`,
  `Papers.«arxiv-2106.00953».lemma_4_1`
* `Papers.«arxiv-2106.00953».theorem_4_1_a`, `Papers.«arxiv-2106.00953».theorem_4_1_b`,
  `Papers.«arxiv-2106.00953».theorem_4_1_c`, `Papers.«arxiv-2106.00953».theorem_4_1`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Lemma 4.2 (`lem:kernel`) and `kernel-estimate1` (line 348).
* Theorem 4.3 (`thm:main-per`), parts `(a)`, `(b)`, `(c)`.

## Formalization notes

None for the theorem statements. (Note: Lemma 4.2 remarks `0 < Δt ≪ 1` for continuity and
strict positivity; as shown in `StepKernelDensity.lean`, continuity and `(2π u)⁻¹ exp(-1/u) < 1`
hold for every integer `N ≥ 1` and `σ ≠ 0`.)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Doeblin Minorization and Multi-Step Semigroup Mixing -/

section PeriodSemigroupAndMixing

/-- Uniform-in-`τ` global Doeblin minorization of `periodKernel2D` with explicit constant
$\delta = (2\pi\sigma^2/N)^{-1}\exp(-N/\sigma^2) \in (0, 1)$ against Haar `volume`. -/
theorem periodKernel2D_isDoeblinMinorized (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) (τ : UnitAddCircle) :
    let δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
    0 < δ ∧ δ < 1 ∧
      IsDoeblinMinorized (periodKernel2D v σ N τ) δ (volume : Measure (UnitAddTorus (Fin 2))) := by
  dsimp only
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  have hu : 0 < σ ^ 2 / N := div_pos (sq_pos_of_ne_zero hσ) (Nat.cast_pos.mpr hN)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    have h := periodKernelDensity2D_lower_lt_one hu
    have heq : -(N : ℝ) / σ ^ 2 = -1 / (σ ^ 2 / N) := by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hσ, hN0]
    simpa only [δ, heq] using h
  refine ⟨hδ_pos, hδ_lt, ?_⟩
  set r : ℝ := Metric.diam (Set.univ : Set (UnitAddTorus (Fin 2))) + 1
  have hU₀ : Metric.ball (0 : UnitAddTorus (Fin 2)) r = Set.univ := by
    ext y
    simp only [Metric.mem_ball, mem_univ, iff_true]
    exact lt_of_le_of_lt
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ 0))
      (lt_add_one _)
  have hμ_real : (volume : Measure (UnitAddTorus (Fin 2))).real
      (Metric.ball (0 : UnitAddTorus (Fin 2)) r) = 1 := by
    rw [hU₀, Measure.real, measure_univ, ENNReal.toReal_one]
  have hp_meas : ∀ x, Measurable (periodKernelDensity2D v σ N τ x) := fun x ↦
    ((continuous_periodKernelDensity2D v σ hN).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
  have hP_dens : ∀ x (E : Set (UnitAddTorus (Fin 2))), MeasurableSet E →
      periodKernel2D v σ N τ x E =
        ∫⁻ y in E, ENNReal.ofReal (periodKernelDensity2D v σ N τ x y) ∂volume := fun x E hE ↦ by
    rw [periodKernel2D_eq_withDensity v hσ hN τ x, withDensity_apply _ hE]
  have hmin := doeblinMinorized_of_density_ball hp_meas hP_dens
    (by rw [hμ_real]; exact zero_lt_one) hδ_pos
    (fun x y _ ↦ periodKernelDensity2D_ge v hσ hN τ x y)
  simpa only [hU₀, measure_univ, inv_one, one_smul, Measure.restrict_univ,
    Measure.real, ENNReal.toReal_one, mul_one] using hmin

/-- Iterating `periodOp2D` $n$ times integrates against the $n$-th kernel power
`(periodKernel2D v σ N τ) ^ n`. -/
theorem periodOp2D_iterate_eq_pow (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle)
    {ψ : UnitAddTorus (Fin 2) → ℝ} (hψm : Measurable ψ) {M : ℝ} (hψb : ∀ x, |ψ x| ≤ M)
    (n : ℕ) (x : UnitAddTorus (Fin 2)) :
    (periodOp2D v σ N τ)^[n] ψ x =
      ∫ y : UnitAddTorus (Fin 2), ψ y ∂((periodKernel2D v σ N τ ^ n :
        Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))) x) := by
  induction n generalizing x with
  | zero =>
    have hk0 : (periodKernel2D v σ N τ ^ 0 :
        Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))) x = Measure.dirac x := by
      simp [Kernel.one_def, Kernel.id_apply]
    rw [Function.iterate_zero_apply, hk0, integral_dirac' ψ x hψm.stronglyMeasurable]
  | succ n ih =>
    have hpow : (periodKernel2D v σ N τ ^ (n + 1) :
        Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))) =
        (periodKernel2D v σ N τ ^ n) ∘ₖ periodKernel2D v σ N τ := rfl
    have hint : Integrable ψ (((periodKernel2D v σ N τ ^ n) ∘ₖ periodKernel2D v σ N τ) x) :=
      .of_bound hψm.stronglyMeasurable.aestronglyMeasurable M
        (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hψb y)
    rw [Function.iterate_succ_apply', hpow, Kernel.integral_comp hint, periodOp2D_apply]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ ih y)

/-- Iterating the 1-period discrete flow `(flowOp2D v σ (1/N))^[N]` $n$ times coincides with
iterating the 1-period spatial operator `periodOp2D v σ N τ` $n$ times on each `τ`-slice. -/
theorem flowOp2D_pow_N_iterate_eq_periodOp2D (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N)
    {φ : SpaceTimeTorus 2 → ℝ} (hφm : StronglyMeasurable φ) {M : ℝ} (hφb : ∀ p, |φ p| ≤ M)
    (n : ℕ) (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    (flowOp2D v σ (1 / (N : ℝ)))^[N * n] φ (τ, x) =
      (periodOp2D v σ N τ)^[n] (fun y ↦ φ (τ, y)) x := by
  have hmul : (flowOp2D v σ (1 / (N : ℝ)))^[N * n] φ =
      ((flowOp2D v σ (1 / (N : ℝ)))^[N])^[n] φ := by
    rw [Function.iterate_mul]
  rw [hmul]
  clear hmul
  induction n generalizing φ x with
  | zero => simp
  | succ n ih =>
    let T : (SpaceTimeTorus 2 → ℝ) → (SpaceTimeTorus 2 → ℝ) :=
      (flowOp2D v σ (1 / (N : ℝ)))^[N]
    change T^[n + 1] φ (τ, x) = (periodOp2D v σ N τ)^[n + 1] (fun y ↦ φ (τ, y)) x
    have hstep_meas : ∀ ψ : SpaceTimeTorus 2 → ℝ, StronglyMeasurable ψ →
        (∀ p, |ψ p| ≤ M) →
        StronglyMeasurable (flowOp2D v σ (1 / (N : ℝ)) ψ) ∧
          ∀ p, |flowOp2D v σ (1 / (N : ℝ)) ψ p| ≤ M := fun ψ hψm hψb ↦ by
      refine ⟨?_, fun p ↦ ?_⟩
      · rw [flowOp2D_def]; exact hψm.integral_kernel
      · rw [flowOp2D_apply]
        have hint : Integrable ψ (spaceTimeStepKernel2D v σ (1 / (N : ℝ)) p) :=
          .of_bound hψm.aestronglyMeasurable M
            (Eventually.of_forall fun q ↦ by simpa only [Real.norm_eq_abs] using hψb q)
        refine abs_integral_le_integral_abs.trans ?_
        have h1 : ∫ q, |ψ q| ∂spaceTimeStepKernel2D v σ (1 / (N : ℝ)) p ≤
            ∫ _ : SpaceTimeTorus 2, M ∂spaceTimeStepKernel2D v σ (1 / (N : ℝ)) p :=
          integral_mono hint.abs (integrable_const _) fun q ↦ hψb q
        simpa [measure_univ] using h1
    have hTn_prop : ∀ k : ℕ, ∀ ψ : SpaceTimeTorus 2 → ℝ, StronglyMeasurable ψ →
        (∀ p, |ψ p| ≤ M) →
        StronglyMeasurable ((flowOp2D v σ (1 / (N : ℝ)))^[k] ψ) ∧
          ∀ p, |(flowOp2D v σ (1 / (N : ℝ)))^[k] ψ p| ≤ M := by
      intro k
      induction k with
      | zero => intro ψ hm hb; exact ⟨hm, fun p ↦ hb p⟩
      | succ k ihk =>
        intro ψ hm hb
        rw [Function.iterate_succ_apply]
        exact ihk _ (hstep_meas ψ hm hb).1 (hstep_meas ψ hm hb).2
    have hTn := hTn_prop (N * n) φ hφm hφb
    have hTn' : StronglyMeasurable (T^[n] φ) ∧ ∀ p, |T^[n] φ p| ≤ M := by
      simpa only [T, ← Function.iterate_mul] using hTn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change T (T^[n] φ) (τ, x) = periodOp2D v σ N τ ((periodOp2D v σ N τ)^[n] (fun y ↦ φ (τ, y))) x
    dsimp only [T]
    rw [flowOp2D_pow_N_eq_periodOp2D v σ hN hTn'.1 hTn'.2 τ x]
    congr 1
    ext y
    exact ih hφm hφb y

/-- Chapman–Kolmogorov semigroup addition law for `multiStepKernel2D`. -/
theorem multiStepKernel2D_add (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) (a b : ℕ) :
    multiStepKernel2D v σ dt τ (a + b) =
      multiStepKernel2D v σ dt (τ + ((a : ℝ) * dt : UnitAddCircle)) b ∘ₖ
        multiStepKernel2D v σ dt τ a := by
  induction b with
  | zero => rw [add_zero, multiStepKernel2D_zero v, Kernel.id_comp]
  | succ b ih =>
    have htime : τ + (((a + b : ℕ) : ℝ) * dt : UnitAddCircle) =
        (τ + ((a : ℝ) * dt : UnitAddCircle)) + ((b : ℝ) * dt : UnitAddCircle) := by
      push_cast
      rw [add_mul, QuotientAddGroup.mk_add, add_assoc]
    rw [← add_assoc, multiStepKernel2D_succ v, multiStepKernel2D_succ v, ih, htime,
      Kernel.comp_assoc]

/-- `q * N` single steps with step `1 / N` equal the `q`-th power of `periodKernel2D`. -/
theorem multiStepKernel2D_mul_N (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N)
    (τ : UnitAddCircle) (q : ℕ) :
    multiStepKernel2D v σ (1 / (N : ℝ)) τ (q * N) = periodKernel2D v σ N τ ^ q := by
  induction q with
  | zero => rw [zero_mul, multiStepKernel2D_zero, pow_zero, Kernel.one_def]
  | succ q ih =>
    have htime : ((q * N : ℕ) : ℝ) * (1 / (N : ℝ)) = ((q : ℤ) : ℝ) * (1 : ℝ) := by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hN0]
    have hτ : (((q * N : ℕ) : ℝ) * (1 / (N : ℝ)) : UnitAddCircle) = 0 := by
      rw [htime, mul_one]
      change ((((q : ℤ) : ℝ) : UnitAddCircle)) = ((0 : ℝ) : UnitAddCircle)
      rw [QuotientAddGroup.eq_iff_sub_mem, sub_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨q, by simp [zsmul_eq_mul]⟩
    have hpow : periodKernel2D v σ N τ ^ (q + 1) =
        periodKernel2D v σ N τ ∘ₖ (periodKernel2D v σ N τ ^ q) := by
      rw [add_comm q 1, pow_add, pow_one]
      rfl
    rw [Nat.succ_mul, multiStepKernel2D_add, hτ, add_zero, ← periodKernel2D_def, ih, hpow]

/-- Residue-period decomposition `k = k % N + (k / N) * N` for `multiStepKernel2D`. -/
theorem multiStepKernel2D_mod_add_div (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N)
    (τ : UnitAddCircle) (k : ℕ) :
    multiStepKernel2D v σ (1 / (N : ℝ)) τ k =
      (periodKernel2D v σ N (τ + (((k % N : ℕ) : ℝ) * (1 / (N : ℝ)) : UnitAddCircle)) ^ (k / N))
        ∘ₖ multiStepKernel2D v σ (1 / (N : ℝ)) τ (k % N) := by
  have hdiv : k % N + N * (k / N) = k := Nat.mod_add_div k N
  have hdiv' : k % N + (k / N) * N = k := by simpa only [Nat.mul_comm] using hdiv
  calc multiStepKernel2D v σ (1 / (N : ℝ)) τ k
      = multiStepKernel2D v σ (1 / (N : ℝ)) τ (k % N + (k / N) * N) := by rw [hdiv']
    _ = multiStepKernel2D v σ (1 / (N : ℝ))
          (τ + (((k % N : ℕ) : ℝ) * (1 / (N : ℝ)) : UnitAddCircle)) ((k / N) * N) ∘ₖ
          multiStepKernel2D v σ (1 / (N : ℝ)) τ (k % N) := multiStepKernel2D_add _ _ _ _ _ _
    _ = (periodKernel2D v σ N
          (τ + (((k % N : ℕ) : ℝ) * (1 / (N : ℝ)) : UnitAddCircle)) ^ (k / N))
          ∘ₖ multiStepKernel2D v σ (1 / (N : ℝ)) τ (k % N) := by
        rw [multiStepKernel2D_mul_N v σ hN]

/-- Uniform-in-`(τ, x)` exponential mixing decay of `multiStepKernel2D` at every intermediate step
`k : ℕ` for any bounded measurable function `ψ` of spatial mean zero. -/
theorem multiStepKernel2D_mixing_decay (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    let δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
    let ρ : ℝ := Real.log (1 / (1 - δ)) / N
    let C : ℝ := 2 / (1 - δ)
    0 < ρ ∧ 0 < C ∧
    ∀ {ψ : UnitAddTorus (Fin 2) → ℝ} {M : ℝ}, 0 ≤ M → Measurable ψ →
      (∀ y, |ψ y| ≤ M) → (∫ y, ψ y ∂volume = 0) →
      ∀ (τ : UnitAddCircle) (k : ℕ) (x : UnitAddTorus (Fin 2)),
        |∫ y, ψ y ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| ≤ C * M * Real.exp (-ρ * k) := by
  dsimp only
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  obtain ⟨hδ_pos, hδ_lt, _⟩ := periodKernel2D_isDoeblinMinorized v hσ hN 0
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have h1δ_le : 1 - δ ≤ 1 := sub_le_self 1 hδ_pos.le
  have hρ_pos : 0 < ρ := div_pos (Real.log_pos (one_lt_one_div h1δ_pos (by linarith)))
    (Nat.cast_pos.mpr hN)
  have hC_pos : 0 < C := div_pos zero_lt_two h1δ_pos
  refine ⟨hρ_pos, hC_pos, fun {ψ} {M} hM hψm hψb hmean τ k x ↦ ?_⟩
  set τr : UnitAddCircle := τ + (((k % N : ℕ) : ℝ) * (1 / (N : ℝ)) : UnitAddCircle)
  have hdoeb := (periodKernel2D_isDoeblinMinorized v hσ hN τr).2.2
  set μr : Measure (UnitAddTorus (Fin 2)) := multiStepKernel2D v σ (1 / (N : ℝ)) τ (k % N) x
  have htv : tvDist ((periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr) volume ≤ 2 * (1 - δ) ^ (k / N) := by
    have h1 := hdoeb.tvDist_pow_comp_invariant_le (μ := μr)
      (periodKernel2D_invariant_volume v σ N τr) (k / N)
    have htv_le : tvDist μr volume ≤ 2 :=
      tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
    exact h1.trans ((mul_le_mul_of_nonneg_left htv_le
      (pow_nonneg h1δ_pos.le (k / N))).trans_eq (mul_comm _ 2))
  have hcomp_eq : multiStepKernel2D v σ (1 / (N : ℝ)) τ k x =
      (periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr := by
    rw [multiStepKernel2D_mod_add_div v σ hN τ k, Kernel.comp_apply, Measure.bind]
  have hmain : |∫ y, ψ y ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ k x)| ≤
      2 * M * (1 - δ) ^ (k / N) := by
    rw [hcomp_eq, ← sub_zero (∫ y, ψ y ∂((periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr)), ← hmean]
    calc |∫ y, ψ y ∂((periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr) - ∫ y, ψ y ∂volume|
        ≤ M * tvDist ((periodKernel2D v σ N τr ^ (k / N)) ∘ₘ μr) volume :=
          abs_integral_sub_le_mul_tvDist hM hψm hψb
      _ ≤ M * (2 * (1 - δ) ^ (k / N)) := mul_le_mul_of_nonneg_left htv hM
      _ = 2 * M * (1 - δ) ^ (k / N) := by ring
  have hexp_bound : (1 - δ) ^ (k / N) ≤ (1 - δ)⁻¹ * Real.exp (-ρ * k) := by
    have hdiv_le : ((k : ℝ) / (N : ℝ)) - 1 ≤ ((k / N : ℕ) : ℝ) := by
      have hk_eq : k = (k / N) * N + k % N := by
        rw [add_comm, Nat.mul_comm, Nat.mod_add_div]
      have hrem : (k % N : ℕ) < N := Nat.mod_lt k hN
      have hk_real : (k : ℝ) < ((k / N : ℕ) : ℝ) * (N : ℝ) + (N : ℝ) := by
        have h1 : (k : ℝ) = ((k / N : ℕ) : ℝ) * (N : ℝ) + ((k % N : ℕ) : ℝ) := by
          exact_mod_cast hk_eq
        have h2 : ((k % N : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hrem
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [sub_le_iff_le_add, div_le_iff₀ hNpos]
      nlinarith
    have hlog_neg : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1δ_pos.le h1δ_le
    have hexp_mul : Real.exp (((k / N : ℕ) : ℝ) * Real.log (1 - δ)) = (1 - δ) ^ (k / N) := by
      rw [Real.exp_nat_mul, Real.exp_log h1δ_pos]
    have hlin_le : ((k : ℝ) / (N : ℝ) - 1) * Real.log (1 - δ) ≥
        ((k / N : ℕ) : ℝ) * Real.log (1 - δ) :=
      mul_le_mul_of_nonpos_right hdiv_le hlog_neg
    have hlog_eq : -ρ * (k : ℝ) - Real.log (1 - δ) =
        ((k : ℝ) / (N : ℝ) - 1) * Real.log (1 - δ) := by
      have hρ_eq : ρ = -Real.log (1 - δ) / (N : ℝ) := by
        simp only [ρ, one_div, Real.log_inv]
      rw [hρ_eq]
      ring
    have hexp_le : (1 - δ) ^ (k / N) ≤ Real.exp (-ρ * (k : ℝ) - Real.log (1 - δ)) := by
      rw [← hexp_mul, hlog_eq]
      exact Real.exp_le_exp.mpr hlin_le
    simpa only [Real.exp_sub, Real.exp_log h1δ_pos, div_eq_mul_inv, mul_comm (Real.exp (-ρ * k))]
      using hexp_le
  refine hmain.trans ?_
  calc 2 * M * (1 - δ) ^ (k / N)
      ≤ 2 * M * ((1 - δ)⁻¹ * Real.exp (-ρ * k)) :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = C * M * Real.exp (-ρ * k) := by simp only [C, div_eq_mul_inv]; ring

end PeriodSemigroupAndMixing

/-! ### 2. Lemma 4.2 (`lem:kernel`): Compact Operator, Fredholm Alternative & Ergodicity -/

section Lemma4_1_Kernel

/-- Compact linear integral operator `I_{τ, 1+τ}` on `C(UnitAddTorus (Fin 2), ℝ)` induced by the
continuous 1-period transition density `periodKernelDensity2D v σ N τ`. -/
def periodOp2DCLM (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N) (τ : UnitAddCircle) :
    C(UnitAddTorus (Fin 2), ℝ) →L[ℝ] C(UnitAddTorus (Fin 2), ℝ) :=
  let w : C(UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2), ℝ) :=
    ⟨fun q ↦ periodKernelDensity2D v σ N τ q.1 q.2,
      (continuous_periodKernelDensity2D v σ hN).comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))⟩
  l1ContinuousKernelCLM (volume : Measure (UnitAddTorus (Fin 2)))
    (periodKernelDensity2D v σ N τ) (IsL1ContinuousKernel.continuous volume w)

/-- Pointwise evaluation of `periodOp2DCLM` agrees with `periodOp2D`. -/
theorem periodOp2DCLM_apply (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    (τ : UnitAddCircle) (ψ : C(UnitAddTorus (Fin 2), ℝ)) (x : UnitAddTorus (Fin 2)) :
    periodOp2DCLM v σ hN τ ψ x = periodOp2D v σ N τ ψ x := by
  dsimp only [periodOp2DCLM]
  rw [l1ContinuousKernelCLM_apply, periodOp2D_apply, periodKernel2D_eq_withDensity v hσ hN τ x]
  have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦
      ENNReal.ofReal (periodKernelDensity2D v σ N τ x y)) :=
    ((continuous_periodKernelDensity2D v σ hN).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
  have hd_lt_top : ∀ᵐ y ∂(volume : Measure (UnitAddTorus (Fin 2))),
      ENNReal.ofReal (periodKernelDensity2D v σ N τ x y) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt_top]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (periodKernelDensity2D_nonneg v σ N τ x y)]

/-- `periodOp2DCLM` is a compact linear operator on `C(UnitAddTorus (Fin 2), ℝ)`. -/
theorem isCompactOperator_periodOp2DCLM (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N)
    (τ : UnitAddCircle) :
    IsCompactOperator (periodOp2DCLM v σ hN τ) := by
  dsimp only [periodOp2DCLM]
  exact isCompactOperator_l1ContinuousKernelCLM (volume : Measure (UnitAddTorus (Fin 2)))
    (periodKernelDensity2D v σ N τ) _

/-- Constant `1` is an eigenvector with eigenvalue `1` for `periodOp2DCLM`. -/
theorem hasEigenvalue_one_periodOp2DCLM (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) (τ : UnitAddCircle) :
    Module.End.HasEigenvalue (periodOp2DCLM v σ hN τ :
      Module.End ℝ C(UnitAddTorus (Fin 2), ℝ)) 1 := by
  have h1 : periodOp2DCLM v σ hN τ (1 : C(UnitAddTorus (Fin 2), ℝ)) = 1 := by
    ext x
    rw [periodOp2DCLM_apply v hσ hN τ 1 x, periodOp2D_apply]
    simp
  have hne : (1 : C(UnitAddTorus (Fin 2), ℝ)) ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C(UnitAddTorus (Fin 2), ℝ) ↦ f 0) h0
    norm_num at hval
  have hev : Module.End.HasEigenvector
      (periodOp2DCLM v σ hN τ : Module.End ℝ C(UnitAddTorus (Fin 2), ℝ)) 1 1 := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, one_smul]
    exact ⟨h1, hne⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector hev

/-- `1` belongs to the spectrum of `periodOp2DCLM` via the Fredholm alternative. -/
theorem one_mem_spectrum_periodOp2DCLM (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) (τ : UnitAddCircle) :
    (1 : ℝ) ∈ spectrum ℝ (periodOp2DCLM v σ hN τ) :=
  ((isCompactOperator_periodOp2DCLM v σ hN τ).hasEigenvalue_iff_mem_spectrum one_ne_zero).mp
    (hasEigenvalue_one_periodOp2DCLM v hσ hN τ)

/-- **Lemma 4.2 (`lem:kernel`)**: for each initial phase `τ`, Haar `volume` is the unique
invariant probability measure of `periodKernel2D v σ N τ`; the 1-period operator `periodOp2D`
satisfies the uniform exponential mixing estimate (line 348); its kernel on bounded measurable
functions `ℬ(𝕋²)` consists exactly of constant functions; and `periodOp2DCLM` is a compact
Fredholm operator on `C(𝕋², ℝ)` with `Module.finrank ℝ ker(I - I_{τ, 1+τ}) = 1`. -/
theorem lemma_4_1 (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    (τ : UnitAddCircle) :
    (∃! πₘ : Measure (UnitAddTorus (Fin 2)),
        IsProbabilityMeasure πₘ ∧ (periodKernel2D v σ N τ).Invariant πₘ ∧
        πₘ = volume) ∧
      (let δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
       let ρ : ℝ := Real.log (1 / (1 - δ))
       let C : ℝ := 2 / (1 - δ)
       0 < ρ ∧ 0 < C ∧
       ∀ (φ : UnitAddTorus (Fin 2) → ℝ) {M : ℝ}, 0 ≤ M → Measurable φ →
         (∀ x, |φ x| ≤ M) → ∀ (n : ℕ) (x : UnitAddTorus (Fin 2)),
           |(periodOp2D v σ N τ)^[n] φ x - ∫ y, φ y ∂volume| ≤ C * M * Real.exp (-ρ * n)) ∧
      (∀ (φ : UnitAddTorus (Fin 2) → ℝ) (_ : Measurable φ) (M : ℝ) (_ : ∀ x, |φ x| ≤ M),
        periodOp2D v σ N τ φ = φ ↔ ∃ c : ℝ, φ = fun _ ↦ c) ∧
      IsCompactOperator (periodOp2DCLM v σ hN τ) ∧
      LinearMap.ker (ContinuousLinearMap.id ℝ C(UnitAddTorus (Fin 2), ℝ) -
          periodOp2DCLM v σ hN τ :
          C(UnitAddTorus (Fin 2), ℝ) →ₗ[ℝ] C(UnitAddTorus (Fin 2), ℝ)) =
        Submodule.span ℝ {(1 : C(UnitAddTorus (Fin 2), ℝ))} ∧
      Module.finrank ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ C(UnitAddTorus (Fin 2), ℝ) -
          periodOp2DCLM v σ hN τ :
          C(UnitAddTorus (Fin 2), ℝ) →ₗ[ℝ] C(UnitAddTorus (Fin 2), ℝ))) = 1 := by
  obtain ⟨hδ_pos, hδ_lt, hdoeb⟩ := periodKernel2D_isDoeblinMinorized v hσ hN τ
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ))
  set C : ℝ := 2 / (1 - δ)
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hρ_pos : 0 < ρ := Real.log_pos (one_lt_one_div h1δ_pos (by linarith))
  have hC_pos : 0 < C := div_pos zero_lt_two h1δ_pos
  have hC_ge_two : 2 ≤ C := by rw [le_div_iff₀ h1δ_pos]; nlinarith
  have huniq : ∃! πₘ : Measure (UnitAddTorus (Fin 2)),
      IsProbabilityMeasure πₘ ∧ (periodKernel2D v σ N τ).Invariant πₘ ∧ πₘ = volume := by
    refine ⟨volume, ⟨inferInstance, periodKernel2D_invariant_volume v σ N τ, rfl⟩,
      fun π' ⟨_, _, hvol⟩ ↦ hvol⟩
  have hmix : ∀ (φ : UnitAddTorus (Fin 2) → ℝ) {M : ℝ}, 0 ≤ M → Measurable φ →
      (∀ x, |φ x| ≤ M) → ∀ (n : ℕ) (x : UnitAddTorus (Fin 2)),
        |(periodOp2D v σ N τ)^[n] φ x - ∫ y, φ y ∂volume| ≤ C * M * Real.exp (-ρ * n) := by
    intro φ M hM hφm hφb n x
    have hpow : ((periodKernel2D v σ N τ ^ n :
        Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))) x) =
        (periodKernel2D v σ N τ ^ n) ∘ₘ Measure.dirac x :=
      (Measure.dirac_bind (periodKernel2D v σ N τ ^ n).measurable x).symm
    have htv : tvDist ((periodKernel2D v σ N τ ^ n) x) volume ≤ 2 * (1 - δ) ^ n := by
      have h1 := hdoeb.tvDist_pow_comp_invariant_le (μ := Measure.dirac x)
        (periodKernel2D_invariant_volume v σ N τ) n
      rw [← hpow] at h1
      have htv2 : tvDist (Measure.dirac x) volume ≤ 2 :=
        tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
      exact h1.trans ((mul_le_mul_of_nonneg_left htv2 (pow_nonneg h1δ_pos.le n)).trans_eq
        (mul_comm _ 2))
    have hexp_eq : Real.exp (-ρ * n) = (1 - δ) ^ n := by
      have hlog : -ρ = Real.log (1 - δ) := by simp only [ρ, one_div, Real.log_inv, neg_neg]
      rw [show -ρ * n = (n : ℝ) * (-ρ) by ring, Real.exp_nat_mul, hlog, Real.exp_log h1δ_pos]
    rw [periodOp2D_iterate_eq_pow v σ N τ hφm hφb n x]
    calc |∫ y, φ y ∂((periodKernel2D v σ N τ ^ n) x) - ∫ y, φ y ∂volume|
        ≤ M * tvDist ((periodKernel2D v σ N τ ^ n) x) volume :=
          abs_integral_sub_le_mul_tvDist hM hφm hφb
      _ ≤ M * (2 * (1 - δ) ^ n) := mul_le_mul_of_nonneg_left htv hM
      _ = 2 * M * Real.exp (-ρ * n) := by rw [hexp_eq]; ring
      _ ≤ C * M * Real.exp (-ρ * n) := by gcongr
  have hker_borel : ∀ (φ : UnitAddTorus (Fin 2) → ℝ) (_ : Measurable φ) (M : ℝ)
      (_ : ∀ x, |φ x| ≤ M), periodOp2D v σ N τ φ = φ ↔ ∃ c : ℝ, φ = fun _ ↦ c := by
    intro φ hφm M hφb
    constructor
    · intro hfix
      have hit : ∀ n : ℕ, (periodOp2D v σ N τ)^[n] φ = φ := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
      have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hφb 0)
      refine ⟨∫ y, φ y ∂volume, funext fun x ↦ ?_⟩
      have hle : ∀ n : ℕ, |φ x - ∫ y, φ y ∂volume| ≤ C * M * Real.exp (-ρ * n) := fun n ↦ by
        simpa only [hit n] using hmix φ hM0 hφm hφb n x
      have htend : Tendsto (fun n : ℕ ↦ C * M * Real.exp (-ρ * n)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (n : ℝ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
            (neg_lt_zero.mpr hρ_pos) tendsto_natCast_atTop_atTop)
        simpa only [mul_zero] using h1.const_mul (C * M)
      have hzero : |φ x - ∫ y, φ y ∂volume| ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hle)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
    · rintro ⟨c, rfl⟩
      ext x
      rw [periodOp2D_apply, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
  have hker_clm : LinearMap.ker (ContinuousLinearMap.id ℝ C(UnitAddTorus (Fin 2), ℝ) -
      periodOp2DCLM v σ hN τ : C(UnitAddTorus (Fin 2), ℝ) →ₗ[ℝ] C(UnitAddTorus (Fin 2), ℝ)) =
      Submodule.span ℝ {(1 : C(UnitAddTorus (Fin 2), ℝ))} := by
    apply le_antisymm
    · intro ψ hψ
      rw [LinearMap.mem_ker] at hψ
      change (ContinuousLinearMap.id ℝ C(UnitAddTorus (Fin 2), ℝ) -
        periodOp2DCLM v σ hN τ) ψ = 0 at hψ
      rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hψ
      have hfix : periodOp2D v σ N τ ψ = ψ := by
        ext x
        rw [← periodOp2DCLM_apply v hσ hN τ ψ x, ← hψ]
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn ψ.continuous.continuousOn
      obtain ⟨c, hc⟩ := (hker_borel ψ ψ.continuous.measurable M (fun x ↦ hM x (mem_univ x))).mp hfix
      have hψ_eq : ψ = c • (1 : C(UnitAddTorus (Fin 2), ℝ)) := by
        ext x
        have hx := congrFun hc x
        simpa [smul_eq_mul] using hx
      rw [hψ_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change (ContinuousLinearMap.id ℝ C(UnitAddTorus (Fin 2), ℝ) -
        periodOp2DCLM v σ hN τ) 1 = 0
      rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
      ext x
      rw [periodOp2DCLM_apply v hσ hN τ 1 x, periodOp2D_apply]
      simp
  have h1_ne : (1 : C(UnitAddTorus (Fin 2), ℝ)) ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C(UnitAddTorus (Fin 2), ℝ) ↦ f 0) h0
    norm_num at hval
  have hfin : Module.finrank ℝ (LinearMap.ker (ContinuousLinearMap.id ℝ
      C(UnitAddTorus (Fin 2), ℝ) - periodOp2DCLM v σ hN τ :
      C(UnitAddTorus (Fin 2), ℝ) →ₗ[ℝ] C(UnitAddTorus (Fin 2), ℝ))) = 1 := by
    rw [hker_clm, finrank_span_singleton h1_ne]
  exact ⟨huniq, ⟨hρ_pos, hC_pos, hmix⟩, hker_borel,
    isCompactOperator_periodOp2DCLM v σ hN τ, hker_clm, hfin⟩

end Lemma4_1_Kernel

/-! ### 3. Theorem 4.3 (`thm:main-per`): Space-Time Periodic Ergodicity -/

section Theorem4_1_MainPer

/-- **Theorem 4.3(a) (`thm:main-per`)**: uniform-in-`(φ, τ)` geometric convergence of
`(I_{Δt}^N)^n φ(τ, x)` to the spatial average `∫ y, φ(τ, y) dy` at time step `Δt = 1 / N`. -/
theorem theorem_4_1_a (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N) :
    let δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
    let ρ : ℝ := Real.log (1 / (1 - δ))
    let C : ℝ := 2 / (1 - δ)
    0 < ρ ∧ 0 < C ∧
    ∀ (φ : SpaceTimeTorus 2 → ℝ) {M : ℝ}, 0 ≤ M → StronglyMeasurable φ →
      (∀ p, |φ p| ≤ M) → ∀ (n : ℕ) (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)),
        |(flowOp2D v σ (1 / (N : ℝ)))^[N * n] φ (τ, x) - ∫ y, φ (τ, y) ∂volume| ≤
          C * M * Real.exp (-ρ * n) := by
  dsimp only
  obtain ⟨hρ_pos, hC_pos, _⟩ := (lemma_4_1 v hσ hN 0).2.1
  refine ⟨hρ_pos, hC_pos, fun φ {M} hM hφm hφb n τ x ↦ ?_⟩
  rw [flowOp2D_pow_N_iterate_eq_periodOp2D v σ hN hφm hφb n τ x]
  have hslice_m : Measurable (fun y : UnitAddTorus (Fin 2) ↦ φ (τ, y)) :=
    hφm.measurable.comp (measurable_const.prodMk measurable_id)
  exact (lemma_4_1 v hσ hN τ).2.1.2.2 (fun y ↦ φ (τ, y)) hM hslice_m (fun y ↦ hφb (τ, y)) n x

/-- **Theorem 4.3(b) (`thm:main-per`)**: for any bounded measurable `φ : SpaceTimeTorus 2 → ℝ`
with `∫ y, φ (τ, y) dy = 0`, the cumulative expectations
`∑_{i=1}^n 𝔼[φ(τ, X^{Nτ + i}) | X^{Nτ} = x]` are absolutely summable, uniformly bounded in `n`,
and converge to a finite limit as `n → ∞`. -/
theorem theorem_4_1_b (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {φ : SpaceTimeTorus 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hφm : StronglyMeasurable φ)
    (hφb : ∀ p, |φ p| ≤ M) (τ : UnitAddCircle) (hmean : ∫ y, φ (τ, y) ∂volume = 0)
    (x : UnitAddTorus (Fin 2)) :
    Summable (fun i : ℕ ↦ |∫ y, φ (τ, y) ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)|) ∧
    Summable (fun i : ℕ ↦ ∫ y, φ (τ, y) ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)) ∧
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦
        ∑ i ∈ Finset.Ico 1 (n + 1),
          ∫ y, φ (τ, y) ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)) atTop (𝓝 L) := by
  obtain ⟨hρ_pos, hC_pos, hmix⟩ := multiStepKernel2D_mixing_decay v hσ hN
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  have hslice_m : Measurable (fun y : UnitAddTorus (Fin 2) ↦ φ (τ, y)) :=
    hφm.measurable.comp (measurable_const.prodMk measurable_id)
  have hgeom : Summable (fun i : ℕ ↦ C * M * Real.exp (-ρ * i)) := by
    have hr_norm : ‖Real.exp (-ρ)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr hρ_pos
    have hpow : Summable (fun i : ℕ ↦ (Real.exp (-ρ)) ^ i) :=
      summable_geometric_of_norm_lt_one hr_norm
    simpa only [← Real.exp_nat_mul, mul_comm _ (-ρ)] using hpow.mul_left (C * M)
  have hle : ∀ i : ℕ, |∫ y, φ (τ, y) ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)| ≤
      C * M * Real.exp (-ρ * i) := fun i ↦
    hmix hM hslice_m (fun y ↦ hφb (τ, y)) hmean τ i x
  have habs : Summable (fun i : ℕ ↦
      |∫ y, φ (τ, y) ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hgeom
  have hsum : Summable (fun i : ℕ ↦
      ∫ y, φ (τ, y) ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)) :=
    habs.of_abs
  refine ⟨habs, hsum, ?_⟩
  set f : ℕ → ℝ := fun i ↦ ∫ y, φ (τ, y) ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)
  refine ⟨(∑' i : ℕ, f i) - f 0, ?_⟩
  have htend := hsum.hasSum.tendsto_sum_nat
  have hsub : ∀ n : ℕ, ∑ i ∈ Finset.Ico 1 (n + 1), f i = (∑ i ∈ Finset.range (n + 1), f i) - f 0 :=
    fun n ↦ by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n) f]
      ring
  simp_rw [hsub]
  exact (htend.comp (tendsto_add_atTop_nat 1)).sub_const (f 0)

/-- **Theorem 4.3(c) (`thm:main-per`)**: on bounded measurable functions on `SpaceTimeTorus 2`,
the kernel space of `I - I_{Δt}^N` consists precisely of space-independent time-periodic functions
`w (τ, x) = c τ`. -/
theorem theorem_4_1_c (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {w : SpaceTimeTorus 2 → ℝ} (hwm : StronglyMeasurable w) {M : ℝ} (hwb : ∀ p, |w p| ≤ M) :
    (flowOp2D v σ (1 / (N : ℝ)))^[N] w = w ↔
      ∃ c : UnitAddCircle → ℝ,
        Measurable c ∧ (∀ τ, |c τ| ≤ M) ∧ ∀ τ x, w (τ, x) = c τ := by
  constructor
  · intro hfix
    have hM0 : 0 ≤ M := (abs_nonneg (w (0, 0))).trans (hwb (0, 0))
    refine ⟨fun τ ↦ w (τ, 0),
      hwm.measurable.comp (measurable_id.prodMk measurable_const),
      fun τ ↦ hwb (τ, 0), fun τ x ↦ ?_⟩
    have hslice_fix : periodOp2D v σ N τ (fun y ↦ w (τ, y)) = fun y ↦ w (τ, y) := by
      ext y
      have hy := congrFun hfix (τ, y)
      rw [flowOp2D_pow_N_eq_periodOp2D v σ hN hwm hwb τ y] at hy
      exact hy
    have hslice_m : Measurable (fun y : UnitAddTorus (Fin 2) ↦ w (τ, y)) :=
      hwm.measurable.comp (measurable_const.prodMk measurable_id)
    obtain ⟨c, hc⟩ := ((lemma_4_1 v hσ hN τ).2.2.1 (fun y ↦ w (τ, y)) hslice_m M
      (fun y ↦ hwb (τ, y))).mp hslice_fix
    exact (congrFun hc x).trans (congrFun hc 0).symm
  · rintro ⟨c, -, -, hwc⟩
    ext ⟨τ, x⟩
    rw [flowOp2D_pow_N_eq_periodOp2D v σ hN hwm hwb τ x, periodOp2D_apply]
    simp_rw [hwc]
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- Combined statement of **Theorem 4.3 (`thm:main-per`)**, parts `(a)`, `(b)`, and `(c)`. -/
theorem theorem_4_1 (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N) :
    (∃ C > 0, ∃ ρ > 0,
      ∀ (φ : SpaceTimeTorus 2 → ℝ) {M : ℝ}, 0 ≤ M → StronglyMeasurable φ →
        (∀ p, |φ p| ≤ M) → ∀ (n : ℕ) (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)),
          |(flowOp2D v σ (1 / (N : ℝ)))^[N * n] φ (τ, x) - ∫ y, φ (τ, y) ∂volume| ≤
            C * M * Real.exp (-ρ * n)) ∧
    (∀ (φ : SpaceTimeTorus 2 → ℝ) {M : ℝ}, 0 ≤ M → StronglyMeasurable φ →
      (∀ p, |φ p| ≤ M) → ∀ (τ : UnitAddCircle), (∫ y, φ (τ, y) ∂volume = 0) →
        ∀ x : UnitAddTorus (Fin 2),
          ∃ L : ℝ, Tendsto (fun n : ℕ ↦
            ∑ i ∈ Finset.Ico 1 (n + 1),
              ∫ y, φ (τ, y) ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)) atTop (𝓝 L)) ∧
    (∀ (w : SpaceTimeTorus 2 → ℝ), StronglyMeasurable w → ∀ (M : ℝ), (∀ p, |w p| ≤ M) →
      ((flowOp2D v σ (1 / (N : ℝ)))^[N] w = w ↔
        ∃ c : UnitAddCircle → ℝ,
          Measurable c ∧ (∀ τ, |c τ| ≤ M) ∧ ∀ τ x, w (τ, x) = c τ)) := by
  obtain ⟨hρ_pos, hC_pos, hmix⟩ := theorem_4_1_a v hσ hN
  refine ⟨⟨_, hC_pos, _, hρ_pos, hmix⟩,
    fun φ {M} hM hφm hφb τ hmean x ↦ (theorem_4_1_b v hσ hN hM hφm hφb τ hmean x).2.2,
    fun w hwm M hwb ↦ theorem_4_1_c v hσ hN hwm (M := M) hwb⟩

end Theorem4_1_MainPer

end Papers.arxiv_2106_00953
