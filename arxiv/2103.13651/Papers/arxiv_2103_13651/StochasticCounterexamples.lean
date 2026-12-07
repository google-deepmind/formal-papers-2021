module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic, "An inexact restoration-nonsmooth algorithm
with variable accuracy for stochastic nonsmooth convex optimization problems in machine learning
and stochastic linear complementarity problems", arXiv:2103.13651 (v6),
https://arxiv.org/abs/2103.13651. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2103_13651.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2103_13651.Complexity

/-!
# Stochastic i.i.d. SAA Counterexamples to Literal Theorem 3.4

Provides two full stochastic counterexamples to the literal statement and optional-stopping step of
Theorem 3.4 (`oktobar_NKNKJTO_clean.tex`, lines 443–473) under the complete standing assumptions
of `arXiv:2103.13651v6` (Assumptions A1–A5, Steps S0–S4 of Algorithm 1 `IR-NS`, genuine i.i.d.
Sample Average Approximation, and exact conditional unbiasedness eq. (2.6) with respect to the
natural iterate filtration `ℱ k = σ(x_0, ..., x_k)`):

1. **`Papers.arxiv_2103_13651.stochastic_fixed_kBar_theorem34_counterexample`**:
   refutes the literal fixed-index bound `E[f(x_{kBar}) - f^*] ≤ ε` at
   `kBar = complexityBound R tBar (f(x_0)) f^* η αBar ε`. On `E = EuclideanSpace ℝ (Fin 1)` with
   `F(x, ξ) = (1/2) (x_0 - s(ξ))^2` under the uniform probability measure on `Ξ = Fin 2`
   (`s(0) = -1`, `s(1) = 1`), `f(x) = (1/2) x_0^2 + 1/2` has global minimizer `x^* = 0`
   (`f^* = 1/2`). Using the exact size-1 random sample `ω ~ P` at iteration `kBar` (after a
   Step S3 sample-size reduction allowed by eq. (2.3)) and the exact size-2 finite sum otherwise,
   all hypotheses A1–A5, Steps S0–S4, eq. (2.6), and `∑' k, t_k ≤ tBar` hold, yet
   `E[f(x_{kBar}) - f^*] = 1/8 > 1/16 = ε`.
2. **`Papers.arxiv_2103_13651.stochastic_optional_stopping_theorem34_counterexample`**:
   refutes `E[f(x_{kStop}) - f^*] ≤ ε` even at the random first hitting time
   `kStop ω := Nat.find (‖(run ω).gBar k‖ ≤ ε / R)` (lines 455 and 471–472 of
   `oktobar_NKNKJTO_clean.tex`), thereby proving that stopping-sample unbiasedness
   (`hunbiased_stop`) genuinely fails under i.i.d. SAA and eq. (2.6) alone. On
   `E = EuclideanSpace ℝ (Fin 1)` with `F(x, ξ) = (1/2) (x_0 - b(ξ))^2` (`b(0) = 0`, `b(1) = 1`)
   and independent draws `(ω.1, ω.2)` on `Ω = Fin 2 × Fin 2` under the product measure `P × P`
   (size-2 i.i.d. SAA at `k = 0`, exact full objective for `k ≥ 1`), all hypotheses A1–A5,
   Steps S0–S4, eq. (2.6), and `∑' k, t_k ≤ tBar` hold, the empirical stopping suboptimality
   satisfies `E[f_{N_{kStop+1}}(x_{kStop}) - f_{N_{kStop+1}}(x^*)] ≤ ε`, yet
   `E[f(x_{kStop}) - f^*] ≥ 1/32 > 1/64 = ε`.

## Main declarations

* `Papers.arxiv_2103_13651.stochastic_fixed_kBar_theorem34_counterexample`
* `Papers.arxiv_2103_13651.stochastic_optional_stopping_theorem34_counterexample`

## Source correspondence

* `oktobar_NKNKJTO_clean.tex` (`arXiv:2103.13651v6`):
  - `Theorem 3.4` (lines 443–473):
    `Papers.arxiv_2103_13651.stochastic_fixed_kBar_theorem34_counterexample`,
    `Papers.arxiv_2103_13651.stochastic_optional_stopping_theorem34_counterexample`.
-/

public section

open Filter MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2103_13651

section Helpers

private noncomputable def e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

private lemma e0_apply : e0 0 = 1 := rfl

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : inner ℝ u v = u 0 * v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]
  ring

private lemma norm_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  have hsq : ‖u‖ ^ 2 = |u 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  nlinarith [norm_nonneg u, abs_nonneg (u 0)]

private lemma norm_smul_e0 (a : ℝ) : ‖a • e0‖ = |a| := by
  rw [norm_fin1]
  simp [e0_apply]

private lemma dist_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : dist u v = |u 0 - v 0| := by
  rw [dist_eq_norm, norm_fin1]
  simp

private lemma convexOn_half_sq_sub_add (c d : ℝ) :
    ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z 0 - c) ^ 2 + d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change (1 / 2 : ℝ) * (a * x 0 + b * y 0 - c) ^ 2 + d ≤
    a * ((1 / 2 : ℝ) * (x 0 - c) ^ 2 + d) + b * ((1 / 2 : ℝ) * (y 0 - c) ^ 2 + d)
  have hlin : a * x 0 + b * y 0 - c = a * (x 0 - c) + b * (y 0 - c) := by
    have : c = (a + b) * c := by rw [hab, one_mul]
    linarith
  have hd : d = a * d + b * d := by
    have : (1 : ℝ) * d = (a + b) * d := by rw [hab]
    linarith
  rw [hlin]
  have hid : (a * (x 0 - c) + b * (y 0 - c)) ^ 2 -
      (a * (x 0 - c) ^ 2 + b * (y 0 - c) ^ 2) =
      -(a * b * ((x 0 - c) - (y 0 - c)) ^ 2) := by
    have : a * (x 0 - c) ^ 2 + b * (y 0 - c) ^ 2 =
        (a + b) * (a * (x 0 - c) ^ 2 + b * (y 0 - c) ^ 2) := by rw [hab, one_mul]
    nlinarith
  nlinarith [mul_nonneg ha hb, sq_nonneg ((x 0 - c) - (y 0 - c))]

private lemma subdifferential_half_sq_sub_add (c d : ℝ) (x g : EuclideanSpace ℝ (Fin 1)) :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun z ↦ (((1 / 2 : ℝ) * (z 0 - c) ^ 2 + d : ℝ) : EReal)) x ↔
      g = (x 0 - c) • e0 := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro hg
    let v : EuclideanSpace ℝ (Fin 1) := (g 0 - (x 0 - c)) • e0
    have h1 := hg (x + v)
    simp only [innerₗ_apply_apply, add_sub_cancel_left] at h1
    rw [inner_fin1] at h1
    have hv0 : v 0 = g 0 - (x 0 - c) := by simp [v, e0_apply]
    have hxadd : (x + v) 0 = x 0 + (g 0 - (x 0 - c)) := by simp [hv0]
    rw [hxadd, hv0] at h1
    have hdiff : g 0 - (x 0 - c) = 0 := by nlinarith [sq_nonneg (g 0 - (x 0 - c))]
    ext i
    fin_cases i
    simp [e0_apply]
    linarith
  · rintro rfl y
    simp only [innerₗ_apply_apply]
    rw [inner_fin1]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, mul_one]
    nlinarith [sq_nonneg (y 0 - x 0)]

private lemma finiteSumInfeasibility_props {Nmax : ℕ} (hNmax : 0 < Nmax) :
    (∀ N : ℕ, 0 ≤ finiteSumInfeasibility Nmax N) ∧
    Antitone (finiteSumInfeasibility Nmax) ∧
    Tendsto (finiteSumInfeasibility Nmax) atTop (𝓝 0) := by
  have hNmax_pos : (0 : ℝ) < Nmax := Nat.cast_pos.2 hNmax
  refine ⟨fun N ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · rw [finiteSumInfeasibility_apply]
    split_ifs <;> positivity
  · simp only [finiteSumInfeasibility_apply]
    split_ifs with hb ha ha
    · refine div_le_div_of_nonneg_right ?_ hNmax_pos.le
      exact_mod_cast Nat.sub_le_sub_left hab Nmax
    · omega
    · positivity
    · exact le_rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop Nmax] with N hN
    rw [finiteSumInfeasibility_apply]
    split_ifs with hle
    · have heq : N = Nmax := le_antisymm hle hN
      simp [heq]
    · rfl

private lemma isProbabilityMeasure_unifFin2 :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 2))) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma unifFin2_real_singleton (i : Fin 2) :
    ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 2))).real {i} = 1 / 2 := by
  rw [Measure.real, smul_apply, smul_eq_mul,
    Measure.count_apply (measurableSet_singleton i), Set.encard_singleton]
  simp

private lemma integral_unifFin2 (g : Fin 2 → ℝ) :
    ∫ i, g i ∂((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 2))) =
      (1 / 2 : ℝ) * (g 0 + g 1) := by
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 2))) :=
    isProbabilityMeasure_unifFin2
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [unifFin2_real_singleton, smul_eq_mul]
  ring

private lemma diam_closedBall_fin1 (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (Metric.closedBall c r) = 2 * r := by
  refine le_antisymm (Metric.diam_closedBall hr) ?_
  have h1 : c + r • e0 ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_e0, abs_of_nonneg hr]
  have h2 : c - r • e0 ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul_e0,
      abs_of_nonneg hr]
  calc 2 * r = dist (c + r • e0) (c - r • e0) := by
        rw [dist_fin1]
        have hval : (c + r • e0) 0 - (c - r • e0) 0 = 2 * r := by
          change (c 0 + r * e0 0) - (c 0 - r * e0 0) = 2 * r
          simp only [e0_apply, mul_one]; ring
        rw [hval, abs_of_nonneg (by linarith)]
    _ ≤ Metric.diam (Metric.closedBall c r) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_closedBall h1 h2

private lemma isBounded_sublevel_half_sq_sub_add (c d level : ℝ) :
    Bornology.IsBounded
      {z : EuclideanSpace ℝ (Fin 1) | (1 / 2 : ℝ) * (z 0 - c) ^ 2 + d ≤ level} := by
  refine (Metric.isBounded_iff_subset_closedBall (c • e0)).2
    ⟨max 0 (|2 * (level - d)| + 1), fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_fin1]
  have hc0 : (c • e0) 0 = c := by change c * e0 0 = c; simp [e0_apply]
  rw [hc0]
  have hz' : (1 / 2 : ℝ) * (z 0 - c) ^ 2 + d ≤ level := hz
  have hsq : |z 0 - c| ^ 2 ≤ 2 * (level - d) := by rw [sq_abs]; linarith
  have hle : |z 0 - c| ≤ |2 * (level - d)| + 1 := by
    by_cases h1 : |z 0 - c| ≤ 1
    · linarith [abs_nonneg (2 * (level - d))]
    · push Not at h1
      have h2 : |z 0 - c| ≤ |z 0 - c| ^ 2 := by nlinarith
      linarith [le_abs_self (2 * (level - d))]
  exact hle.trans (le_max_right _ _)

private lemma condExp_bot_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ) :
    μ[g | (⊥ : MeasurableSpace Ω)] =ᵐ[μ] fun _ ↦ ∫ ω, g ω ∂μ := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le hg
    (fun s _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_const.aestronglyMeasurable)).symm
  rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
  · simp
  · simp [Measure.restrict_univ, integral_const, Measure.real, measure_univ]

private lemma naturalFiltration_eq_bot {Ω E : Type*} [MeasurableSpace E]
    {x : ℕ → Ω → E} {k : ℕ} (hconst : ∀ j ≤ k, ∃ c : E, ∀ ω : Ω, x j ω = c) :
    (⨆ j ≤ k, MeasurableSpace.comap (x j) inferInstance : MeasurableSpace Ω) = ⊥ := by
  apply le_antisymm _ bot_le
  refine iSup₂_le fun j hj ↦ ?_
  obtain ⟨c, hc⟩ := hconst j hj
  have hfun : x j = fun _ ↦ c := funext hc
  rw [hfun]
  rintro s ⟨t, _, rfl⟩
  by_cases hct : c ∈ t
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' t = Set.univ := by ext _; simp [hct]
    rw [hpre]
    exact @MeasurableSet.univ Ω ⊥
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' t = ∅ := by ext _; simp [hct]
    rw [hpre]
    exact @MeasurableSet.empty Ω ⊥

private lemma condExp_natural_self {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Finite Ω] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : ℕ → Ω → E} {f : E → ℝ} (hf : Continuous f)
    (k : ℕ) :
    let m : MeasurableSpace Ω := ⨆ j ≤ k, MeasurableSpace.comap (x j) inferInstance
    μ[fun ω ↦ f (x k ω) | m] =ᵐ[μ] fun ω ↦ f (x k ω) := by
  intro m
  have hm_le : m ≤ mΩ := fun s _ ↦ @MeasurableSet.of_discrete Ω mΩ _ s
  have hxk_meas : Measurable[m] (x k) :=
    Measurable.mono (Measurable.of_comap_le le_rfl) (le_iSup₂_of_le k le_rfl le_rfl) le_rfl
  have hfx_meas : StronglyMeasurable[m] (fun ω ↦ f (x k ω)) :=
    (hf.measurable.comp hxk_meas).stronglyMeasurable
  exact Filter.EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable hm_le hfx_meas Integrable.of_finite)

end Helpers

section StochasticFixedIndexCounterexample

/-- **Full stochastic i.i.d. SAA counterexample to the literal fixed-index claim of Theorem 3.4**:
under all standing hypotheses of Theorem 3.4 (`oktobar_NKNKJTO_clean.tex`, lines 443–473)—
Assumptions A1–A5, Steps S0–S4 (`IsIRNSTrajectory`), genuine SAA subsampling drawn from `prob.P`,
conditional unbiasedness eq. (2.6) with respect to the natural filtration
`ℱ k = ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance`, `α_k ≥ αBar > 0`, and
`∑' k, t_k ≤ tBar`—the literal fixed-index bound `E[f(x_{kBar}) - f^*] ≤ ε` fails strictly:
`ε = 1 / 16 < 1 / 8 = ∫ ω, (prob.objective ((run ω).x kBar) - prob.objective 0) ∂μ`. -/
theorem stochastic_fixed_kBar_theorem34_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let Ξ := Fin 2
    let Ω := Fin 2
    let P : Measure Ξ := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let μ : Measure Ω := P
    let s : Ξ → ℝ := fun i ↦ if i = 0 then -1 else 1
    let h : ℕ → ℝ := finiteSumInfeasibility 2
    let Dtilde : Set E := Metric.closedBall 0 3
    let ε : ℝ := 1 / 16
    let R : ℝ := 4
    let tBar : ℝ := 8
    let αBar : ℝ := 1 / 2
    let γ : ℝ := 1 / 4
    let m : ℝ := 1
    IsProbabilityMeasure μ ∧
    ∃ prob : StochasticOptProblem E Ξ,
      prob.F = (fun x i ↦ (1 / 2 : ℝ) * (x 0 - s i) ^ 2) ∧
      prob.P = P ∧
      prob.h = h ∧
      prob.lowerBound = 0 ∧
      let D : Set E := {x : E | prob.objective x ≤ 5 / 2}
      let kBar : ℕ :=
        complexityBound R tBar (prob.objective 0) (prob.objective 0) (γ * m ^ 2) αBar ε
      (∀ c : ℝ, Bornology.IsBounded {x : E | prob.objective x ≤ c}) ∧
      IsCompact D ∧ IsCompact Dtilde ∧ D ⊆ interior Dtilde ∧
      Metric.diam D = R ∧ (0 : E) ∈ D ∧ IsMinOn prob.objective Set.univ 0 ∧
      (∀ i : Ξ, Continuous (fun x ↦ prob.F x i) ∧ ConvexOn ℝ Set.univ (fun x ↦ prob.F x i) ∧
        ∀ x : E, 0 ≤ prob.F x i) ∧
      (∀ i : Ξ, prob.F 0 i ≤ 1 / 2) ∧
      (∃ κ : Ξ → ℝ, Integrable κ prob.P ∧ ∀ x ∈ Dtilde, ∀ i : Ξ, |prob.F x i| ≤ κ i) ∧
      ∃ run : Ω → IRNSRun E,
        let ℱ : ℕ → MeasurableSpace Ω := fun k ↦
          ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance
        (∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω)) ∧
        (∀ ω : Ω, (run ω).x 0 = 0 ∧ (run ω).γ = γ ∧ (run ω).m = m ∧ (run ω).M = 1) ∧
        (∀ (ω : Ω) (k : ℕ), (run ω).p k = -(run ω).gBar k) ∧
        (∀ (ω : Ω) (k : ℕ), (run ω).x k ∈ D ∧ αBar ≤ (run ω).α k) ∧
        (∀ ω : Ω, (run ω).N kBar = 1 ∧
          (run ω).fIter kBar = saaObjective prob.F (fun _ ↦ ω) 1 ∧
          Measure.map (id : Ω → Ξ) μ = prob.P) ∧
        (∀ (ω : Ω) (k : ℕ), k ≠ kBar → (run ω).N k = 2 ∧
          (run ω).fIter k = saaObjective prob.F (fun i ↦ if i = 0 then (0 : Ξ) else 1) 2) ∧
        (∀ (ω : Ω) (k : ℕ), (run ω).Ntilde k = 2 ∧
          (run ω).fTilde k = saaObjective prob.F (fun i ↦ if i = 0 then (0 : Ξ) else 1) 2) ∧
        (∀ k : ℕ,
          μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
            fun ω ↦ prob.objective ((run ω).x k)) ∧
        (∀ k : ℕ,
          μ[fun ω ↦ (run ω).fIter (k + 1) ((run ω).x k) | ℱ k] =ᵐ[μ]
            fun ω ↦ prob.objective ((run ω).x k)) ∧
        (∀ ω : Ω, Summable (fun k ↦ sublevelError prob.objective (run ω).fIter (run ω).fTilde
            Dtilde k) ∧
          ∑' k, sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k ≤ tBar) ∧
        ε < ∫ ω, (prob.objective ((run ω).x kBar) - prob.objective 0) ∂μ := by
  intro E Ξ Ω P μ s h Dtilde ε R tBar αBar γ m
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_unifFin2
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_unifFin2
  obtain ⟨hh_nn, hh_anti, hh_tend⟩ := finiteSumInfeasibility_props (by norm_num : 0 < 2)
  let prob : StochasticOptProblem E Ξ := {
    F := fun x i ↦ (1 / 2 : ℝ) * (x 0 - s i) ^ 2
    P := P
    prob := hP_prob
    lowerBound := 0
    convex_F := fun i ↦ by simpa only [add_zero] using convexOn_half_sq_sub_add (s i) 0
    bddBelow_F := fun x i ↦ by positivity
    integrable_F := fun _ ↦ Integrable.of_finite
    h := h
    h_nonneg := hh_nn
    h_anti := hh_anti
    h_tendsto := hh_tend
  }
  let D : Set E := {x : E | prob.objective x ≤ 5 / 2}
  let kBar : ℕ :=
    complexityBound R tBar (prob.objective 0) (prob.objective 0) (γ * m ^ 2) αBar ε
  have hobj_eq : ∀ z : E, prob.objective z = (1 / 2 : ℝ) * (z 0) ^ 2 + 1 / 2 := fun z ↦ by
    rw [StochasticOptProblem.objective_apply]
    dsimp [prob, P]
    rw [integral_unifFin2]
    simp [s]
    ring
  have hobj_fun : prob.objective = fun z : E ↦ (1 / 2 : ℝ) * (z 0) ^ 2 + 1 / 2 :=
    funext hobj_eq
  have hobj_conv : ConvexOn ℝ Set.univ prob.objective := by
    rw [hobj_fun]
    simpa only [sub_zero] using convexOn_half_sq_sub_add 0 (1 / 2)
  have hobj_cont : Continuous prob.objective :=
    continuousOn_univ.1 (hobj_conv.continuousOn isOpen_univ)
  have hA4 : ∀ c : ℝ, Bornology.IsBounded {x : E | prob.objective x ≤ c} := fun c ↦ by
    have hset : {x : E | prob.objective x ≤ c} =
        {x : E | (1 / 2 : ℝ) * (x 0 - 0) ^ 2 + 1 / 2 ≤ c} := by
      ext x; simp only [Set.mem_ofPred_eq, hobj_eq, sub_zero]
    rw [hset]
    exact isBounded_sublevel_half_sq_sub_add 0 (1 / 2) c
  have hD_eq : D = Metric.closedBall 0 2 := by
    ext x
    simp only [D, Set.mem_ofPred_eq, Metric.mem_closedBall, hobj_eq]
    rw [dist_fin1]
    simp only [PiLp.zero_apply, sub_zero]
    constructor
    · intro hx
      have hsq : |x 0| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (x 0)]
    · intro hx
      have hsq : |x 0| ^ 2 ≤ 2 ^ 2 := by nlinarith [abs_nonneg (x 0)]
      rw [sq_abs] at hsq
      linarith
  have hD_comp : IsCompact D := hD_eq ▸ isCompact_closedBall 0 2
  have hDtilde_comp : IsCompact Dtilde := isCompact_closedBall 0 3
  have hD_sub : D ⊆ interior Dtilde := by
    rw [hD_eq]
    intro x hx
    exact mem_interior.2 ⟨Metric.ball 0 3, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (by norm_num)⟩
  have hR_diam : Metric.diam D = R := by
    rw [hD_eq, diam_closedBall_fin1 0 (by norm_num)]
    norm_num [R]
  have h0_mem : (0 : E) ∈ D := by rw [hD_eq]; simp
  have h0_min : IsMinOn prob.objective Set.univ 0 := isMinOn_iff.2 fun z _ ↦ by
    rw [hobj_eq, hobj_eq]
    simp only [PiLp.zero_apply]
    nlinarith [sq_nonneg (z 0)]
  have hA1 : ∀ i : Ξ, Continuous (fun x ↦ prob.F x i) ∧
      ConvexOn ℝ Set.univ (fun x ↦ prob.F x i) ∧ ∀ x : E, 0 ≤ prob.F x i := fun i ↦
    ⟨continuousOn_univ.1 ((prob.convex_F i).continuousOn isOpen_univ),
      prob.convex_F i, fun x ↦ prob.bddBelow_F x i⟩
  have hC0 : ∀ i : Ξ, prob.F 0 i ≤ 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [prob, s]
  have hA5 : ∃ κ : Ξ → ℝ, Integrable κ prob.P ∧ ∀ x ∈ Dtilde, ∀ i : Ξ, |prob.F x i| ≤ κ i := by
    refine ⟨fun _ ↦ 8, Integrable.of_finite, fun x hx i ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_fin1] at hx
    simp only [PiLp.zero_apply, sub_zero] at hx
    have hsi : |s i| = 1 := by fin_cases i <;> norm_num [s]
    have hnn : 0 ≤ prob.F x i := (hA1 i).2.2 x
    rw [abs_of_nonneg hnn]
    dsimp [prob]
    have htr : |x 0 - s i| ≤ 4 := by
      calc |x 0 - s i| ≤ |x 0| + |s i| := abs_sub _ _
        _ ≤ 3 + 1 := by linarith
        _ = 4 := by norm_num
    have hsq : (x 0 - s i) ^ 2 ≤ 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x 0 - s i)]
    linarith
  have hkBar_ge2 : 2 ≤ kBar := by
    dsimp [kBar]
    rw [complexityBound_apply]
    have hle : (2 : ℝ) ≤ R ^ 2 * (tBar + prob.objective 0 - prob.objective 0) /
        (γ * m ^ 2 * αBar) * (ε ^ 2)⁻¹ := by
      dsimp [R, tBar, γ, m, αBar, ε]; norm_num
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hsaa1 : ∀ ω : Ω, saaObjective prob.F (fun _ ↦ ω) 1 = fun z : E ↦ prob.F z ω := fun ω ↦ by
    ext z; simp [saaObjective_apply]
  have hsaa2 : saaObjective prob.F (fun i ↦ if i = 0 then (0 : Ξ) else 1) 2 = prob.objective := by
    ext z
    rw [saaObjective_apply, hobj_eq]
    simp [Finset.sum_range_succ, prob, s]
    ring
  let xSeq : Ω → ℕ → E := fun ω k ↦
    if k < kBar then 0 else ((1 / 2 : ℝ) ^ (k - kBar + 1) * s ω) • e0
  let run : Ω → IRNSRun E := fun ω ↦ {
    x := xSeq ω
    N := fun k ↦ if k = kBar then 1 else 2
    Ntilde := fun _ ↦ 2
    θ := fun k ↦ if k ≤ kBar then 3 / 4 else 3 / 8
    α := fun _ ↦ 1 / 2
    p := fun k ↦ if k < kBar - 1 then 0 else if k = kBar - 1 then s ω • e0 else -(xSeq ω k)
    gBar := fun k ↦ if k < kBar - 1 then 0 else if k = kBar - 1 then (-s ω) • e0 else xSeq ω k
    fTilde := fun _ ↦ saaObjective prob.F (fun i ↦ if i = 0 then (0 : Ξ) else 1) 2
    fIter := fun k ↦
      if k = kBar then saaObjective prob.F (fun _ ↦ ω) 1
      else saaObjective prob.F (fun i ↦ if i = 0 then (0 : Ξ) else 1) 2
    r := 1 / 2
    β := 1
    γ := γ
    γBar := 2
    m := m
    M := 1
    lowerBound := 0
  }
  have hs_sq : ∀ ω : Ω, s ω ^ 2 = 1 := fun ω ↦ by fin_cases ω <;> norm_num [s]
  have hs_abs : ∀ ω : Ω, |s ω| = 1 := fun ω ↦ by fin_cases ω <;> norm_num [s]
  have hh1 : h 1 = 1 / 2 := by simp [h, finiteSumInfeasibility_apply]
  have hh2 : h 2 = 0 := by simp [h, finiteSumInfeasibility_apply]
  have hsub_obj : ∀ x g : E,
      g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (prob.objective z : EReal)) x ↔ g = x := by
    intro x g
    rw [hobj_fun]
    have h1 := subdifferential_half_sq_sub_add 0 (1 / 2) x g
    simp only [sub_zero] at h1
    rw [h1]
    constructor
    · rintro rfl; ext i; fin_cases i; simp [e0_apply]
    · rintro rfl; ext i; fin_cases i; simp [e0_apply]
  have hsub_F : ∀ (ω : Ω) (x g : E),
      g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (prob.F z ω : EReal)) x ↔
        g = (x 0 - s ω) • e0 := fun ω x g ↦ by
    simpa only [prob, add_zero] using subdifferential_half_sq_sub_add (s ω) 0 x g
  have hp_neg_g : ∀ (ω : Ω) (k : ℕ), (run ω).p k = -(run ω).gBar k := fun ω k ↦ by
    dsimp [run]
    split_ifs <;> simp
  have htraj : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω) := fun ω ↦ by
    have hxBar : xSeq ω kBar = ((1 / 2 : ℝ) * s ω) • e0 := by simp [xSeq]
    have hxBar_succ : xSeq ω (kBar + 1) = ((1 / 4 : ℝ) * s ω) • e0 := by
      simp [xSeq, show ¬ kBar + 1 < kBar by omega]
      ring_nf
    have hF_xBar : prob.F (xSeq ω kBar) ω = 1 / 8 := by
      rw [hxBar]
      dsimp [prob]
      rw [e0_apply]
      nlinarith [hs_sq ω]
    have hobj_xBar : prob.objective (xSeq ω kBar) = 5 / 8 := by
      rw [hxBar, hobj_eq]
      have h0 : (((1 / 2 : ℝ) * s ω) • e0) 0 = (1 / 2 : ℝ) * s ω := by
        change ((1 / 2 : ℝ) * s ω) * e0 0 = _; simp [e0_apply]
      rw [h0]
      nlinarith [hs_sq ω]
    have hobj_xBar_succ : prob.objective (xSeq ω (kBar + 1)) = 17 / 32 := by
      rw [hxBar_succ, hobj_eq]
      have h0 : (((1 / 4 : ℝ) * s ω) • e0) 0 = (1 / 4 : ℝ) * s ω := by
        change ((1 / 4 : ℝ) * s ω) * e0 0 = _; simp [e0_apply]
      rw [h0]
      nlinarith [hs_sq ω]
    have hobj_0 : prob.objective 0 = 1 / 2 := by rw [hobj_eq]; simp
    have hstep_pt_kBar : (0 : E) + (1 / 2 : ℝ) • (s ω • e0) = xSeq ω kBar := by
      rw [hxBar, zero_add, smul_smul]
    have hobj_half : ∀ z : E,
        prob.objective ((1 / 2 : ℝ) • z) - prob.objective z = -(3 / 8 : ℝ) * ‖z‖ ^ 2 := fun z ↦ by
      rw [hobj_eq, hobj_eq, norm_fin1, sq_abs]
      have hz0 : ((1 / 2 : ℝ) • z) 0 = (1 / 2 : ℝ) * z 0 := rfl
      rw [hz0]
      ring
    have hph : prob.h = h := rfl
    refine ⟨⟨by dsimp [run]; norm_num, by dsimp [run]; norm_num⟩,
      ⟨by norm_num, by norm_num⟩,
      by norm_num, by norm_num [γ], by norm_num, by norm_num [m], by norm_num [m],
      hh_nn, hh_anti, hh_tend,
      hobj_conv, fun z ↦ by rw [hobj_eq]; positivity,
      fun k ↦ by
        dsimp [run]; split_ifs
        · rw [hsaa1]; exact (hA1 ω).2.1
        · rw [hsaa2]; exact hobj_conv,
      fun k z ↦ by
        dsimp [run]; split_ifs
        · rw [hsaa1]; exact (hA1 ω).2.2 z
        · rw [hsaa2, hobj_eq]; positivity,
      fun _ ↦ by dsimp [run]; rw [hsaa2]; exact hobj_conv,
      fun _ z ↦ by dsimp [run]; rw [hsaa2, hobj_eq]; positivity,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp [run]
      rcases lt_trichotomy k (kBar - 1) with hlt | rfl | hgt
      · have h1 : k + 1 ≠ kBar := by omega
        have h2 : k < kBar := by omega
        simp only [hlt, h1, ↓reduceIte, hsaa2]
        rw [hsub_obj]
        simp [xSeq, h2]
      · have h1 : kBar - 1 + 1 = kBar := by omega
        have h2 : ¬ kBar - 1 < kBar - 1 := by omega
        have h3 : kBar - 1 < kBar := by omega
        simp only [h1, h2, ↓reduceIte, hsaa1]
        rw [hsub_F]
        simp [xSeq, h3]
      · have h1 : k + 1 ≠ kBar := by omega
        have h2 : ¬ k < kBar - 1 := by omega
        have h3 : k ≠ kBar - 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, hsaa2]
        exact (hsub_obj _ _).2 rfl
    · intro k
      dsimp [run]
      split_ifs <;> simp [m]
    · intro k
      dsimp [run]
      split_ifs <;> simp
    · intro k g hg
      dsimp [run] at hg ⊢
      rcases lt_trichotomy k (kBar - 1) with hlt | rfl | hgt
      · simp only [hlt, ↓reduceIte]; simp
      · have h1 : kBar - 1 + 1 = kBar := by omega
        have h2 : ¬ kBar - 1 < kBar - 1 := by omega
        have h3 : kBar - 1 < kBar := by omega
        simp only [h1, h2, ↓reduceIte, hsaa1] at hg ⊢
        simp only [xSeq, h3, ↓reduceIte] at hg
        rw [(hsub_F ω 0 g).1 hg, inner_fin1, norm_smul_e0]
        have h00 : (((0 : E) 0 - s ω) • e0) 0 = -s ω := by
          change ((0 : ℝ) - s ω) * e0 0 = -s ω; simp [e0_apply]
        have hs0 : (s ω • e0) 0 = s ω := by change s ω * e0 0 = s ω; simp [e0_apply]
        rw [h00, hs0, abs_neg, hs_abs]
        dsimp [m]
        nlinarith [hs_sq ω]
      · have h1 : k + 1 ≠ kBar := by omega
        have h2 : ¬ k < kBar - 1 := by omega
        have h3 : k ≠ kBar - 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, hsaa2] at hg ⊢
        rw [(hsub_obj _ g).1 hg, inner_neg_right, real_inner_self_eq_norm_sq]
        dsimp [m]
        nlinarith [sq_nonneg ‖xSeq ω k‖]
    · intro k; dsimp [run]; split_ifs <;> omega
    · intro k; dsimp only [run]; rw [hph, hh2]; split_ifs <;> simp [hh1, hh2]
    · intro k
      dsimp only [run]
      rw [hph]
      by_cases hk : k = kBar
      · subst hk
        simp only [↓reduceIte, hsaa1, hsaa2, hobj_xBar, hF_xBar, hh1]
        norm_num
      · simp only [hk, ↓reduceIte, sub_self, hh2]
        norm_num
    · intro k
      dsimp only [run]
      rw [hph]
      by_cases hk : k = kBar
      · subst hk
        have hnot : ¬ kBar + 1 ≤ kBar := by omega
        simp only [le_refl, hnot, ↓reduceIte, hsaa1, hsaa2, hobj_xBar, hF_xBar, hh1, hh2]
        norm_num
      · have hiff : k + 1 ≤ kBar ↔ k ≤ kBar := by omega
        simp only [hk, ↓reduceIte, sub_self, mul_zero, le_refl, hiff]
    · intro k; dsimp [run]; split_ifs <;> omega
    · intro k; dsimp [run]; exact ⟨by norm_num, by norm_num⟩
    · intro k
      dsimp [run]
      rcases lt_trichotomy k (kBar - 1) with hlt | rfl | hgt
      · have h1 : k + 1 ≠ kBar := by omega
        simp only [hlt, h1, ↓reduceIte, hsaa2]; simp
      · have h1 : kBar - 1 + 1 = kBar := by omega
        have h2 : ¬ kBar - 1 < kBar - 1 := by omega
        have h3 : kBar - 1 < kBar := by omega
        simp only [h1, h2, ↓reduceIte, hsaa1, hsaa2, xSeq, h3, hstep_pt_kBar]
        rw [hF_xBar, hobj_0, norm_smul_e0, hs_abs]
        dsimp [γ]; norm_num
      · have h1 : k + 1 ≠ kBar := by omega
        have h2 : ¬ k < kBar - 1 := by omega
        have h3 : k ≠ kBar - 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, hsaa2]
        have hpt : xSeq ω k + (1 / 2 : ℝ) • -xSeq ω k = (1 / 2 : ℝ) • xSeq ω k := by module
        rw [hpt, hobj_half, norm_neg]
        dsimp [γ]; nlinarith [sq_nonneg ‖xSeq ω k‖]
    · intro k
      dsimp only [run]
      rw [hph]
      by_cases hk : k = kBar - 1
      · subst hk
        have h1 : kBar - 1 + 1 = kBar := by omega
        have h2 : ¬ kBar - 1 < kBar - 1 := by omega
        simp only [h1, h2, ↓reduceIte, hh1, hh2]
        rw [norm_smul_e0, hs_abs]
        norm_num
      · have h1 : k + 1 ≠ kBar := by omega
        simp only [h1, ↓reduceIte, le_add_iff_nonneg_right]
        positivity
    · intro k
      dsimp only [run]
      rw [hph]
      rcases lt_trichotomy k (kBar - 1) with hlt | rfl | hgt
      · have h1 : k + 1 ≠ kBar := by omega
        have h2 : k ≠ kBar := by omega
        simp only [hlt, h1, h2, ↓reduceIte, smul_zero, add_zero, sub_self, mul_zero, le_refl]
      · have h1 : kBar - 1 + 1 = kBar := by omega
        have h2 : ¬ kBar - 1 < kBar - 1 := by omega
        have h3 : kBar - 1 ≠ kBar := by omega
        have h4 : kBar - 1 < kBar := by omega
        simp only [h1, h2, h3, le_refl, ↓reduceIte, hsaa1, hsaa2, hh1, hh2]
        rw [show xSeq ω (kBar - 1) = 0 by simp [xSeq, h4], hstep_pt_kBar, hF_xBar, hobj_0]
        norm_num
      · by_cases hk : k = kBar
        · subst hk
          have h1 : kBar + 1 ≠ kBar := by omega
          have h2 : ¬ kBar < kBar - 1 := by omega
          have h3 : kBar ≠ kBar - 1 := by omega
          have h4 : ¬ kBar + 1 ≤ kBar := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, hsaa1, hsaa2, hh1, hh2]
          have hpt : xSeq ω kBar + (1 / 2 : ℝ) • -xSeq ω kBar = xSeq ω (kBar + 1) := by
            rw [hxBar, hxBar_succ]
            ext i; fin_cases i
            change ((1 / 2 : ℝ) * s ω) * e0 0 + (1 / 2 : ℝ) * -(((1 / 2 : ℝ) * s ω) * e0 0) =
              ((1 / 4 : ℝ) * s ω) * e0 0
            simp only [e0_apply]; ring
          rw [hpt, hobj_xBar_succ, hF_xBar]
          norm_num
        · have h1 : k + 1 ≠ kBar := by omega
          have h2 : ¬ k < kBar - 1 := by omega
          have h3 : k ≠ kBar - 1 := by omega
          have h4 : ¬ k + 1 ≤ kBar := by omega
          simp only [h1, h2, h3, h4, hk, ↓reduceIte, hsaa2, hh2]
          have hpt : xSeq ω k + (1 / 2 : ℝ) • -xSeq ω k = (1 / 2 : ℝ) • xSeq ω k := by module
          rw [hpt]
          have hdec := hobj_half (xSeq ω k)
          nlinarith [sq_nonneg ‖xSeq ω k‖]
    · intro k
      dsimp [run]
      rcases lt_trichotomy k (kBar - 1) with hlt | rfl | hgt
      · have h1 : k + 1 < kBar := by omega
        have h2 : k < kBar := by omega
        simp only [hlt, ↓reduceIte, xSeq, h1, h2]; simp
      · have h1 : ¬ kBar - 1 < kBar - 1 := by omega
        have h2 : kBar - 1 + 1 = kBar := by omega
        have h3 : kBar - 1 < kBar := by omega
        simp only [h1, ↓reduceIte]
        rw [h2, show xSeq ω (kBar - 1) = 0 by simp [xSeq, h3], hstep_pt_kBar]
      · have h1 : ¬ k < kBar - 1 := by omega
        have h2 : k ≠ kBar - 1 := by omega
        have h3 : ¬ k + 1 < kBar := by omega
        have h4 : ¬ k < kBar := by omega
        simp only [h1, h2, ↓reduceIte]
        simp only [xSeq, h3, h4, ↓reduceIte]
        rw [show k + 1 - kBar + 1 = (k - kBar + 1) + 1 by omega, pow_succ']
        ext i; fin_cases i
        change (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - kBar + 1) * s ω * e0 0 =
          (1 / 2 : ℝ) ^ (k - kBar + 1) * s ω * e0 0 +
            (1 / 2 : ℝ) * -((1 / 2 : ℝ) ^ (k - kBar + 1) * s ω * e0 0)
        simp only [e0_apply]; ring
  have hx_in_D : ∀ (ω : Ω) (k : ℕ), (run ω).x k ∈ D := fun ω k ↦ by
    rw [hD_eq, Metric.mem_closedBall, dist_zero_right]
    dsimp [run, xSeq]
    split_ifs
    · simp
    · rw [norm_smul_e0, abs_mul, abs_of_nonneg (by positivity), hs_abs, mul_one]
      have hpow : (1 / 2 : ℝ) ^ (k - kBar + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  have hcond_tilde : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) |
        ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k) := fun k ↦ by
    simpa only [run, hsaa2] using
      condExp_natural_self (Ω := Ω) (μ := μ) (x := fun j ω ↦ (run ω).x j) hobj_cont k
  have hcond_iter : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fIter (k + 1) ((run ω).x k) |
        ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k) := fun k ↦ by
    by_cases hk : k + 1 = kBar
    · have hbot :
          (⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance :
            MeasurableSpace Ω) = ⊥ :=
        naturalFiltration_eq_bot fun j hj ↦ ⟨0, fun ω ↦ by
          dsimp [run, xSeq]; simp [show j < kBar by omega]⟩
      rw [hbot]
      have hfun : (fun ω ↦ (run ω).fIter (k + 1) ((run ω).x k)) = fun ω ↦ prob.F 0 ω := by
        ext ω
        dsimp [run]
        simp only [hk, ↓reduceIte, hsaa1, xSeq, show k < kBar by omega]
      rw [hfun]
      refine (condExp_bot_prob (μ := μ) Integrable.of_finite).trans ?_
      filter_upwards with ω
      have hxk : (run ω).x k = 0 := by dsimp [run, xSeq]; simp [show k < kBar by omega]
      rw [hxk, StochasticOptProblem.objective_apply]
    · have hfun : (fun ω ↦ (run ω).fIter (k + 1) ((run ω).x k)) =
          fun ω ↦ prob.objective ((run ω).x k) := by
        ext ω; dsimp only [run]; simp only [hk, ↓reduceIte, hsaa2]
      rw [hfun]
      exact condExp_natural_self (Ω := Ω) (μ := μ) (x := fun j ω ↦ (run ω).x j) hobj_cont k
  have ht_props : ∀ ω : Ω,
      Summable (fun k ↦ sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k) ∧
      ∑' k, sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k ≤ tBar := fun ω ↦ by
    have ht_zero : ∀ k : ℕ, k ≠ kBar - 1 →
        sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k = 0 := fun k hk ↦ by
      have hk1 : k + 1 ≠ kBar := by omega
      rw [sublevelError_apply]
      have hset : {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde,
          |prob.objective x - (run ω).fIter (k + 1) x| +
            |prob.objective y - (run ω).fTilde k y| = r} = {0} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, run, hk1, ↓reduceIte, hsaa2,
          sub_self, abs_zero, add_zero]
        exact ⟨fun ⟨_, _, _, _, hr⟩ ↦ hr.symm,
          fun hr ↦ ⟨0, by simp [Dtilde], 0, by simp [Dtilde], hr.symm⟩⟩
      rw [hset, csSup_singleton]
    have ht_bdd :
        sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde (kBar - 1) ≤ tBar := by
      have hk1 : kBar - 1 + 1 = kBar := by omega
      rw [sublevelError_apply]
      refine csSup_le ⟨0, 0, by simp [Dtilde], 0, by simp [Dtilde], ?_⟩ ?_
      · simp only [run, hk1, ↓reduceIte, hsaa1, hsaa2, sub_self, abs_zero, add_zero]
        rw [hobj_eq]
        dsimp [prob]
        simp only [zero_sub, neg_sq, hs_sq]
        norm_num
      rintro r ⟨x, hx, y, _, rfl⟩
      simp only [run, hk1, ↓reduceIte, hsaa1, hsaa2, sub_self, abs_zero, add_zero]
      rw [Metric.mem_closedBall, dist_fin1] at hx
      simp only [PiLp.zero_apply, sub_zero] at hx
      have hdiff : prob.objective x - prob.F x ω = x 0 * s ω := by
        rw [hobj_eq]; dsimp [prob]; nlinarith [hs_sq ω]
      rw [hdiff, abs_mul, hs_abs, mul_one]
      dsimp [tBar]; linarith
    refine ⟨summable_of_ne_finset_zero (s := {kBar - 1}) fun k hk ↦
      ht_zero k (Finset.notMem_singleton.1 hk), ?_⟩
    rw [tsum_eq_single (kBar - 1) fun k hk ↦ ht_zero k hk]
    exact ht_bdd
  have hrefute : ε < ∫ ω, (prob.objective ((run ω).x kBar) - prob.objective 0) ∂μ := by
    have hconst : (fun ω : Ω ↦ prob.objective ((run ω).x kBar) - prob.objective 0) =
        fun _ ↦ (1 / 8 : ℝ) := by
      ext ω
      dsimp [run, xSeq]
      simp only [lt_irrefl, ↓reduceIte, tsub_self, zero_add, pow_one, hobj_eq]
      have h0 : (((1 / 2 : ℝ) * s ω) • e0) 0 = (1 / 2 : ℝ) * s ω := by
        change ((1 / 2 : ℝ) * s ω) * e0 0 = _; simp [e0_apply]
      rw [h0]
      simp only [PiLp.zero_apply]
      nlinarith [hs_sq ω]
    rw [hconst, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    dsimp [ε]; norm_num
  exact ⟨hμ_prob, prob, rfl, rfl, rfl, rfl, hA4, hD_comp, hDtilde_comp, hD_sub, hR_diam,
    h0_mem, h0_min, hA1, hC0, hA5, run, htraj,
    fun ω ↦ ⟨by simp [run, xSeq, show 0 < kBar by omega], rfl, rfl, rfl⟩,
    hp_neg_g, fun ω k ↦ ⟨hx_in_D ω k, le_rfl⟩,
    fun ω ↦ ⟨by dsimp only [run]; change (if kBar = kBar then 1 else 2) = 1; simp only [↓reduceIte],
      by
        dsimp only [run]
        change (if kBar = kBar then saaObjective prob.F (fun _ ↦ ω) 1 else _) = _
        simp only [↓reduceIte],
      by simp [Measure.map_id, μ, prob]⟩,
    fun ω k hk ↦ ⟨by
        dsimp only [run]
        have hk' : k ≠ kBar := hk
        simp only [hk', ↓reduceIte],
      by
        dsimp only [run]
        have hk' : k ≠ kBar := hk
        simp only [hk', ↓reduceIte]⟩,
    fun ω k ↦ ⟨rfl, rfl⟩, hcond_tilde, hcond_iter, ht_props, hrefute⟩

end StochasticFixedIndexCounterexample

section StochasticOptionalStoppingCounterexample

/-- **Full stochastic i.i.d. SAA counterexample to optional-stopping Theorem 3.4**:
under all standing hypotheses of Theorem 3.4 (`oktobar_NKNKJTO_clean.tex`, lines 443–473)—
Assumptions A1–A5, Steps S0–S4 (`IsIRNSTrajectory`), genuine size-2 i.i.d. SAA sampling
(`Prod.fst ⟂ᵢ[μ] Prod.snd`, each with law `prob.P`), and exact conditional unbiasedness eq. (2.6)
with respect to the natural filtration
`ℱ k = ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance`—at the random first
hitting time `kStop ω := Nat.find (‖(run ω).gBar k‖ ≤ ε / R)`:
1. Pathwise complexity and empirical stopping suboptimality hold for every `ω`, and
   `E[f_{N_{kStop+1}}(x_{kStop}) - f_{N_{kStop+1}}(x^*)] ≤ ε`.
2. Yet the true expected suboptimality strictly exceeds `ε`:
   `ε = 1 / 64 < 1 / 32 ≤ ∫ ω, (prob.objective ((run ω).x (kStop ω)) - prob.objective xStar) ∂μ`.
This proves that stopping-sample unbiasedness (`hunbiased_stop`) genuinely fails under i.i.d. SAA
and eq. (2.6) due to optional-stopping sample-selection bias. -/
theorem stochastic_optional_stopping_theorem34_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let Ξ := Fin 2
    let Ω := Fin 2 × Fin 2
    let P : Measure Ξ := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let μ : Measure Ω := P.prod P
    let b : Ξ → ℝ := fun i ↦ if i = 0 then 0 else 1
    let h : ℕ → ℝ := finiteSumInfeasibility 4
    let u0 : E := WithLp.toLp 2 ![1]
    let xStar : E := (1 / 2 : ℝ) • u0
    let Dtilde : Set E := Metric.closedBall xStar 3
    let ε : ℝ := 1 / 64
    let R : ℝ := 4
    let tBar : ℝ := 4
    let αBar : ℝ := 1 / 2
    let γ : ℝ := 1 / 4
    let m : ℝ := 1
    IsProbabilityMeasure μ ∧
    Prod.fst ⟂ᵢ[μ] Prod.snd ∧
    ∃ prob : StochasticOptProblem E Ξ,
      prob.F = (fun x i ↦ (1 / 2 : ℝ) * (x 0 - b i) ^ 2) ∧
      prob.P = P ∧
      prob.h = h ∧
      prob.lowerBound = 0 ∧
      Measure.map (Prod.fst : Ω → Ξ) μ = prob.P ∧
      Measure.map (Prod.snd : Ω → Ξ) μ = prob.P ∧
      let D : Set E := {x : E | prob.objective x ≤ 17 / 8}
      (∀ c : ℝ, Bornology.IsBounded {x : E | prob.objective x ≤ c}) ∧
      IsCompact D ∧ IsCompact Dtilde ∧ D ⊆ interior Dtilde ∧
      Metric.diam D = R ∧ xStar ∈ D ∧ IsMinOn prob.objective Set.univ xStar ∧
      (∀ i : Ξ, Continuous (fun x ↦ prob.F x i) ∧ ConvexOn ℝ Set.univ (fun x ↦ prob.F x i) ∧
        ∀ x : E, 0 ≤ prob.F x i) ∧
      (∀ i : Ξ, prob.F u0 i ≤ 1 / 2) ∧
      (∃ κ : Ξ → ℝ, Integrable κ prob.P ∧ ∀ x ∈ Dtilde, ∀ i : Ξ, |prob.F x i| ≤ κ i) ∧
      ∃ run : Ω → IRNSRun E,
        let ℱ : ℕ → MeasurableSpace Ω := fun k ↦
          ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance
        (∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω)) ∧
        (∀ ω : Ω, (run ω).x 0 = u0 ∧ (run ω).γ = γ ∧ (run ω).m = m ∧ (run ω).M = 1) ∧
        (∀ (ω : Ω) (k : ℕ), (run ω).p k = -(run ω).gBar k) ∧
        (∀ (ω : Ω) (k : ℕ), (run ω).x k ∈ D ∧ αBar ≤ (run ω).α k) ∧
        (∀ ω : Ω, (run ω).N 1 = 2 ∧ (run ω).Ntilde 0 = 2 ∧
          (run ω).fIter 1 = saaObjective prob.F (fun i ↦ if i = 0 then ω.1 else ω.2) 2 ∧
          (run ω).fTilde 0 = saaObjective prob.F (fun i ↦ if i = 0 then ω.1 else ω.2) 2) ∧
        (∀ k : ℕ,
          μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
            fun ω ↦ prob.objective ((run ω).x k)) ∧
        (∀ k : ℕ,
          μ[fun ω ↦ (run ω).fIter (k + 1) ((run ω).x k) | ℱ k] =ᵐ[μ]
            fun ω ↦ prob.objective ((run ω).x k)) ∧
        (∀ ω : Ω, Summable (fun k ↦ sublevelError prob.objective (run ω).fIter (run ω).fTilde
            Dtilde k) ∧
          ∑' k, sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k ≤ tBar) ∧
        ∃ hex : ∀ ω : Ω, ∃ k : ℕ, ‖(run ω).gBar k‖ ≤ ε / R,
          let kStop : Ω → ℕ := fun ω ↦
            @Nat.find (fun k ↦ ‖(run ω).gBar k‖ ≤ ε / R) (Classical.decPred _) (hex ω)
          (∀ ω : Ω,
            kStop ω ≤ complexityBound R tBar (prob.objective u0) (prob.objective xStar)
              (γ * m ^ 2) αBar ε ∧
            (run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
              (run ω).fIter (kStop ω + 1) xStar ≤ ε) ∧
          (∫ ω, ((run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
            (run ω).fIter (kStop ω + 1) xStar) ∂μ ≤ ε) ∧
          ε < ∫ ω, (prob.objective ((run ω).x (kStop ω)) - prob.objective xStar) ∂μ := by
  intro E Ξ Ω P μ b h u0 xStar Dtilde ε R tBar αBar γ m
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_unifFin2
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure P P
  obtain ⟨hh_nn, hh_anti, hh_tend⟩ := finiteSumInfeasibility_props (by norm_num : 0 < 4)
  let prob : StochasticOptProblem E Ξ := {
    F := fun x i ↦ (1 / 2 : ℝ) * (x 0 - b i) ^ 2
    P := P
    prob := hP_prob
    lowerBound := 0
    convex_F := fun i ↦ by simpa only [add_zero] using convexOn_half_sq_sub_add (b i) 0
    bddBelow_F := fun x i ↦ by positivity
    integrable_F := fun _ ↦ Integrable.of_finite
    h := h
    h_nonneg := hh_nn
    h_anti := hh_anti
    h_tendsto := hh_tend
  }
  let D : Set E := {x : E | prob.objective x ≤ 17 / 8}
  have hmap_fst : Measure.map (Prod.fst : Ω → Ξ) μ = prob.P := by
    dsimp [μ, prob]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_snd : Measure.map (Prod.snd : Ω → Ξ) μ = prob.P := by
    dsimp [μ, prob]
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hindep : Prod.fst ⟂ᵢ[μ] Prod.snd := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have hfst : μ (Prod.fst ⁻¹' s) = P s := by
      change μ (Prod.fst ⁻¹' s) = prob.P s
      rw [← hmap_fst, Measure.map_apply measurable_fst MeasurableSet.of_discrete]
    have hsnd : μ (Prod.snd ⁻¹' t) = P t := by
      change μ (Prod.snd ⁻¹' t) = prob.P t
      rw [← hmap_snd, Measure.map_apply measurable_snd MeasurableSet.of_discrete]
    have hinter : (Prod.fst : Ω → Ξ) ⁻¹' s ∩ (Prod.snd : Ω → Ξ) ⁻¹' t = s ×ˢ t := rfl
    rw [hinter, hfst, hsnd]
    exact Measure.prod_prod s t
  have hμ_real_sing : ∀ ω : Ω, μ.real {ω} = 1 / 4 := fun ⟨i, j⟩ ↦ by
    have hsing : ({(i, j)} : Set Ω) = {i} ×ˢ {j} := Set.singleton_prod_singleton.symm
    rw [hsing]
    dsimp [μ]
    rw [measureReal_prod_prod]
    dsimp [P]
    rw [unifFin2_real_singleton i, unifFin2_real_singleton j]
    norm_num
  have hint_μ : ∀ g : Ω → ℝ, ∫ ω, g ω ∂μ = (1 / 4 : ℝ) * ∑ ω : Ω, g ω := fun g ↦ by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hμ_real_sing, smul_eq_mul, ← Finset.mul_sum]
  have hobj_eq : ∀ z : E, prob.objective z = (1 / 2 : ℝ) * (z 0 - 1 / 2) ^ 2 + 1 / 8 := fun z ↦ by
    rw [StochasticOptProblem.objective_apply]
    dsimp [prob, P]
    rw [integral_unifFin2]
    simp [b]
    ring
  have hobj_fun : prob.objective = fun z : E ↦ (1 / 2 : ℝ) * (z 0 - 1 / 2) ^ 2 + 1 / 8 :=
    funext hobj_eq
  have hobj_conv : ConvexOn ℝ Set.univ prob.objective := by
    rw [hobj_fun]
    exact convexOn_half_sq_sub_add (1 / 2) (1 / 8)
  have hobj_cont : Continuous prob.objective :=
    continuousOn_univ.1 (hobj_conv.continuousOn isOpen_univ)
  have hA4 : ∀ c : ℝ, Bornology.IsBounded {x : E | prob.objective x ≤ c} := fun c ↦ by
    have hset : {x : E | prob.objective x ≤ c} =
        {x : E | (1 / 2 : ℝ) * (x 0 - 1 / 2) ^ 2 + 1 / 8 ≤ c} := by
      ext x; simp only [Set.mem_ofPred_eq, hobj_eq]
    rw [hset]
    exact isBounded_sublevel_half_sq_sub_add (1 / 2) (1 / 8) c
  have hu0_eq : u0 = e0 := rfl
  have hxStar0 : xStar 0 = 1 / 2 := by
    change (1 / 2 : ℝ) * e0 0 = 1 / 2
    simp [e0_apply]
  have hD_eq : D = Metric.closedBall xStar 2 := by
    ext x
    simp only [D, Set.mem_ofPred_eq, Metric.mem_closedBall, hobj_eq]
    rw [dist_fin1, hxStar0]
    constructor
    · intro hx
      have hsq : |x 0 - 1 / 2| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (x 0 - 1 / 2)]
    · intro hx
      have hsq : |x 0 - 1 / 2| ^ 2 ≤ 2 ^ 2 := by nlinarith [abs_nonneg (x 0 - 1 / 2)]
      rw [sq_abs] at hsq
      linarith
  have hD_comp : IsCompact D := hD_eq ▸ isCompact_closedBall xStar 2
  have hDtilde_comp : IsCompact Dtilde := isCompact_closedBall xStar 3
  have hD_sub : D ⊆ interior Dtilde := by
    rw [hD_eq]
    intro x hx
    exact mem_interior.2 ⟨Metric.ball xStar 3, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (by norm_num)⟩
  have hR_diam : Metric.diam D = R := by
    rw [hD_eq, diam_closedBall_fin1 xStar (by norm_num)]
    norm_num [R]
  have hxStar_mem : xStar ∈ D := by rw [hD_eq]; simp
  have hxStar_min : IsMinOn prob.objective Set.univ xStar := isMinOn_iff.2 fun z _ ↦ by
    rw [hobj_eq, hobj_eq, hxStar0]
    nlinarith [sq_nonneg (z 0 - 1 / 2)]
  have hA1 : ∀ i : Ξ, Continuous (fun x ↦ prob.F x i) ∧
      ConvexOn ℝ Set.univ (fun x ↦ prob.F x i) ∧ ∀ x : E, 0 ≤ prob.F x i := fun i ↦
    ⟨continuousOn_univ.1 ((prob.convex_F i).continuousOn isOpen_univ),
      prob.convex_F i, fun x ↦ prob.bddBelow_F x i⟩
  have hC0 : ∀ i : Ξ, prob.F u0 i ≤ 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [prob, b, hu0_eq, e0_apply]
  have hA5 : ∃ κ : Ξ → ℝ, Integrable κ prob.P ∧ ∀ x ∈ Dtilde, ∀ i : Ξ, |prob.F x i| ≤ κ i := by
    refine ⟨fun _ ↦ 8, Integrable.of_finite, fun x hx i ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_fin1, hxStar0] at hx
    have hbi : |1 / 2 - b i| = 1 / 2 := by fin_cases i <;> norm_num [b]
    have hnn : 0 ≤ prob.F x i := (hA1 i).2.2 x
    rw [abs_of_nonneg hnn]
    dsimp [prob]
    have htr : |x 0 - b i| ≤ 7 / 2 := by
      have hsp : x 0 - b i = (x 0 - 1 / 2) + (1 / 2 - b i) := by ring
      rw [hsp]
      calc |(x 0 - 1 / 2) + (1 / 2 - b i)| ≤ |x 0 - 1 / 2| + |1 / 2 - b i| := abs_add_le _ _
        _ ≤ 3 + 1 / 2 := by linarith
        _ = 7 / 2 := by norm_num
    have hsq : (x 0 - b i) ^ 2 ≤ 49 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x 0 - b i)]
    linarith
  let mAvg : Ω → ℝ := fun ω ↦ (b ω.1 + b ω.2) / 2
  let cVar : Ω → ℝ := fun ω ↦ (1 / 8 : ℝ) * (b ω.1 - b ω.2) ^ 2
  let f2 : Ω → E → ℝ := fun ω ↦ saaObjective prob.F (fun i ↦ if i = 0 then ω.1 else ω.2) 2
  have hf2_eq : ∀ (ω : Ω) (z : E), f2 ω z = (1 / 2 : ℝ) * (z 0 - mAvg ω) ^ 2 + cVar ω :=
    fun ω z ↦ by
      dsimp [f2, mAvg, cVar]
      rw [saaObjective_apply]
      simp [Finset.sum_range_succ, prob]
      ring
  have hf2_fun : ∀ ω : Ω, f2 ω = fun z : E ↦ (1 / 2 : ℝ) * (z 0 - mAvg ω) ^ 2 + cVar ω :=
    fun ω ↦ funext (hf2_eq ω)
  have hf2_conv : ∀ ω : Ω, ConvexOn ℝ Set.univ (f2 ω) := fun ω ↦ by
    rw [hf2_fun ω]
    exact convexOn_half_sq_sub_add (mAvg ω) (cVar ω)
  have hf2_nonneg : ∀ (ω : Ω) (z : E), 0 ≤ f2 ω z := fun ω z ↦ by
    rw [hf2_eq]; dsimp [cVar]; positivity
  have hmAvg_bounds : ∀ ω : Ω, 0 ≤ mAvg ω ∧ mAvg ω ≤ 1 := fun ω ↦ by
    rcases ω with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [mAvg, b]
  let xSeq : Ω → ℕ → E := fun ω k ↦
    match k with
    | 0 => e0
    | k + 1 => xStar + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) • e0
  let run : Ω → IRNSRun E := fun ω ↦ {
    x := xSeq ω
    N := fun k ↦ match k with | 0 => 1 | 1 => 2 | _ + 2 => 4
    Ntilde := fun k ↦ match k with | 0 => 2 | _ + 1 => 4
    θ := fun _ ↦ 1 / 2
    α := fun _ ↦ 1 / 2
    p := fun k ↦ match k with | 0 => -((1 - mAvg ω) • e0) | k + 1 => -(xSeq ω (k + 1) - xStar)
    gBar := fun k ↦ match k with | 0 => (1 - mAvg ω) • e0 | k + 1 => xSeq ω (k + 1) - xStar
    fTilde := fun k ↦ match k with | 0 => f2 ω | _ + 1 => prob.objective
    fIter := fun k ↦ match k with | 0 => fun z ↦ prob.F z 0 | 1 => f2 ω | _ + 2 => prob.objective
    r := 3 / 4
    β := 1 / 2
    γ := γ
    γBar := 1
    m := m
    M := 1
    lowerBound := 0
  }
  have hh1 : h 1 = 3 / 4 := by simp [h, finiteSumInfeasibility_apply]
  have hh2 : h 2 = 1 / 2 := by simp [h, finiteSumInfeasibility_apply]; norm_num
  have hh4 : h 4 = 0 := by simp [h, finiteSumInfeasibility_apply]
  have hsub_obj : ∀ x g : E,
      g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (prob.objective z : EReal)) x ↔
        g = x - xStar := fun x g ↦ by
    rw [hobj_fun, subdifferential_half_sq_sub_add (1 / 2) (1 / 8) x g]
    constructor
    · rintro rfl; ext i; fin_cases i
      change (x 0 - 1 / 2) * e0 0 = x 0 - xStar 0
      rw [e0_apply, hxStar0, mul_one]
    · rintro rfl; ext i; fin_cases i
      change x 0 - xStar 0 = (x 0 - 1 / 2) * e0 0
      rw [e0_apply, hxStar0, mul_one]
  have hsub_f2 : ∀ (ω : Ω) (x g : E),
      g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f2 ω z : EReal)) x ↔
        g = (x 0 - mAvg ω) • e0 := fun ω x g ↦ by
    rw [hf2_fun ω]
    exact subdifferential_half_sq_sub_add (mAvg ω) (cVar ω) x g
  have hp_neg_g : ∀ (ω : Ω) (k : ℕ), (run ω).p k = -(run ω).gBar k := fun ω k ↦ by
    cases k <;> rfl
  have htraj : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω) := fun ω ↦ by
    have hstep0 : e0 + (1 / 2 : ℝ) • -((1 - mAvg ω) • e0) = xSeq ω 1 := by
      ext i; fin_cases i
      change e0 0 + (1 / 2 : ℝ) * -((1 - mAvg ω) * e0 0) =
        xStar 0 + ((1 / 2 : ℝ) ^ 0 * (mAvg ω / 2)) * e0 0
      rw [e0_apply, hxStar0]; ring
    have hf2_e0_le : f2 ω e0 - prob.F e0 0 ≤ 0 := by
      rcases ω with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [hf2_eq, mAvg, cVar, prob, b, e0_apply] <;> norm_num
    have hobj_sub_f2_x1 : prob.objective (xSeq ω 1) - f2 ω (xSeq ω 1) ≤ 1 / 4 := by
      rw [hobj_eq, hf2_eq]
      have hx10 : (xSeq ω 1) 0 = 1 / 2 + mAvg ω / 2 := by
        change xStar 0 + ((1 / 2 : ℝ) ^ 0 * (mAvg ω / 2)) * e0 0 = 1 / 2 + mAvg ω / 2
        rw [hxStar0, e0_apply]; ring
      rw [hx10]
      rcases ω with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [mAvg, cVar, b] <;> norm_num
    have hobj_half : ∀ z : E,
        prob.objective (z + (1 / 2 : ℝ) • -(z - xStar)) - prob.objective z =
          -(3 / 8 : ℝ) * ‖z - xStar‖ ^ 2 := fun z ↦ by
      rw [hobj_eq, hobj_eq, norm_fin1, sq_abs]
      have hz0 : (z + (1 / 2 : ℝ) • -(z - xStar)) 0 = z 0 - (1 / 2 : ℝ) * (z 0 - 1 / 2) := by
        change z 0 + (1 / 2 : ℝ) * -(z 0 - xStar 0) = z 0 - (1 / 2 : ℝ) * (z 0 - 1 / 2)
        rw [hxStar0]; ring
      have hsub0 : (z - xStar) 0 = z 0 - 1 / 2 := by
        change z 0 - xStar 0 = z 0 - 1 / 2; rw [hxStar0]
      rw [hz0, hsub0]
      ring
    have hS3_arm : ∀ k : ℕ,
        (run ω).fIter (k + 1) ((run ω).x k + (run ω).α k • (run ω).p k) -
          (run ω).fTilde k ((run ω).x k) ≤
        -(run ω).γ * (run ω).α k * ‖(run ω).p k‖ ^ 2 := fun k ↦ by
      cases k with
      | zero =>
        dsimp [run]
        rw [hstep0, hf2_eq, hf2_eq, norm_neg, norm_smul_e0, sq_abs]
        have hx10 : (xSeq ω 1) 0 = 1 / 2 + mAvg ω / 2 := by
          change xStar 0 + ((1 / 2 : ℝ) ^ 0 * (mAvg ω / 2)) * e0 0 = 1 / 2 + mAvg ω / 2
          rw [hxStar0, e0_apply]; ring
        rw [hx10, e0_apply]
        dsimp [γ]
        nlinarith [sq_nonneg (1 - mAvg ω)]
      | succ k =>
        dsimp [run]
        rw [hobj_half, norm_neg]
        dsimp [γ]
        nlinarith [sq_nonneg ‖xSeq ω (k + 1) - xStar‖]
    have hΦ_tilde_le : ∀ k : ℕ,
        (run ω).θ k * (run ω).fTilde k ((run ω).x k) + (1 - (run ω).θ k) * h ((run ω).Ntilde k) -
        ((run ω).θ k * (run ω).fIter k ((run ω).x k) + (1 - (run ω).θ k) * h ((run ω).N k)) ≤
        (1 - (run ω).r) / 2 * (h ((run ω).Ntilde k) - h ((run ω).N k)) := fun k ↦ by
      cases k with
      | zero => dsimp [run]; rw [hh1, hh2]; linarith
      | succ k =>
        cases k with
        | zero => dsimp [run]; rw [hh2, hh4]; linarith
        | succ k => dsimp [run]; rw [hh4]; norm_num
    refine ⟨⟨by dsimp [run]; norm_num, by dsimp [run]; norm_num⟩,
      ⟨by norm_num, by norm_num⟩,
      by norm_num, by norm_num [γ], by norm_num, by norm_num [m], by norm_num [m],
      hh_nn, hh_anti, hh_tend,
      hobj_conv, fun z ↦ by rw [hobj_eq]; positivity,
      fun k ↦ by cases k with
        | zero => exact (hA1 0).2.1
        | succ k => cases k with | zero => exact hf2_conv ω | succ _ => exact hobj_conv,
      fun k z ↦ by cases k with
        | zero => exact (hA1 0).2.2 z
        | succ k => cases k with
          | zero => exact hf2_nonneg ω z
          | succ _ => dsimp [run]; rw [hobj_eq]; positivity,
      fun k ↦ by cases k with | zero => exact hf2_conv ω | succ _ => exact hobj_conv,
      fun k z ↦ by cases k with
        | zero => exact hf2_nonneg ω z
        | succ _ => dsimp [run]; rw [hobj_eq]; positivity,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS3_arm, ?_, ?_, ?_⟩
    · intro k
      cases k with
      | zero =>
        dsimp [run]
        rw [hsub_f2]
        simp [xSeq, e0_apply]
      | succ k =>
        dsimp [run]
        exact (hsub_obj _ _).2 rfl
    · intro k; cases k <;> simp [run, m, norm_sub_rev]
    · intro k; cases k <;> simp [run, norm_sub_rev]
    · intro k g hg
      cases k with
      | zero =>
        dsimp [run] at hg ⊢
        rw [(hsub_f2 ω e0 g).1 hg, inner_neg_right, inner_fin1, norm_smul_e0, sq_abs]
        have h1 : ((e0 0 - mAvg ω) • e0) 0 = 1 - mAvg ω := by
          change (e0 0 - mAvg ω) * e0 0 = 1 - mAvg ω; simp [e0_apply]
        have h2 : ((1 - mAvg ω) • e0) 0 = 1 - mAvg ω := by
          change (1 - mAvg ω) * e0 0 = 1 - mAvg ω; simp [e0_apply]
        rw [h1, h2]
        dsimp [m]
        nlinarith [sq_nonneg (1 - mAvg ω)]
      | succ k =>
        dsimp [run] at hg ⊢
        rw [(hsub_obj _ g).1 hg, inner_neg_right, real_inner_self_eq_norm_sq]
        dsimp [m]
        nlinarith [sq_nonneg ‖xSeq ω (k + 1) - xStar‖]
    · intro k
      cases k with
      | zero => simp [run]
      | succ k => cases k <;> simp [run]
    · intro k
      cases k with
      | zero => dsimp [prob, run]; rw [hh1, hh2]; norm_num
      | succ k => cases k with
        | zero => dsimp [prob, run]; rw [hh2, hh4]; norm_num
        | succ k => dsimp [prob, run]; rw [hh4]; norm_num
    · intro k
      cases k with
      | zero =>
        dsimp only [run, xSeq]
        rw [show prob.h = h from rfl, hh1]
        linarith
      | succ k => cases k with
        | zero => dsimp only [run]; rw [show prob.h = h from rfl, hh2]; linarith
        | succ k => dsimp only [run]; rw [show prob.h = h from rfl, hh4]; norm_num
    · intro k
      have hc := hΦ_tilde_le k
      dsimp [prob, run] at hc ⊢
      simp only [hc, ↓reduceIte]
    · intro k
      cases k with
      | zero => simp [run]
      | succ k => simp [run]
    · intro k; exact ⟨by norm_num, by norm_num⟩
    · intro k
      have hN_eq : (run ω).N (k + 1) = (run ω).Ntilde k := by cases k <;> rfl
      rw [hN_eq]
      dsimp [prob, run]
      have hnn : 0 ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ 2 * ‖(run ω).p k‖ ^ 2 := by positivity
      linarith
    · intro k
      have hN_eq : (run ω).N (k + 1) = (run ω).Ntilde k := by cases k <;> rfl
      have hθ_eq : (run ω).θ (k + 1) = (run ω).θ k := rfl
      have harm := hS3_arm k
      have hq : 0 ≤ (run ω).γ * (run ω).α k * ‖(run ω).p k‖ ^ 2 := by
        dsimp [run]; positivity
      have hft : (run ω).fIter (k + 1) ((run ω).x k + (run ω).α k • (run ω).p k) ≤
          (run ω).fTilde k ((run ω).x k) := by linarith
      have hbase := hΦ_tilde_le k
      rw [hN_eq, hθ_eq]
      have hθ_nn : 0 ≤ (run ω).θ k := by dsimp [run]; norm_num
      dsimp [prob] at hbase ⊢
      nlinarith
    · intro k
      cases k with
      | zero => exact hstep0.symm
      | succ k =>
        dsimp [run, xSeq]
        ext i; fin_cases i
        have hlhs : (xStar + ((1 / 2 : ℝ) ^ (k + 1) * (mAvg ω / 2)) • e0) 0 =
            1 / 2 + (1 / 2 : ℝ) ^ (k + 1) * (mAvg ω / 2) := by
          change xStar 0 + ((1 / 2 : ℝ) ^ (k + 1) * (mAvg ω / 2)) * e0 0 = _
          rw [hxStar0, e0_apply, mul_one]
        have hrhs : (xStar + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) • e0 +
            (1 / 2 : ℝ) • -(xStar + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) • e0 - xStar)) 0 =
            1 / 2 + (1 / 2 : ℝ) ^ k * (mAvg ω / 2) -
              (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) := by
          change xStar 0 + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) * e0 0 +
            (1 / 2 : ℝ) * -(xStar 0 + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) * e0 0 - xStar 0) = _
          rw [hxStar0, e0_apply, mul_one]; ring
        change (xStar + ((1 / 2 : ℝ) ^ (k + 1) * (mAvg ω / 2)) • e0) 0 =
          (xStar + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) • e0 +
            (1 / 2 : ℝ) • -(xStar + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) • e0 - xStar)) 0
        rw [hlhs, hrhs, pow_succ']
        ring
  have hx_in_D : ∀ (ω : Ω) (k : ℕ), (run ω).x k ∈ D := fun ω k ↦ by
    rw [hD_eq, Metric.mem_closedBall, dist_fin1, hxStar0]
    cases k with
    | zero => dsimp [run, xSeq]; simp [e0_apply]; norm_num
    | succ k =>
      dsimp [run, xSeq]
      have h0 : (xStar + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) • e0) 0 - 1 / 2 =
          (1 / 2 : ℝ) ^ k * (mAvg ω / 2) := by
        change xStar 0 + ((1 / 2 : ℝ) ^ k * (mAvg ω / 2)) * e0 0 - 1 / 2 = _
        rw [hxStar0, e0_apply, mul_one]; ring
      rw [h0]
      obtain ⟨hm0, hm1⟩ := hmAvg_bounds ω
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ k * (mAvg ω / 2) := by positivity
      rw [abs_of_nonneg hnn]
      nlinarith
  have hf2_int : ∀ z : E, ∫ ω, f2 ω z ∂μ = prob.objective z := fun z ↦ by
    rw [hint_μ, hobj_eq]
    have hsum : ∑ ω : Ω, f2 ω z =
        f2 (0, 0) z + f2 (0, 1) z + f2 (1, 0) z + f2 (1, 1) z := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
    rw [hsum]
    simp only [hf2_eq, mAvg, cVar, b]
    norm_num
    ring
  have hcond_tilde : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) |
        ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k) := fun k ↦ by
    cases k with
    | zero =>
      have hbot :
          (⨆ j ≤ 0, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance :
            MeasurableSpace Ω) = ⊥ :=
        naturalFiltration_eq_bot fun j hj ↦ ⟨e0, fun ω ↦ by
          have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst hj0; rfl⟩
      rw [hbot]
      refine (condExp_bot_prob (μ := μ) Integrable.of_finite).trans ?_
      filter_upwards with ω
      exact hf2_int e0
    | succ k =>
      exact condExp_natural_self (Ω := Ω) (μ := μ) (x := fun j ω ↦ (run ω).x j) hobj_cont (k + 1)
  have hcond_iter : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fIter (k + 1) ((run ω).x k) |
        ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (run ω).x j) inferInstance] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k) := fun k ↦ by
    have hfun : (fun ω ↦ (run ω).fIter (k + 1) ((run ω).x k)) =
        fun ω ↦ (run ω).fTilde k ((run ω).x k) := by
      ext ω; cases k <;> rfl
    rw [hfun]
    exact hcond_tilde k
  have ht_props : ∀ ω : Ω,
      Summable (fun k ↦ sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k) ∧
      ∑' k, sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k ≤ tBar := fun ω ↦ by
    have ht_zero : ∀ k : ℕ, k ≠ 0 →
        sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k = 0 := fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [sublevelError_apply]
      have hset : {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde,
          |prob.objective x - (run ω).fIter (j + 2) x| +
            |prob.objective y - (run ω).fTilde (j + 1) y| = r} = {0} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, run, sub_self, abs_zero, add_zero]
        exact ⟨fun ⟨_, _, _, _, hr⟩ ↦ hr.symm,
          fun hr ↦ ⟨xStar, by simp [Dtilde], xStar, by simp [Dtilde], hr.symm⟩⟩
      rw [hset, csSup_singleton]
    have hpt_bd : ∀ z ∈ Dtilde, |prob.objective z - f2 ω z| ≤ 3 / 2 := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_fin1, hxStar0] at hz
      rcases ω with ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · change |prob.objective z - f2 (0, 0) z| ≤ 3 / 2
        have hd : prob.objective z - f2 (0, 0) z = -(1 / 2 : ℝ) * (z 0 - 1 / 2) := by
          rw [hobj_eq, hf2_eq]; simp [mAvg, cVar, b]; ring
        rw [hd, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
      · change |prob.objective z - f2 (0, 1) z| ≤ 3 / 2
        have hd : prob.objective z - f2 (0, 1) z = 0 := by
          rw [hobj_eq, hf2_eq]; simp [mAvg, cVar, b]
        rw [hd, abs_zero]; norm_num
      · change |prob.objective z - f2 (1, 0) z| ≤ 3 / 2
        have hd : prob.objective z - f2 (1, 0) z = 0 := by
          rw [hobj_eq, hf2_eq]; simp [mAvg, cVar, b]
        rw [hd, abs_zero]; norm_num
      · change |prob.objective z - f2 (1, 1) z| ≤ 3 / 2
        have hd : prob.objective z - f2 (1, 1) z = (1 / 2 : ℝ) * (z 0 - 1 / 2) := by
          rw [hobj_eq, hf2_eq]; simp [mAvg, cVar, b]; ring
        rw [hd, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
    have ht_bdd : sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde 0 ≤ tBar := by
      rw [sublevelError_apply]
      refine csSup_le ⟨|prob.objective xStar - f2 ω xStar| + |prob.objective xStar - f2 ω xStar|,
        xStar, by simp [Dtilde], xStar, by simp [Dtilde], rfl⟩ ?_
      rintro r ⟨x, hx, y, hy, rfl⟩
      have hbx := hpt_bd x hx
      have hby := hpt_bd y hy
      dsimp [tBar]
      linarith
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦
      ht_zero k (Finset.notMem_singleton.1 hk), ?_⟩
    rw [tsum_eq_single 0 fun k hk ↦ ht_zero k hk]
    exact ht_bdd
  have hex : ∀ ω : Ω, ∃ k : ℕ, ‖(run ω).gBar k‖ ≤ ε / R := fun ω ↦ by
    obtain ⟨k, _, hg, _, _⟩ := exists_stopping_iter_le_complexityBound (htraj ω) hD_comp
      hDtilde_comp hD_sub (hx_in_D ω) hxStar_mem hxStar_min (R := R) (tBar := tBar)
      (αBar := αBar) (ε := ε) (by norm_num [R]) hR_diam.le (by norm_num [αBar]) (fun _ ↦ le_rfl)
      (ht_props ω).1 (ht_props ω).2 (by norm_num [ε])
    exact ⟨k, hg⟩
  let kStop : Ω → ℕ := fun ω ↦
    @Nat.find (fun k ↦ ‖(run ω).gBar k‖ ≤ ε / R) (Classical.decPred _) (hex ω)
  have hpath : ∀ ω : Ω,
      kStop ω ≤ complexityBound R tBar (prob.objective u0) (prob.objective xStar)
        (γ * m ^ 2) αBar ε ∧
      (run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
        (run ω).fIter (kStop ω + 1) xStar ≤ ε := fun ω ↦ by
    obtain ⟨k0, hk0_le, hg0_le, _, _⟩ := exists_stopping_iter_le_complexityBound (htraj ω) hD_comp
      hDtilde_comp hD_sub (hx_in_D ω) hxStar_mem hxStar_min (R := R) (tBar := tBar)
      (αBar := αBar) (ε := ε) (by norm_num [R]) hR_diam.le (by norm_num [αBar]) (fun _ ↦ le_rfl)
      (ht_props ω).1 (ht_props ω).2 (by norm_num [ε])
    have hkStop_le : kStop ω ≤ k0 := @Nat.find_min' _ (Classical.decPred _) (hex ω) k0 hg0_le
    have hg_le : ‖(run ω).gBar (kStop ω)‖ ≤ ε / R :=
      @Nat.find_spec (fun k ↦ ‖(run ω).gBar k‖ ≤ ε / R) (Classical.decPred _) (hex ω)
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E)
      ((run ω).fIter (kStop ω + 1))).1 ((htraj ω).gBar_mem (kStop ω)) xStar
    simp only [innerₗ_apply_apply] at hsub
    have hcs : -‖(run ω).gBar (kStop ω)‖ * ‖xStar - (run ω).x (kStop ω)‖ ≤
        inner ℝ (xStar - (run ω).x (kStop ω)) ((run ω).gBar (kStop ω)) := by
      have h1 := abs_real_inner_le_norm (xStar - (run ω).x (kStop ω)) ((run ω).gBar (kStop ω))
      have h2 := (abs_le.1 h1).1
      linarith [mul_comm ‖xStar - (run ω).x (kStop ω)‖ ‖(run ω).gBar (kStop ω)‖]
    have hdist : ‖xStar - (run ω).x (kStop ω)‖ ≤ R := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hD_comp.isBounded hxStar_mem (hx_in_D ω (kStop ω))).trans
        hR_diam.le
    have hprod : ‖(run ω).gBar (kStop ω)‖ * ‖xStar - (run ω).x (kStop ω)‖ ≤ ε := by
      calc ‖(run ω).gBar (kStop ω)‖ * ‖xStar - (run ω).x (kStop ω)‖
          ≤ (ε / R) * R := mul_le_mul hg_le hdist (norm_nonneg _) (by positivity)
        _ = ε := div_mul_cancel₀ ε (by norm_num [R])
    exact ⟨hkStop_le.trans hk0_le, by linarith⟩
  have hemp_int : ∫ ω, ((run ω).fIter (kStop ω + 1) ((run ω).x (kStop ω)) -
      (run ω).fIter (kStop ω + 1) xStar) ∂μ ≤ ε := by
    have hle := integral_mono_ae (μ := μ) Integrable.of_finite (integrable_const ε)
      (Filter.Eventually.of_forall fun ω ↦ (hpath ω).2)
    simpa using hle
  have hkStop_11 : kStop (1, 1) = 0 := by
    refine Nat.eq_zero_of_le_zero (@Nat.find_min' _ (Classical.decPred _) (hex (1, 1)) 0 ?_)
    dsimp [run]
    rw [norm_smul_e0]
    simp [mAvg, b, ε, R]
    norm_num
  have htrue_gt : ε < ∫ ω, (prob.objective ((run ω).x (kStop ω)) - prob.objective xStar) ∂μ := by
    rw [hint_μ]
    have hnn : ∀ ω : Ω, 0 ≤ prob.objective ((run ω).x (kStop ω)) - prob.objective xStar :=
      fun ω ↦ sub_nonneg.2 (hxStar_min (mem_univ _))
    have h11 : prob.objective ((run (1, 1)).x (kStop (1, 1))) - prob.objective xStar = 1 / 8 := by
      rw [hkStop_11]
      dsimp [run, xSeq]
      rw [hobj_eq, hobj_eq, e0_apply, hxStar0]
      norm_num
    have hsum_ge : (1 / 8 : ℝ) ≤
        ∑ ω : Ω, (prob.objective ((run ω).x (kStop ω)) - prob.objective xStar) := by
      calc (1 / 8 : ℝ)
          = prob.objective ((run (1, 1)).x (kStop (1, 1))) - prob.objective xStar := h11.symm
        _ ≤ ∑ ω : Ω, (prob.objective ((run ω).x (kStop ω)) - prob.objective xStar) :=
            Finset.single_le_sum (fun ω _ ↦ hnn ω) (Finset.mem_univ (1, 1))
    dsimp [ε]
    linarith
  exact ⟨hμ_prob, hindep, prob, rfl, rfl, rfl, rfl, hmap_fst, hmap_snd, hA4, hD_comp, hDtilde_comp,
    hD_sub, hR_diam, hxStar_mem, hxStar_min, hA1, hC0, hA5, run, htraj,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, hp_neg_g, fun ω k ↦ ⟨hx_in_D ω k, le_rfl⟩,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, hcond_tilde, hcond_iter, ht_props, hex, hpath, hemp_int,
    htrue_gt⟩

end StochasticOptionalStoppingCounterexample

end Papers.arxiv_2103_13651
