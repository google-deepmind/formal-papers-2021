module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Zhang, Yule Zhang, Jia Wu, Xiantao
   Xiao, "Solving Stochastic Optimization with Expectation Constraints Efficiently by a
   Stochastic Augmented Lagrangian-Type Algorithm", arXiv:2106.11577v3,
   https://arxiv.org/abs/2106.11577. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11577.ExpectedRates
public import Papers.arxiv_2106_11577.HighProbConstraints
public import Papers.arxiv_2106_11577.HighProbObjective
public import Papers.arxiv_2106_11577.Subproblem

import PaperLib.Probability.Independence.IIDSample
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Stochastic QCQP Joint Non-Vacuity Witness and Index-Range Sharpness

Constructs a concrete multi-dimensional (`n = 2`, `p = 2`) stochastic quadratically constrained
quadratic program (QCQP) driven by independent fair Bernoulli noise on `(ℕ → Bool)` that
simultaneously satisfies all domain, Slater, subgradient, i.i.d. sampling, and light-tail
hypotheses for Liwei Zhang, Yule Zhang, Jia Wu, and Xiantao Xiao, *Solving Stochastic Optimization
with Expectation Constraints Efficiently by a Stochastic Augmented Lagrangian-Type Algorithm*
(`arXiv:2106.11577v3`), instantiating the expected and high-probability convergence theorems
(`expected_constraint_rate`, `expected_objective_rate`, `high_prob_constraint_rate`,
`high_prob_objective_rate`) on a single genuinely random model with strictly positive
high-probability confidence lower bounds, together with a `n = 2, p = 1` specialization for the
single-constraint closed-form subproblem update (`slpmmStep_eq_phiSubpStationaryOne_of_mem`) and
the fair-coin adapted process counterexample (`exists_lemma5_one_le_counterexample`) showing that
omitting `t = 0` in the piecewise drift lemma breaks both its expectation and tail conclusions at
`t = 1`.

## Main declarations

* `Papers.arxiv_2106_11577.qcqpSet`, `Papers.arxiv_2106_11577.qcqpF`,
  `Papers.arxiv_2106_11577.qcqpG`, `Papers.arxiv_2106_11577.qcqpV0`,
  `Papers.arxiv_2106_11577.qcqpV`: two-variable, two-constraint stochastic QCQP model on
  `EuclideanSpace ℝ (Fin 2)` driven by fair Bernoulli noise.
* `Papers.arxiv_2106_11577.qcqp_slpmmStep_zero_eq_phiSubpStationaryOne`: specialization of the
  `p = 1` closed-form subproblem update on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2106_11577.qcqp_joint_convergence_rates`,
  `Papers.arxiv_2106_11577.exists_qcqp_joint_convergence_witness`: joint non-vacuity witness
  instantiating expected and high-probability constraint and objective convergence rates at
  `n = 2, p = 2` with strictly positive confidence bounds.
* `Papers.arxiv_2106_11577.exists_lemma5_one_le_counterexample`: fair-coin counterexample to the
  `t ≥ 1` index-range omission in Lemma 5.

## Source correspondence

* Section 3 (``), Section 4 (``, ``), and
  Section 5.3: `qcqp_joint_convergence_rates`, `exists_qcqp_joint_convergence_witness`.
* Section 5.1 (``, ``):
  `qcqp_slpmmStep_zero_eq_phiSubpStationaryOne`.
* Section 2, Lemma 5 (``, ``, ``):
  `exists_lemma5_one_le_counterexample`.

## Formalization Notes

`exists_lemma5_one_le_counterexample` refutes Lemma 5 (``) as stated in
`arXiv:2106.11577v3` when its step and drift hypotheses are restricted to `t ≥ 1` instead of
`t ≥ 0`. See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_11577

/-! ### Fair Bernoulli noise and i.i.d. infinite-product sample model -/

/-- Fair Bernoulli marginal law on `Bool` assigning mass `1 / 2` to `true` and `false`. -/
noncomputable def qcqpNoiseMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- `qcqpNoiseMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureQcqpNoise : IsProbabilityMeasure qcqpNoiseMeasure := by
  dsimp only [qcqpNoiseMeasure]; infer_instance

/-- Every function out of `Bool` into a normed group is integrable under `qcqpNoiseMeasure`. -/
theorem integrable_qcqpNoiseMeasure {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    Integrable f qcqpNoiseMeasure :=
  integrable_bernoulliMeasure _ _ _ f

/-- Explicit expectation formula under `qcqpNoiseMeasure` as the equal average over `true` and
`false`. -/
@[simp] theorem integral_qcqpNoiseMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂qcqpNoiseMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  dsimp only [qcqpNoiseMeasure]; rw [integral_bernoulliMeasure]; norm_num

/-- Infinite product sample measure on trajectories `ℕ → Bool` with i.i.d. fair Bernoulli
coordinates. -/
noncomputable def qcqpSampleMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (Function.const ℕ qcqpNoiseMeasure)

/-- Coordinate evaluation sample sequence `ξ k ω = ω k` on `ℕ → Bool`. -/
def qcqpSample (k : ℕ) (ω : ℕ → Bool) : Bool := ω k

/-- Unapplied definitional formula for `qcqpSample`. -/
lemma qcqpSample_def (k : ℕ) : qcqpSample k = fun ω ↦ ω k := by rfl

/-- Evaluation formula for `qcqpSample`. -/
@[simp] lemma qcqpSample_apply (k : ℕ) (ω : ℕ → Bool) : qcqpSample k ω = ω k := by rfl

private lemma isIIDSample_qcqpSample :
    IsIIDSample qcqpSample qcqpNoiseMeasure qcqpSampleMeasure :=
  isIIDSample_eval_infinitePi qcqpNoiseMeasure

/-- `qcqpSampleMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureQcqpSample : IsProbabilityMeasure qcqpSampleMeasure :=
  isIIDSample_qcqpSample.isProbabilityMeasure_left

/-- Each coordinate sample `qcqpSample k` is measurable. -/
theorem measurable_qcqpSample (k : ℕ) : Measurable (qcqpSample k) :=
  isIIDSample_qcqpSample.measurable k

/-- The coordinate samples `qcqpSample` are mutually independent under `qcqpSampleMeasure`. -/
theorem iIndepFun_qcqpSample : iIndepFun qcqpSample qcqpSampleMeasure :=
  isIIDSample_qcqpSample.iIndepFun

/-- Each coordinate sample `qcqpSample k` has marginal law `qcqpNoiseMeasure` under
`qcqpSampleMeasure`. -/
@[simp] theorem map_qcqpSample (k : ℕ) :
    Measure.map (qcqpSample k) qcqpSampleMeasure = qcqpNoiseMeasure :=
  isIIDSample_qcqpSample.map_eq k

/-! ### Two-dimensional, two-constraint stochastic QCQP model -/

private noncomputable def qcqpBasis (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = j then (1 : ℝ) else 0)

private lemma norm_qcqpBasis (j : Fin 2) : ‖qcqpBasis j‖ = 1 := by
  have hsq : ‖qcqpBasis j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [qcqpBasis]
  nlinarith [norm_nonneg (qcqpBasis j)]

private lemma norm_toLp_basis_smul (r : ℝ) (j : Fin 2) :
    ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = j then r else 0)‖ = |r| := by
  have heq : WithLp.toLp 2 (fun i : Fin 2 ↦ if i = j then r else 0) = r • qcqpBasis j := by
    ext i; simp [qcqpBasis]
  rw [heq, norm_smul, Real.norm_eq_abs, norm_qcqpBasis, mul_one]

private lemma inner_toLp_basis_left (r : ℝ) (j : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 (fun i : Fin 2 ↦ if i = j then r else 0), z⟫_ℝ = r * z.ofLp j := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases j <;> simp [mul_comm]

private lemma abs_ofLp_le_norm_two (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |x.ofLp j| ≤ ‖x‖ := by
  have hsq : (x.ofLp j) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,
      show (x.ofLp j) ^ 2 = ‖x.ofLp j‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x.ofLp i‖) (Finset.mem_univ j)
  have hnn : 0 ≤ ‖x‖ := norm_nonneg x
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma measurable_uncurry_bool {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {H : X → Bool → Y} (ht : Continuous fun x ↦ H x true) (hf : Continuous fun x ↦ H x false) :
    Measurable (Function.uncurry H) := by
  have heq : Function.uncurry H = fun p : X × Bool ↦
      if p.2 = true then H p.1 true else H p.1 false := by ext ⟨x, b⟩; cases b <;> rfl
  rw [heq]
  exact Measurable.ite (measurable_snd (measurableSet_singleton true))
    (ht.measurable.comp measurable_fst) (hf.measurable.comp measurable_fst)

private lemma continuous_ofLp_two (j : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp j) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous

private lemma half_norm_sq_add_inner_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y - x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    conv_lhs => rw [(add_sub_cancel x y).symm]
    exact norm_add_sq_real x (y - x)
  linarith [sq_nonneg ‖y - x‖]

/-- Closed unit ball `{x ∈ ℝ² | ‖x‖ ≤ 1}` serving as the compact convex domain `C` for the
two-dimensional stochastic QCQP witness. -/
def qcqpSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ≤ 1}

/-- Definitional formula for `qcqpSet`. -/
lemma qcqpSet_def : qcqpSet = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} := by rfl

/-- Membership characterization for `qcqpSet`. -/
@[simp] lemma mem_qcqpSet_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ qcqpSet ↔ ‖x‖ ≤ 1 := by rfl

private lemma qcqpSet_eq_closedBall :
    qcqpSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x; simp [Metric.mem_closedBall, dist_zero_right]

/-- The origin `0` belongs to `qcqpSet`. -/
theorem zero_mem_qcqpSet : (0 : EuclideanSpace ℝ (Fin 2)) ∈ qcqpSet := by simp

/-- `qcqpSet` is nonempty. -/
theorem qcqpSet_nonempty : qcqpSet.Nonempty := ⟨0, zero_mem_qcqpSet⟩

/-- `qcqpSet` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_qcqpSet : IsCompact qcqpSet := by
  rw [qcqpSet_eq_closedBall]; exact isCompact_closedBall 0 1

/-- `qcqpSet` is convex over `ℝ`. -/
theorem convex_qcqpSet : Convex ℝ qcqpSet := by
  rw [qcqpSet_eq_closedBall]; exact convex_closedBall 0 1

/-- Every pair of points in `qcqpSet` has Euclidean distance at most `2`. -/
theorem norm_sub_le_two_of_mem_qcqpSet {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ qcqpSet) (hy : y ∈ qcqpSet) :
    ‖x - y‖ ≤ 2 :=
  (norm_sub_le x y).trans (by linarith [mem_qcqpSet_iff.mp hx, mem_qcqpSet_iff.mp hy])

/-- Stochastic quadratic objective `F(x, b) = (1 / 2) ‖x‖² ± x₀` on `EuclideanSpace ℝ (Fin 2)`
with zero-mean Rademacher linear perturbation along coordinate `0`. -/
noncomputable def qcqpF (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2 + (if b then (1 : ℝ) else -1) * x.ofLp 0

/-- Unapplied definitional formula for `qcqpF`. -/
lemma qcqpF_def :
    qcqpF = fun (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) ↦
      (1 / 2) * ‖x‖ ^ 2 + (if b then (1 : ℝ) else -1) * x.ofLp 0 := by rfl

/-- Evaluation formula for `qcqpF`. -/
@[simp] lemma qcqpF_apply (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    qcqpF x b = (1 / 2) * ‖x‖ ^ 2 + (if b then (1 : ℝ) else -1) * x.ofLp 0 := by rfl

/-- Stochastic objective gradient `v₀(x, b) = x ± e₀` associated with `qcqpF`. -/
noncomputable def qcqpV0 (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  x + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (if b then (1 : ℝ) else -1) else 0)

/-- Unapplied definitional formula for `qcqpV0`. -/
lemma qcqpV0_def :
    qcqpV0 = fun (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) ↦
      x + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (if b then (1 : ℝ) else -1) else 0) := by
  rfl

/-- Evaluation formula for `qcqpV0`. -/
@[simp] lemma qcqpV0_apply (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    qcqpV0 x b =
      x + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (if b then (1 : ℝ) else -1) else 0) := by
  rfl

/-- Two-component stochastic quadratic constraint `G_j(x, b) = (1 / 2) ‖x‖² ± (1 / 2) x_j - 1`
valued in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def qcqpG (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦
    (1 / 2) * ‖x‖ ^ 2 + (if b then (1 / 2 : ℝ) else -(1 / 2)) * x.ofLp j - 1)

/-- Unapplied definitional formula for `qcqpG`. -/
lemma qcqpG_def :
    qcqpG = fun (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) ↦
      WithLp.toLp 2 (fun j : Fin 2 ↦
        (1 / 2) * ‖x‖ ^ 2 + (if b then (1 / 2 : ℝ) else -(1 / 2)) * x.ofLp j - 1) := by rfl

/-- Coordinate evaluation formula for `qcqpG`. -/
@[simp] lemma qcqpG_ofLp_apply (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) (j : Fin 2) :
    (qcqpG x b).ofLp j =
      (1 / 2) * ‖x‖ ^ 2 + (if b then (1 / 2 : ℝ) else -(1 / 2)) * x.ofLp j - 1 := by rfl

/-- Stochastic constraint gradient `v(x, b, j) = x ± (1 / 2) e_j` associated with `qcqpG`. -/
noncomputable def qcqpV (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) (j : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  x + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = j then (if b then (1 / 2 : ℝ) else -(1 / 2)) else 0)

/-- Unapplied definitional formula for `qcqpV`. -/
lemma qcqpV_def :
    qcqpV = fun (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) (j : Fin 2) ↦
      x + WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = j then (if b then (1 / 2 : ℝ) else -(1 / 2)) else 0) := by rfl

/-- Evaluation formula for `qcqpV`. -/
@[simp] lemma qcqpV_apply (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) (j : Fin 2) :
    qcqpV x b j =
      x + WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = j then (if b then (1 / 2 : ℝ) else -(1 / 2)) else 0) := by rfl

/-! ### Verification of measurability, expectations, Slater condition, and light tails -/

/-- First unit coordinate vector `e₀ = (1, 0) ∈ qcqpSet` used to witness stochastic
non-degeneracy. -/
noncomputable def qcqpPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

/-- `qcqpPoint` belongs to `qcqpSet`. -/
theorem qcqpPoint_mem_qcqpSet : qcqpPoint ∈ qcqpSet := by
  rw [mem_qcqpSet_iff]
  have h : ‖qcqpPoint‖ = |(1 : ℝ)| := norm_toLp_basis_smul 1 0
  linarith [abs_of_pos (zero_lt_one : (0 : ℝ) < 1)]

/-- `qcqpF` is genuinely stochastic at `qcqpPoint ∈ qcqpSet`. -/
theorem qcqpF_point_true_ne_false :
    qcqpF qcqpPoint true ≠ qcqpF qcqpPoint false := by
  have h : ‖qcqpPoint‖ = 1 := by
    simpa [qcqpPoint] using norm_toLp_basis_smul 1 0
  norm_num [qcqpF_apply, qcqpPoint, h]

/-- `qcqpG` is genuinely stochastic at `qcqpPoint ∈ qcqpSet`. -/
theorem qcqpG_point_true_ne_false :
    qcqpG qcqpPoint true ≠ qcqpG qcqpPoint false := by
  intro h
  have h0 := congrArg (fun v ↦ v.ofLp 0) h
  have hn : ‖qcqpPoint‖ = 1 := by simpa [qcqpPoint] using norm_toLp_basis_smul 1 0
  norm_num [qcqpG_ofLp_apply, qcqpPoint, hn] at h0

/-- Joint measurability of `Function.uncurry qcqpF`. -/
theorem measurable_uncurry_qcqpF : Measurable (Function.uncurry qcqpF) := by
  refine measurable_uncurry_bool ?_ ?_ <;>
    exact (continuous_const.mul (continuous_norm.pow 2)).add
      (continuous_const.mul (continuous_ofLp_two 0))

/-- Joint measurability of `Function.uncurry qcqpG`. -/
theorem measurable_uncurry_qcqpG : Measurable (Function.uncurry qcqpG) := by
  have hform : ∀ b : Bool, (fun x ↦ qcqpG x b) = fun x ↦
      ((1 / 2) * ‖x‖ ^ 2 + (if b then (1 / 2 : ℝ) else -(1 / 2)) * x.ofLp 0 - 1) • qcqpBasis 0 +
      ((1 / 2) * ‖x‖ ^ 2 + (if b then (1 / 2 : ℝ) else -(1 / 2)) * x.ofLp 1 - 1) • qcqpBasis 1 := by
    intro b; ext x j; fin_cases j <;> simp [qcqpG_ofLp_apply, qcqpBasis]
  refine measurable_uncurry_bool ?_ ?_ <;> [rw [hform true]; rw [hform false]] <;>
    exact ((((continuous_const.mul (continuous_norm.pow 2)).add
        (continuous_const.mul (continuous_ofLp_two 0))).sub continuous_const).smul
          continuous_const).add
      ((((continuous_const.mul (continuous_norm.pow 2)).add
        (continuous_const.mul (continuous_ofLp_two 1))).sub continuous_const).smul
          continuous_const)

/-- Joint measurability of `Function.uncurry qcqpV0`. -/
theorem measurable_uncurry_qcqpV0 : Measurable (Function.uncurry qcqpV0) :=
  measurable_uncurry_bool (continuous_id.add continuous_const)
    (continuous_id.add continuous_const)

/-- Joint measurability of `Function.uncurry (fun x z ↦ qcqpV x z j)` for each index `j`. -/
theorem measurable_uncurry_qcqpV (j : Fin 2) :
    Measurable (Function.uncurry fun x z ↦ qcqpV x z j) :=
  measurable_uncurry_bool (continuous_id.add continuous_const)
    (continuous_id.add continuous_const)

/-- Expected objective value `fObj qcqpNoiseMeasure qcqpF x = (1 / 2) * ‖x‖ ^ 2`. -/
@[simp] theorem fObj_qcqpF (x : EuclideanSpace ℝ (Fin 2)) :
    fObj qcqpNoiseMeasure qcqpF x = (1 / 2) * ‖x‖ ^ 2 := by
  rw [fObj_def, integral_qcqpNoiseMeasure]
  simp only [qcqpF_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring

/-- Expected constraint value `(gVec qcqpNoiseMeasure qcqpG x).ofLp j = (1 / 2) * ‖x‖ ^ 2 - 1`. -/
theorem gVec_qcqpG_ofLp (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    (gVec qcqpNoiseMeasure qcqpG x).ofLp j = (1 / 2) * ‖x‖ ^ 2 - 1 := by
  rw [gVec_ofLp_apply (integrable_qcqpNoiseMeasure (qcqpG x)) j, integral_qcqpNoiseMeasure]
  simp only [qcqpG_ofLp_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring

/-- Uniform bound `‖qcqpG x b‖ ≤ 3` on `qcqpSet`. -/
theorem norm_qcqpG_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ qcqpSet) (b : Bool) :
    ‖qcqpG x b‖ ≤ 3 := by
  have hx1 : ‖x‖ ≤ 1 := mem_qcqpSet_iff.mp hx
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hsq_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have hcoord : ∀ j : Fin 2, |(qcqpG x b).ofLp j| ≤ 2 := fun j ↦ by
    have hxj : |x.ofLp j| ≤ 1 := (abs_ofLp_le_norm_two x j).trans hx1
    rw [qcqpG_ofLp_apply, abs_le]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      constructor <;> linarith [(abs_le.mp hxj).1, (abs_le.mp hxj).2]
  have h0_sq : ((qcqpG x b).ofLp 0) ^ 2 ≤ 4 := by
    nlinarith [(abs_le.mp (hcoord 0)).1, (abs_le.mp (hcoord 0)).2]
  have h1_sq : ((qcqpG x b).ofLp 1) ^ 2 ≤ 4 := by
    nlinarith [(abs_le.mp (hcoord 1)).1, (abs_le.mp (hcoord 1)).2]
  have hnorm_sq : ‖qcqpG x b‖ ^ 2 ≤ 9 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  nlinarith [norm_nonneg (qcqpG x b)]

/-- Uniform bound `‖qcqpV0 x b‖ ≤ 2` on `qcqpSet`. -/
theorem norm_qcqpV0_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ qcqpSet) (b : Bool) :
    ‖qcqpV0 x b‖ ≤ 2 := by
  have hx1 : ‖x‖ ≤ 1 := mem_qcqpSet_iff.mp hx
  refine (norm_add_le _ _).trans ?_
  rw [norm_toLp_basis_smul]; cases b <;> norm_num <;> linarith

/-- Uniform bound `‖qcqpV x b j‖ ≤ 2` on `qcqpSet`. -/
theorem norm_qcqpV_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ qcqpSet) (b : Bool) (j : Fin 2) :
    ‖qcqpV x b j‖ ≤ 2 := by
  have hx1 : ‖x‖ ≤ 1 := mem_qcqpSet_iff.mp hx
  refine (norm_add_le _ _).trans ?_
  rw [norm_toLp_basis_smul]; cases b <;> norm_num <;> linarith

/-- Subgradient inequality for `qcqpF` and `qcqpV0`. -/
theorem qcqpF_subgrad (x y : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    qcqpF x b + ⟪qcqpV0 x b, y - x⟫_ℝ ≤ qcqpF y b := by
  have hquad := half_norm_sq_add_inner_le x y
  rw [qcqpF_apply, qcqpF_apply, qcqpV0_apply, inner_add_left, inner_toLp_basis_left]
  simp only [PiLp.sub_apply]; linarith

/-- Subgradient inequality for `qcqpG` and `qcqpV`. -/
theorem qcqpG_subgrad (x y : EuclideanSpace ℝ (Fin 2)) (b : Bool) (j : Fin 2) :
    (qcqpG x b).ofLp j + ⟪qcqpV x b j, y - x⟫_ℝ ≤ (qcqpG y b).ofLp j := by
  have hquad := half_norm_sq_add_inner_le x y
  rw [qcqpG_ofLp_apply, qcqpG_ofLp_apply, qcqpV_apply, inner_add_left, inner_toLp_basis_left]
  simp only [PiLp.sub_apply]; linarith

/-- Strict Slater feasibility `(gVec qcqpNoiseMeasure qcqpG 0).ofLp j ≤ -1` at `0 ∈ qcqpSet`. -/
theorem slater_qcqpG_zero (j : Fin 2) :
    (gVec qcqpNoiseMeasure qcqpG 0).ofLp j ≤ -(1 : ℝ) := by
  rw [gVec_qcqpG_ofLp]; norm_num

/-- The origin `0` is an optimal solution to the stochastic QCQP `(qcqpSet, qcqpNoiseMeasure,
qcqpF, qcqpG)`. -/
theorem isOptimal_qcqp_zero : IsOptimal qcqpSet qcqpNoiseMeasure qcqpF qcqpG 0 := by
  rw [isOptimal_iff]
  refine ⟨⟨zero_mem_qcqpSet, fun j ↦ by rw [gVec_qcqpG_ofLp]; norm_num⟩, fun z _ ↦ ?_⟩
  simp only [fObj_qcqpF, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero]
  positivity

/-- Light-tail moment condition for `qcqpG` with scale parameter `σc = 1`. -/
theorem lightTail_qcqpG {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ qcqpSet) (j : Fin 2) :
    ∫ z, Real.exp
        (((qcqpG x z).ofLp j - (gVec qcqpNoiseMeasure qcqpG x).ofLp j) ^ 2 / (1 : ℝ) ^ 2)
      ∂qcqpNoiseMeasure ≤ Real.exp 1 := by
  have hxj : |x.ofLp j| ≤ 1 := (abs_ofLp_le_norm_two x j).trans (mem_qcqpSet_iff.mp hx)
  have hsqj : (x.ofLp j) ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hxj).1, (abs_le.mp hxj).2]
  have hpt : ∀ b : Bool, Real.exp
      (((qcqpG x b).ofLp j - (gVec qcqpNoiseMeasure qcqpG x).ofLp j) ^ 2 / (1 : ℝ) ^ 2) ≤
        Real.exp 1 := fun b ↦ by
    apply Real.exp_le_exp.mpr; rw [qcqpG_ofLp_apply, gVec_qcqpG_ofLp]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith
  rw [integral_qcqpNoiseMeasure]; simp only [smul_eq_mul]; linarith [hpt true, hpt false]

/-- Light-tail moment condition for `qcqpF` with scale parameter `σo = 1`. -/
theorem lightTail_qcqpF {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ qcqpSet) :
    ∫ z, Real.exp ((qcqpF x z - fObj qcqpNoiseMeasure qcqpF x) ^ 2 / (1 : ℝ) ^ 2)
      ∂qcqpNoiseMeasure ≤ Real.exp 1 := by
  have hx0 : |x.ofLp 0| ≤ 1 := (abs_ofLp_le_norm_two x 0).trans (mem_qcqpSet_iff.mp hx)
  have hsq0 : (x.ofLp 0) ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hx0).1, (abs_le.mp hx0).2]
  have hpt : ∀ b : Bool,
      Real.exp ((qcqpF x b - fObj qcqpNoiseMeasure qcqpF x) ^ 2 / (1 : ℝ) ^ 2) ≤
        Real.exp 1 := fun b ↦ by
    apply Real.exp_le_exp.mpr; rw [qcqpF_apply, fObj_qcqpF]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith
  rw [integral_qcqpNoiseMeasure]; simp only [smul_eq_mul]; linarith [hpt true, hpt false]

/-! ### Single-constraint (`n = 2, p = 1`) closed-form subproblem instantiation -/

/-- First constraint projection of `qcqpG` into `EuclideanSpace ℝ (Fin 1)` for instantiating the
`p = 1` closed-form subproblem theorem on `qcqpSet ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def qcqpGOne (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (qcqpG x b).ofLp 0)

/-- First constraint subgradient family for `qcqpGOne` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def qcqpVOne (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) (_ : Fin 1) :
    EuclideanSpace ℝ (Fin 2) :=
  qcqpV x b 0

/-- Closed-form primal subproblem update at `(yk, lam) = (0, 0)` on `qcqpSet ⊆ ℝ²` for `p = 1`
whenever `1 ≤ α` and `0 < σ`. -/
theorem qcqp_slpmmStep_zero_eq_phiSubpStationaryOne {σ α : ℝ} (hσ : 0 < σ) (hα : 1 ≤ α)
    (b : Bool) :
    slpmmStep qcqpSet σ α 0 0 (qcqpV0 0 b) (qcqpGOne 0 b) (qcqpVOne 0 b) =
      phiSubpStationaryOne (subpCoeffA σ α (qcqpVOne 0 b) 0)
        (subpCoeffB σ α 0 (qcqpGOne 0 b) (qcqpVOne 0 b) 0 0) (subpCoeffC α (qcqpV0 0 b) 0) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  apply slpmmStep_eq_phiSubpStationaryOne_of_mem convex_qcqpSet hσ hα_pos
  have hle : -⟪subpCoeffA σ α (qcqpVOne 0 b) 0, subpCoeffC α (qcqpV0 0 b) 0⟫_ℝ +
      subpCoeffB σ α 0 (qcqpGOne 0 b) (qcqpVOne 0 b) 0 0 ≤ 0 := by
    have hpos_term : 0 ≤ Real.sqrt (σ / α) * (1 + 1 / (2 * α)) := by positivity
    rw [subpCoeffA_apply, subpCoeffB_apply, subpCoeffC_def]
    simp only [qcqpVOne, qcqpGOne, qcqpV_apply, qcqpV0_apply, qcqpG_ofLp_apply, zero_add, sub_zero,
      PiLp.zero_apply, zero_div, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, inner_zero_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [inner_toLp_basis_left]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have heq : -(1 / α * (Real.sqrt (σ / α) * (-(1 / 2) * -1))) + Real.sqrt (σ / α) * (0 - 1) =
          -(Real.sqrt (σ / α) * (1 + 1 / (2 * α))) := by ring
      linarith
    · have heq : -(1 / α * (Real.sqrt (σ / α) * (1 / 2 * 1))) + Real.sqrt (σ / α) * (0 - 1) =
          -(Real.sqrt (σ / α) * (1 + 1 / (2 * α))) := by ring
      linarith
  rw [phiSubpStationaryOne_of_le hle, mem_qcqpSet_iff, norm_neg, subpCoeffC_def]
  simp only [qcqpV0_apply, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hα_pos), norm_toLp_basis_smul]
  have h1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  cases b <;> norm_num <;> linarith

/-! ### Joint `n = 2, p = 2` non-vacuity instantiation of expected and high-probability rates -/

private lemma exp_neg_three_lt_quarter : Real.exp (-3 : ℝ) < 1 / 4 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have he3_eq : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he3_gt : (4 : ℝ) < Real.exp 3 := by
    rw [← he3_eq]
    calc (4 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := by gcongr
  have hmul : Real.exp (-3 : ℝ) * Real.exp 3 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-3 : ℝ)]

private lemma pos_constraint_confidence_at_three :
    0 < 1 - Real.exp (-3 : ℝ) - Real.exp (-3 : ℝ) := by linarith [exp_neg_three_lt_quarter]

private lemma pos_objective_confidence_at_three :
    0 < 1 - 2 * Real.exp (-3 : ℝ) - 2 * Real.exp (-3 : ℝ) := by
  linarith [exp_neg_three_lt_quarter]

/-- Joint convergence rates on the concrete two-variable, two-constraint stochastic QCQP model
`(qcqpSet, qcqpNoiseMeasure, qcqpF, qcqpG, qcqpV0, qcqpV, qcqpSampleMeasure, qcqpSample)`
simultaneously establishing stochastic non-degeneracy, optimality of `0`, expected constraint and
objective `O(1 / √K)` rates, and high-probability constraint and objective convergence rates for
all `1 ≤ K` with strictly positive confidence at `ρ = 3`. -/
theorem qcqp_joint_convergence_rates :
    qcqpPoint ∈ qcqpSet ∧
    qcqpF qcqpPoint true ≠ qcqpF qcqpPoint false ∧
    qcqpG qcqpPoint true ≠ qcqpG qcqpPoint false ∧
    IsOptimal qcqpSet qcqpNoiseMeasure qcqpF qcqpG 0 ∧
    (∀ K : ℕ, 1 ≤ K → ∀ i : Fin 2,
      ∫ ω, (gVec qcqpNoiseMeasure qcqpG (slpmmAvg qcqpSet qcqpG qcqpV0 qcqpV
          (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) 0 qcqpSample K ω)).ofLp i
        ∂qcqpSampleMeasure ≤
        ((1 + Real.sqrt ((2 : ℕ) : ℝ) * (2 : ℝ) ^ 2) * kappaBar 2 3 2 2 1 2 + 2 * 2) /
            Real.sqrt (K : ℝ) +
          ((1 + Real.sqrt ((2 : ℕ) : ℝ) * (2 : ℝ) ^ 2) * kappa2 2 3 2 1 2 +
            Real.sqrt ((2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ 2) / (K : ℝ)) ∧
    (∀ K : ℕ, 1 ≤ K →
      (∫ ω, fObj qcqpNoiseMeasure qcqpF (slpmmAvg qcqpSet qcqpG qcqpV0 qcqpV
          (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) 0 qcqpSample K ω) ∂qcqpSampleMeasure) -
        fObj qcqpNoiseMeasure qcqpF 0 ≤
        ((2 : ℝ) ^ 2 + (3 : ℝ) ^ 2 + (2 : ℝ) ^ 2) / (2 * Real.sqrt (K : ℝ))) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ ρ : ℝ, 0 ≤ ρ → ∀ i : Fin 2,
      qcqpSampleMeasure.real {ω | (gVec qcqpNoiseMeasure qcqpG (slpmmAvg qcqpSet qcqpG qcqpV0
          qcqpV (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) 0 qcqpSample K ω)).ofLp i ≤
        (theta1 2 3 2 1 2 1 * ρ + theta2 2 3 2 2 1 2 +
            theta3 2 3 2 1 2 * Real.log ((K : ℝ) + 1)) / Real.sqrt (K : ℝ) +
          theta4 2 3 2 1 2 / (K : ℝ)} ≥
        1 - Real.exp (-ρ ^ 2 / 3) - Real.exp (-ρ)) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ ρ : ℝ, 0 ≤ ρ →
      qcqpSampleMeasure.real {ω | fObj qcqpNoiseMeasure qcqpF (slpmmAvg qcqpSet qcqpG qcqpV0
          qcqpV (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ)) 0 qcqpSample K ω) -
        fObj qcqpNoiseMeasure qcqpF 0 ≤
        Real.sqrt (2 * ρ) * 3 *
          ((kappa0 2 1 2 + kappa1 1 2 + 2 * kappa3 2 3 2 1 2) / Real.sqrt (K : ℝ) +
            ((16 * (beta0 2 3 2 2) ^ 2 / 1) * (ρ + Real.log (K : ℝ))) / Real.sqrt (K : ℝ) +
            kappa2 2 3 2 1 2 / (K : ℝ)) +
          2 * 1 * ρ / Real.sqrt (K : ℝ) + theta5 3 2 2 / Real.sqrt (K : ℝ)} ≥
        1 - 2 * Real.exp (-ρ ^ 2 / 3) - 2 * Real.exp (-ρ)) ∧
    0 < 1 - Real.exp (-3 : ℝ) - Real.exp (-3 : ℝ) ∧
    0 < 1 - 2 * Real.exp (-3 : ℝ) - 2 * Real.exp (-3 : ℝ) := by
  refine ⟨qcqpPoint_mem_qcqpSet, qcqpF_point_true_ne_false, qcqpG_point_true_ne_false,
    isOptimal_qcqp_zero,
    fun K hK i ↦ expected_constraint_rate qcqpSet_nonempty isCompact_qcqpSet convex_qcqpSet
      (fun _ hx _ hy ↦ norm_sub_le_two_of_mem_qcqpSet hx hy)
      measurable_uncurry_qcqpG measurable_uncurry_qcqpV0 measurable_uncurry_qcqpV
      (fun _ hx z ↦ norm_qcqpG_le hx z) (fun _ hx z ↦ norm_qcqpV0_le hx z)
      (fun _ hx z j ↦ norm_qcqpV_le hx z j) (by norm_num)
      (fun x _ y _ z j ↦ qcqpG_subgrad x y z j) zero_mem_qcqpSet zero_mem_qcqpSet
      zero_lt_one slater_qcqpG_zero measurable_qcqpSample iIndepFun_qcqpSample map_qcqpSample hK i,
    fun K hK ↦ expected_objective_rate qcqpSet_nonempty isCompact_qcqpSet convex_qcqpSet
      (fun _ hx _ hy ↦ norm_sub_le_two_of_mem_qcqpSet hx hy)
      measurable_uncurry_qcqpF measurable_uncurry_qcqpG
      measurable_uncurry_qcqpV0 measurable_uncurry_qcqpV
      (fun x _ ↦ integrable_qcqpNoiseMeasure (qcqpF x))
      (fun _ hx z ↦ norm_qcqpG_le hx z) (fun _ hx z ↦ norm_qcqpV0_le hx z)
      (fun _ hx z j ↦ norm_qcqpV_le hx z j) (by norm_num)
      (fun x _ y _ z ↦ qcqpF_subgrad x y z) (fun x _ y _ z j ↦ qcqpG_subgrad x y z j)
      zero_mem_qcqpSet isOptimal_qcqp_zero measurable_qcqpSample iIndepFun_qcqpSample
      map_qcqpSample hK,
    fun K hK ρ hρ i ↦ high_prob_constraint_rate qcqpSet_nonempty isCompact_qcqpSet convex_qcqpSet
      (fun _ hx _ hy ↦ norm_sub_le_two_of_mem_qcqpSet hx hy)
      measurable_uncurry_qcqpG measurable_uncurry_qcqpV0 measurable_uncurry_qcqpV
      (fun _ hx z ↦ norm_qcqpG_le hx z) (fun _ hx z ↦ norm_qcqpV0_le hx z)
      (fun _ hx z j ↦ norm_qcqpV_le hx z j) (by norm_num)
      (fun x _ y _ z j ↦ qcqpG_subgrad x y z j) zero_mem_qcqpSet zero_mem_qcqpSet
      zero_lt_one slater_qcqpG_zero measurable_qcqpSample iIndepFun_qcqpSample map_qcqpSample
      zero_lt_one (fun _ hx j ↦ lightTail_qcqpG hx j) hK hρ i,
    fun K hK ρ hρ ↦ high_prob_objective_rate qcqpSet_nonempty isCompact_qcqpSet convex_qcqpSet
      (fun _ hx _ hy ↦ norm_sub_le_two_of_mem_qcqpSet hx hy)
      measurable_uncurry_qcqpF measurable_uncurry_qcqpG
      measurable_uncurry_qcqpV0 measurable_uncurry_qcqpV
      (fun _ hx z ↦ norm_qcqpG_le hx z) (fun _ hx z ↦ norm_qcqpV0_le hx z)
      (fun _ hx z j ↦ norm_qcqpV_le hx z j) (by norm_num)
      (fun x _ y _ z ↦ qcqpF_subgrad x y z) (fun x _ y _ z j ↦ qcqpG_subgrad x y z j)
      zero_mem_qcqpSet zero_mem_qcqpSet zero_lt_one slater_qcqpG_zero isOptimal_qcqp_zero
      measurable_qcqpSample iIndepFun_qcqpSample map_qcqpSample zero_lt_one
      (fun x _ ↦ integrable_qcqpNoiseMeasure _) (fun _ hx ↦ lightTail_qcqpF hx) hK hρ,
    pos_constraint_confidence_at_three, pos_objective_confidence_at_three⟩

/-- Existential joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `Fin 2` expectation
constraints packaging `(qcqpSet, qcqpNoiseMeasure, qcqpF, qcqpG, qcqpV0, qcqpV,
qcqpSampleMeasure, qcqpSample, qcqpPoint)` so that every hypothesis and rate conclusion across
expected and high-probability SLPMM convergence holds simultaneously on a single multi-dimensional
non-deterministic problem instance. -/
theorem exists_qcqp_joint_convergence_witness :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (Pξ : Measure Bool)
      (F : EuclideanSpace ℝ (Fin 2) → Bool → ℝ)
      (G v0 : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2) → Bool → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (P : Measure (ℕ → Bool)) (ξ : ℕ → (ℕ → Bool) → Bool)
      (x_ne : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure Pξ ∧ IsProbabilityMeasure P ∧
      C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ k, Measurable (ξ k)) ∧ iIndepFun ξ P ∧ (∀ k, Measure.map (ξ k) P = Pξ) ∧
      x_ne ∈ C ∧ F x_ne true ≠ F x_ne false ∧ G x_ne true ≠ G x_ne false ∧
      IsOptimal C Pξ F G 0 ∧
      (∀ K : ℕ, 1 ≤ K → ∀ i : Fin 2,
        ∫ ω, (gVec Pξ G (slpmmAvg C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ))
            0 ξ K ω)).ofLp i ∂P ≤
          ((1 + Real.sqrt ((2 : ℕ) : ℝ) * (2 : ℝ) ^ 2) * kappaBar 2 3 2 2 1 2 + 2 * 2) /
              Real.sqrt (K : ℝ) +
            ((1 + Real.sqrt ((2 : ℕ) : ℝ) * (2 : ℝ) ^ 2) * kappa2 2 3 2 1 2 +
              Real.sqrt ((2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ 2) / (K : ℝ)) ∧
      (∀ K : ℕ, 1 ≤ K →
        (∫ ω, fObj Pξ F (slpmmAvg C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ))
            0 ξ K ω) ∂P) - fObj Pξ F 0 ≤
          ((2 : ℝ) ^ 2 + (3 : ℝ) ^ 2 + (2 : ℝ) ^ 2) / (2 * Real.sqrt (K : ℝ))) ∧
      (∀ K : ℕ, 1 ≤ K → ∀ ρ : ℝ, 0 ≤ ρ → ∀ i : Fin 2,
        P.real {ω | (gVec Pξ G (slpmmAvg C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ))
              0 ξ K ω)).ofLp i ≤
            (theta1 2 3 2 1 2 1 * ρ + theta2 2 3 2 2 1 2 +
                theta3 2 3 2 1 2 * Real.log ((K : ℝ) + 1)) / Real.sqrt (K : ℝ) +
              theta4 2 3 2 1 2 / (K : ℝ)} ≥
          1 - Real.exp (-ρ ^ 2 / 3) - Real.exp (-ρ)) ∧
      (∀ K : ℕ, 1 ≤ K → ∀ ρ : ℝ, 0 ≤ ρ →
        P.real {ω | fObj Pξ F (slpmmAvg C G v0 v (1 / Real.sqrt (K : ℝ)) (Real.sqrt (K : ℝ))
              0 ξ K ω) - fObj Pξ F 0 ≤
            Real.sqrt (2 * ρ) * 3 *
               ((kappa0 2 1 2 + kappa1 1 2 + 2 * kappa3 2 3 2 1 2) / Real.sqrt (K : ℝ) +
                ((16 * (beta0 2 3 2 2) ^ 2 / 1) * (ρ + Real.log (K : ℝ))) /
                  Real.sqrt (K : ℝ) +
                kappa2 2 3 2 1 2 / (K : ℝ)) +
              2 * 1 * ρ / Real.sqrt (K : ℝ) + theta5 3 2 2 / Real.sqrt (K : ℝ)} ≥
          1 - 2 * Real.exp (-ρ ^ 2 / 3) - 2 * Real.exp (-ρ)) ∧
      0 < 1 - Real.exp (-3 : ℝ) - Real.exp (-3 : ℝ) ∧
      0 < 1 - 2 * Real.exp (-3 : ℝ) - 2 * Real.exp (-3 : ℝ) := by
  obtain ⟨hx_ne, hF_ne, hG_ne, hopt, he_c, he_o, hp_c, hp_o, hc3, ho3⟩ :=
    qcqp_joint_convergence_rates
  exact ⟨qcqpSet, qcqpNoiseMeasure, qcqpF, qcqpG, qcqpV0, qcqpV, qcqpSampleMeasure, qcqpSample,
    qcqpPoint, inferInstance, inferInstance, qcqpSet_nonempty, isCompact_qcqpSet, convex_qcqpSet,
    measurable_qcqpSample, iIndepFun_qcqpSample, map_qcqpSample,
    hx_ne, hF_ne, hG_ne, hopt, he_c, he_o, hp_c, hp_o, hc3, ho3⟩

/-! ### Sharpness counterexample for omitting `t = 0` in the piecewise drift bound -/

/-- Fair-coin probability space, filtration `ℱ` with `ℱ 0 = ⊥`, and adapted process `Z` with
`Z 0 = 0` satisfying the unit step bound and unit piecewise drift condition for all `1 ≤ t`, yet
violating both the expectation bound and the tail bound (at level `1 / 2`) at `t = 1`. -/
theorem exists_lemma5_one_le_counterexample :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧ ℱ 0 = ⊥ ∧ Z 0 = 0 ∧
      Z 1 true ≠ Z 1 false ∧
      (∀ t ≥ 1, ∀ᵐ ω ∂μ, |Z (t + 1) ω - Z t ω| ≤ (1 : ℝ)) ∧
      (∀ t ≥ 1, ∀ᵐ ω ∂μ, (1 : ℝ) ≤ Z t ω →
        μ[fun ω' ↦ Z (t + 1) ω' - Z t ω' | ℱ t] ω ≤ -(1 : ℝ) * 1) ∧
      (1 : ℝ) + 1 * 1 + 1 * (4 * 1 ^ 2 / 1) * Real.log (8 * 1 ^ 2 / 1 ^ 2) <
        ∫ ω, Z 1 ω ∂μ ∧
      (1 / 2 : ℝ) < μ.real {ω | 1 + 1 * 1 + 1 * (4 * 1 ^ 2 / 1) * Real.log (8 * 1 ^ 2 / 1 ^ 2) +
        1 * (4 * 1 ^ 2 / 1) * Real.log (1 / (1 / 2)) ≤ Z 1 ω} := by
  obtain ⟨μ, ℱ₀, Z₀, hprob, hadp₀, _, hne, hstep₀, hdrift₀, hviol1, hviol2⟩ :=
    ProbabilityTheory.exists_nontrivial_one_le_piecewise_drift_counterexample
  let Z : ℕ → Bool → ℝ | 0 => 0 | k + 1 => Z₀ (k + 1)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun | 0 => ⊥ | k + 1 => ℱ₀ (k + 1)
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ _ => cases j with | zero => omega | succ _ => exact ℱ₀.mono hij
      le' := fun | 0 => bot_le | k + 1 => ℱ₀.le (k + 1) }
  have hadp : StronglyAdapted ℱ Z := fun | 0 => stronglyMeasurable_zero | k + 1 => hadp₀ (k + 1)
  have hstep : ∀ t ≥ 1, ∀ᵐ ω ∂μ, |Z (t + 1) ω - Z t ω| ≤ (1 : ℝ) := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; exact hstep₀ (k + 1) ht
  have hdrift : ∀ t ≥ 1, ∀ᵐ ω ∂μ, (1 : ℝ) ≤ Z t ω →
      μ[fun ω' ↦ Z (t + 1) ω' - Z t ω' | ℱ t] ω ≤ -(1 : ℝ) * 1 := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; exact hdrift₀ (k + 1) ht
  exact ⟨μ, ℱ, Z, hprob, hadp, rfl, rfl, hne, hstep, hdrift, hviol1, hviol2⟩

end Papers.arxiv_2106_11577
