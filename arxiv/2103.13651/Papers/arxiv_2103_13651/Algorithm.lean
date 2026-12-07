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

public import Papers.arxiv_2103_13651.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# IR-NS Algorithm Properties, Lemma 2.1–2.3, and Infeasibility Summability

Formalizes convexity and uniform bounds for the SAA and population objectives, trajectory
projections for `Papers.arxiv_2103_13651.IsIRNSTrajectory`, general inner-product and Loewner
subgradient Armijo line search (Lemma 2.1), penalty parameter convergence (Lemma 2.2), Step S3
well-definedness (Lemma 2.3), and infeasibility summability (eq. (2.5)) from Section 2 and the
start of Section 3 of Krejic, Krklec Jerinkic, and Ostojic (`arXiv:2103.13651v6`).

## Main declarations

* `Papers.arxiv_2103_13651.convexOn_saaObjective`,
  `Papers.arxiv_2103_13651.le_saaObjective_of_pos`,
  `Papers.arxiv_2103_13651.saaObjective_le_of_pos`: convexity and uniform bounds for
  `Papers.arxiv_2103_13651.saaObjective`.
* `Papers.arxiv_2103_13651.StochasticOptProblem.convex_objective`,
  `Papers.arxiv_2103_13651.StochasticOptProblem.bddBelow_objective`: convexity and lower bound
  for `Papers.arxiv_2103_13651.StochasticOptProblem.objective` under Assumption A1.
* `Papers.arxiv_2103_13651.armijo_exists_of_assumptions`,
  `Papers.arxiv_2103_13651.armijo_exists_of_loewner`:
  Lemma 2.1 in general real inner product spaces and under Loewner-bounded directions.
* `Papers.arxiv_2103_13651.IsIRNSTrajectory.*`: component projections for
  `Papers.arxiv_2103_13651.IsIRNSTrajectory`.
* `Papers.arxiv_2103_13651.penalty_antitone_pos_tendsto`: Lemma 2.2.
* `Papers.arxiv_2103_13651.step3_wellDefined_of_loewner`,
  `Papers.arxiv_2103_13651.step3_wellDefined_uniform_of_loewner`: Lemma 2.3.
* `Papers.arxiv_2103_13651.irnsSummabilityBound`,
  `Papers.arxiv_2103_13651.irnsSummabilityBound_def`,
  `Papers.arxiv_2103_13651.irnsSummabilityBound_apply`,
  `Papers.arxiv_2103_13651.irnsSummabilityBound_pos`,
  `Papers.arxiv_2103_13651.summable_and_tendsto_zero_h`,
  `Papers.arxiv_2103_13651.summable_and_tendsto_zero_h_le_bound`,
  `Papers.arxiv_2103_13651.tendsto_N_atTop_of_pos`: summability estimate `∑' k, h (N k) ≤ C₁`
  (eq. (2.5)), explicit deterministic bound, infeasibility vanishing `h (N k) → 0`, and
  `N_k → ∞` for strictly positive `h`.

## Source correspondence

* `oktobar_NKNKJTO_clean.tex` (`arXiv:2103.13651v6`):
  - `Assumption A1`, `Assumption A2`, `Assumption A3`: properties on
    `Papers.arxiv_2103_13651.StochasticOptProblem` and
    `Papers.arxiv_2103_13651.IsIRNSTrajectory`.
  - `Lemma 2.1`:
    `Papers.arxiv_2103_13651.armijo_exists_of_assumptions`,
    `Papers.arxiv_2103_13651.armijo_exists_of_loewner`.
  - `Lemma 2.2`: `Papers.arxiv_2103_13651.penalty_antitone_pos_tendsto`.
  - `Lemma 2.3` & eq. (2.5):
    `Papers.arxiv_2103_13651.step3_wellDefined_of_loewner`,
    `Papers.arxiv_2103_13651.step3_wellDefined_uniform_of_loewner`,
    `Papers.arxiv_2103_13651.summable_and_tendsto_zero_h`,
    `Papers.arxiv_2103_13651.summable_and_tendsto_zero_h_le_bound`,
    `Papers.arxiv_2103_13651.tendsto_N_atTop_of_pos`.
-/

public section

open Filter Matrix MeasureTheory Optimization Set Topology
open scoped InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2103_13651

section ProblemAndAssumptions

/-- Convexity of the SAA objective when `F(·, ξ)` is convex for every `ξ`. -/
theorem convexOn_saaObjective {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → Ξ → ℝ} (hconv : ∀ ξval : Ξ, ConvexOn ℝ Set.univ (fun x ↦ F x ξval))
    (sample : ℕ → Ξ) (N : ℕ) :
    ConvexOn ℝ Set.univ (saaObjective F sample N) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [saaObjective_apply, smul_eq_mul]
  have hsum : ∑ i ∈ Finset.range N, F (a • x + b • y) (sample i) ≤
      ∑ i ∈ Finset.range N, (a * F x (sample i) + b * F y (sample i)) :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using (hconv (sample i)).2 (mem_univ x) (mem_univ y) ha hb hab
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
  calc (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F (a • x + b • y) (sample i)
      ≤ (N : ℝ)⁻¹ * (a * ∑ i ∈ Finset.range N, F x (sample i) +
          b * ∑ i ∈ Finset.range N, F y (sample i)) :=
        mul_le_mul_of_nonneg_left hsum hinv
    _ = a * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F x (sample i)) +
          b * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F y (sample i)) := by ring

/-- Uniform lower bound on the SAA objective for `N ≥ 1`. -/
theorem le_saaObjective_of_pos {E Ξ : Type*} {F : E → Ξ → ℝ} {C : ℝ}
    (hbdd : ∀ x ξval, C ≤ F x ξval) (sample : ℕ → Ξ) {N : ℕ} (hN : 0 < N) (x : E) :
    C ≤ saaObjective F sample N x := by
  simp only [saaObjective_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : (N : ℝ) * C ≤ ∑ i ∈ Finset.range N, F x (sample i) := by
    calc (N : ℝ) * C = ∑ _i ∈ Finset.range N, C := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range N, F x (sample i) := Finset.sum_le_sum fun i _ ↦ hbdd x (sample i)
  calc C = (N : ℝ)⁻¹ * ((N : ℝ) * C) := by field_simp [hN_pos.ne']
    _ ≤ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F x (sample i) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Uniform upper bound on the SAA objective at `x` when `F x ξ ≤ C₀` for all `ξ` and `N ≥ 1`. -/
theorem saaObjective_le_of_pos {E Ξ : Type*} {F : E → Ξ → ℝ} {C₀ : ℝ} {x : E}
    (hbdd : ∀ ξval, F x ξval ≤ C₀) (sample : ℕ → Ξ) {N : ℕ} (hN : 0 < N) :
    saaObjective F sample N x ≤ C₀ := by
  simp only [saaObjective_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ i ∈ Finset.range N, F x (sample i) ≤ (N : ℝ) * C₀ := by
    calc ∑ i ∈ Finset.range N, F x (sample i) ≤ ∑ _i ∈ Finset.range N, C₀ :=
          Finset.sum_le_sum fun i _ ↦ hbdd (sample i)
      _ = (N : ℝ) * C₀ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F x (sample i)
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * C₀) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C₀ := by field_simp [hN_pos.ne']

/-- Assumption A1 implies the expected objective `f(x) = E[F(x, ξ)]` is convex on `E`. -/
theorem StochasticOptProblem.convex_objective {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ) :
    ConvexOn ℝ Set.univ prob.objective := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [StochasticOptProblem.objective_apply, smul_eq_mul]
  have hint_rhs : Integrable (fun ξval ↦ a * prob.F x ξval + b * prob.F y ξval) prob.P :=
    ((prob.integrable_F x).const_mul a).add ((prob.integrable_F y).const_mul b)
  have hmono : (fun ξval ↦ prob.F (a • x + b • y) ξval) ≤
      (fun ξval ↦ a * prob.F x ξval + b * prob.F y ξval) := fun ξval ↦ by
    simpa only [smul_eq_mul] using (prob.convex_F ξval).2 (mem_univ x) (mem_univ y) ha hb hab
  calc ∫ ξval, prob.F (a • x + b • y) ξval ∂prob.P
      ≤ ∫ ξval, (a * prob.F x ξval + b * prob.F y ξval) ∂prob.P :=
        integral_mono (prob.integrable_F _) hint_rhs hmono
    _ = a * (∫ ξval, prob.F x ξval ∂prob.P) + b * (∫ ξval, prob.F y ξval ∂prob.P) := by
        rw [integral_add ((prob.integrable_F x).const_mul a) ((prob.integrable_F y).const_mul b),
          integral_const_mul, integral_const_mul]

/-- Assumption A1 implies the expected objective `f(x) = E[F(x, ξ)]` is bounded below by
`prob.lowerBound`. -/
theorem StochasticOptProblem.bddBelow_objective {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ) (x : E) :
    prob.lowerBound ≤ prob.objective x := by
  rw [StochasticOptProblem.objective_apply]
  have hconst : prob.lowerBound = ∫ _ξval, prob.lowerBound ∂prob.P := by simp
  conv_lhs => rw [hconst]
  exact integral_mono (integrable_const _) (prob.integrable_F x)
    fun ξval ↦ prob.bddBelow_F x ξval

/-- **Lemma 2.1 (general real inner product space)**:
Under Assumptions A1 (`hfN` convex) and A2 (`g₀ ∈ ∂f_N(x)`, `‖p‖ ≤ M ‖g₀‖`, and
`⟪g, p⟫ ≤ -(m/2) ‖g₀‖^2` for all `g ∈ ∂f_N(x)` with `m > 0`, `M > 0`), there exist `γ ∈ (0, 1)`
and `τ > 0` such that the subgradient Armijo condition `f_N(x + α p) ≤ f_N(x) - γ α ‖p‖^2` holds
for all `α ∈ [0, τ]`. -/
theorem armijo_exists_of_assumptions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {fN : E → ℝ} (hfN : ConvexOn ℝ Set.univ fN) {x p g₀ : E} {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hg₀_mem : g₀ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (fN z : EReal)) x)
    (hp_norm : ‖p‖ ≤ M * ‖g₀‖)
    (hp_desc : ∀ g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (fN z : EReal)) x,
      inner ℝ g p ≤ -(m / 2) * ‖g₀‖ ^ 2) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ τ > 0,
      ∀ α ∈ Set.Icc (0 : ℝ) τ, SatisfiesSubgradientArmijo fN x p γ α := by
  have hne : ((fun g ↦ inner ℝ g p) ''
      TauCeti.subdifferential (innerₗ E) (fun z ↦ (fN z : EReal)) x).Nonempty :=
    ⟨inner ℝ g₀ p, g₀, hg₀_mem, rfl⟩
  have hsup : sSup ((fun g ↦ inner ℝ g p) ''
      TauCeti.subdifferential (innerₗ E) (fun z ↦ (fN z : EReal)) x) ≤
      -(m / 2) * ‖g₀‖ ^ 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hp_desc g hg
  let γ : ℝ := min (1 / 2) (m / (4 * M ^ 2))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_lt1 : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hγ_lt2 : γ < m / (2 * M ^ 2) := (min_le_right _ _).trans_lt (by
    have hpos : 0 < m / (2 * M ^ 2) := by positivity
    calc m / (4 * M ^ 2) = (1 / 2) * (m / (2 * M ^ 2)) := by ring
      _ < m / (2 * M ^ 2) := by linarith)
  obtain ⟨τ, hτ, harm⟩ := exists_subgradientArmijo_bound hfN hm hM hp_norm hsup hγ_pos hγ_lt2
  exact ⟨γ, ⟨hγ_pos, hγ_lt1⟩, τ, hτ, harm⟩

/-- **Lemma 2.1**: Under Assumptions A1 (`hfN` convex) and A2
(Loewner-bounded matrix `m I ⪯ B ⪯ M I` with `0 < m ≤ M`, direction `p = -B g₀` with
`g₀ ∈ ∂f_N(x)`, and `sup_{g ∈ ∂f_N(x)} ⟪g, p⟫ ≤ -(m/2) ‖g₀‖^2`), there exist `γ ∈ (0, 1)` and
`τ > 0` such that the subgradient Armijo condition `f_N(x + α p) ≤ f_N(x) - γ α ‖p‖^2` holds
for all `α ∈ [0, τ]`. -/
theorem armijo_exists_of_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fN : EuclideanSpace ℝ ι → ℝ} (hfN : ConvexOn ℝ Set.univ fN)
    {x g₀ : EuclideanSpace ℝ ι} {m M : ℝ} {B : Matrix ι ι ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hB : IsLoewnerBounded m M B)
    (hg₀_mem : g₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (fN z : EReal)) x)
    (hp_desc : ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (fN z : EReal)) x,
      inner ℝ g (-WithLp.toLp 2 (B *ᵥ WithLp.ofLp g₀)) ≤ -(m / 2) * ‖g₀‖ ^ 2) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ τ > 0,
      ∀ α ∈ Set.Icc (0 : ℝ) τ,
        SatisfiesSubgradientArmijo fN x (-WithLp.toLp 2 (B *ᵥ WithLp.ofLp g₀)) γ α := by
  have hM : 0 < M := hm.trans_le hmM
  have hp_norm : ‖-WithLp.toLp 2 (B *ᵥ WithLp.ofLp g₀)‖ ≤ M * ‖g₀‖ := by
    rw [norm_neg]; exact hB.norm_toLp_mulVec_le hm.le hM.le g₀
  exact armijo_exists_of_assumptions hfN hm hM hg₀_mem hp_norm hp_desc

end ProblemAndAssumptions

section AlgorithmAndBasicLemmas

section Projections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}

/-- Positive `β` constant from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.beta_pos (hrun : IsIRNSTrajectory h f run) : 0 < run.β := hrun.2.2.1

/-- Positive `γ` constant from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.gamma_pos (hrun : IsIRNSTrajectory h f run) : 0 < run.γ := hrun.2.2.2.1

/-- Positive `m` constant from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.m_pos (hrun : IsIRNSTrajectory h f run) : 0 < run.m := hrun.2.2.2.2.2.1

/-- Nonnegativity of `h` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.h_nonneg (hrun : IsIRNSTrajectory h f run) (N : ℕ) : 0 ≤ h N :=
  hrun.2.2.2.2.2.2.2.1 N

/-- Antitonicity of `h` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.h_antitone (hrun : IsIRNSTrajectory h f run) : Antitone h :=
  hrun.2.2.2.2.2.2.2.2.1

/-- Global convexity of `f` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.convex_f (hrun : IsIRNSTrajectory h f run) : ConvexOn ℝ Set.univ f :=
  hrun.2.2.2.2.2.2.2.2.2.2.1

/-- Global lower bound on `f` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.bddBelow_f (hrun : IsIRNSTrajectory h f run) (z : E) :
    run.lowerBound ≤ f z :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.1 z

/-- Global convexity of `run.fIter k` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.convex_fIter (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    ConvexOn ℝ Set.univ (run.fIter k) :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Global convexity of `run.fTilde k` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.convex_fTilde (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    ConvexOn ℝ Set.univ (run.fTilde k) :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Subgradient membership `gBar k ∈ ∂ f_{N_{k+1}}(x_k)` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.gBar_mem (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    run.gBar k ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ (run.fIter (k + 1) z : EReal)) (run.x k) :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Direction lower norm bound `m * ‖gBar k‖ ≤ ‖p k‖` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.m_norm_gBar_le (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    run.m * ‖run.gBar k‖ ≤ ‖run.p k‖ :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Sample size relation `N k ≤ Ntilde k` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.N_le_Ntilde (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    run.N k ≤ run.Ntilde k :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Assumption A3 bound `fTilde k (x k) - fIter k (x k) ≤ β * h (N k)` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.fTilde_sub_fIter_le (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    run.fTilde k (run.x k) - run.fIter k (run.x k) ≤ run.β * h (run.N k) :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Step size interval `α k ∈ (0, 1]` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.alpha_mem (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    run.α k ∈ Set.Ioc (0 : ℝ) 1 :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Step S3 Armijo decrease inequality from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.armijo_step (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    run.fIter (k + 1) (run.x k + run.α k • run.p k) - run.fTilde k (run.x k) ≤
      -run.γ * run.α k * ‖run.p k‖ ^ 2 :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

/-- Step S4 iterate update `x (k + 1) = x k + α k • p k` from `IsIRNSTrajectory`. -/
theorem IsIRNSTrajectory.x_succ_eq (hrun : IsIRNSTrajectory h f run) (k : ℕ) :
    run.x (k + 1) = run.x k + run.α k • run.p k :=
  hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k

end Projections

section Lemma22And23

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 2.2**: Under Steps S0–S2 of Algorithm 1 (`IR-NS`) and
Assumption A3 (`f_{\tilde{N}_{k+1}}(x_k) - f_{N_k}(x_k) ≤ β h(N_k)`), the penalty sequence
`θ_k` satisfies:
1. `0 < θMin ≤ θ_{k+1} ≤ θ_k ≤ θ_0 < 1` where `θMin = min (θ 0) ((1 - r) / (2 * (β + 1)))`;
2. `Φ(x_k, \tilde{N}_{k+1}, θ_{k+1}) - Φ(x_k, N_k, θ_{k+1})` is at most
   `((1 - r) / 2) * (h(\tilde{N}_{k+1}) - h(N_k))`;
3. `θ_k` is antitone and converges to some `θ^* ≥ θMin > 0`. -/
theorem penalty_antitone_pos_tendsto {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) :
    let θMin : ℝ := min (run.θ 0) ((1 - run.r) / (2 * (run.β + 1)))
    0 < θMin ∧
      (∀ k : ℕ, θMin ≤ run.θ k ∧ run.θ (k + 1) ≤ run.θ k ∧ run.θ k < 1) ∧
      (∀ k : ℕ,
        meritFun (fun _ ↦ run.fTilde k) h (run.x k) (run.Ntilde k) (run.θ (k + 1)) -
          meritFun (fun _ ↦ run.fIter k) h (run.x k) (run.N k) (run.θ (k + 1)) ≤
          (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k))) ∧
      (∃ θStar ≥ θMin, 0 < θStar ∧ Tendsto run.θ atTop (𝓝 θStar)) := by
  rcases isIRNSTrajectory_iff.1 hrun with ⟨hθ0, hr, hβ, _, _, _, _, hh_nonneg, _, _, _, _, _, _, _,
    _,
    _, _, _, _, _, hS1h, hA3, hS2, _, _, _, _, _, _⟩
  let θMin : ℝ := min (run.θ 0) ((1 - run.r) / (2 * (run.β + 1)))
  have h1r : 0 < 1 - run.r := sub_pos.2 hr.2
  have hθMin_pos : 0 < θMin := lt_min hθ0.1 (div_pos h1r (by positivity))
  have hθMin_le_ratio : θMin ≤ (1 - run.r) / (2 * (run.β + 1)) := min_le_right _ _
  have hstep : ∀ k : ℕ, θMin ≤ run.θ k → run.θ k < 1 →
      θMin ≤ run.θ (k + 1) ∧ run.θ (k + 1) ≤ run.θ k ∧ run.θ (k + 1) < 1 ∧
      (run.θ (k + 1) * run.fTilde k (run.x k) + (1 - run.θ (k + 1)) * h (run.Ntilde k) -
        (run.θ (k + 1) * run.fIter k (run.x k) + (1 - run.θ (k + 1)) * h (run.N k)) ≤
        (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k))) := by
    intro k hk_ge hk_lt1
    have hk_upd := hS2 k
    set A := run.fTilde k (run.x k) - run.fIter k (run.x k)
    set H := h (run.N k) - h (run.Ntilde k)
    have hH_nonneg : (1 - run.r) * h (run.N k) ≤ H := by
      have := hS1h k; dsimp [H]; linarith
    have hH_nn : 0 ≤ H := le_trans (mul_nonneg h1r.le (hh_nonneg (run.N k))) hH_nonneg
    have hLHS_id : run.θ k * run.fTilde k (run.x k) + (1 - run.θ k) * h (run.Ntilde k) -
        (run.θ k * run.fIter k (run.x k) + (1 - run.θ k) * h (run.N k)) =
        run.θ k * A - (1 - run.θ k) * H := by
      dsimp [A, H]; ring
    dsimp only at hk_upd
    split_ifs at hk_upd with hcond
    · rw [hk_upd]
      refine ⟨hk_ge, le_rfl, hk_lt1, ?_⟩
      simpa [A, H] using hcond
    · push Not at hcond
      have hcond' : (1 - run.r) / 2 * (-H) < run.θ k * A - (1 - run.θ k) * H := by
        have hnegH : h (run.Ntilde k) - h (run.N k) = -H := by dsimp [H]; ring
        rw [hLHS_id, hnegH] at hcond
        exact hcond
      have hH_pos : 0 < H := by
        by_contra hH0
        have hH_eq : H = 0 := le_antisymm (not_lt.1 hH0) hH_nn
        have hNk0 : h (run.N k) = 0 := by
          have h1 : (1 - run.r) * h (run.N k) ≤ 0 := hH_eq ▸ hH_nonneg
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 h1r).le
          rw [← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul, mul_zero] at h2
          exact le_antisymm h2 (hh_nonneg _)
        have hA_le0 : A ≤ 0 := by simpa [A, hNk0] using hA3 k
        have hθk_pos : 0 < run.θ k := hθMin_pos.trans_le hk_ge
        nlinarith
      have hden_pos : 0 < A + H := by
        have hθk_pos : 0 < run.θ k := hθMin_pos.trans_le hk_ge
        have h2 : 0 < (1 + run.r) / 2 * H := mul_pos (by linarith [hr.1]) hH_pos
        nlinarith
      have hA_le_H : A ≤ (run.β / (1 - run.r)) * H := by
        have hmul : run.β * h (run.N k) ≤ run.β * (H / (1 - run.r)) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ h1r).2 (by linarith [hH_nonneg])) hβ.le
        linarith [hA3 k, show run.β * (H / (1 - run.r)) = (run.β / (1 - run.r)) * H by ring]
      have hden_le : A + H ≤ (run.β + 1) / (1 - run.r) * H := by
        have hH1 : H ≤ (1 / (1 - run.r)) * H :=
          le_mul_of_one_le_left hH_nn ((one_le_div h1r).2 (by linarith [hr.1]))
        linarith [show (run.β / (1 - run.r)) * H + (1 / (1 - run.r)) * H =
          (run.β + 1) / (1 - run.r) * H by ring]
      have hden_eq : run.fTilde k (run.x k) - run.fIter k (run.x k) + h (run.N k) -
          h (run.Ntilde k) = A + H := by dsimp [A, H]; ring
      have hθ_next_ge : (1 - run.r) / (2 * (run.β + 1)) ≤ run.θ (k + 1) := by
        rw [hk_upd, hden_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ (1 - run.r) * 2 by positivity)
        have hcalc : (1 - run.r) * 2 * ((run.β + 1) / (1 - run.r) * H) =
            2 * (run.β + 1) * H := by field_simp [h1r.ne']
        have hpos : 0 ≤ run.r * H * (2 * (run.β + 1)) := by have := hr.1; positivity
        linarith [show (1 - run.r) * (2 * (A + H)) = (1 - run.r) * 2 * (A + H) by ring,
          show (1 + run.r) * H * (2 * (run.β + 1)) =
            2 * (run.β + 1) * H + run.r * H * (2 * (run.β + 1)) by ring]
      have hθ_next_lt : run.θ (k + 1) < run.θ k := by
        rw [hk_upd, hden_eq, div_lt_iff₀ (by positivity)]; linarith
      have hmerit : run.θ (k + 1) * run.fTilde k (run.x k) +
          (1 - run.θ (k + 1)) * h (run.Ntilde k) -
          (run.θ (k + 1) * run.fIter k (run.x k) + (1 - run.θ (k + 1)) * h (run.N k)) ≤
          (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k)) := by
        have hLHS_next : run.θ (k + 1) * run.fTilde k (run.x k) +
            (1 - run.θ (k + 1)) * h (run.Ntilde k) -
            (run.θ (k + 1) * run.fIter k (run.x k) + (1 - run.θ (k + 1)) * h (run.N k)) =
            run.θ (k + 1) * (A + H) - H := by dsimp [A, H]; ring
        have hR : (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k)) =
            -(1 - run.r) / 2 * H := by dsimp [H]; ring
        rw [hLHS_next, hR, hk_upd, hden_eq]
        have hsimp : (1 + run.r) * H / (2 * (A + H)) * (A + H) = (1 + run.r) / 2 * H := by
          field_simp [hden_pos.ne']
        linarith
      refine ⟨hθMin_le_ratio.trans hθ_next_ge, hθ_next_lt.le, hθ_next_lt.trans hk_lt1, hmerit⟩
  have hθ_inv : ∀ k : ℕ, θMin ≤ run.θ k ∧ run.θ k < 1 := by
    intro k
    induction k with
    | zero => exact ⟨min_le_left _ _, hθ0.2⟩
    | succ k ih =>
      have hs := hstep k ih.1 ih.2
      exact ⟨hs.1, hs.2.2.1⟩
  have hθ_mono : ∀ k : ℕ, run.θ (k + 1) ≤ run.θ k := fun k ↦
    (hstep k (hθ_inv k).1 (hθ_inv k).2).2.1
  have hmerit_all : ∀ k : ℕ,
      meritFun (fun _ ↦ run.fTilde k) h (run.x k) (run.Ntilde k) (run.θ (k + 1)) -
        meritFun (fun _ ↦ run.fIter k) h (run.x k) (run.N k) (run.θ (k + 1)) ≤
        (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k)) := fun k ↦ by
    simpa only [meritFun_apply] using (hstep k (hθ_inv k).1 (hθ_inv k).2).2.2.2
  have hanti : Antitone run.θ := antitone_nat_of_succ_le hθ_mono
  have hbdd : BddBelow (Set.range run.θ) := ⟨θMin, by rintro _ ⟨k, rfl⟩; exact (hθ_inv k).1⟩
  let θStar : ℝ := ⨅ k : ℕ, run.θ k
  have htend : Tendsto run.θ atTop (𝓝 θStar) := tendsto_atTop_ciInf hanti hbdd
  have hθStar_ge : θMin ≤ θStar := le_ciInf fun k ↦ (hθ_inv k).1
  refine ⟨hθMin_pos, fun k ↦ ⟨(hθ_inv k).1, hθ_mono k, (hθ_inv k).2⟩, hmerit_all,
    θStar, hθStar_ge, hθMin_pos.trans_le hθStar_ge, htend⟩

private theorem step3_bundle_of_armijo
    {h : ℕ → ℝ} {fNtilde fNk : E → ℝ} {xNk p : E} {Nk Ntilde : ℕ}
    {r γ γBar θnext τ : ℝ} (hγ_pos : 0 < γ) (hγBar : 0 < γBar) (hθnext : θnext ∈ Set.Ioo (0 : ℝ) 1)
    (harm : ∀ α ∈ Set.Icc (0 : ℝ) τ, SatisfiesSubgradientArmijo fNtilde xNk p γ α)
    (hS2_merit :
      meritFun (fun _ ↦ fNtilde) h xNk Ntilde θnext -
        meritFun (fun _ ↦ fNk) h xNk Nk θnext ≤
        (1 - r) / 2 * (h Ntilde - h Nk)) :
    ∀ α ∈ Set.Ioc (0 : ℝ) (min 1 τ),
      (fNtilde (xNk + α • p) - fNtilde xNk ≤ -γ * α * ‖p‖ ^ 2) ∧
      (h Ntilde ≤ h Ntilde + γBar * α ^ 2 * ‖p‖ ^ 2) ∧
      (meritFun (fun _ ↦ fNtilde) h (xNk + α • p) Ntilde θnext -
        meritFun (fun _ ↦ fNk) h xNk Nk θnext ≤
        (1 - r) / 2 * (h Ntilde - h Nk)) := by
  intro α hα
  have hS31 : fNtilde (xNk + α • p) - fNtilde xNk ≤ -γ * α * ‖p‖ ^ 2 := by
    have harm_a := satisfiesSubgradientArmijo_iff.1
      (harm α ⟨hα.1.le, hα.2.trans (min_le_right _ _)⟩)
    linarith
  have hS32 : h Ntilde ≤ h Ntilde + γBar * α ^ 2 * ‖p‖ ^ 2 := by
    have hnn : 0 ≤ γBar * α ^ 2 * ‖p‖ ^ 2 :=
      mul_nonneg (mul_nonneg hγBar.le (sq_nonneg _)) (sq_nonneg _)
    linarith
  have hS3NK : meritFun (fun _ ↦ fNtilde) h (xNk + α • p) Ntilde θnext -
      meritFun (fun _ ↦ fNk) h xNk Nk θnext ≤
      (1 - r) / 2 * (h Ntilde - h Nk) := by
    have hdiff : meritFun (fun _ ↦ fNtilde) h (xNk + α • p) Ntilde θnext -
        meritFun (fun _ ↦ fNtilde) h xNk Ntilde θnext =
        θnext * (fNtilde (xNk + α • p) - fNtilde xNk) := by
      simp only [meritFun_apply]; ring
    have hneg_rhs : fNtilde (xNk + α • p) - fNtilde xNk ≤ 0 := by
      have hnn : 0 ≤ γ * α * ‖p‖ ^ 2 := mul_nonneg (mul_nonneg hγ_pos.le hα.1.le) (sq_nonneg _)
      linarith
    have hnonpos : θnext * (fNtilde (xNk + α • p) - fNtilde xNk) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθnext.1.le hneg_rhs
    linarith
  exact ⟨hS31, hS32, hS3NK⟩

/-- **Lemma 2.3**: Under Assumptions A1–A2 and Lemma 2.2 at iteration `k`,
choosing `N_{k+1} = \tilde{N}_{k+1}` (and retaining `f_{N_{k+1}} = f_{\tilde{N}_{k+1}}`)
makes Step S3 of Algorithm 1 (`IR-NS`) well-defined: there exist `γ ∈ (0, 1)` and `τ_k > 0` such
that for every `α ∈ (0, min 1 τ_k]`, all three Step S3 inequalities (eqs. (2.2), (2.3),
and (2.4)) hold simultaneously. -/
theorem step3_wellDefined_of_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℕ → ℝ} {fNtilde fNk : EuclideanSpace ℝ ι → ℝ}
    (hfNtilde : ConvexOn ℝ Set.univ fNtilde)
    {xNk gBar : EuclideanSpace ℝ ι} {Nk Ntilde : ℕ}
    {m M r γBar θnext : ℝ} {B : Matrix ι ι ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hB : IsLoewnerBounded m M B)
    (hγBar : 0 < γBar) (hθnext : θnext ∈ Set.Ioo (0 : ℝ) 1)
    (hgBar : gBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (fNtilde z : EReal)) xNk)
    (hp_desc : ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (fNtilde z : EReal)) xNk,
      inner ℝ g (-WithLp.toLp 2 (B *ᵥ WithLp.ofLp gBar)) ≤ -(m / 2) * ‖gBar‖ ^ 2)
    (hS2_merit :
      meritFun (fun _ ↦ fNtilde) h xNk Ntilde θnext -
        meritFun (fun _ ↦ fNk) h xNk Nk θnext ≤
        (1 - r) / 2 * (h Ntilde - h Nk)) :
    let p : EuclideanSpace ℝ ι := -WithLp.toLp 2 (B *ᵥ WithLp.ofLp gBar)
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ τ > 0, ∀ α ∈ Set.Ioc (0 : ℝ) (min 1 τ),
      (fNtilde (xNk + α • p) - fNtilde xNk ≤ -γ * α * ‖p‖ ^ 2) ∧
      (h Ntilde ≤ h Ntilde + γBar * α ^ 2 * ‖p‖ ^ 2) ∧
      (meritFun (fun _ ↦ fNtilde) h (xNk + α • p) Ntilde θnext -
        meritFun (fun _ ↦ fNk) h xNk Nk θnext ≤
        (1 - r) / 2 * (h Ntilde - h Nk)) := by
  intro p
  obtain ⟨γ, hγ, τ, hτ, harm⟩ := armijo_exists_of_loewner hfNtilde hm hmM hB hgBar hp_desc
  exact ⟨γ, hγ, τ, hτ, step3_bundle_of_armijo hγ.1 hγBar hθnext harm hS2_merit⟩

/-- **Uniform-`\gamma` Lemma 2.3**: any fixed `γ` chosen at Step S0 in
`(0, min 1 (m / (2 * M^2)))` makes Step S3 well-defined with `N_{k+1} = \tilde{N}_{k+1}` at every
iteration satisfying Assumptions A1–A3 and Step S2. -/
theorem step3_wellDefined_uniform_of_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℕ → ℝ} {fNtilde fNk : EuclideanSpace ℝ ι → ℝ}
    (hfNtilde : ConvexOn ℝ Set.univ fNtilde)
    {xNk gBar : EuclideanSpace ℝ ι} {Nk Ntilde : ℕ}
    {m M r γ γBar θnext : ℝ} {B : Matrix ι ι ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hB : IsLoewnerBounded m M B)
    (hγ_pos : 0 < γ) (hγ_lt : γ < min 1 (m / (2 * M ^ 2)))
    (hγBar : 0 < γBar) (hθnext : θnext ∈ Set.Ioo (0 : ℝ) 1)
    (hgBar : gBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (fNtilde z : EReal)) xNk)
    (hp_desc : ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (fNtilde z : EReal)) xNk,
      inner ℝ g (-WithLp.toLp 2 (B *ᵥ WithLp.ofLp gBar)) ≤ -(m / 2) * ‖gBar‖ ^ 2)
    (hS2_merit :
      meritFun (fun _ ↦ fNtilde) h xNk Ntilde θnext -
        meritFun (fun _ ↦ fNk) h xNk Nk θnext ≤
        (1 - r) / 2 * (h Ntilde - h Nk)) :
    let p : EuclideanSpace ℝ ι := -WithLp.toLp 2 (B *ᵥ WithLp.ofLp gBar)
    ∃ τ > 0, ∀ α ∈ Set.Ioc (0 : ℝ) (min 1 τ),
      (fNtilde (xNk + α • p) - fNtilde xNk ≤ -γ * α * ‖p‖ ^ 2) ∧
      (h Ntilde ≤ h Ntilde + γBar * α ^ 2 * ‖p‖ ^ 2) ∧
      (meritFun (fun _ ↦ fNtilde) h (xNk + α • p) Ntilde θnext -
        meritFun (fun _ ↦ fNk) h xNk Nk θnext ≤
        (1 - r) / 2 * (h Ntilde - h Nk)) := by
  intro p
  have hM : 0 < M := hm.trans_le hmM
  have hp_norm : ‖p‖ ≤ M * ‖gBar‖ := by
    dsimp [p]; rw [norm_neg]; exact hB.norm_toLp_mulVec_le hm.le hM.le gBar
  have hne : ((fun g ↦ inner ℝ g p) ''
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun z ↦ (fNtilde z : EReal)) xNk).Nonempty :=
    ⟨inner ℝ gBar p, gBar, hgBar, rfl⟩
  have hsup : sSup ((fun g ↦ inner ℝ g p) ''
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (fun z ↦ (fNtilde z : EReal)) xNk) ≤
      -(m / 2) * ‖gBar‖ ^ 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hp_desc g hg
  obtain ⟨τ, hτ, harm⟩ := exists_subgradientArmijo_bound hfNtilde hm hM hp_norm hsup hγ_pos
    (lt_of_lt_of_le hγ_lt (min_le_right _ _))
  exact ⟨τ, hτ, step3_bundle_of_armijo hγ_pos hγBar hθnext harm hS2_merit⟩

/-- Explicit deterministic constant bounding `∑' k, h (run.N k)` in eq. (2.5) from the
initial parameters `(θ₀, r₀, β₀)`, initial sample upper bound `C₀`, global lower bound `C`,
initial infeasibility `hN₀`, and `h₀ = h 0`. -/
noncomputable def irnsSummabilityBound (θ₀ r₀ β₀ C₀ C hN₀ h₀ : ℝ) : ℝ :=
  max 1
    ((θ₀ * (C₀ - C) + (1 - θ₀) * hN₀ +
        (θ₀ - min θ₀ ((1 - r₀) / (2 * (β₀ + 1)))) * h₀) /
      ((1 - r₀) ^ 2 / 2))

/-- Definitional expansion of `Papers.arxiv_2103_13651.irnsSummabilityBound`. -/
theorem irnsSummabilityBound_def (θ₀ r₀ β₀ C₀ C hN₀ h₀ : ℝ) :
    irnsSummabilityBound θ₀ r₀ β₀ C₀ C hN₀ h₀ =
      max 1
        ((θ₀ * (C₀ - C) + (1 - θ₀) * hN₀ +
            (θ₀ - min θ₀ ((1 - r₀) / (2 * (β₀ + 1)))) * h₀) /
          ((1 - r₀) ^ 2 / 2)) := by rfl

@[simp, grind =]
theorem irnsSummabilityBound_apply (θ₀ r₀ β₀ C₀ C hN₀ h₀ : ℝ) :
    irnsSummabilityBound θ₀ r₀ β₀ C₀ C hN₀ h₀ =
      max 1
        ((θ₀ * (C₀ - C) + (1 - θ₀) * hN₀ +
            (θ₀ - min θ₀ ((1 - r₀) / (2 * (β₀ + 1)))) * h₀) /
          ((1 - r₀) ^ 2 / 2)) := by rfl

/-- Positivity of `irnsSummabilityBound`. -/
theorem irnsSummabilityBound_pos (θ₀ r₀ β₀ C₀ C hN₀ h₀ : ℝ) :
    0 < irnsSummabilityBound θ₀ r₀ β₀ C₀ C hN₀ h₀ := by
  rw [irnsSummabilityBound_apply]
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- **Explicit deterministic bound for eq. (2.5)**: for any valid `IR-NS` trajectory
with `run.fIter 0 (run.x 0) ≤ C₀` and `h (run.N 0) ≤ hN₀`, `h (run.N k)` is summable and
`∑' k, h (run.N k) ≤ irnsSummabilityBound (run.θ 0) run.r run.β C₀ run.lowerBound hN₀ (h 0)`. -/
theorem summable_and_tendsto_zero_h_le_bound
    {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E} (hrun : IsIRNSTrajectory h f run)
    {C₀ hN₀ : ℝ} (hinit0 : run.fIter 0 (run.x 0) ≤ C₀) (hhN0 : h (run.N 0) ≤ hN₀) :
    Summable (fun k : ℕ ↦ h (run.N k)) ∧
      (∑' k : ℕ, h (run.N k) ≤
        irnsSummabilityBound (run.θ 0) run.r run.β C₀ run.lowerBound hN₀ (h 0)) ∧
      Tendsto (fun k : ℕ ↦ h (run.N k)) atTop (𝓝 0) := by
  obtain ⟨hθMin_pos, hθ_bounds, _, θStar, hθStar_ge, _, htend_θ⟩ :=
    penalty_antitone_pos_tendsto hrun
  rcases isIRNSTrajectory_iff.1 hrun with ⟨hθ0, hr, _, _, _, _, _, hh_nonneg, hh_anti, _, _, _, _,
    hfIter_bdd, _, _, _, _, _, _, _, hS1h, _, _, _, _, _, _, hS3NK, hS4⟩
  have h1r : 0 < 1 - run.r := sub_pos.2 hr.2
  have hfac_pos : 0 < (1 - run.r) ^ 2 / 2 := div_pos (sq_pos_of_pos h1r) two_pos
  have hh_le_h0 : ∀ k : ℕ, h (run.N k) ≤ h 0 := fun k ↦ hh_anti (Nat.zero_le _)
  let Ψ : ℕ → ℝ := fun k ↦
    run.θ k * (run.fIter k (run.x k) - run.lowerBound) + (1 - run.θ k) * h (run.N k)
  have hΨ_nonneg : ∀ k : ℕ, 0 ≤ Ψ k := fun k ↦ by
    have hθk := hθ_bounds k
    have hf_ge : 0 ≤ run.fIter k (run.x k) - run.lowerBound :=
      sub_nonneg.2 (hfIter_bdd k (run.x k))
    have h1θ : 0 ≤ 1 - run.θ k := by linarith [hθk.2.2]
    exact add_nonneg (mul_nonneg (hθMin_pos.trans_le hθk.1).le hf_ge)
      (mul_nonneg h1θ (hh_nonneg (run.N k)))
  have hΨ_step : ∀ k : ℕ,
      Ψ (k + 1) - Ψ k ≤ -((1 - run.r) ^ 2 / 2) * h (run.N k) +
        (run.θ k - run.θ (k + 1)) * h 0 := fun k ↦ by
    have hθk := hθ_bounds k
    have hmer := hS3NK k
    dsimp only at hmer
    rw [← hS4 k] at hmer
    have hdiff_h : (1 - run.r) / 2 * (h (run.Ntilde k) - h (run.N k)) ≤
        -((1 - run.r) ^ 2 / 2) * h (run.N k) := by
      have hh := hS1h k
      have h1r_nn : 0 ≤ (1 - run.r) / 2 := div_nonneg h1r.le two_pos.le
      nlinarith
    have hsplit : Ψ (k + 1) - Ψ k =
        (run.θ (k + 1) * run.fIter (k + 1) (run.x (k + 1)) +
          (1 - run.θ (k + 1)) * h (run.N (k + 1)) -
          (run.θ (k + 1) * run.fIter k (run.x k) + (1 - run.θ (k + 1)) * h (run.N k))) +
        ((run.θ (k + 1) - run.θ k) * (run.fIter k (run.x k) - run.lowerBound) +
          (run.θ k - run.θ (k + 1)) * h (run.N k)) := by
      dsimp [Ψ]; ring
    have hterm1 : (run.θ (k + 1) - run.θ k) * (run.fIter k (run.x k) - run.lowerBound) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hθk.2.1)
        (sub_nonneg.2 (hfIter_bdd k (run.x k)))
    have hterm2 : (run.θ k - run.θ (k + 1)) * h (run.N k) ≤ (run.θ k - run.θ (k + 1)) * h 0 :=
      mul_le_mul_of_nonneg_left (hh_le_h0 k) (sub_nonneg.2 hθk.2.1)
    linarith [hmer.trans hdiff_h]
  have hsum_partial : ∀ K : ℕ,
      ((1 - run.r) ^ 2 / 2) * ∑ k ∈ Finset.range K, h (run.N k) ≤
        Ψ 0 + (run.θ 0 - θStar) * h 0 := by
    intro K
    have htel : ∑ k ∈ Finset.range K, ((1 - run.r) ^ 2 / 2) * h (run.N k) ≤
        (Ψ 0 - Ψ K) + (run.θ 0 - run.θ K) * h 0 := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ]; have hs := hΨ_step K; linarith
    have hθK_ge : θStar ≤ run.θ K :=
      le_of_tendsto htend_θ (eventually_atTop.2 ⟨K, fun n hn ↦
        antitone_nat_of_succ_le (fun j ↦ (hθ_bounds j).2.1) hn⟩)
    have hmul1 : (run.θ 0 - run.θ K) * h 0 ≤ (run.θ 0 - θStar) * h 0 :=
      mul_le_mul_of_nonneg_right (by linarith) (hh_nonneg 0)
    have hΨK_nn := hΨ_nonneg K
    rw [← Finset.mul_sum] at htel
    linarith
  let θMin : ℝ := min (run.θ 0) ((1 - run.r) / (2 * (run.β + 1)))
  have hΨ0_le : Ψ 0 ≤ run.θ 0 * (C₀ - run.lowerBound) + (1 - run.θ 0) * hN₀ :=
    add_le_add (mul_le_mul_of_nonneg_left (by linarith) hθ0.1.le)
      (mul_le_mul_of_nonneg_left hhN0 (by linarith [hθ0.2]))
  have hθ_rem_le : (run.θ 0 - θStar) * h 0 ≤ (run.θ 0 - θMin) * h 0 :=
    mul_le_mul_of_nonneg_right (by linarith) (hh_nonneg 0)
  have hrange_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, h (run.N k) ≤
      irnsSummabilityBound (run.θ 0) run.r run.β C₀ run.lowerBound hN₀ (h 0) := fun K ↦ by
    have h1 : ∑ k ∈ Finset.range K, h (run.N k) ≤
        (Ψ 0 + (run.θ 0 - θStar) * h 0) / ((1 - run.r) ^ 2 / 2) :=
      (le_div_iff₀ hfac_pos).2 (by rw [mul_comm]; exact hsum_partial K)
    rw [irnsSummabilityBound_apply]
    exact (h1.trans (div_le_div_of_nonneg_right (add_le_add hΨ0_le hθ_rem_le) hfac_pos.le)).trans
      (le_max_right _ _)
  have hsumm : Summable (fun k : ℕ ↦ h (run.N k)) :=
    summable_of_sum_range_le (fun k ↦ hh_nonneg (run.N k)) hrange_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hrange_le, hsumm.tendsto_atTop_zero⟩

/-- **Equation (2.5) and Infeasibility Vanishing (`\lim_{k \to \infty} h(N_k) = 0`)**:
For any valid `IR-NS` trajectory (`IsIRNSTrajectory h f run`), the merit decrease inequality
eq. (2.4), uniform positive lower bound `θ_k ≥ θ^* > 0` (`Lemma 2.2`), and uniform
objective lower bound `C` (`Assumption A1`) imply:
1. `∑' k : ℕ, h (run.N k) ≤ C₁ < ∞` for an explicit finite constant `C₁ > 0`;
2. `Summable (fun k ↦ h (run.N k))`;
3. `Tendsto (fun k ↦ h (run.N k)) atTop (𝓝 0)`. -/
theorem summable_and_tendsto_zero_h
    {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E} (hrun : IsIRNSTrajectory h f run) :
    ∃ C₁ > (0 : ℝ),
      Summable (fun k : ℕ ↦ h (run.N k)) ∧
      (∑' k : ℕ, h (run.N k) ≤ C₁) ∧
      Tendsto (fun k : ℕ ↦ h (run.N k)) atTop (𝓝 0) := by
  let C₁ := irnsSummabilityBound (run.θ 0) run.r run.β (run.fIter 0 (run.x 0))
    run.lowerBound (h (run.N 0)) (h 0)
  obtain ⟨hsumm, htsum, htend⟩ := summable_and_tendsto_zero_h_le_bound hrun le_rfl le_rfl
  exact ⟨C₁, irnsSummabilityBound_pos _ _ _ _ _ _ _, hsumm, htsum, htend⟩

/-- When the infeasibility measure `h` is strictly positive everywhere (`∀ N, 0 < h N`),
`h (run.N k) → 0` forces `run.N k → ∞` (and `run.Ntilde k → ∞`). -/
theorem tendsto_N_atTop_of_pos {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) (hh_pos : ∀ N : ℕ, 0 < h N) :
    Tendsto run.N atTop atTop ∧ Tendsto run.Ntilde atTop atTop := by
  obtain ⟨_, _, _, _, htend_h⟩ := summable_and_tendsto_zero_h hrun
  have hN_tend : Tendsto run.N atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K, hK⟩ := eventually_atTop.1 (htend_h.eventually (gt_mem_nhds (hh_pos M)))
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra hlt
    linarith [hK k hk, hrun.h_antitone (not_le.1 hlt).le]
  exact ⟨hN_tend, tendsto_atTop_mono hrun.N_le_Ntilde hN_tend⟩

end Lemma22And23

end AlgorithmAndBasicLemmas

end Papers.arxiv_2103_13651
