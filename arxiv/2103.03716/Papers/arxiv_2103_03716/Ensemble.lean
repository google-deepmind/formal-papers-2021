module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Aldeghi, Florian Häse, Riley J.
   Hickman, Isaac Tamblyn, and Alán Aspuru-Guzik, "Golem: An algorithm for robust experiment and
   process optimization", arXiv:2103.03716 (v2), https://arxiv.org/abs/2103.03716, DOI:
   https://doi.org/10.1039/D1SC01545A. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2103_03716.Core
public import Papers.arxiv_2103_03716.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Continuous Regression Tree Ensembles for Golem (`arXiv:2103.03716v2`)

Formalizes analytical Golem expectation, second-moment, and variance identities, across-tree
epistemic variance, and coordinate-evaluation scaling bounds for continuous regression tree
ensembles (`TreeEnsemble`) from Aldeghi, Häse, Hickman, Tamblyn, and Aspuru-Guzik, *Golem: An
algorithm for robust experiment and process optimization* (`arXiv:2103.03716v2`, Section III and
Supplementary Information Sections S.1.A, S.1.D–S.1.F). All results hold under standard Lean axioms
inside `namespace Papers.arxiv_2103_03716`.
-/

public section

namespace Papers.arxiv_2103_03716

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology BigOperators

private lemma indicator_inter_const_mul {α : Type*} (s t : Set α) (a b : ℝ) (x : α) :
    s.indicator (fun _ ↦ a) x * t.indicator (fun _ ↦ b) x =
      (s ∩ t).indicator (fun _ ↦ a * b) x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t
  · simp [Set.indicator_of_mem, hs, ht]
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, ht]
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, ht]
  · simp [Set.indicator_of_notMem, hs, ht]

private lemma regressionTree_eval_eq_sum_indicator {D : ℕ} (T : RegressionTree D)
    (x : Fin D → ℝ) :
    T.eval x =
      ∑ i : Fin T.leaves.length,
        ((T.leaves[i]).1.toSet).indicator (fun _ ↦ (T.leaves[i]).2) x := by
  rw [← T.toTessellation_eval_eq x, FiniteTessellation.eval_def]
  rfl

private lemma integral_sum2 {X α : Type*} [MeasurableSpace X] [Fintype α] {γ : α → Type*}
    [∀ a, Fintype (γ a)] {μ : Measure X} (f : (a : α) → γ a → X → ℝ)
    (hf : ∀ a c, Integrable (f a c) μ) :
    ∫ x, (∑ a, ∑ c, f a c x) ∂μ = ∑ a, ∑ c, ∫ x, f a c x ∂μ := by
  rw [integral_finsetSum Finset.univ
    fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦ hf _ _]
  simp_rw [integral_finsetSum Finset.univ fun _ _ ↦ hf _ _]

/-! ### Continuous tree ensembles: expectations, moments, variance, and scaling -/

namespace TreeEnsemble

/-- Across-tree empirical variance $\frac{1}{T}\sum_{t=1}^T (g_t(\nu) - \bar{g}(\nu))^2$ is
always nonnegative. -/
theorem acrossTreeVariance_nonneg {D : ℕ} (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) :
    0 ≤ E.acrossTreeVariance ν := by
  rw [E.acrossTreeVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every continuous tree ensemble prediction function is Borel measurable on $\mathbb{R}^D$. -/
theorem measurable_eval {D : ℕ} (E : TreeEnsemble D) : Measurable E.eval := by
  have hcongr : E.eval = fun x ↦ (E.size : ℝ)⁻¹ * ∑ t : Fin E.size, (E.trees t).eval x :=
    funext E.eval_def
  rw [hcongr]
  exact measurable_const.mul
    (Finset.measurable_sum Finset.univ fun t _ ↦ (E.trees t).measurable_eval)

/-- Every continuous tree ensemble prediction is globally bounded on $\mathbb{R}^D$. -/
theorem exists_bound_abs_eval {D : ℕ} (E : TreeEnsemble D) :
    ∃ C : ℝ, ∀ x : Fin D → ℝ, |E.eval x| ≤ C := by
  choose B hB using fun t : Fin E.size ↦ (E.trees t).exists_bound_abs_eval
  refine ⟨(E.size : ℝ)⁻¹ * ∑ t : Fin E.size, B t, fun x ↦ ?_⟩
  rw [eval_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hB t x)

/-- Every continuous tree ensemble belongs to $L^p(\mu)$ for any finite measure $\mu$ on
$\mathbb{R}^D$. -/
theorem memLp_eval {D : ℕ} (E : TreeEnsemble D) (μ : Measure (Fin D → ℝ))
    [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp E.eval p μ := by
  obtain ⟨C, hC⟩ := E.exists_bound_abs_eval
  refine MemLp.of_bound E.measurable_eval.aestronglyMeasurable C (ae_of_all _ fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hC x

/-- Every continuous tree ensemble is integrable with respect to any finite measure $\mu$ on
$\mathbb{R}^D$. -/
theorem integrable_eval {D : ℕ} (E : TreeEnsemble D) (μ : Measure (Fin D → ℝ))
    [IsFiniteMeasure μ] : Integrable E.eval μ :=
  memLp_one_iff_integrable.mp (E.memLp_eval μ 1)

/-- **Main Golem identity for a continuous tree ensemble**: under independent coordinate input laws
$\mu = \bigotimes_{d=1}^D \nu_d$, the true expectation $\mathbb{E}[E(\widetilde{\bm{x}})]$ equals
the closed-form average of the single-tree Golem expectations `E.golemExpectation ν`. -/
theorem integral_eval_pi_eq_golemExpectation {D : ℕ} (E : TreeEnsemble D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, E.eval x ∂(Measure.pi ν) = E.golemExpectation ν := by
  simp only [eval_def, golemExpectation_def, integral_const_mul]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    fun t _ ↦ (E.trees t).integrable_eval (Measure.pi ν)]
  simp_rw [(E.trees _).integral_eval_pi_eq_golemExpectation ν]

/-- Shifted-noise form of the ensemble Golem identity: for query location $\bm{x}$ and
independent coordinate noise laws $\delta_d \sim \eta_d$, the probabilistic robust objective
$g(\bm{x}) = \mathbb{E}[E(\bm{x} + \bm{\delta})]$ equals `E.golemExpectation` evaluated at the
shifted coordinate laws $\eta_d.\mathrm{map}(x_d + \cdot)$. -/
theorem probabilisticObjective_eval_pi_eq_golemExpectation {D : ℕ} (E : TreeEnsemble D)
    (η : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (η d)] (x : Fin D → ℝ) :
    probabilisticObjective E.eval (Measure.pi η) x =
      E.golemExpectation (fun d ↦ (η d).map (x d + ·)) := by
  have hpi : (Measure.pi η).map (x + ·) = Measure.pi (fun d ↦ (η d).map (x d + ·)) :=
    MeasureTheory.Measure.pi_map_pi (μ := η) (f := fun (d : Fin D) (t : ℝ) ↦ x d + t)
      (fun d ↦ (measurable_const.add measurable_id).aemeasurable)
  have hadd : Measurable fun t : Fin D → ℝ ↦ x + t := measurable_const.add measurable_id
  rw [probabilisticObjective_eq_integral_shift hadd
        E.measurable_eval.aestronglyMeasurable, hpi]
  exact E.integral_eval_pi_eq_golemExpectation (fun d ↦ (η d).map (x d + ·))

/-- Query-conditional noise form of the ensemble Golem identity: when the coordinate noise law
$\eta(\bm{x})_d$ depends on the query location $\bm{x}$, the robust objective equals
`E.golemExpectation` at the shifted conditional coordinate distributions. -/
theorem probabilisticObjective_eval_pi_kernel_eq_golemExpectation {D : ℕ} (E : TreeEnsemble D)
    (η : (Fin D → ℝ) → Fin D → Measure ℝ) [∀ x d, IsProbabilityMeasure (η x d)]
    (x : Fin D → ℝ) :
    probabilisticObjective E.eval (Measure.pi (η x)) x =
      E.golemExpectation (fun d ↦ (η x d).map (x d + ·)) :=
  E.probabilisticObjective_eval_pi_eq_golemExpectation (η x) x

/-- Closed-form second moment for a continuous tree ensemble via pairwise leaf tile intersections
under independent coordinate input laws. -/
theorem integral_sq_eval_pi_eq_golemSecondMoment {D : ℕ} (E : TreeEnsemble D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    ∫ x, (E.eval x) ^ 2 ∂(Measure.pi ν) = E.golemSecondMoment ν := by
  let term : (t₁ t₂ : Fin E.size) → Fin (E.trees t₁).leaves.length →
      Fin (E.trees t₂).leaves.length → (Fin D → ℝ) → ℝ := fun t₁ t₂ i₁ i₂ x ↦
    ((((E.trees t₁).leaves[i₁]).1.inter ((E.trees t₂).leaves[i₂]).1).toSet).indicator
      (fun _ ↦ ((E.trees t₁).leaves[i₁]).2 * ((E.trees t₂).leaves[i₂]).2) x
  have hint : ∀ t₁ t₂ i₁ i₂, Integrable (term t₁ t₂ i₁ i₂) (Measure.pi ν) :=
    fun _ _ _ _ ↦ (integrable_const _).indicator (AxisBox.measurableSet_toSet _)
  have hsq : (fun x ↦ (E.eval x) ^ 2) = fun x ↦ (E.size : ℝ)⁻¹ ^ 2 *
      ∑ t₁ : Fin E.size, ∑ t₂ : Fin E.size, ∑ i₁ : Fin (E.trees t₁).leaves.length,
        ∑ i₂ : Fin (E.trees t₂).leaves.length, term t₁ t₂ i₁ i₂ x := by
    funext x
    rw [eval_def, mul_pow]
    congr 1
    simp_rw [regressionTree_eval_eq_sum_indicator, sq, Finset.sum_mul_sum,
      indicator_inter_const_mul, ← AxisBox.toSet_inter]
    rfl
  rw [hsq, integral_const_mul, golemSecondMoment_def,
    integral_sum2 _ fun _ _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦
      integrable_finsetSum Finset.univ fun _ _ ↦ hint ..]
  congr 1
  refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [integral_sum2 _ fun _ _ ↦ hint ..]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [MeasureTheory.integral_indicator (AxisBox.measurableSet_toSet _), setIntegral_const,
    smul_eq_mul, mul_comm, AxisBox.measureReal_pi_eq_prod_cdfDiff]
  rfl

/-- Closed-form variance for a continuous tree ensemble under independent coordinate laws:
$\mathrm{Var}[E(\widetilde{\bm{x}})] = \mathbb{E}[E(\widetilde{\bm{x}})^2] -
\mathbb{E}[E(\widetilde{\bm{x}})]^2$. -/
theorem variance_eval_pi_eq_golem {D : ℕ} (E : TreeEnsemble D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    Var[E.eval; Measure.pi ν] = E.golemSecondMoment ν - (E.golemExpectation ν) ^ 2 := by
  rw [variance_eq_sub (E.memLp_eval (Measure.pi ν) 2),
    E.integral_eval_pi_eq_golemExpectation ν]
  change ∫ x, (E.eval x) ^ 2 ∂(Measure.pi ν) - (E.golemExpectation ν) ^ 2 = _
  rw [E.integral_sq_eval_pi_eq_golemSecondMoment ν]

/-- If every tree in an ensemble of size $T$ has at most $M$ leaves, then the total leaf count
across the ensemble is at most $T \cdot M$. -/
theorem totalLeaves_le_mul {D : ℕ} (E : TreeEnsemble D) {M : ℕ}
    (hM : ∀ t : Fin E.size, (E.trees t).numLeaves ≤ M) :
    E.totalLeaves ≤ E.size * M := by
  rw [totalLeaves_def]
  calc
    ∑ t : Fin E.size, (E.trees t).numLeaves ≤ ∑ _t : Fin E.size, M :=
      Finset.sum_le_sum fun t _ ↦ hM t
    _ = E.size * M := by simp

/-- **Computational scaling (`SI S.1.F`)**: evaluating `E.golemExpectation` across $S$ query
locations performs at most $S \cdot T \cdot M \cdot D$ coordinate CDF evaluations when each of the
$T$ trees has at most $M$ leaves. -/
theorem query_coord_evals_le {D : ℕ} (E : TreeEnsemble D) (S : ℕ) {M : ℕ}
    (hM : ∀ t : Fin E.size, (E.trees t).numLeaves ≤ M) :
    S * E.totalLeaves * D ≤ S * E.size * M * D := by
  have htot : E.totalLeaves ≤ E.size * M := E.totalLeaves_le_mul hM
  calc
    S * E.totalLeaves * D ≤ S * (E.size * M) * D := by gcongr
    _ = S * E.size * M * D := by simp only [Nat.mul_assoc]

/-- **Bounded-depth scaling (`SI S.1.F`)**: if every tree in the ensemble has depth at most $d$,
then evaluating across $S$ query locations performs at most $S \cdot T \cdot 2^d \cdot D$
coordinate CDF evaluations. -/
theorem query_coord_evals_le_of_depth_le {D : ℕ} (E : TreeEnsemble D) (S : ℕ) {d : ℕ}
    (hd : ∀ t : Fin E.size, (E.trees t).depth ≤ d) :
    S * E.totalLeaves * D ≤ S * E.size * 2 ^ d * D :=
  E.query_coord_evals_le S fun t ↦
    (E.trees t).numLeaves_le_two_pow_depth.trans (Nat.pow_le_pow_right (by norm_num) (hd t))

end TreeEnsemble

/-! ### Non-vacuity witness: concrete 2D tree ensemble with Uniform input noise -/

/-- Concrete two-tree 2D ensemble combining `witnessTree2D` and `witnessTree2DAlt`. -/
@[expose]
noncomputable def witnessEnsemble2D : TreeEnsemble 2 where
  size := 2
  trees := ![witnessTree2D, witnessTree2DAlt]

/-- Closed-form Golem expectation of `witnessEnsemble2D` under independent `Uniform(0, 1)`
coordinate laws equals $13 / 2$. -/
theorem witnessEnsemble2D_golemExpectation_uniform :
    witnessEnsemble2D.golemExpectation
        (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 13 / 2 := by
  rw [TreeEnsemble.golemExpectation_def]
  change (2 : ℝ)⁻¹ * ∑ t : Fin 2,
      (![witnessTree2D, witnessTree2DAlt] t).golemExpectation
        (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 13 / 2
  rw [Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [witnessTree2D_golemExpectation_uniform, witnessTree2DAlt_golemExpectation_uniform]
  norm_num

/-- Exact closed-form evaluation of `witnessEnsemble2D` under independent `Uniform(0, 1)` ×
`Uniform(0, 1)` input uncertainty. -/
theorem witnessEnsemble2D_integral_uniform :
    ∫ x, witnessEnsemble2D.eval x
        ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 13 / 2 := by
  have : ∀ _ : Fin 2, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  rw [witnessEnsemble2D.integral_eval_pi_eq_golemExpectation,
    witnessEnsemble2D_golemExpectation_uniform]

/-- Across-tree variance of `witnessEnsemble2D` under independent `Uniform(0, 1)` coordinate laws
equals $1 / 4$ and is strictly positive. -/
theorem witnessEnsemble2D_acrossTreeVariance_pos :
    witnessEnsemble2D.acrossTreeVariance
        (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 1 / 4 ∧
      0 < witnessEnsemble2D.acrossTreeVariance
        (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  have hval :
      witnessEnsemble2D.acrossTreeVariance
          (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 1 / 4 := by
    rw [TreeEnsemble.acrossTreeVariance_def, witnessEnsemble2D_golemExpectation_uniform]
    change (2 : ℝ)⁻¹ * ∑ t : Fin 2,
        ((![witnessTree2D, witnessTree2DAlt] t).golemExpectation
          (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) - 13 / 2) ^ 2 = 1 / 4
    rw [Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [witnessTree2D_golemExpectation_uniform, witnessTree2DAlt_golemExpectation_uniform]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Closed-form Golem second moment of `witnessEnsemble2D` under independent `Uniform(0, 1)`
coordinate laws equals $169 / 4$. -/
theorem witnessEnsemble2D_golemSecondMoment_uniform :
    witnessEnsemble2D.golemSecondMoment
        (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 169 / 4 := by
  let ν : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
  have hprob : ∀ d, IsProbabilityMeasure (ν d) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hnull : (Measure.pi ν) {x : Fin 2 → ℝ | x 0 ≤ 0} = 0 := by
    have hset : {x : Fin 2 → ℝ | x 0 ≤ 0} =
        Set.univ.pi fun d : Fin 2 ↦ if d = 0 then Iic 0 else Set.univ := by
      ext x
      simp
    rw [hset, Measure.pi_pi, Fin.prod_univ_two]
    have h0 : ν 0 (Iic 0) = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
      norm_num
    simp [h0]
  have hae : ∀ᵐ x ∂(Measure.pi ν), (witnessEnsemble2D.eval x) ^ 2 = (169 / 4 : ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hgt : ¬ (x 0 ≤ 0) := hx
    have h0 : witnessTree2D.eval x =
        if x 0 ≤ 0 then (2 : ℝ) else if x 1 ≤ 1 / 2 then 10 else 4 := rfl
    have h1 : witnessTree2DAlt.eval x =
        if x 1 ≤ 1 / 2 then (3 : ℝ) else 9 := rfl
    have heval : witnessEnsemble2D.eval x =
        (2 : ℝ)⁻¹ * (witnessTree2D.eval x + witnessTree2DAlt.eval x) := by
      rw [TreeEnsemble.eval_def]
      change (2 : ℝ)⁻¹ * ∑ t : Fin 2, (![witnessTree2D, witnessTree2DAlt] t).eval x = _
      rw [Fin.sum_univ_two]
      rfl
    rw [heval, h0, h1, ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
    split_ifs <;> norm_num
  rw [← witnessEnsemble2D.integral_sq_eval_pi_eq_golemSecondMoment ν,
    integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Closed-form variance of `witnessEnsemble2D` under independent `Uniform(0, 1)` coordinate laws
vanishes because the two trees complement each other on $(0, 1]^2$, while
`acrossTreeVariance` remains strictly positive ($1 / 4$). -/
theorem witnessEnsemble2D_variance_uniform :
    Var[witnessEnsemble2D.eval;
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1] = 0 := by
  have : ∀ _ : Fin 2, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  rw [witnessEnsemble2D.variance_eval_pi_eq_golem, witnessEnsemble2D_golemSecondMoment_uniform,
    witnessEnsemble2D_golemExpectation_uniform]
  norm_num

end Papers.arxiv_2103_03716
