module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Lattimore, Botao Hao, "Bandit Phase
   Retrieval", arXiv:2106.01660 (v2), https://arxiv.org/abs/2106.01660. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2106_01660.Defs
public import Papers.arxiv_2106_01660.SphericalMoments

/-!
# Bandit Phase Retrieval: Adaptive Cumulative Regret and Non-Adaptive Simple Regret Lower Bounds

This module formalizes the minimax cumulative regret lower bound for adaptive policies (Section 7,
`lower_bound.tex`) and the simple regret lower bound for non-adaptive policies (Appendix C,
`rank-1.tex`) for *Bandit Phase Retrieval* (`arXiv:2106.01660v2`).

## Main declarations

- `logLikelihoodProcess`, `integral_playedAction_pow_four_indicator_logLikelihoodProcess_eq`,
  `integral_uniformSphereMeasure_playedAction_pow_four_indicator_le`: log-likelihood process $Z_t$,
  triangular Gaussian change-of-measure identity, and integrated fourth-moment bound.
- `lowerGamma`, `fourthMomentProcess`, `stoppingEvent`, `stoppingEvent_subset_union`,
  `measureReal_bound_A_le_quarter`, `integral_measureReal_bound_B_le`,
  `integral_measureReal_bound_B_le_quarter`, `exists_mem_euclideanSphere_cumulativeRegret_ge`,
  `thm_lower`, `thm_lower_exists`: stopping-time decomposition, Bounds (A) and (B), and the minimax
  cumulative regret lower bound.
- `eqn_fano`, `eqn_fano_of_le`, `app_lower_step1_denom_le`, `app_lower_step1_denom_ge`,
  `klDiv_nonAdaptive_conditional_eq`, `eqn_kl_bound_sharp`, `eqn_kl_bound`,
  `thm_simple_lower_unguarded_counterexample`, `thm_simple_lower`, `thm_simple_lower_clamped`:
  continuous Fano inequality, spherical cap denominator bound, non-adaptive KL divergence bound,
  erratum counterexample, and repaired non-adaptive simple regret lower bounds.

## Source correspondence

- Section 1 (``, ``, lines 221–234):
  `thm_lower`, `thm_lower_exists`, `thm_simple_lower`, `thm_simple_lower_clamped`.
- Section 7 (`lower_bound.tex`, ``, lines 10–75): `logLikelihoodProcess`,
  `stoppingEvent_subset_union`, `measureReal_bound_A_le_quarter`,
  `integral_measureReal_bound_B_le_quarter`, `exists_mem_euclideanSphere_cumulativeRegret_ge`.
- Appendix C (`rank-1.tex`, ``, ``, ``,
  ``, lines 853–940): `eqn_fano`, `app_lower_step1_denom_ge`, `eqn_kl_bound`,
  `thm_simple_lower_unguarded_counterexample`, `thm_simple_lower`, `thm_simple_lower_clamped`.

## Formalization Notes

- In Section 1 (``, line 232, `arXiv:2106.01660v2`), the statement assumes
  only $n \ge d \ge 8$ with $r \in [0, 1]$, where $\mathrm{reg}_n(\pi, \theta_\star) \le r^2 \le 1$
  while $\sqrt{d^3 / n} = d$ at $n = d$. Theorem `thm_simple_lower_unguarded_counterexample` proves
  a counterexample for every $c > 0$, and Theorems `thm_simple_lower` ($n \ge d^3$) and
  `thm_simple_lower_clamped` ($\min(1, \sqrt{d^3 / n})$ for all $n \ge d \ge 8$) prove the sharp
  repaired statements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Log-Likelihood Process and Triangular Gaussian Change of Measure -/

private lemma filter_lt_succ_eq_insert {n k : ℕ} (hk : k < n) :
    ({s : Fin n | s.val < k + 1} : Finset (Fin n)) =
      insert ⟨k, hk⟩ ({s : Fin n | s.val < k} : Finset (Fin n)) := by
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega
private lemma measurable_inner_const {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, θ⟫_ℝ) :=
  (continuous_id.inner continuous_const).measurable

/-- The log-likelihood process $Z_k = \sum_{s < k} (X_s \langle A_s, \theta' \rangle^2 -
\frac{1}{2} \langle A_s, \theta' \rangle^4)$ accumulated over the first $k$ rounds. -/
noncomputable def logLikelihoodProcess {d n : ℕ} (π : Policy d n)
    (θ θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : PolicySeed d n × (Fin n → ℝ)) : ℝ :=
  ∑ s : Fin n with s.val < k,
    (observedReward π θ s ω * ⟪playedAction π θ s ω, θ'⟫_ℝ ^ 2 -
      (1 / 2 : ℝ) * ⟪playedAction π θ s ω, θ'⟫_ℝ ^ 4)
/-- Definitional equality for `logLikelihoodProcess`. -/
lemma logLikelihoodProcess_def {d n : ℕ} (π : Policy d n)
    (θ θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : PolicySeed d n × (Fin n → ℝ)) :
    logLikelihoodProcess π θ θ' k ω =
      ∑ s : Fin n with s.val < k,
        (observedReward π θ s ω * ⟪playedAction π θ s ω, θ'⟫_ℝ ^ 2 -
          (1 / 2 : ℝ) * ⟪playedAction π θ s ω, θ'⟫_ℝ ^ 4) := rfl
/-- At round $k = 0$, the log-likelihood process is $0$. -/
@[simp] lemma logLikelihoodProcess_zero {d n : ℕ} (π : Policy d n)
    (θ θ' : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    logLikelihoodProcess π θ θ' 0 ω = 0 := by simp [logLikelihoodProcess]
/-- Step recursion for `logLikelihoodProcess` when $k < n$. -/
lemma logLikelihoodProcess_succ {d n : ℕ} (π : Policy d n)
    (θ θ' : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    logLikelihoodProcess π θ θ' (k + 1) ω =
      logLikelihoodProcess π θ θ' k ω +
        (observedReward π θ ⟨k, hk⟩ ω * ⟪playedAction π θ ⟨k, hk⟩ ω, θ'⟫_ℝ ^ 2 -
          (1 / 2 : ℝ) * ⟪playedAction π θ ⟨k, hk⟩ ω, θ'⟫_ℝ ^ 4) := by
  rw [logLikelihoodProcess, logLikelihoodProcess, filter_lt_succ_eq_insert hk,
    Finset.sum_insert (by simp), add_comm]
/-- Joint measurability of `logLikelihoodProcess`. -/
@[fun_prop] lemma measurable_logLikelihoodProcess {d n : ℕ} (π : Policy d n)
    (θ θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (logLikelihoodProcess π θ θ' k) := by
  unfold logLikelihoodProcess; refine Finset.measurable_sum _ fun s _ ↦ ?_
  have hA := (measurable_inner_const θ').comp (measurable_playedAction π θ s)
  exact ((measurable_observedReward π θ s).mul (hA.pow_const 2)).sub
    (measurable_const.mul (hA.pow_const 4))
/-- Under parameter $\theta = 0$, the observed reward at round $s$ is $\omega.2\ s$. -/
@[simp] lemma observedReward_zero {d n : ℕ} (π : Policy d n) (s : Fin n)
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    observedReward π 0 s ω = ω.2 s := by simp [observedReward_def]
/-- If two noise sequences agree on all coordinates $i < k$, they generate the same length-$k$
reward prefix. -/
lemma rewardPrefix_congr {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ζ : PolicySeed d n) {η₁ η₂ : Fin n → ℝ} (k : ℕ) (hk : k ≤ n)
    (h : ∀ s : Fin n, s.val < k → η₁ s = η₂ s) :
    rewardPrefix π θ ζ η₁ k hk = rewardPrefix π θ ζ η₂ k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    funext i; let s : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward,
      observedReward_def, observedReward_def, playedAction_def, playedAction_def]
    dsimp only; rw [ih i.val i.isLt s.isLt.le (fun u hu ↦ h u (hu.trans i.isLt)), h s i.isLt]
/-- Updating a noise coordinate $s$ with $t.\mathrm{val} \le s.\mathrm{val}$ leaves
`playedAction π θ t` unchanged. -/
lemma playedAction_update_of_le {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ζ : PolicySeed d n) (η : Fin n → ℝ) {t s : Fin n} (hts : t.val ≤ s.val) (z : ℝ) :
    playedAction π θ t (ζ, Function.update η s z) = playedAction π θ t (ζ, η) := by
  simp only [playedAction_def]
  rw [rewardPrefix_congr π θ ζ t.val t.isLt.le fun _ hi ↦
    Function.update_of_ne (fun h ↦ by subst h; omega) z η]
/-- Updating a noise coordinate $s$ with $t.\mathrm{val} < s.\mathrm{val}$ leaves
`observedReward π θ t` unchanged. -/
lemma observedReward_update_of_lt {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ζ : PolicySeed d n) (η : Fin n → ℝ) {t s : Fin n} (hts : t.val < s.val) (z : ℝ) :
    observedReward π θ t (ζ, Function.update η s z) = observedReward π θ t (ζ, η) := by
  simp only [observedReward_def, playedAction_update_of_le π θ ζ η hts.le z,
    Function.update_of_ne (fun h : t = s ↦ by subst h; omega)]
/-- Updating a noise coordinate $s$ with $k \le s.\mathrm{val}$ leaves
`logLikelihoodProcess π θ θ' k` unchanged. -/
lemma logLikelihoodProcess_update_of_le {d n : ℕ} (π : Policy d n)
    (θ θ' : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {k : ℕ} {s : Fin n} (hks : k ≤ s.val) (z : ℝ) :
    logLikelihoodProcess π θ θ' k (ζ, Function.update η s z) =
      logLikelihoodProcess π θ θ' k (ζ, η) := by
  unfold logLikelihoodProcess; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his : i.val < s.val := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hks
  rw [playedAction_update_of_le π θ ζ η his.le z, observedReward_update_of_lt π θ ζ η his z]
private lemma measurable_update_fin {n : ℕ} (s : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (fun x : Fin n → ℝ ↦ Function.update x s (f x)) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases his : i = s
  · subst his; simpa using hf
  · simpa [Function.update_of_ne his] using measurable_pi_apply i
private lemma gaussianPDFReal_zero_one_sub (y μ : ℝ) :
    gaussianPDFReal 0 1 (y - μ) =
      gaussianPDFReal 0 1 y * Real.exp (y * μ - (1 / 2 : ℝ) * μ ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma lintegral_add_right_gaussianReal_zero_one {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (μ : ℝ) :
    ∫⁻ x, g (x + μ) ∂(gaussianReal 0 1) =
      ∫⁻ x, g x * ENNReal.ofReal (Real.exp (x * μ - (1 / 2 : ℝ) * μ ^ 2))
        ∂(gaussianReal 0 1) := by
  have hg1 : Measurable (fun x : ℝ ↦ g (x + μ)) := hg.comp (measurable_id.add_const μ)
  have hg2 : Measurable (fun x : ℝ ↦
      g x * ENNReal.ofReal (Real.exp (x * μ - (1 / 2 : ℝ) * μ ^ 2))) :=
    hg.mul (Measurable.ennreal_ofReal (by fun_prop))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg1,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg2]
  dsimp only [Pi.mul_apply]
  have htrans := lintegral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ gaussianPDF 0 1 (y - μ) * g y) μ
  simp only [add_sub_cancel_right] at htrans; rw [htrans]; refine lintegral_congr fun y ↦ ?_
  simp only [gaussianPDF, gaussianPDFReal_zero_one_sub y μ,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y)]; ring
private lemma lintegral_add_update_stdGaussianSeqMeasure {n : ℕ} (s : Fin n)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) {μ : (Fin n → ℝ) → ℝ} (hμ : Measurable μ)
    (hμ_indep : ∀ (x : Fin n → ℝ) (z : ℝ), μ (Function.update x s z) = μ x) :
    ∫⁻ x, G (Function.update x s (x s + μ x)) ∂(stdGaussianSeqMeasure n) =
      ∫⁻ x, G x * ENNReal.ofReal (Real.exp (x s * μ x - (1 / 2 : ℝ) * μ x ^ 2))
        ∂(stdGaussianSeqMeasure n) := by
  rcases n with _ | m
  · exact s.elim0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) s
  have he : MeasurePreserving e.symm
      ((gaussianReal 0 1).prod (stdGaussianSeqMeasure m)) (stdGaussianSeqMeasure (m + 1)) := by
    rw [stdGaussianSeqMeasure_def, stdGaussianSeqMeasure_def]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) s).symm
  have hL : Measurable (fun x : Fin (m + 1) → ℝ ↦ G (Function.update x s (x s + μ x))) :=
    hG.comp (measurable_update_fin s ((measurable_pi_apply s).add hμ))
  have hR : Measurable (fun x : Fin (m + 1) → ℝ ↦
      G x * ENNReal.ofReal (Real.exp (x s * μ x - (1 / 2 : ℝ) * μ x ^ 2))) :=
    hG.mul (Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
      (((measurable_pi_apply s).mul hμ).sub (measurable_const.mul (hμ.pow_const 2)))))
  rw [← he.lintegral_comp hL, ← he.lintegral_comp hR,
    lintegral_prod_symm
      (f := fun p ↦ G (Function.update (e.symm p) s ((e.symm p) s + μ (e.symm p))))
      (hL.comp e.symm.measurable).aemeasurable,
    lintegral_prod_symm
      (f := fun p ↦ G (e.symm p) *
        ENNReal.ofReal (Real.exp ((e.symm p) s * μ (e.symm p) - (1 / 2 : ℝ) * μ (e.symm p) ^ 2)))
      (hR.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hes_apply : ∀ z : ℝ, (e.symm (z, y)) s = z := fun z ↦ by simp [e]
  have hes_upd : ∀ z w : ℝ, Function.update (e.symm (z, y)) s w = e.symm (w, y) := fun z w ↦
    funext <| s.forall_iff_succAbove.mpr ⟨by simp [e], fun j ↦ by simp [e, Fin.succAbove_ne]⟩
  have hμ_const : ∀ z : ℝ, μ (e.symm (z, y)) = μ (e.symm (0, y)) := fun z ↦ by
    rw [← hes_upd 0 z, hμ_indep]
  have hG_meas_y : Measurable (fun z : ℝ ↦ G (e.symm (z, y))) :=
    hG.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  calc ∫⁻ z, G (Function.update (e.symm (z, y)) s ((e.symm (z, y)) s + μ (e.symm (z, y))))
        ∂(gaussianReal 0 1)
    _ = ∫⁻ z, G (e.symm (z + μ (e.symm (0, y)), y)) ∂(gaussianReal 0 1) := by
      refine lintegral_congr fun z ↦ ?_; rw [hes_apply, hμ_const, hes_upd]
    _ = ∫⁻ z, G (e.symm (z, y)) *
          ENNReal.ofReal (Real.exp (z * μ (e.symm (0, y)) - (1 / 2 : ℝ) * μ (e.symm (0, y)) ^ 2))
          ∂(gaussianReal 0 1) :=
      lintegral_add_right_gaussianReal_zero_one hG_meas_y (μ (e.symm (0, y)))
    _ = ∫⁻ z, G (e.symm (z, y)) *
          ENNReal.ofReal (Real.exp
            ((e.symm (z, y)) s * μ (e.symm (z, y)) - (1 / 2 : ℝ) * μ (e.symm (z, y)) ^ 2))
          ∂(gaussianReal 0 1) := by
      refine lintegral_congr fun z ↦ ?_; rw [hes_apply, ← hμ_const z]
private lemma lintegral_exp_update_stdGaussianSeqMeasure {n : ℕ} (s : Fin n)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hG_indep : ∀ (x : Fin n → ℝ) (z : ℝ), G (Function.update x s z) = G x)
    {μ : (Fin n → ℝ) → ℝ} (hμ : Measurable μ)
    (hμ_indep : ∀ (x : Fin n → ℝ) (z : ℝ), μ (Function.update x s z) = μ x) :
    ∫⁻ x, G x * ENNReal.ofReal (Real.exp (x s * μ x - (1 / 2 : ℝ) * μ x ^ 2))
        ∂(stdGaussianSeqMeasure n) = ∫⁻ x, G x ∂(stdGaussianSeqMeasure n) := by
  rw [← lintegral_add_update_stdGaussianSeqMeasure s hG hμ hμ_indep]
  exact lintegral_congr fun x ↦ hG_indep x (x s + μ x)
private noncomputable def truncatedRewards {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (k : ℕ) (η : Fin n → ℝ) : Fin n → ℝ :=
  fun s ↦ if s.val < k then observedReward π θ s (ζ, η) else η s
private lemma truncatedRewards_zero {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ) :
    truncatedRewards π θ ζ 0 η = η := by ext s; simp [truncatedRewards]
private lemma rewardPrefix_zero_truncatedRewards {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    rewardPrefix π 0 ζ (truncatedRewards π θ ζ k η) j (hjk.trans hk) =
      rewardPrefix π θ ζ η j (hjk.trans hk) := by
  ext i; rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward, observedReward_zero]
  simp [truncatedRewards, lt_of_lt_of_le i.isLt hjk]
private lemma playedAction_zero_truncatedRewards {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {k : ℕ} (hk : k ≤ n) {s : Fin n} (hsk : s.val ≤ k) :
    playedAction π 0 s (ζ, truncatedRewards π θ ζ k η) = playedAction π θ s (ζ, η) := by
  simp only [playedAction_def, rewardPrefix_zero_truncatedRewards π θ ζ η hsk hk]
private lemma observedReward_zero_truncatedRewards {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {k : ℕ} {s : Fin n} (hsk : s.val < k) :
    observedReward π 0 s (ζ, truncatedRewards π θ ζ k η) = observedReward π θ s (ζ, η) := by
  simp [observedReward_zero, truncatedRewards, hsk]
private lemma logLikelihoodProcess_zero_truncatedRewards {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    logLikelihoodProcess π 0 θ j (ζ, truncatedRewards π θ ζ k η) =
      logLikelihoodProcess π θ θ j (ζ, η) := by
  unfold logLikelihoodProcess; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s.val < k := lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hjk
  rw [playedAction_zero_truncatedRewards π θ ζ η hk hsk.le,
    observedReward_zero_truncatedRewards π θ ζ η hsk]
private lemma truncatedRewards_succ {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    truncatedRewards π θ ζ (k + 1) η =
      Function.update (truncatedRewards π θ ζ k η) ⟨k, hk⟩
        (truncatedRewards π θ ζ k η ⟨k, hk⟩ +
          ⟪playedAction π 0 ⟨k, hk⟩ (ζ, truncatedRewards π θ ζ k η), θ⟫_ℝ ^ 2) := by
  ext s; by_cases hs : s = ⟨k, hk⟩
  · subst hs
    have hact := playedAction_zero_truncatedRewards π θ ζ η hk.le (s := ⟨k, hk⟩) le_rfl
    simp only [Function.update_self, truncatedRewards, Nat.lt_succ_self, ↓reduceIte,
      lt_self_iff_false, hact, observedReward_def]; ring
  · rw [Function.update_of_ne hs]; simp only [truncatedRewards]
    have hval : s.val ≠ k := fun h ↦ hs (Fin.ext h)
    simp [show s.val < k + 1 ↔ s.val < k by omega]
private lemma lintegral_truncatedRewards_stdGaussianSeqMeasure {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) :
    ∀ (k : ℕ) (_hk : k ≤ n) {F : (Fin n → ℝ) → ℝ≥0∞} (_hF : Measurable F),
      ∫⁻ η, F (truncatedRewards π θ ζ k η) ∂(stdGaussianSeqMeasure n) =
        ∫⁻ x, F x * ENNReal.ofReal (Real.exp (logLikelihoodProcess π 0 θ k (ζ, x)))
          ∂(stdGaussianSeqMeasure n)
  | 0, _, F, _ => by simp [truncatedRewards_zero]
  | k + 1, hk, F, hF => by
    let sk : Fin n := ⟨k, hk⟩
    let μ : (Fin n → ℝ) → ℝ := fun x ↦ ⟪playedAction π 0 sk (ζ, x), θ⟫_ℝ ^ 2
    have hμ_meas : Measurable μ :=
      (((measurable_inner_const θ).comp ((measurable_playedAction π 0 sk).comp
        (measurable_const.prodMk measurable_id)))).pow_const 2
    have hμ_indep : ∀ (x : Fin n → ℝ) (z : ℝ), μ (Function.update x sk z) = μ x := fun x z ↦ by
      dsimp only [μ]; rw [playedAction_update_of_le π 0 ζ x le_rfl z]
    let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ Function.update x sk (x sk + μ x)
    have hΨ_meas : Measurable Ψ := measurable_update_fin sk ((measurable_pi_apply sk).add hμ_meas)
    simp_rw [show ∀ η, F (truncatedRewards π θ ζ (k + 1) η) = (F ∘ Ψ) (truncatedRewards π θ ζ k η)
      from fun η ↦ congrArg F (truncatedRewards_succ π θ ζ η hk)]
    rw [lintegral_truncatedRewards_stdGaussianSeqMeasure π θ ζ k (Nat.le_of_succ_le hk)
      (hF.comp hΨ_meas)]
    let G : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦
      F x * ENNReal.ofReal (Real.exp (logLikelihoodProcess π 0 θ k (ζ, x)))
    have hG_meas : Measurable G :=
      hF.mul (Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
        ((measurable_logLikelihoodProcess π 0 θ k).comp (measurable_const.prodMk measurable_id))))
    simp_rw [show ∀ x : Fin n → ℝ,
        (F ∘ Ψ) x * ENNReal.ofReal (Real.exp (logLikelihoodProcess π 0 θ k (ζ, x))) = G (Ψ x)
      from fun x ↦ by
        dsimp only [G, Ψ, Function.comp_apply]
        rw [logLikelihoodProcess_update_of_le π 0 θ ζ x (s := sk) le_rfl (x sk + μ x)]]
    rw [lintegral_add_update_stdGaussianSeqMeasure sk hG_meas hμ_meas hμ_indep]
    refine lintegral_congr fun x ↦ ?_; dsimp only [G, μ, sk]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      logLikelihoodProcess_succ π 0 θ hk (ζ, x), observedReward_zero]; congr 3; ring

/-- Triangular Gaussian change-of-measure identity between $\mathbb{P}_\theta$ and $\mathbb{P}_0$.
-/
theorem integral_playedAction_pow_four_indicator_logLikelihoodProcess_eq {d n : ℕ}
    (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) (t : Fin n) (γ : ℝ) :
    ∫ ω, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ γ}.indicator (fun _ ↦ (1 : ℝ)) ω)
        ∂(envMeasure d n) =
      ∫ ω, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π 0 θ t.val ω ≤ γ}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        Real.exp (logLikelihoodProcess π 0 θ t.val ω) ∂(envMeasure d n) := by
  let fL : PolicySeed d n × (Fin n → ℝ) → ℝ := fun ω ↦
    ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
      ({ω | logLikelihoodProcess π θ θ t.val ω ≤ γ}.indicator (fun _ ↦ (1 : ℝ)) ω)
  let fR : PolicySeed d n × (Fin n → ℝ) → ℝ := fun ω ↦
    ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4 *
      ({ω | logLikelihoodProcess π 0 θ t.val ω ≤ γ}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      Real.exp (logLikelihoodProcess π 0 θ t.val ω)
  have hfL_meas : Measurable fL :=
    ((((measurable_inner_const θ).comp (measurable_playedAction π θ t)).pow_const 4)).mul
      (measurable_const.indicator
        (measurableSet_le (measurable_logLikelihoodProcess π θ θ t.val) measurable_const))
  have hfR_meas : Measurable fR :=
    (((((measurable_inner_const θ).comp (measurable_playedAction π 0 t)).pow_const 4)).mul
      (measurable_const.indicator
        (measurableSet_le (measurable_logLikelihoodProcess π 0 θ t.val) measurable_const))).mul
      (Real.continuous_exp.measurable.comp (measurable_logLikelihoodProcess π 0 θ t.val))
  have hfL_nn : ∀ ω, 0 ≤ fL ω := fun ω ↦
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hfR_nn : ∀ ω, 0 ≤ fR ω := fun ω ↦
    mul_nonneg (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
      (Real.exp_nonneg _)
  change ∫ ω, fL ω ∂(envMeasure d n) = ∫ ω, fR ω ∂(envMeasure d n)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hfL_nn) hfL_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hfR_nn) hfR_meas.aestronglyMeasurable]
  congr 1; rw [envMeasure_def, lintegral_prod _ (Measurable.ennreal_ofReal hfL_meas).aemeasurable,
    lintegral_prod _ (Measurable.ennreal_ofReal hfR_meas).aemeasurable]
  refine lintegral_congr fun ζ ↦ ?_
  let F : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (⟪playedAction π 0 t (ζ, x), θ⟫_ℝ ^ 4 *
      ({ω | logLikelihoodProcess π 0 θ t.val ω ≤ γ}.indicator (fun _ ↦ (1 : ℝ)) (ζ, x)))
  have hF_meas : Measurable F :=
    Measurable.ennreal_ofReal
      ((((((measurable_inner_const θ).comp (measurable_playedAction π 0 t)).pow_const 4)).mul
        (measurable_const.indicator
          (measurableSet_le (measurable_logLikelihoodProcess π 0 θ t.val) measurable_const))).comp
        (measurable_const.prodMk measurable_id))
  calc ∫⁻ η, ENNReal.ofReal (fL (ζ, η)) ∂(stdGaussianSeqMeasure n)
    _ = ∫⁻ η, F (truncatedRewards π θ ζ t.val η) ∂(stdGaussianSeqMeasure n) := by
      refine lintegral_congr fun η ↦ ?_; dsimp only [fL, F]
      rw [playedAction_zero_truncatedRewards π θ ζ η t.isLt.le le_rfl]; congr 2
      simp only [Set.indicator_apply, Set.mem_ofPred_eq,
        logLikelihoodProcess_zero_truncatedRewards π θ ζ η le_rfl t.isLt.le]
    _ = ∫⁻ x, F x * ENNReal.ofReal (Real.exp (logLikelihoodProcess π 0 θ t.val (ζ, x)))
          ∂(stdGaussianSeqMeasure n) :=
      lintegral_truncatedRewards_stdGaussianSeqMeasure π θ ζ t.val t.isLt.le hF_meas
    _ = ∫⁻ x, ENNReal.ofReal (fR (ζ, x)) ∂(stdGaussianSeqMeasure n) := by
      refine lintegral_congr fun x ↦ ?_; dsimp only [F, fR]
      rw [← ENNReal.ofReal_mul
        (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (ζ, x)))]
private lemma inner_playedAction_pow_four_le {d n : ℕ} (π : Policy d n)
    (θ₀ θ : EuclideanSpace ℝ (Fin d)) (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    ⟪playedAction π θ₀ t ω, θ⟫_ℝ ^ 4 ≤ ‖θ‖ ^ 4 := by
  have hsq := inner_sq_le_norm_sq_of_mem_euclideanBall_one (playedAction_mem π θ₀ t ω) θ
  calc ⟪playedAction π θ₀ t ω, θ⟫_ℝ ^ 4 = (⟪playedAction π θ₀ t ω, θ⟫_ℝ ^ 2) ^ 2 := by ring
    _ ≤ (‖θ‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = ‖θ‖ ^ 4 := by ring
private lemma integral_le_integral_of_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hg : Integrable g μ) (hgnn : ∀ x, 0 ≤ g x) (hle : ∀ x, f x ≤ g x) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hle
  · rw [integral_undef hf]; exact integral_nonneg hgnn
private lemma integrable_playedAction_zero_pow_four_prod {d n : ℕ} (r : ℝ)
    (π : Policy d n) (t : Fin n) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × (PolicySeed d n × (Fin n → ℝ)) ↦
        ⟪playedAction π 0 t p.2, p.1⟫_ℝ ^ 4)
      ((uniformSphereMeasure d r).prod (envMeasure d n)) := by
  have hmeas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × (PolicySeed d n × (Fin n → ℝ)) ↦
        ⟪playedAction π 0 t p.2, p.1⟫_ℝ ^ 4) :=
    ((continuous_fst.inner continuous_snd).measurable.comp
      (((measurable_playedAction π 0 t).comp measurable_snd).prodMk measurable_fst)).pow_const 4
  refine Integrable.of_bound hmeas.aestronglyMeasurable (r ^ 4) ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_norm_le_abs_uniformSphereMeasure d r)] with p hp
  rw [Real.norm_of_nonneg (by positivity)]
  refine (inner_playedAction_pow_four_le π 0 p.1 t p.2).trans ?_
  have hsq : ‖p.1‖ ^ 2 ≤ r ^ 2 := by simpa [sq_abs] using sq_le_sq.mpr (by simpa using hp)
  calc ‖p.1‖ ^ 4 = (‖p.1‖ ^ 2) ^ 2 := by ring
    _ ≤ (r ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = r ^ 4 := by ring
private lemma integral_playedAction_pow_four_indicator_le_exp_mul {d n : ℕ}
    (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) (t : Fin n) (γ : ℝ) :
    (∫ ω, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ γ}.indicator (fun _ ↦ (1 : ℝ)) ω)
        ∂(envMeasure d n)) ≤
      Real.exp γ * ∫ ω, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4 ∂(envMeasure d n) := by
  rw [integral_playedAction_pow_four_indicator_logLikelihoodProcess_eq, ← integral_const_mul]
  have hint2 : Integrable (fun ω ↦ Real.exp γ * ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4)
      (envMeasure d n) := by
    refine Integrable.of_bound
      (measurable_const.mul
        (((measurable_inner_const θ).comp (measurable_playedAction π 0 t)).pow_const
          4)).aestronglyMeasurable
      (Real.exp γ * ‖θ‖ ^ 4) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (inner_playedAction_pow_four_le π 0 θ t ω) (Real.exp_nonneg γ)
  refine integral_le_integral_of_le_of_nonneg hint2 (fun _ ↦ by positivity) fun ω ↦ ?_
  by_cases hω : logLikelihoodProcess π 0 θ t.val ω ≤ γ
  · rw [Set.indicator_of_mem hω, mul_one, mul_comm (Real.exp γ)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hω) (by positivity)
  · rw [Set.indicator_of_notMem hω, mul_zero, zero_mul]; positivity
private lemma integral_exp_mul_playedAction_zero_pow_four_le {d n : ℕ} (hd : 0 < d)
    (r : ℝ) (π : Policy d n) (t : Fin n) (γ : ℝ) :
    ∫ θ, Real.exp γ * (∫ ω, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4 ∂(envMeasure d n))
        ∂(uniformSphereMeasure d r) ≤
      3 * Real.exp γ * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
  have hprod_int := integrable_playedAction_zero_pow_four_prod r π t
  rw [integral_const_mul, integral_integral_swap hprod_int]
  have hswap_le : (∫ ω, (∫ θ, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure d r))
        ∂(envMeasure d n)) ≤ 3 * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
    calc (∫ ω, (∫ θ, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure d r))
          ∂(envMeasure d n))
      _ ≤ ∫ _ω, (3 * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ))) ∂(envMeasure d n) :=
        integral_mono hprod_int.integral_prod_right (integrable_const _) fun ω ↦
          integral_inner_pow_four_uniformSphereMeasure_le hd r (playedAction_mem π 0 t ω)
      _ = 3 * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc Real.exp γ * ∫ ω, (∫ θ, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4 ∂(uniformSphereMeasure d r))
        ∂(envMeasure d n)
    _ ≤ Real.exp γ * (3 * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hswap_le (Real.exp_nonneg γ)
    _ = 3 * Real.exp γ * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by ring
/-- Integrated spherical fourth-moment bound under change of measure. -/
theorem integral_uniformSphereMeasure_playedAction_pow_four_indicator_le {d n : ℕ} (hd : 0 < d)
    (r : ℝ) (π : Policy d n) (t : Fin n) (γ : ℝ) :
    ∫ θ, (∫ ω, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ γ}.indicator (fun _ ↦ (1 : ℝ)) ω)
        ∂(envMeasure d n)) ∂(uniformSphereMeasure d r) ≤
      3 * Real.exp γ * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) :=
  (integral_le_integral_of_le_of_nonneg
    ((integrable_playedAction_zero_pow_four_prod r π t).integral_prod_left.const_mul (Real.exp γ))
    (fun _ ↦ mul_nonneg (Real.exp_nonneg γ) (integral_nonneg fun _ ↦ by positivity))
    (fun θ ↦ integral_playedAction_pow_four_indicator_le_exp_mul π θ t γ)).trans
    (integral_exp_mul_playedAction_zero_pow_four_le hd r π t γ)

/-! ### 2. Stopping-Time Decomposition, Bounds (A) and (B), and Adaptive Lower Bound -/

/-- Stopping threshold $\gamma = 1 + \log 4$ used in the proof of the adaptive lower bound. -/
noncomputable def lowerGamma : ℝ := 1 + Real.log 4
/-- Definitional equality for `lowerGamma`. -/
lemma lowerGamma_def : lowerGamma = 1 + Real.log 4 := rfl
/-- Evaluation of $\exp(\gamma - 1) = 4$. -/
lemma exp_lowerGamma_sub_one : Real.exp (lowerGamma - 1) = 4 := by
  rw [show lowerGamma - 1 = Real.log 4 by rw [lowerGamma_def]; ring, Real.exp_log (by norm_num)]
/-- Evaluation of $\exp(\gamma) = 4 \exp(1)$. -/
lemma exp_lowerGamma : Real.exp lowerGamma = 4 * Real.exp 1 := by
  rw [lowerGamma_def, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
/-- The cumulative fourth-moment process $S_k = \sum_{s < k} \langle A_s, \theta \rangle^4$. -/
noncomputable def fourthMomentProcess {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : PolicySeed d n × (Fin n → ℝ)) : ℝ :=
  ∑ s : Fin n with s.val < k, ⟪playedAction π θ s ω, θ⟫_ℝ ^ 4
/-- Definitional equality for `fourthMomentProcess`. -/
lemma fourthMomentProcess_def {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : PolicySeed d n × (Fin n → ℝ)) :
    fourthMomentProcess π θ k ω =
      ∑ s : Fin n with s.val < k, ⟪playedAction π θ s ω, θ⟫_ℝ ^ 4 := rfl
/-- Measurability of `fourthMomentProcess`. -/
@[fun_prop] lemma measurable_fourthMomentProcess {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (fourthMomentProcess π θ k) :=
  Finset.measurable_sum _ fun s _ ↦
    (((measurable_inner_const θ).comp (measurable_playedAction π θ s)).pow_const 4)
/-- Updating a noise coordinate $s$ with $k \le s.\mathrm{val}$ leaves
`fourthMomentProcess π θ k` unchanged. -/
lemma fourthMomentProcess_update_of_le {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {k : ℕ} {s : Fin n} (hks : k ≤ s.val) (z : ℝ) :
    fourthMomentProcess π θ k (ζ, Function.update η s z) = fourthMomentProcess π θ k (ζ, η) := by
  unfold fourthMomentProcess; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [playedAction_update_of_le π θ ζ η ((Finset.mem_filter.mp hi).2.le.trans hks) z]
/-- The stopping event $\{\tau \le n\}$ that at some prefix length $k \le n$, either
$Z_k \ge \gamma$ or $\sum_{s < k} \langle A_s, \theta \rangle^4 \ge 1$. -/
noncomputable def stoppingEvent {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) : Set (PolicySeed d n × (Fin n → ℝ)) :=
  {ω | ∃ k ≤ n, lowerGamma ≤ logLikelihoodProcess π θ θ k ω ∨ 1 ≤ fourthMomentProcess π θ k ω}
/-- Definitional equality for `stoppingEvent`. -/
lemma stoppingEvent_def {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    stoppingEvent π θ =
      {ω | ∃ k ≤ n,
        lowerGamma ≤ logLikelihoodProcess π θ θ k ω ∨ 1 ≤ fourthMomentProcess π θ k ω} := rfl
private noncomputable def shiftedLogLikelihoodProcess {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : PolicySeed d n × (Fin n → ℝ)) : ℝ :=
  ∑ s : Fin n with s.val < k,
    (observedReward π θ s ω * ⟪playedAction π θ s ω, θ⟫_ℝ ^ 2 -
      (3 / 2 : ℝ) * ⟪playedAction π θ s ω, θ⟫_ℝ ^ 4)
private lemma shiftedLogLikelihoodProcess_eq_sub {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : PolicySeed d n × (Fin n → ℝ)) :
    shiftedLogLikelihoodProcess π θ k ω =
      logLikelihoodProcess π θ θ k ω - fourthMomentProcess π θ k ω := by
  rw [shiftedLogLikelihoodProcess, logLikelihoodProcess_def, fourthMomentProcess_def,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[fun_prop]
private lemma measurable_shiftedLogLikelihoodProcess {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (shiftedLogLikelihoodProcess π θ k) := by
  rw [funext (shiftedLogLikelihoodProcess_eq_sub π θ k)]
  exact (measurable_logLikelihoodProcess π θ θ k).sub (measurable_fourthMomentProcess π θ k)
private lemma shiftedLogLikelihoodProcess_update_of_le {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {k : ℕ} {s : Fin n} (hks : k ≤ s.val) (z : ℝ) :
    shiftedLogLikelihoodProcess π θ k (ζ, Function.update η s z) =
      shiftedLogLikelihoodProcess π θ k (ζ, η) := by
  simp only [shiftedLogLikelihoodProcess_eq_sub, logLikelihoodProcess_update_of_le π θ θ ζ η hks z,
    fourthMomentProcess_update_of_le π θ ζ η hks z]
/-- Stopping-time inclusion $\{\tau \le n\} \subseteq \text{(A)} \cup \text{(B)}$. -/
theorem stoppingEvent_subset_union {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    stoppingEvent π θ ⊆
      {ω | ∃ k ≤ n,
        (∀ j < k, logLikelihoodProcess π θ θ j ω < lowerGamma ∧
          ∑ s : Fin n with s.val < j, ⟪playedAction π θ s ω, θ⟫_ℝ ^ 4 < 1) ∧
        lowerGamma - 1 ≤
          ∑ s : Fin n with s.val < k,
            (observedReward π θ s ω * ⟪playedAction π θ s ω, θ⟫_ℝ ^ 2 -
              (3 / 2 : ℝ) * ⟪playedAction π θ s ω, θ⟫_ℝ ^ 4)} ∪
      {ω | 1 ≤ ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator
          (fun _ ↦ (1 : ℝ)) ω)} := by
  intro ω hω; classical
  simp only [stoppingEvent, Set.mem_ofPred_eq] at hω
  let k₀ := Nat.find hω
  have hk₀_spec := Nat.find_spec hω
  have hk₀_le : k₀ ≤ n := hk₀_spec.1
  have hk₀_min : ∀ j < k₀,
      logLikelihoodProcess π θ θ j ω < lowerGamma ∧
        ∑ s : Fin n with s.val < j, ⟪playedAction π θ s ω, θ⟫_ℝ ^ 4 < 1 := fun j hj ↦ by
    have hnot := Nat.find_min hω hj; push Not at hnot; exact hnot (hj.le.trans hk₀_le)
  by_cases hS : 1 ≤ fourthMomentProcess π θ k₀ ω
  · right; simp only [Set.mem_ofPred_eq]
    calc (1 : ℝ) ≤ ∑ t : Fin n with t.val < k₀, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 := hS
      _ ≤ ∑ t : Fin n with t.val < k₀, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
            ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator
              (fun _ ↦ (1 : ℝ)) ω) := Finset.sum_le_sum fun t ht ↦ by
        rw [Set.indicator_of_mem (hk₀_min t.val (Finset.mem_filter.mp ht).2).1.le, mul_one]
      _ ≤ ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
            ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator
              (fun _ ↦ (1 : ℝ)) ω) :=
        Finset.sum_le_univ_sum_of_nonneg fun t ↦
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  · left; push Not at hS
    have hZ : lowerGamma ≤ logLikelihoodProcess π θ θ k₀ ω := hk₀_spec.2.resolve_right hS.not_ge
    refine ⟨k₀, hk₀_le, hk₀_min, ?_⟩
    change lowerGamma - 1 ≤ shiftedLogLikelihoodProcess π θ k₀ ω
    linarith [shiftedLogLikelihoodProcess_eq_sub π θ k₀ ω]
private noncomputable def activeStepSet {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Set (PolicySeed d n × (Fin n → ℝ)) :=
  ⋂ j : Fin (m + 1), {ω | shiftedLogLikelihoodProcess π θ j.val ω < lowerGamma - 1}
private lemma measurableSet_activeStepSet {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    MeasurableSet (activeStepSet π θ m) :=
  MeasurableSet.iInter fun j ↦
    measurableSet_lt (measurable_shiftedLogLikelihoodProcess π θ j.val) measurable_const
private lemma mem_activeStepSet_iff {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (ω : PolicySeed d n × (Fin n → ℝ)) :
    ω ∈ activeStepSet π θ m ↔ ∀ j ≤ m, shiftedLogLikelihoodProcess π θ j ω < lowerGamma - 1 := by
  simp only [activeStepSet, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h ⟨j, hj⟩ ↦ h j (Nat.le_of_lt_succ hj)⟩
private lemma mem_activeStepSet_update_of_le {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {m : ℕ} {s : Fin n} (hms : m ≤ s.val) (z : ℝ) :
    (ζ, Function.update η s z) ∈ activeStepSet π θ m ↔ (ζ, η) ∈ activeStepSet π θ m := by
  rw [mem_activeStepSet_iff, mem_activeStepSet_iff]
  exact forall_congr' fun j ↦ imp_congr_right fun hj ↦ by
    rw [shiftedLogLikelihoodProcess_update_of_le π θ ζ η (hj.trans hms) z]
private noncomputable def stoppedMartingaleLog {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : PolicySeed d n × (Fin n → ℝ)) : ℝ :=
  ∑ s : Fin n with s.val < k,
    (activeStepSet π θ s.val).indicator
      (fun ω' ↦ observedReward π θ s ω' * ⟪playedAction π θ s ω', θ⟫_ℝ ^ 2 -
        (3 / 2 : ℝ) * ⟪playedAction π θ s ω', θ⟫_ℝ ^ 4) ω
@[fun_prop]
private lemma measurable_stoppedMartingaleLog {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (stoppedMartingaleLog π θ k) := by
  unfold stoppedMartingaleLog; refine Finset.measurable_sum _ fun s _ ↦ ?_
  have hA := (measurable_inner_const θ).comp (measurable_playedAction π θ s)
  exact (((measurable_observedReward π θ s).mul (hA.pow_const 2)).sub
    (measurable_const.mul (hA.pow_const 4))).indicator (measurableSet_activeStepSet π θ s.val)
private lemma stoppedMartingaleLog_zero {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    stoppedMartingaleLog π θ 0 ω = 0 := by simp [stoppedMartingaleLog]
private lemma stoppedMartingaleLog_succ {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    stoppedMartingaleLog π θ (k + 1) ω =
      stoppedMartingaleLog π θ k ω +
        (activeStepSet π θ k).indicator
          (fun ω' ↦ observedReward π θ ⟨k, hk⟩ ω' * ⟪playedAction π θ ⟨k, hk⟩ ω', θ⟫_ℝ ^ 2 -
            (3 / 2 : ℝ) * ⟪playedAction π θ ⟨k, hk⟩ ω', θ⟫_ℝ ^ 4) ω := by
  rw [stoppedMartingaleLog, stoppedMartingaleLog, filter_lt_succ_eq_insert hk,
    Finset.sum_insert (by simp), add_comm]
private lemma stoppedMartingaleLog_update_of_le {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ)
    {k : ℕ} {s : Fin n} (hks : k ≤ s.val) (z : ℝ) :
    stoppedMartingaleLog π θ k (ζ, Function.update η s z) =
      stoppedMartingaleLog π θ k (ζ, η) := by
  unfold stoppedMartingaleLog; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his : i.val < s.val := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hks
  by_cases hmem : (ζ, η) ∈ activeStepSet π θ i.val
  · rw [Set.indicator_of_mem ((mem_activeStepSet_update_of_le π θ ζ η his.le z).mpr hmem),
      Set.indicator_of_mem hmem, playedAction_update_of_le π θ ζ η his.le z,
      observedReward_update_of_lt π θ ζ η his z]
  · rw [Set.indicator_of_notMem
        (fun h ↦ hmem ((mem_activeStepSet_update_of_le π θ ζ η his.le z).mp h)),
      Set.indicator_of_notMem hmem]
private lemma lintegral_exp_stoppedMartingaleLog_stdGaussianSeqMeasure {d n : ℕ}
    (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) :
    ∀ (k : ℕ) (_hk : k ≤ n),
      ∫⁻ η, ENNReal.ofReal (Real.exp (stoppedMartingaleLog π θ k (ζ, η)))
        ∂(stdGaussianSeqMeasure n) = 1
  | 0, _ => by simp [stoppedMartingaleLog_zero]
  | k + 1, hk => by
    let sk : Fin n := ⟨k, hk⟩
    let G : (Fin n → ℝ) → ℝ≥0∞ := fun η ↦
      ENNReal.ofReal (Real.exp (stoppedMartingaleLog π θ k (ζ, η)))
    have hG_meas : Measurable G :=
      Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
        ((measurable_stoppedMartingaleLog π θ k).comp (measurable_const.prodMk measurable_id)))
    have hG_indep : ∀ (η : Fin n → ℝ) (z : ℝ), G (Function.update η sk z) = G η := fun η z ↦ by
      dsimp only [G]; rw [stoppedMartingaleLog_update_of_le π θ ζ η (s := sk) le_rfl z]
    let μ : (Fin n → ℝ) → ℝ := fun η ↦
      (activeStepSet π θ k).indicator (fun ω' ↦ ⟪playedAction π θ sk ω', θ⟫_ℝ ^ 2) (ζ, η)
    have hμ_meas : Measurable μ :=
      (((((measurable_inner_const θ).comp (measurable_playedAction π θ sk)).pow_const 2)).indicator
        (measurableSet_activeStepSet π θ k)).comp (measurable_const.prodMk measurable_id)
    have hμ_indep : ∀ (η : Fin n → ℝ) (z : ℝ), μ (Function.update η sk z) = μ η := fun η z ↦ by
      dsimp only [μ]; by_cases hmem : (ζ, η) ∈ activeStepSet π θ k
      · rw [Set.indicator_of_mem
            ((mem_activeStepSet_update_of_le π θ ζ η (s := sk) le_rfl z).mpr hmem),
          Set.indicator_of_mem hmem, playedAction_update_of_le π θ ζ η (s := sk) le_rfl z]
      · rw [Set.indicator_of_notMem
            (fun h ↦ hmem ((mem_activeStepSet_update_of_le π θ ζ η (s := sk) le_rfl z).mp h)),
          Set.indicator_of_notMem hmem]
    simp_rw [show ∀ η : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (stoppedMartingaleLog π θ (k + 1) (ζ, η))) =
          G η * ENNReal.ofReal (Real.exp (η sk * μ η - (1 / 2 : ℝ) * μ η ^ 2)) from fun η ↦ by
      dsimp only [G, μ]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        stoppedMartingaleLog_succ π θ hk (ζ, η)]; congr 3
      by_cases hmem : (ζ, η) ∈ activeStepSet π θ k
      · simp only [Set.indicator_of_mem hmem, observedReward_def]; ring
      · simp [Set.indicator_of_notMem hmem]]
    rw [lintegral_exp_update_stdGaussianSeqMeasure sk hG_meas hG_indep hμ_meas hμ_indep]
    exact lintegral_exp_stoppedMartingaleLog_stdGaussianSeqMeasure π θ ζ k (Nat.le_of_succ_le hk)
private lemma lintegral_exp_stoppedMartingaleLog_envMeasure {d n : ℕ}
    (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ n) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (stoppedMartingaleLog π θ k ω)) ∂(envMeasure d n) = 1 := by
  have hmeas : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (stoppedMartingaleLog π θ k ω))) :=
    Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
      (measurable_stoppedMartingaleLog π θ k))
  rw [envMeasure_def, lintegral_prod _ hmeas.aemeasurable]
  simp_rw [lintegral_exp_stoppedMartingaleLog_stdGaussianSeqMeasure π θ _ k hk]; simp
/-- **Bound (A) $\le 1 / 4$** (`lower_bound.tex` lines 44–48). -/
theorem measureReal_bound_A_le_quarter {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (envMeasure d n).real
      {ω | ∃ k ≤ n,
        (∀ j < k, logLikelihoodProcess π θ θ j ω < lowerGamma ∧
          ∑ s : Fin n with s.val < j, ⟪playedAction π θ s ω, θ⟫_ℝ ^ 4 < 1) ∧
        lowerGamma - 1 ≤
          ∑ s : Fin n with s.val < k,
            (observedReward π θ s ω * ⟪playedAction π θ s ω, θ⟫_ℝ ^ 2 -
              (3 / 2 : ℝ) * ⟪playedAction π θ s ω, θ⟫_ℝ ^ 4)} ≤ 1 / 4 := by
  refine (measureReal_mono (s₂ := {ω | ENNReal.ofReal 4 ≤
      ENNReal.ofReal (Real.exp (stoppedMartingaleLog π θ n ω))}) ?_ (measure_ne_top _ _)).trans ?_
  · rintro ω ⟨k, hk, -, hk_ge⟩; classical
    simp only [Set.mem_ofPred_eq]
    have hex : ∃ k : ℕ, k ≤ n ∧ lowerGamma - 1 ≤ shiftedLogLikelihoodProcess π θ k ω :=
      ⟨k, hk, hk_ge⟩
    let k₀ := Nat.find hex
    have hk₀_spec := Nat.find_spec hex
    have hk₀_prev : ∀ j < k₀, shiftedLogLikelihoodProcess π θ j ω < lowerGamma - 1 := fun j hj ↦ by
      have hnot := Nat.find_min hex hj; push Not at hnot; exact hnot (hj.le.trans hk₀_spec.1)
    have hnot_k₀ : ω ∉ activeStepSet π θ k₀ := by
      rw [mem_activeStepSet_iff]; intro hall; exact (hall k₀ le_rfl).not_ge hk₀_spec.2
    have hact_iff : ∀ s : Fin n, ω ∈ activeStepSet π θ s.val ↔ s.val < k₀ := fun s ↦
      ⟨fun hs ↦ by
        by_contra hnot_lt; push Not at hnot_lt; rw [mem_activeStepSet_iff] at hs
        exact hnot_k₀ ((mem_activeStepSet_iff π θ k₀ ω).mpr fun j hj ↦ hs j (hj.trans hnot_lt)),
       fun hs ↦ (mem_activeStepSet_iff π θ s.val ω).mpr fun j hj ↦
        hk₀_prev j (lt_of_le_of_lt hj hs)⟩
    have hW_eq : stoppedMartingaleLog π θ n ω = shiftedLogLikelihoodProcess π θ k₀ ω := by
      rw [stoppedMartingaleLog, shiftedLogLikelihoodProcess,
        show ({s : Fin n | s.val < n} : Finset (Fin n)) = Finset.univ by ext s; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs with hs
      · exact Set.indicator_of_mem ((hact_iff s).mpr hs) _
      · exact Set.indicator_of_notMem (fun h ↦ hs ((hact_iff s).mp h)) _
    rw [hW_eq, ← exp_lowerGamma_sub_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hk₀_spec.2)
  · have hmeas : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (stoppedMartingaleLog π θ n ω))) :=
      Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
        (measurable_stoppedMartingaleLog π θ n))
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := envMeasure d n) hmeas.aemeasurable
      (ENNReal.ofReal 4)
    rw [lintegral_exp_stoppedMartingaleLog_envMeasure π θ le_rfl] at hmarkov
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at hreal
    change 4 * (envMeasure d n).real
      {ω | ENNReal.ofReal 4 ≤ ENNReal.ofReal (Real.exp (stoppedMartingaleLog π θ n ω))} ≤ 1
      at hreal
    linarith
private lemma integrable_sum_exp_mul_playedAction_zero_pow_four {d n : ℕ} (r : ℝ)
    (π : Policy d n) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦
      ∑ t : Fin n, Real.exp lowerGamma * ∫ ω, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4
        ∂(envMeasure d n)) (uniformSphereMeasure d r) :=
  integrable_finsetSum Finset.univ fun t _ ↦
    ((integrable_playedAction_zero_pow_four_prod r π t).integral_prod_left).const_mul _
private lemma measureReal_bound_B_le_sum_exp_mul {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (envMeasure d n).real
      {ω | 1 ≤ ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator (fun _ ↦ (1 : ℝ)) ω)} ≤
      ∑ t : Fin n, Real.exp lowerGamma * ∫ ω, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4
        ∂(envMeasure d n) := by
  have hf_term_int : ∀ t : Fin n,
      Integrable (fun ω ↦ ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator (fun _ ↦ (1 : ℝ)) ω))
        (envMeasure d n) := fun t ↦ by
    have hm : Measurable (fun ω ↦ ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator (fun _ ↦ (1 : ℝ)) ω)) :=
      ((((measurable_inner_const θ).comp (measurable_playedAction π θ t)).pow_const 4)).mul
        (measurable_const.indicator
          (measurableSet_le (measurable_logLikelihoodProcess π θ θ t.val) measurable_const))
    refine Integrable.of_bound hm.aestronglyMeasurable (‖θ‖ ^ 4) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) ω))]
    by_cases h : logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma
    · rw [Set.indicator_of_mem h, mul_one]; exact inner_playedAction_pow_four_le π θ θ t ω
    · rw [Set.indicator_of_notMem h, mul_zero]; positivity
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
    (integrable_finsetSum Finset.univ fun t _ ↦ hf_term_int t) 1
  rw [one_mul, integral_finsetSum Finset.univ fun t _ ↦ hf_term_int t] at hm
  exact hm.trans (Finset.sum_le_sum fun t _ ↦
    integral_playedAction_pow_four_indicator_le_exp_mul π θ t lowerGamma)

private lemma integral_sum_exp_mul_playedAction_zero_pow_four_le {d n : ℕ} (hd : 0 < d) (r : ℝ)
    (π : Policy d n) :
    ∫ θ, (∑ t : Fin n, Real.exp lowerGamma * ∫ ω, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4
        ∂(envMeasure d n)) ∂(uniformSphereMeasure d r) ≤
      3 * Real.exp lowerGamma * (n : ℝ) * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
  rw [integral_finsetSum Finset.univ fun t _ ↦
    ((integrable_playedAction_zero_pow_four_prod r π t).integral_prod_left).const_mul _]
  calc (∑ t : Fin n, ∫ θ, Real.exp lowerGamma * (∫ ω, ⟪playedAction π 0 t ω, θ⟫_ℝ ^ 4
          ∂(envMeasure d n)) ∂(uniformSphereMeasure d r))
    _ ≤ ∑ _t : Fin n, (3 * Real.exp lowerGamma * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ))) :=
      Finset.sum_le_sum fun t _ ↦
        integral_exp_mul_playedAction_zero_pow_four_le hd r π t lowerGamma
    _ = 3 * Real.exp lowerGamma * (n : ℝ) * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
/-- **Bound (B) general inequality** (`lower_bound.tex` lines 50–52). -/
theorem integral_measureReal_bound_B_le {d n : ℕ} (hd : 0 < d) (r : ℝ) (π : Policy d n) :
    ∫ θ, (envMeasure d n).real
      {ω | 1 ≤ ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator (fun _ ↦ (1 : ℝ)) ω)}
      ∂(uniformSphereMeasure d r) ≤
    3 * Real.exp lowerGamma * (n : ℝ) * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ)) :=
  (integral_le_integral_of_le_of_nonneg
    (integrable_sum_exp_mul_playedAction_zero_pow_four r π)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ by positivity))
    (measureReal_bound_B_le_sum_exp_mul π)).trans
    (integral_sum_exp_mul_playedAction_zero_pow_four_le hd r π)
/-- **Bound (B) $\le 1 / 4$** (`lower_bound.tex` lines 50–54). -/
theorem integral_measureReal_bound_B_le_quarter {d n : ℕ} (hd : 0 < d) (r : ℝ)
    (hr : (n : ℝ) * r ^ 4 ≤ ((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1)) (π : Policy d n) :
    ∫ θ, (envMeasure d n).real
      {ω | 1 ≤ ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator (fun _ ↦ (1 : ℝ)) ω)}
      ∂(uniformSphereMeasure d r) ≤ 1 / 4 := by
  refine (integral_measureReal_bound_B_le hd r π).trans ?_
  rw [exp_lowerGamma, div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hr; nlinarith [Real.exp_pos 1]
/-- For any $\theta \in \mathbb{R}^d$, the stopping probability $\mathbb{P}_\theta(\tau \le n)$ is
at most $1 / 4$ plus the Bound (B) tail probability. -/
theorem measureReal_stoppingEvent_le_quarter_add {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (envMeasure d n).real (stoppingEvent π θ) ≤
      1 / 4 + (envMeasure d n).real
        {ω | 1 ≤ ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
          ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator
            (fun _ ↦ (1 : ℝ)) ω)} := by
  refine (measureReal_mono (stoppingEvent_subset_union π θ) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (by gcongr; exact measureReal_bound_A_le_quarter π θ))
/-- Under `uniformSphereMeasure d r` ($d > 0, r \ge 0$), almost every $\theta$ lies on the sphere
`euclideanSphere d r`. -/
lemma ae_mem_euclideanSphere_uniformSphereMeasure {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ θ ∂(uniformSphereMeasure d r), θ ∈ euclideanSphere d r := by
  rw [uniformSphereMeasure_def]
  exact (ae_map_iff (measurable_sphereProj d r).aemeasurable
    (isCompact_euclideanSphere d r).isClosed.measurableSet).mpr
    ((ae_ne_zero_stdGaussianVecMeasure hd).mono fun _ hx ↦
      sphereProj_mem_euclideanSphere_of_ne_zero hr hx)
private lemma exists_mem_le_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : Set α} (hS : ∀ᵐ x ∂μ, x ∈ S) {g : α → ℝ} (hg : Integrable g μ) :
    ∃ x ∈ S, g x ≤ ∫ y, g y ∂μ := by
  let c := ∫ y, g y ∂μ; by_contra hnot; push Not at hnot
  have hae_gt : ∀ᵐ x ∂μ, c < g x := hS.mono hnot
  have hint_eq : ∫ _y, c ∂μ = ∫ y, g y ∂μ := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hae_eq : (fun _ : α ↦ c) =ᵐ[μ] g :=
    (integral_eq_iff_of_ae_le (integrable_const c) hg (hae_gt.mono fun _ hx ↦ hx.le)).mp hint_eq
  have hfalse : ∀ᵐ _x : α ∂μ, False := hae_gt.mp (hae_eq.mono fun _ h1 h2 ↦ h2.ne h1)
  rw [ae_iff] at hfalse; simp at hfalse
/-- Existence of a parameter $\theta \in \mathbb{S}^{d-1}_r$ under which
$\mathbb{P}_\theta(\sum_{t=1}^n \langle A_t, \theta \rangle^4 \le 1) \ge 1 / 2$. -/
theorem exists_mem_euclideanSphere_measureReal_sum_pow_four_le_one_ge_half {d n : ℕ}
    (hd : 0 < d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (n : ℝ) * r ^ 4 ≤ ((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1)) (π : Policy d n) :
    ∃ θ ∈ euclideanSphere d r,
      (1 / 2 : ℝ) ≤
        (envMeasure d n).real {ω | ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 ≤ 1} := by
  let E_sum : EuclideanSpace ℝ (Fin d) → Set (PolicySeed d n × (Fin n → ℝ)) := fun θ ↦
    {ω | ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 ≤ 1}
  have hE_sum_meas : ∀ θ, MeasurableSet (E_sum θ) := fun θ ↦
    measurableSet_le
      (Finset.measurable_sum Finset.univ fun t _ ↦
        (((measurable_inner_const θ).comp (measurable_playedAction π θ t)).pow_const 4))
      measurable_const
  have hcompl_sub : ∀ θ, (E_sum θ)ᶜ ⊆ stoppingEvent π θ := fun θ ω hω ↦ by
    simp only [E_sum, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    refine ⟨n, le_rfl, Or.inr ?_⟩
    rw [fourthMomentProcess_def,
      show ({s : Fin n | s.val < n} : Finset (Fin n)) = Finset.univ by ext s; simp]
    exact hω.le
  obtain ⟨θ, hθ_mem, hθ_g⟩ := exists_mem_le_integral (uniformSphereMeasure d r)
    (ae_mem_euclideanSphere_uniformSphereMeasure hd hr0)
    (integrable_sum_exp_mul_playedAction_zero_pow_four r π)
  have hB_le : (envMeasure d n).real
      {ω | 1 ≤ ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 *
        ({ω | logLikelihoodProcess π θ θ t.val ω ≤ lowerGamma}.indicator (fun _ ↦ (1 : ℝ)) ω)} ≤
      1 / 4 := by
    refine (measureReal_bound_B_le_sum_exp_mul π θ).trans
      (hθ_g.trans ((integral_sum_exp_mul_playedAction_zero_pow_four_le hd r π).trans ?_))
    rw [exp_lowerGamma, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hr; nlinarith [Real.exp_pos 1]
  have hc := (measureReal_mono (hcompl_sub θ) (measure_ne_top _ _)).trans
    (measureReal_stoppingEvent_le_quarter_add π θ)
  rw [measureReal_compl (hE_sum_meas θ), probReal_univ] at hc
  exact ⟨θ, hθ_mem, by linarith⟩
/-- Cauchy–Schwarz inequality between the second and fourth empirical moments of played actions. -/
theorem sum_sq_le_sqrt_mul_sqrt_sum_pow_four {n : ℕ} (u : Fin n → ℝ) :
    ∑ t : Fin n, u t ^ 2 ≤ Real.sqrt ((n : ℝ) * ∑ t : Fin n, u t ^ 4) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
    (fun t : Fin n ↦ u t ^ 2)
  have h4 : (∑ t : Fin n, (u t ^ 2) ^ 2) = ∑ t : Fin n, u t ^ 4 :=
    Finset.sum_congr rfl fun t _ ↦ by ring
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul, h4] at hcs
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun t _ ↦ sq_nonneg (u t))]; exact Real.sqrt_le_sqrt hcs
/-- Bayesian-to-worst-case cumulative regret lower bound on $\mathbb{S}^{d-1}_r$
(`lower_bound.tex` lines 67–73). -/
theorem exists_mem_euclideanSphere_cumulativeRegret_ge {d n : ℕ} (hd : 0 < d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (n : ℝ) * r ^ 4 ≤ ((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1)) (π : Policy d n) :
    ∃ θ ∈ euclideanSphere d r,
      ((n : ℝ) * r ^ 2 - Real.sqrt (n : ℝ)) / 2 ≤ cumulativeRegret π θ := by
  obtain ⟨θ, hθ_mem, hθ_prob⟩ :=
    exists_mem_euclideanSphere_measureReal_sum_pow_four_le_one_ge_half hd hr0 hr π
  refine ⟨θ, hθ_mem, ?_⟩
  by_cases hpos : (n : ℝ) * r ^ 2 - Real.sqrt (n : ℝ) ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg hpos zero_le_two).trans (cumulativeRegret_nonneg π θ)
  push Not at hpos
  have hθ_norm : ‖θ‖ = r := mem_euclideanSphere_iff.mp hθ_mem
  let E_sq : Set (PolicySeed d n × (Fin n → ℝ)) :=
    {ω | ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2 ≤ Real.sqrt (n : ℝ)}
  have hE_sq_meas : MeasurableSet E_sq :=
    measurableSet_le
      (Finset.measurable_sum Finset.univ fun t _ ↦
        (((measurable_inner_const θ).comp (measurable_playedAction π θ t)).pow_const 2))
      measurable_const
  have hsub : {ω | ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 4 ≤ 1} ⊆ E_sq := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, E_sq] at hω ⊢
    exact (sum_sq_le_sqrt_mul_sqrt_sum_pow_four (fun t ↦ ⟪playedAction π θ t ω, θ⟫_ℝ)).trans
      ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg n))).trans
        (by rw [mul_one]))
  have hprob_sq : (1 / 2 : ℝ) ≤ (envMeasure d n).real E_sq :=
    hθ_prob.trans (measureReal_mono hsub (measure_ne_top _ _))
  rw [cumulativeRegret_eq_integral_sum_sub, hθ_norm]
  have hint_reg : Integrable
      (fun ω ↦ ∑ t : Fin n, (r ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2)) (envMeasure d n) :=
    integrable_finsetSum Finset.univ fun t _ ↦
      (integrable_const (r ^ 2)).sub (integrable_inner_playedAction_sq π θ t)
  have hpoint : ∀ ω : PolicySeed d n × (Fin n → ℝ),
      E_sq.indicator (fun _ ↦ (n : ℝ) * r ^ 2 - Real.sqrt (n : ℝ)) ω ≤
        ∑ t : Fin n, (r ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2) := fun ω ↦ by
    by_cases hω : ω ∈ E_sq
    · rw [Set.indicator_of_mem hω]; simp only [E_sq, Set.mem_ofPred_eq] at hω
      have hsum : (∑ t : Fin n, (r ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2)) =
          (n : ℝ) * r ^ 2 - ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2 := by
        simp [Finset.sum_sub_distrib]
      linarith
    · rw [Set.indicator_of_notMem hω]; refine Finset.sum_nonneg fun t _ ↦ ?_
      rw [← hθ_norm]; exact sub_nonneg.mpr (inner_playedAction_sq_le π θ t ω)
  have hle := integral_mono ((integrable_const _).indicator hE_sq_meas) hint_reg hpoint
  rw [integral_indicator_const _ hE_sq_meas, smul_eq_mul] at hle; nlinarith
private lemma exp_one_le_eleven_fourths : Real.exp 1 ≤ 11 / 4 := by
  have h1 := Real.add_one_le_exp (-1 / 64 : ℝ)
  have h2 : Real.exp (1 / 64 : ℝ) * Real.exp (-1 / 64 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (1 / 64 : ℝ) ≤ 64 / 63 := by nlinarith [Real.exp_pos (1 / 64 : ℝ)]
  rw [show Real.exp 1 = Real.exp (1 / 64 : ℝ) ^ 64 by rw [← Real.exp_nat_mul]; norm_num]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) h3 64).trans (by norm_num)
private lemma bddAbove_image_cumulativeRegret {d n : ℕ} (π : Policy d n) (r : ℝ) :
    BddAbove ((fun θ ↦ cumulativeRegret π θ) '' euclideanSphere d r) :=
  ⟨(n : ℝ) * r ^ 2, by
    rintro _ ⟨θ, hθ, rfl⟩; rw [← mem_euclideanSphere_iff.mp hθ]; exact cumulativeRegret_le π θ⟩
private lemma fourthRoot_sq_and_pow_four {q : ℝ} (hq : 0 ≤ q) :
    Real.sqrt (Real.sqrt q) ^ 2 = Real.sqrt q ∧ Real.sqrt (Real.sqrt q) ^ 4 = q :=
  ⟨Real.sq_sqrt (Real.sqrt_nonneg q), by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg q),
      Real.sq_sqrt hq]⟩
/-- Adaptive minimax cumulative regret lower bound (``): for all $d \ge 32$ and
$n \ge d^2$, $\mathrm{Reg}_n^\star \ge \frac{1}{64} d \sqrt{n}$. -/
theorem thm_lower {d n : ℕ} (hd : 32 ≤ d) (hn : d ^ 2 ≤ n) :
    (1 / 64 : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ) ≤ minimaxRegret d n := by
  have hd_pos : 0 < d := by omega
  have hn_pos : 0 < n := by nlinarith
  have hd32 : (32 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hn_ge : (d : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let q : ℝ := ((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1 * (n : ℝ))
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_le_one : q ≤ 1 := by
    dsimp only [q]; rw [div_le_one (by positivity)]; nlinarith [Real.add_one_le_exp 1]
  let r : ℝ := Real.sqrt (Real.sqrt q)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le_one : r ≤ 1 := Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hq_le_one)
  obtain ⟨hr_sq, hr_four⟩ := fourthRoot_sq_and_pow_four hq_nonneg
  have hr_cond : (n : ℝ) * r ^ 4 ≤ ((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1) := by
    rw [hr_four]; dsimp only [q]
    have hrew : (n : ℝ) * (((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1 * (n : ℝ))) =
        ((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1) := by
      field_simp [hn_pos_real.ne', (Real.exp_pos 1).ne']
    linarith
  have hrad_ge : (d : ℝ) / 32 + 1 ≤
      Real.sqrt (((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (d : ℝ) / 32 + 1)]
    refine Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).mpr ?_)
    have hexp := exp_one_le_eleven_fourths
    have hdiff : ((d : ℝ) ^ 2 + 2 * (d : ℝ)) - 264 * ((d : ℝ) / 32 + 1) ^ 2 =
        (95 * ((d : ℝ) - 32) ^ 2 + 4224 * ((d : ℝ) - 32) + 4096) / 128 := by ring
    calc ((d : ℝ) / 32 + 1) ^ 2 * (96 * Real.exp 1)
      _ ≤ ((d : ℝ) / 32 + 1) ^ 2 * (96 * (11 / 4)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ (d : ℝ) ^ 2 + 2 * (d : ℝ) := by linarith [sq_nonneg ((d : ℝ) - 32)]
  have hnr2_ge : (1 / 64 : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ) ≤
      ((n : ℝ) * r ^ 2 - Real.sqrt (n : ℝ)) / 2 := by
    have hnr2_eq : (n : ℝ) * r ^ 2 =
        Real.sqrt (n : ℝ) * Real.sqrt (((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1)) := by
      rw [hr_sq]; dsimp only [q]
      rw [show ((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1 * (n : ℝ)) =
          (((d : ℝ) ^ 2 + 2 * (d : ℝ)) / (96 * Real.exp 1)) / (n : ℝ) by ring,
        Real.sqrt_div (by positivity)]
      have hn_sqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos_real).ne'
      nth_rw 1 [← Real.sq_sqrt hn_pos_real.le]; field_simp [hn_sqrt_ne]
    rw [hnr2_eq]; linarith [mul_le_mul_of_nonneg_left hrad_ge (Real.sqrt_nonneg (n : ℝ))]
  have hinf_ge : (1 / 64 : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ) ≤
      sInf (Set.range (fun π : Policy d n ↦
        sSup ((fun θ ↦ cumulativeRegret π θ) '' euclideanSphere d r))) := by
    refine le_csInf ⟨_, ⟨zeroPolicy d n, rfl⟩⟩ ?_; rintro _ ⟨π, rfl⟩
    obtain ⟨θ, hθ_mem, hθ_reg⟩ :=
      exists_mem_euclideanSphere_cumulativeRegret_ge hd_pos hr_nonneg hr_cond π
    exact hnr2_ge.trans
      (hθ_reg.trans (le_csSup (bddAbove_image_cumulativeRegret π r) ⟨θ, hθ_mem, rfl⟩))
  rw [minimaxRegret_def]
  have hbba_r : BddAbove ((fun r' : ℝ ↦
      sInf (Set.range (fun π : Policy d n ↦
        sSup ((fun θ ↦ cumulativeRegret π θ) '' euclideanSphere d r')))) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨(n : ℝ), ?_⟩; rintro _ ⟨r', ⟨hr'0, hr'1⟩, rfl⟩
    obtain ⟨θ₀, hθ₀⟩ := euclideanSphere_nonempty hd_pos hr'0
    have hle_z : sInf (Set.range (fun π : Policy d n ↦
        sSup ((fun θ ↦ cumulativeRegret π θ) '' euclideanSphere d r'))) ≤
        sSup ((fun θ ↦ cumulativeRegret (zeroPolicy d n) θ) '' euclideanSphere d r') := by
      refine csInf_le ⟨0, ?_⟩ ⟨zeroPolicy d n, rfl⟩; rintro _ ⟨π, rfl⟩
      exact (cumulativeRegret_nonneg π θ₀).trans
        (le_csSup (bddAbove_image_cumulativeRegret π r') ⟨θ₀, hθ₀, rfl⟩)
    refine hle_z.trans (csSup_le ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩ ?_); rintro _ ⟨θ', hθ', rfl⟩
    have h1 := cumulativeRegret_le (zeroPolicy d n) θ'
    rw [mem_euclideanSphere_iff.mp hθ'] at h1; nlinarith [show r' ^ 2 ≤ 1 by nlinarith]
  exact hinf_ge.trans (le_csSup hbba_r ⟨r, ⟨hr_nonneg, hr_le_one⟩, rfl⟩)
/-- Existential universal-constant form of the adaptive minimax cumulative regret lower bound
(``). -/
theorem thm_lower_exists :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * (d : ℝ) * Real.sqrt (n : ℝ) ≤ minimaxRegret d n :=
  ⟨1 / 64, by norm_num, 32, fun d hd ↦ ⟨d ^ 2, fun _ hn ↦ thm_lower hd hn⟩⟩

/-! ### 3. Non-Adaptive Simple Regret Lower Bound via Continuous Fano Inequality (Appendix C) -/

private lemma pointwise_fano_bound {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {s : Set α} (hs : MeasurableSet s) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    μ.real s * (-Real.log q₀) ≤
      Real.log 2 + (klDiv μ ν).toReal + ν.real s / (2 * q₀) - 1 / 2 := by
  let p : unitInterval := ⟨μ.real s, by simp⟩
  let q : unitInterval := ⟨ν.real s, by simp⟩
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
  have hq1 : (q : ℝ) ≤ 1 := unitInterval.le_one q
  have hkl_le : binaryKL p q ≤ klDiv μ ν := binaryKL_measureReal_le_klDiv μ ν hs
  have hb_fin : binaryKL p q ≠ ∞ := ne_top_of_le_ne_top hfin hkl_le
  have hq0_imp : (q : ℝ) = 0 → (p : ℝ) = 0 := fun h0 ↦ by
    have hq_eq : q = 0 := Subtype.ext h0; rw [hq_eq, binaryKL_zero_right] at hb_fin
    by_contra hp_ne; simp [show p ≠ 0 from fun h ↦ hp_ne (congrArg Subtype.val h)] at hb_fin
  have hq1_imp : (q : ℝ) = 1 → (p : ℝ) = 1 := fun h1 ↦ by
    have hq_eq : q = 1 := Subtype.ext h1; rw [hq_eq, binaryKL_one_right] at hb_fin
    by_contra hp_ne; simp [show p ≠ 1 from fun h ↦ hp_ne (congrArg Subtype.val h)] at hb_fin
  have hbin_le : (p : ℝ) * Real.log ((p : ℝ) / q) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) ≤ (klDiv μ ν).toReal := by
    rcases hq0.eq_or_lt with hq_zero | hq_pos
    · rw [← hq_zero, hq0_imp hq_zero.symm]; simp
    rcases hq1.eq_or_lt with hq_one | hq_lt
    · rw [hq_one, hq1_imp hq_one]; simp
    · rw [binaryKL_of_pos_of_lt_one p hq_pos hq_lt] at hkl_le
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hkl_le
  have hstep1 : (p : ℝ) * (-Real.log q₀) - (p : ℝ) * Real.log 2 + (p : ℝ) - (q : ℝ) / (2 * q₀) ≤
      (p : ℝ) * Real.log ((p : ℝ) / q) := by
    rcases hp0.eq_or_lt with hp_zero | hp_pos
    · rw [← hp_zero]; simp only [zero_mul, sub_zero, add_zero]
      linarith [div_nonneg hq0 (by positivity : (0 : ℝ) ≤ 2 * q₀)]
    · have hq_pos : 0 < (q : ℝ) := hq0.lt_of_ne' (fun h0 ↦ hp_pos.ne' (hq0_imp h0))
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (q : ℝ) / (2 * q₀ * (p : ℝ)))
      rw [Real.log_div hq_pos.ne' (by positivity), Real.log_mul (by positivity) hp_pos.ne',
        Real.log_mul two_ne_zero hq₀.ne'] at hlog
      rw [Real.log_div hp_pos.ne' hq_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hlog hp0
      have hrhs : (p : ℝ) * ((q : ℝ) / (2 * q₀ * (p : ℝ)) - 1) =
          (q : ℝ) / (2 * q₀) - (p : ℝ) := by field_simp [hp_pos.ne', hq₀.ne']
      linarith
  have hstep2 : -(1 - (p : ℝ)) * Real.log 2 + (1 - (p : ℝ)) - 1 / 2 ≤
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
    rcases hp1.eq_or_lt with hp_one | hp_lt
    · rw [hp_one]; norm_num
    · have hq_lt : (q : ℝ) < 1 := hq1.lt_of_ne (fun h1 ↦ hp_lt.ne (hq1_imp h1))
      have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
      have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq_lt
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (2 * (1 - (p : ℝ))))
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero h1p.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h1p.le
      have hrhs : (1 - (p : ℝ)) * ((2 * (1 - (p : ℝ)))⁻¹ - 1) =
          1 / 2 - (1 - (p : ℝ)) := by field_simp [h1p.ne']
      have hdiv : Real.log (1 - (p : ℝ)) ≤ Real.log ((1 - (p : ℝ)) / (1 - q)) := by
        rw [Real.log_div h1p.ne' h1q.ne']; linarith [Real.log_nonpos h1q.le (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hdiv h1p.le]
  change (p : ℝ) * (-Real.log q₀) ≤
    Real.log 2 + (klDiv μ ν).toReal + (q : ℝ) / (2 * q₀) - 1 / 2
  linarith
/-- **Continuous Fano inequality with denominator upper bound** (`rank-1.tex` line 861,
``). -/
theorem eqn_fano_of_le {Θ α : Type*} [MeasurableSpace Θ] [MeasurableSpace α]
    (P₀ : Measure Θ) [IsProbabilityMeasure P₀]
    (P : Θ → Measure α) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Measure α) [IsProbabilityMeasure Q] (hfin : ∀ θ, klDiv (P θ) Q ≠ ∞)
    {E : Θ → Set α} (hE : ∀ θ, MeasurableSet (E θ))
    (hQ_int : Integrable (fun θ ↦ Q.real (E θ)) P₀)
    (hKL_int : Integrable (fun θ ↦ (klDiv (P θ) Q).toReal) P₀)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq1 : q₀ < 1) (hQ_le : ∫ θ, Q.real (E θ) ∂P₀ ≤ q₀) :
    ∫ θ, (P θ).real (E θ) ∂P₀ ≤
      (Real.log 2 + ∫ θ, (klDiv (P θ) Q).toReal ∂P₀) / (-Real.log q₀) := by
  have hlog_pos : 0 < -Real.log q₀ := neg_pos.mpr (Real.log_neg hq₀ hq1)
  rw [le_div_iff₀ hlog_pos, ← integral_mul_const]
  have h1 : Integrable (fun θ ↦ Real.log 2 + (klDiv (P θ) Q).toReal) P₀ :=
    (integrable_const _).add hKL_int
  have h2 : Integrable (fun θ ↦ Q.real (E θ) / (2 * q₀) - 1 / 2) P₀ :=
    (hQ_int.div_const _).sub (integrable_const _)
  have hpt : ∀ θ, (P θ).real (E θ) * (-Real.log q₀) ≤
      (Real.log 2 + (klDiv (P θ) Q).toReal) + (Q.real (E θ) / (2 * q₀) - 1 / 2) := fun θ ↦ by
    rw [← add_sub_assoc]; exact pointwise_fano_bound (P θ) Q (hfin θ) (hE θ) hq₀
  have hmono := integral_le_integral_of_le_of_nonneg (g := fun θ ↦
      (Real.log 2 + (klDiv (P θ) Q).toReal) + (Q.real (E θ) / (2 * q₀) - 1 / 2)) (h1.add h2)
    (fun θ ↦ (mul_nonneg measureReal_nonneg hlog_pos.le).trans (hpt θ)) hpt
  rw [integral_add h1 h2, integral_add (integrable_const _) hKL_int,
    integral_sub (hQ_int.div_const _) (integrable_const _)] at hmono
  simp only [integral_const, integral_div, probReal_univ, smul_eq_mul, one_mul] at hmono
  have hdiv_le : (∫ θ, Q.real (E θ) ∂P₀) / (2 * q₀) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith
/-- **Continuous Fano inequality (``, `rank-1.tex` line 861)**. -/
theorem eqn_fano {Θ α : Type*} [MeasurableSpace Θ] [MeasurableSpace α]
    (P₀ : Measure Θ) [IsProbabilityMeasure P₀]
    (P : Θ → Measure α) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Measure α) [IsProbabilityMeasure Q] (hfin : ∀ θ, klDiv (P θ) Q ≠ ∞)
    {E : Θ → Set α} (hE : ∀ θ, MeasurableSet (E θ))
    (hQ_int : Integrable (fun θ ↦ Q.real (E θ)) P₀)
    (hKL_int : Integrable (fun θ ↦ (klDiv (P θ) Q).toReal) P₀)
    (hQ_pos : 0 < ∫ θ, Q.real (E θ) ∂P₀) (hQ_lt : ∫ θ, Q.real (E θ) ∂P₀ < 1) :
    ∫ θ, (P θ).real (E θ) ∂P₀ ≤
      (Real.log 2 + ∫ θ, (klDiv (P θ) Q).toReal ∂P₀) /
        (-Real.log (∫ θ, Q.real (E θ) ∂P₀)) :=
  eqn_fano_of_le P₀ P Q hfin hE hQ_int hKL_int hQ_pos hQ_lt le_rfl
private lemma log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  have h1 : (647 / 640 : ℝ) ≤ Real.exp (7 / 640 : ℝ) := by
    linarith [Real.add_one_le_exp (7 / 640 : ℝ)]
  have h2 : (2 : ℝ) ≤ (647 / 640 : ℝ) ^ 64 := by norm_num
  have h3 : (647 / 640 : ℝ) ^ 64 ≤ Real.exp (7 / 10 : ℝ) := by
    rw [show Real.exp (7 / 10 : ℝ) = Real.exp (7 / 640 : ℝ) ^ 64 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 647 / 640) h1 64
  rw [← Real.log_exp (7 / 10 : ℝ)]; exact Real.log_le_log zero_lt_two (h2.trans h3)
/-- **Appendix C, Step 1 denominator upper bound (``, `rank-1.tex` lines
868–879)**. -/
theorem app_lower_step1_denom_le {α : Type*} [MeasurableSpace α] {d : ℕ} (hd : 8 ≤ d)
    {r : ℝ} (hr : 0 < r) (Q : Measure α) [IsProbabilityMeasure Q]
    {A_hat : α → EuclideanSpace ℝ (Fin d)} (hA_meas : Measurable A_hat)
    (hA_mem : ∀ ω, A_hat ω ∈ euclideanBall d 1) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦
      Q.real {ω | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2}) (uniformSphereMeasure d r) ∧
    ∫ θ, Q.real {ω | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2}
      ∂(uniformSphereMeasure d r) ≤ Real.exp (-3 * (d : ℝ) / 16) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × α) := {p | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat p.2, p.1⟫_ℝ ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (((continuous_fst.inner continuous_snd).measurable.comp
        ((hA_meas.comp measurable_snd).prodMk measurable_fst)).pow_const 2)
  let f : EuclideanSpace ℝ (Fin d) → α → ℝ := fun θ ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (θ, ω)
  have hprod_int : Integrable (Function.uncurry f) ((uniformSphereMeasure d r).prod Q) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hfst_eq : (fun θ : EuclideanSpace ℝ (Fin d) ↦
      Q.real {ω | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2}) = fun θ ↦ ∫ ω, f θ ω ∂Q := by
    funext θ
    have hmeas_θ : MeasurableSet {ω | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2} :=
      hS_meas.preimage measurable_prodMk_left
    have hind_eq : f θ =
        {ω | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω; simp [f, S, Set.indicator_apply]
    rw [hind_eq, integral_indicator_const _ hmeas_θ, smul_eq_mul, mul_one]
  have hsnd_le : ∀ ω : α,
      (∫ θ, f θ ω ∂(uniformSphereMeasure d r)) ≤ Real.exp (-3 * (d : ℝ) / 16) := fun ω ↦ by
    have hmeas_ω : MeasurableSet
        {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2} :=
      hS_meas.preimage measurable_prodMk_right
    have hind_eq : (fun θ ↦ f θ ω) =
        {θ : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2}.indicator
          (fun _ ↦ (1 : ℝ)) := by funext θ; simp [f, S, Set.indicator_apply]
    rw [hind_eq, integral_indicator_const _ hmeas_ω, smul_eq_mul, mul_one]
    exact uniformSphereMeasure_inner_sq_ge_three_quarters_le_of_pos hd hr (hA_mem ω)
  refine ⟨by rw [hfst_eq]; exact hprod_int.integral_prod_left, ?_⟩
  rw [hfst_eq, integral_integral_swap hprod_int]
  calc (∫ ω, (∫ θ, f θ ω ∂(uniformSphereMeasure d r)) ∂Q)
    _ ≤ ∫ _ω, Real.exp (-3 * (d : ℝ) / 16) ∂Q :=
      integral_mono hprod_int.integral_prod_right (integrable_const _) hsnd_le
    _ = Real.exp (-3 * (d : ℝ) / 16) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
/-- **Appendix C, Step 1 denominator lower bound (`rank-1.tex` line 882)**. -/
theorem app_lower_step1_denom_ge {α : Type*} [MeasurableSpace α] {d : ℕ} (hd : 8 ≤ d)
    {r : ℝ} (hr : 0 < r) (Q : Measure α) [IsProbabilityMeasure Q]
    {A_hat : α → EuclideanSpace ℝ (Fin d)} (hA_meas : Measurable A_hat)
    (hA_mem : ∀ ω, A_hat ω ∈ euclideanBall d 1)
    (hpos : 0 < ∫ θ, Q.real {ω | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2}
      ∂(uniformSphereMeasure d r)) :
    3 * (d : ℝ) / 16 ≤
      -Real.log (∫ θ, Q.real {ω | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪A_hat ω, θ⟫_ℝ ^ 2}
        ∂(uniformSphereMeasure d r)) := by
  have hlog := Real.log_le_log hpos (app_lower_step1_denom_le hd hr Q hA_meas hA_mem).2
  rw [Real.log_exp] at hlog; linarith
/-- Conditional reward distribution on `Fin n → ℝ` of a non-adaptive policy $\pi$ given policy seed
$\zeta$ under parameter $\theta$. -/
noncomputable def nonAdaptiveRewardMeasure {d n : ℕ} (π : Policy d n) (ζ : PolicySeed d n)
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (Fin n → ℝ) :=
  Measure.pi fun t : Fin n ↦ gaussianReal (⟪π.act ζ t (fun _ ↦ 0), θ⟫_ℝ ^ 2) 1
/-- `nonAdaptiveRewardMeasure π ζ θ` is a probability measure. -/
instance isProbabilityMeasure_nonAdaptiveRewardMeasure {d n : ℕ} (π : Policy d n)
    (ζ : PolicySeed d n) (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (nonAdaptiveRewardMeasure π ζ θ) := by
  unfold nonAdaptiveRewardMeasure; infer_instance
/-- At parameter $\theta = 0$, `nonAdaptiveRewardMeasure π ζ 0` is `stdGaussianSeqMeasure n`. -/
@[simp] lemma nonAdaptiveRewardMeasure_zero {d n : ℕ} (π : Policy d n) (ζ : PolicySeed d n) :
    nonAdaptiveRewardMeasure π ζ 0 = stdGaussianSeqMeasure n := by
  simp [nonAdaptiveRewardMeasure, stdGaussianSeqMeasure_def]
/-- Finiteness of the KL divergence between non-adaptive conditional reward laws. -/
lemma klDiv_nonAdaptiveRewardMeasure_ne_top {d n : ℕ} (π : Policy d n) (ζ : PolicySeed d n)
    (θ α : EuclideanSpace ℝ (Fin d)) :
    klDiv (nonAdaptiveRewardMeasure π ζ θ) (nonAdaptiveRewardMeasure π ζ α) ≠ ∞ :=
  klDiv_pi_gaussianReal_ne_top _ _ (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
/-- **Appendix C, Step 2 conditional KL divergence identity (`rank-1.tex` line 899)**. -/
theorem klDiv_nonAdaptive_conditional_eq {d n : ℕ} (π : Policy d n) (ζ : PolicySeed d n)
    (θ α : EuclideanSpace ℝ (Fin d)) :
    (klDiv (nonAdaptiveRewardMeasure π ζ θ) (nonAdaptiveRewardMeasure π ζ α)).toReal =
      (1 / 2 : ℝ) * ∑ t : Fin n,
        (⟪π.act ζ t (fun _ ↦ 0), θ⟫_ℝ ^ 2 - ⟪π.act ζ t (fun _ ↦ 0), α⟫_ℝ ^ 2) ^ 2 := by
  unfold nonAdaptiveRewardMeasure
  rw [toReal_klDiv_pi_gaussianReal _ _ (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]; simp
private lemma integrable_klDiv_nonAdaptiveRewardMeasure_zero {d n : ℕ} (r : ℝ)
    (π : Policy d n) (ζ : PolicySeed d n) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦
      (klDiv (nonAdaptiveRewardMeasure π ζ θ) (nonAdaptiveRewardMeasure π ζ 0)).toReal)
      (uniformSphereMeasure d r) := by
  rw [show (fun θ : EuclideanSpace ℝ (Fin d) ↦
      (klDiv (nonAdaptiveRewardMeasure π ζ θ) (nonAdaptiveRewardMeasure π ζ 0)).toReal) =
      fun θ ↦ (1 / 2 : ℝ) * ∑ t : Fin n, ⟪π.act ζ t (fun _ ↦ 0), θ⟫_ℝ ^ 4 from by
    funext θ; rw [klDiv_nonAdaptive_conditional_eq]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ by simp; ring]
  exact (integrable_finsetSum Finset.univ fun t _ ↦
    integrable_inner_pow_uniformSphereMeasure r (π.act ζ t (fun _ ↦ 0)) 4).const_mul (1 / 2 : ℝ)
/-- **Appendix C, Step 2 sharp KL divergence bound (``, `rank-1.tex` lines
911–919)**. -/
theorem eqn_kl_bound_sharp {d n : ℕ} (hd : 0 < d) (r : ℝ) (π : Policy d n)
    (ζ : PolicySeed d n) :
    ∫ θ, (klDiv (nonAdaptiveRewardMeasure π ζ θ) (nonAdaptiveRewardMeasure π ζ 0)).toReal
        ∂(uniformSphereMeasure d r) ≤
      3 * (n : ℝ) * r ^ 4 / (2 * ((d : ℝ) ^ 2 + 2 * (d : ℝ))) := by
  rw [show (fun θ : EuclideanSpace ℝ (Fin d) ↦
      (klDiv (nonAdaptiveRewardMeasure π ζ θ) (nonAdaptiveRewardMeasure π ζ 0)).toReal) =
      fun θ ↦ ∑ t : Fin n, (1 / 2 : ℝ) * ⟪π.act ζ t (fun _ ↦ 0), θ⟫_ℝ ^ 4 from by
    funext θ; rw [klDiv_nonAdaptive_conditional_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by simp; ring,
    integral_finsetSum Finset.univ fun t _ ↦
      (integrable_inner_pow_uniformSphereMeasure r (π.act ζ t (fun _ ↦ 0)) 4).const_mul (1 / 2 : ℝ)]
  calc (∑ t : Fin n, ∫ θ, (1 / 2 : ℝ) * ⟪π.act ζ t (fun _ ↦ 0), θ⟫_ℝ ^ 4
          ∂(uniformSphereMeasure d r))
    _ ≤ ∑ _t : Fin n, (1 / 2 : ℝ) * (3 * r ^ 4 / ((d : ℝ) ^ 2 + 2 * (d : ℝ))) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_inner_pow_four_uniformSphereMeasure_le hd r (π.act_mem ζ t (fun _ ↦ 0)))
        (by norm_num)
    _ = 3 * (n : ℝ) * r ^ 4 / (2 * ((d : ℝ) ^ 2 + 2 * (d : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        one_div, inv_mul_eq_div, div_div]; ring
/-- **Appendix C, Step 2 KL divergence bound (``, `rank-1.tex` line 918)**. -/
theorem eqn_kl_bound {d n : ℕ} (hd : 0 < d) (r : ℝ) (π : Policy d n) (ζ : PolicySeed d n) :
    ∫ θ, (klDiv (nonAdaptiveRewardMeasure π ζ θ) (nonAdaptiveRewardMeasure π ζ 0)).toReal
        ∂(uniformSphereMeasure d r) ≤
      3 * (n : ℝ) * r ^ 4 / (d : ℝ) ^ 2 := by
  refine (eqn_kl_bound_sharp hd r π ζ).trans ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
private lemma map_add_stdGaussianSeqMeasure_eq_nonAdaptiveRewardMeasure {d n : ℕ}
    (π : Policy d n) (ζ : PolicySeed d n) (θ : EuclideanSpace ℝ (Fin d)) :
    (stdGaussianSeqMeasure n).map (fun (η : Fin n → ℝ) (t : Fin n) ↦
      ⟪π.act ζ t (fun _ ↦ 0), θ⟫_ℝ ^ 2 + η t) = nonAdaptiveRewardMeasure π ζ θ := by
  rw [stdGaussianSeqMeasure_def, Measure.pi_map_pi fun _ ↦ (measurable_const_add _).aemeasurable]
  simp [nonAdaptiveRewardMeasure, gaussianReal_map_const_add]
private lemma recommendedAction_eq_of_isNonAdaptivePolicy {d n : ℕ} {π : Policy d n}
    (hπ : IsNonAdaptivePolicy π) (θ : EuclideanSpace ℝ (Fin d))
    (ζ : PolicySeed d n) (η : Fin n → ℝ) :
    recommendedAction π θ (ζ, η) =
      π.recommend ζ (fun t ↦ ⟪π.act ζ t (fun _ ↦ 0), θ⟫_ℝ ^ 2 + η t) := by
  rw [recommendedAction_def, fullRewards_def]
  congr 1; ext t; rw [observedReward_def, playedAction_eq_of_isNonAdaptivePolicy hπ θ t (ζ, η)]
/-- **Appendix C, Step 3 simple regret lower bound on $\mathbb{S}^{d-1}_r$ (`rank-1.tex` lines
924–939)**. -/
theorem exists_mem_euclideanSphere_simpleRegret_ge {d n : ℕ} (hd : 8 ≤ d) {r : ℝ} (hr0 : 0 < r)
    (hr : (n : ℝ) * r ^ 4 ≤ (d : ℝ) ^ 3 / 480) {π : Policy d n} (hπ : IsNonAdaptivePolicy π) :
    ∃ θ ∈ euclideanSphere d r, r ^ 2 / 8 ≤ simpleRegret π θ := by
  have hd_pos : 0 < d := by omega
  have hd_real : (8 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  let S : PolicySeed d n → EuclideanSpace ℝ (Fin d) → Set (Fin n → ℝ) := fun ζ θ ↦
    {x | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪π.recommend ζ x, θ⟫_ℝ ^ 2}
  have hS_meas : ∀ ζ θ, MeasurableSet (S ζ θ) := fun ζ θ ↦
    measurableSet_le measurable_const
      ((((measurable_inner_const θ).comp
        (π.recommend_measurable.comp (measurable_const.prodMk measurable_id))).pow_const 2))
  have hseed_bound : ∀ ζ : PolicySeed d n,
      (∫ θ, (nonAdaptiveRewardMeasure π ζ θ).real (S ζ θ)
          ∂(uniformSphereMeasure d r)) ≤ 1 / 2 := fun ζ ↦ by
    have hstep1 := app_lower_step1_denom_le hd hr0 (nonAdaptiveRewardMeasure π ζ 0)
      (π.recommend_measurable.comp (measurable_const.prodMk measurable_id))
      (fun x ↦ π.recommend_mem ζ x)
    refine (eqn_fano_of_le (uniformSphereMeasure d r)
      (fun θ ↦ nonAdaptiveRewardMeasure π ζ θ) (nonAdaptiveRewardMeasure π ζ 0)
      (klDiv_nonAdaptiveRewardMeasure_ne_top π ζ · 0) (hS_meas ζ)
      hstep1.1 (integrable_klDiv_nonAdaptiveRewardMeasure_zero r π ζ)
      (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith)) hstep1.2).trans ?_
    rw [Real.log_exp, div_le_iff₀ (by linarith : 0 < -(-3 * (d : ℝ) / 16))]
    have hkl := eqn_kl_bound hd_pos r π ζ
    have hkl_d : 3 * (n : ℝ) * r ^ 4 / (d : ℝ) ^ 2 ≤ (d : ℝ) / 160 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith [log_two_le_seven_tenths]
  let E_all : Set (EuclideanSpace ℝ (Fin d) × (PolicySeed d n × (Fin n → ℝ))) :=
    {p | (3 / 4 : ℝ) * r ^ 2 ≤ ⟪recommendedAction π p.1 p.2, p.1⟫_ℝ ^ 2}
  have hE_all_meas : MeasurableSet E_all := by
    have hrec_joint : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × (PolicySeed d n × (Fin n → ℝ)) ↦
          recommendedAction π p.1 p.2) := by
      rw [show (fun p : EuclideanSpace ℝ (Fin d) × (PolicySeed d n × (Fin n → ℝ)) ↦
          recommendedAction π p.1 p.2) = fun p ↦ π.recommend p.2.1
            (fun t ↦ ⟪π.act p.2.1 t (fun _ ↦ 0), p.1⟫_ℝ ^ 2 + p.2.2 t) from by
        funext ⟨θ, ζ, η⟩; exact recommendedAction_eq_of_isNonAdaptivePolicy hπ θ ζ η]
      have hrew : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × (PolicySeed d n × (Fin n → ℝ)) ↦
            fun t : Fin n ↦ ⟪π.act p.2.1 t (fun _ ↦ 0), p.1⟫_ℝ ^ 2 + p.2.2 t) :=
        Measurable.of_eval fun t ↦
          (((continuous_fst.inner continuous_snd).measurable.comp
            (((π.act_measurable t).comp
              ((measurable_fst.comp measurable_snd).prodMk measurable_const)).prodMk
              measurable_fst)).pow_const 2).add
            ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
      exact π.recommend_measurable.comp ((measurable_fst.comp measurable_snd).prodMk hrew)
    exact measurableSet_le measurable_const
      (((continuous_fst.inner continuous_snd).measurable.comp
        (hrec_joint.prodMk measurable_fst)).pow_const 2)
  have hprod_int : Integrable (E_all.indicator (fun _ ↦ (1 : ℝ)))
      ((uniformSphereMeasure d r).prod
        ((policySeedMeasure d n).prod (stdGaussianSeqMeasure n))) := by
    rw [← envMeasure_def]; exact (integrable_const (1 : ℝ)).indicator hE_all_meas
  let F : (EuclideanSpace ℝ (Fin d) × PolicySeed d n) → (Fin n → ℝ) → ℝ :=
    fun p η ↦ E_all.indicator (fun _ ↦ (1 : ℝ)) (p.1, (p.2, η))
  have hF_left : Integrable
      (Function.uncurry (fun θ ζ ↦ ∫ η, F (θ, ζ) η ∂(stdGaussianSeqMeasure n)))
      ((uniformSphereMeasure d r).prod (policySeedMeasure d n)) :=
    ((MeasureTheory.measurePreserving_prodAssoc _ _ _).integrable_comp_of_integrable
      hprod_int).integral_prod_left
  have hF_eval : ∀ (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n),
      (∫ η, F (θ, ζ) η ∂(stdGaussianSeqMeasure n)) =
        (nonAdaptiveRewardMeasure π ζ θ).real (S ζ θ) := fun θ ζ ↦ by
    let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun η t ↦ ⟪π.act ζ t (fun _ ↦ 0), θ⟫_ℝ ^ 2 + η t
    have hΦ_meas : Measurable Φ :=
      Measurable.of_eval fun t ↦ measurable_const.add (measurable_pi_apply t)
    have hind_eq : F (θ, ζ) = (Φ ⁻¹' (S ζ θ)).indicator (fun _ ↦ (1 : ℝ)) := by
      funext η
      by_cases h : (3 / 4 : ℝ) * r ^ 2 ≤ ⟪π.recommend ζ (Φ η), θ⟫_ℝ ^ 2 <;>
        simp [F, E_all, S, Φ, recommendedAction_eq_of_isNonAdaptivePolicy hπ θ ζ η, h]
    rw [hind_eq, integral_indicator_const _ (hΦ_meas (hS_meas ζ θ)), smul_eq_mul, mul_one,
      ← map_add_stdGaussianSeqMeasure_eq_nonAdaptiveRewardMeasure π ζ θ,
      measureReal_def, ← Measure.map_apply hΦ_meas (hS_meas ζ θ), ← measureReal_def]
  let E_θ : EuclideanSpace ℝ (Fin d) → Set (PolicySeed d n × (Fin n → ℝ)) := fun θ ↦
    Prod.mk θ ⁻¹' E_all
  have hE_θ_meas : ∀ θ, MeasurableSet (E_θ θ) := fun _ ↦
    hE_all_meas.preimage measurable_prodMk_left
  have hE_θ_eq : ∀ θ : EuclideanSpace ℝ (Fin d),
      (envMeasure d n).real (E_θ θ) =
        ∫ ζ, (∫ η, F (θ, ζ) η ∂(stdGaussianSeqMeasure n)) ∂(policySeedMeasure d n) := fun θ ↦ by
    have h1 : (envMeasure d n).real (E_θ θ) =
        ∫ ω, (E_θ θ).indicator (fun _ ↦ (1 : ℝ)) ω ∂(envMeasure d n) := by
      rw [integral_indicator_const _ (hE_θ_meas θ), smul_eq_mul, mul_one]
    rw [h1, envMeasure_def, integral_prod _ ((integrable_const _).indicator (hE_θ_meas θ))]; rfl
  obtain ⟨θ, hθ_mem, hθ_le⟩ := exists_mem_le_integral (uniformSphereMeasure d r)
    (ae_mem_euclideanSphere_uniformSphereMeasure hd_pos hr0.le)
    (g := fun θ ↦ (envMeasure d n).real (E_θ θ))
    (by simp_rw [hE_θ_eq]; exact hF_left.integral_prod_left)
  have hθ_prob : (envMeasure d n).real (E_θ θ) ≤ 1 / 2 := by
    refine hθ_le.trans ?_; simp_rw [hE_θ_eq]; rw [integral_integral_swap hF_left]
    calc (∫ ζ, (∫ θ', (∫ η, F (θ', ζ) η ∂(stdGaussianSeqMeasure n))
            ∂(uniformSphereMeasure d r)) ∂(policySeedMeasure d n))
      _ ≤ ∫ _ζ, (1 / 2 : ℝ) ∂(policySeedMeasure d n) := by
        refine integral_mono hF_left.integral_prod_right (integrable_const _) fun ζ ↦ ?_
        simp_rw [hF_eval]; exact hseed_bound ζ
      _ = 1 / 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨θ, hθ_mem, ?_⟩
  have hθ_norm : ‖θ‖ = r := mem_euclideanSphere_iff.mp hθ_mem
  have hcompl_ge : (1 / 2 : ℝ) ≤ (envMeasure d n).real (E_θ θ)ᶜ := by
    rw [measureReal_compl (hE_θ_meas θ), probReal_univ]; linarith
  rw [simpleRegret_eq_integral_sub, hθ_norm]
  have hpoint : ∀ ω : PolicySeed d n × (Fin n → ℝ),
      (E_θ θ)ᶜ.indicator (fun _ ↦ r ^ 2 / 4) ω ≤
        r ^ 2 - ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ (E_θ θ)ᶜ
    · rw [Set.indicator_of_mem hω]
      simp only [E_θ, E_all, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hω
      linarith
    · rw [Set.indicator_of_notMem hω, ← hθ_norm]
      exact sub_nonneg.mpr (inner_recommendedAction_sq_le π θ ω)
  have hle := integral_mono ((integrable_const _).indicator (hE_θ_meas θ).compl)
    (Integrable.sub (integrable_const (r ^ 2)) (integrable_inner_recommendedAction_sq π θ)) hpoint
  rw [integral_indicator_const _ (hE_θ_meas θ).compl, smul_eq_mul] at hle
  change (envMeasure d n).real (E_θ θ)ᶜ * (r ^ 2 / 4) ≤
    ∫ ω, (r ^ 2 - ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2) ∂(envMeasure d n) at hle
  nlinarith
private lemma bddAbove_image_simpleRegret {d n : ℕ} (π : Policy d n) (r : ℝ) :
    BddAbove ((fun θ ↦ simpleRegret π θ) '' euclideanSphere d r) :=
  ⟨r ^ 2, by
    rintro _ ⟨θ, hθ, rfl⟩; rw [← mem_euclideanSphere_iff.mp hθ]; exact simpleRegret_le π θ⟩
/-- Counterexample to the unguarded non-adaptive simple regret bound (``,
`rank-1.tex` line 232, `arXiv:2106.01660v2`) when $n = d$. -/
theorem thm_simple_lower_unguarded_counterexample (c : ℝ) (hc : 0 < c) :
    ∃ d ≥ 8, ∃ n ≥ d,
      IsNonAdaptivePolicy (zeroPolicy d n) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1,
        sSup ((fun θ ↦ simpleRegret (zeroPolicy d n) θ) '' euclideanSphere d r) <
          c * Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  let d : ℕ := max 8 k
  have hd8 : 8 ≤ d := le_max_left 8 k
  have hd_pos : 0 < d := by omega
  have hdk : k ≤ d := le_max_right 8 k
  have hc_gt : 1 < c * (d : ℝ) := by
    linarith [(div_lt_iff₀ hc).mp (hk.trans_le (Nat.cast_le.mpr hdk))]
  refine ⟨d, hd8, d, le_rfl, fun _ _ _ _ ↦ rfl, fun r ⟨hr0, hr1⟩ ↦ ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := euclideanSphere_nonempty hd_pos hr0
  have hsup_le : sSup ((fun θ ↦ simpleRegret (zeroPolicy d d) θ) '' euclideanSphere d r) ≤ 1 := by
    refine csSup_le ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩ ?_; rintro _ ⟨θ, hθ, rfl⟩
    have h1 := simpleRegret_le (zeroPolicy d d) θ
    rw [mem_euclideanSphere_iff.mp hθ] at h1; nlinarith [show r ^ 2 ≤ 1 by nlinarith]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [show (d : ℝ) ^ 3 / (d : ℝ) = (d : ℝ) ^ 2 by field_simp [hd_ne],
    Real.sqrt_sq (by positivity)]; linarith
/-- Clamped non-adaptive simple regret lower bound (``) valid across the
entire regime $n \ge d \ge 8$. -/
theorem thm_simple_lower_clamped {d n : ℕ} (hd : 8 ≤ d) (hn : d ≤ n) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∀ (π : Policy d n), IsNonAdaptivePolicy π →
      (1 / 176 : ℝ) * min 1 (Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ))) ≤
        sSup ((fun θ ↦ simpleRegret π θ) '' euclideanSphere d r) := by
  have hd_pos : 0 < d := by omega
  have hn_pos : 0 < n := by omega
  by_cases hnd3 : 480 * n ≤ d ^ 3
  · have hr_cond : (n : ℝ) * (1 : ℝ) ^ 4 ≤ (d : ℝ) ^ 3 / 480 := by
      have : (480 : ℝ) * (n : ℝ) ≤ (d : ℝ) ^ 3 := by exact_mod_cast hnd3
      linarith
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun π hπ ↦ ?_⟩
    obtain ⟨θ, hθ_mem, hθ_reg⟩ :=
      exists_mem_euclideanSphere_simpleRegret_ge hd zero_lt_one hr_cond hπ
    have hmin_le : (1 / 176 : ℝ) * min 1 (Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ))) ≤ 1 ^ 2 / 8 := by
      linarith [min_le_left 1 (Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ)))]
    exact hmin_le.trans
      (hθ_reg.trans (le_csSup (bddAbove_image_simpleRegret π 1) ⟨θ, hθ_mem, rfl⟩))
  · push Not at hnd3
    let q : ℝ := (d : ℝ) ^ 3 / (480 * (n : ℝ))
    have hq_pos : 0 < q := by positivity
    have hq_le_one : q ≤ 1 := by
      dsimp only [q]; rw [div_le_one (by positivity)]
      have : (d : ℝ) ^ 3 < 480 * (n : ℝ) := by exact_mod_cast hnd3
      linarith
    let r : ℝ := Real.sqrt (Real.sqrt q)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq_pos)
    have hr_le_one : r ≤ 1 := Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hq_le_one)
    obtain ⟨hr_sq, hr_four⟩ := fourthRoot_sq_and_pow_four hq_pos.le
    have hr_cond : (n : ℝ) * r ^ 4 ≤ (d : ℝ) ^ 3 / 480 := by
      rw [hr_four]; dsimp only [q]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hrew : (n : ℝ) * ((d : ℝ) ^ 3 / (480 * (n : ℝ))) = (d : ℝ) ^ 3 / 480 := by
        field_simp [hn_ne]
      linarith
    have hr2_ge : (1 / 176 : ℝ) * min 1 (Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ))) ≤ r ^ 2 / 8 := by
      rw [hr_sq]; dsimp only [q]
      rw [show (d : ℝ) ^ 3 / (480 * (n : ℝ)) = ((d : ℝ) ^ 3 / (n : ℝ)) / 480 by ring,
        Real.sqrt_div (by positivity : 0 ≤ (d : ℝ) ^ 3 / (n : ℝ))]
      have h480 : Real.sqrt 480 ≤ 22 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv_ge : Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ)) / 22 ≤
          Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ)) / Real.sqrt 480 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) h480
      linarith [min_le_right 1 (Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ)))]
    refine ⟨r, ⟨hr_pos.le, hr_le_one⟩, fun π hπ ↦ ?_⟩
    obtain ⟨θ, hθ_mem, hθ_reg⟩ := exists_mem_euclideanSphere_simpleRegret_ge hd hr_pos hr_cond hπ
    exact hr2_ge.trans
      (hθ_reg.trans (le_csSup (bddAbove_image_simpleRegret π r) ⟨θ, hθ_mem, rfl⟩))
/-- Repaired non-adaptive simple regret lower bound (``) for $n \ge d^3$. -/
theorem thm_simple_lower {d n : ℕ} (hd : 8 ≤ d) (hn : d ^ 3 ≤ n) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∀ (π : Policy d n), IsNonAdaptivePolicy π →
      (1 / 176 : ℝ) * Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ)) ≤
        sSup ((fun θ ↦ simpleRegret π θ) '' euclideanSphere d r) := by
  have hd_pos : 0 < d := by omega
  have hdn : d ≤ n := (Nat.le_self_pow (by decide) d).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hd_pos hdn)
  obtain ⟨r, hr_mem, hr_bound⟩ := thm_simple_lower_clamped hd hdn
  have hmin : min 1 (Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ))) = Real.sqrt ((d : ℝ) ^ 3 / (n : ℝ)) :=
    min_eq_right (Real.sqrt_le_one.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hn)))
  rw [hmin] at hr_bound; exact ⟨r, hr_mem, hr_bound⟩

end Papers.arxiv_2106_01660

