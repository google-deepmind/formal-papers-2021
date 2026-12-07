module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification and testing in a stochastic block model with two unequal communities",
   arXiv:2105.08478 (v2), https://arxiv.org/abs/2105.08478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08478.BetaPrior
public import Papers.arxiv_2105_08478.PosteriorConcentration

import Papers.arxiv_2105_08478.PriorRatioBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAP Estimator, Exact Recovery, and Dense-Phase Counterexamples

Formalizes the maximum a posteriori (MAP) estimator `posteriorMode`, general exact-recovery and
posterior-convergence-in-probability criteria, Theorem 4.1
across the uniform-prior Chernoff–Hellinger regime (including the bounded-coefficient link to the
Mossel–Neeman–Sly critical condition Eq. (2), `withmorepriors.tex:362`) and the repaired dense phase
(across folded Bernoulli, Beta-Bernoulli, and uniform-on-class-size priors), shared `n = 2`
posterior helpers, and counterexamples to all statement-domain discrepancies in
`arXiv:2105.08478v2` under standard Lean axioms.

## Main declarations

- **MAP estimator and exact recovery framework**: `posteriorMode`, `posteriorMode_def`,
  `posteriorMode_spec`, `posteriorMode_eq_of_half_lt`, `prob_map_eq_ge_one_sub_two_mul`,
  `prob_posteriorMode_eq_ge_one_sub_two_mul`, `recoversExactly_of_tendsto_posterior_erase`,
  `recoversExactly_posteriorMode_of_tendsto_posterior_erase`,
  `tendsto_integral_posteriorMass_singleton_of_tendsto_erase`, and
  `tendsto_prob_posteriorMass_singleton_ge_of_tendsto_erase`.
- **Uniform and Chernoff–Hellinger exact recovery**: `posterior_erase_uniform_le`,
  `tendsto_posterior_erase_uniform`,
  `recoversExactly_posteriorMode_uniform`, `tendsto_posterior_erase_uniform_chernoffHellinger`,
  `recoversExactly_posteriorMode_uniform_chernoffHellinger`,
  `tendsto_mns_critical_of_bounded_chernoffHellinger`,
  `tendsto_posterior_erase_uniform_bounded_chernoffHellinger`, and
  `recoversExactly_posteriorMode_uniform_bounded_chernoffHellinger`.
- **Repaired dense-phase exact recovery**:
  `posterior_erase_dense_le`, `posterior_erase_dense_bernoulli`,
  `posterior_erase_dense_bernoulli_of_le_exp`, `posterior_erase_dense_beta`,
  `posterior_erase_dense_uniformSize`, `tendsto_posterior_erase_dense`,
  `recoversExactly_posteriorMode_dense`, `recoversExactly_posteriorMode_dense_bernoulli`,
  `recoversExactly_posteriorMode_dense_beta`, and `recoversExactly_posteriorMode_dense_uniformSize`.
- **Shared `n = 2` helpers and discrepancy counterexamples**: `exp_neg_le_inv_two_pow`,
  `max_ratio_log_nonneg`, `n2_integral_posteriorMass_singleton_ge_bot`,
  `betaPrior_two_counterexample_lhs`, `neg_log_bernoulliHellingerAffinity_one_sub_ge`,
  `dense_bound_counterexample_flipped_ineq`,
  `posterior_erase_dense_beta_counterexample_of_lt_one`, and
  `posterior_erase_dense_beta_counterexample_of_gt_n`.

## Source correspondence

- `withmorepriors.tex`, Section 1,
  Section 4.1 (Theorem 4.1, `withmorepriors.tex:776-811`, and `withmorepriors.tex:817-823`),
  and Appendix B.2, `arXiv:2105.08478v2`.

## Formalization Notes

- Dense-phase affinity inequality in Theorem 4.1
  (`withmorepriors.tex:788-791`, `arXiv:2105.08478v2`):
  the theorem writes `c \ge -\log \rho(p_n, q_n)`, under which the claimed bound fails even for
  the uniform prior (`dense_bound_counterexample_flipped_ineq`, `n = 2`, `p = 1/2`, `q = 1/4`,
  `c = 10`). The proof requires the reversed lower bound `c \le -\log \rho(p_n, q_n)`
  (`posterior_erase_dense_le`).
- Beta-Bernoulli hyperparameter domain in Theorem 4.1 (`withmorepriors.tex:788-791`,
  `arXiv:2105.08478v2`): the dense-phase Beta bound inherits `\alpha, \beta > 0` without
  `n \ge \alpha + \beta - 2` in the main-text specialization, whereas it fails both when
  `0 < \alpha, \beta < 1` (`posterior_erase_dense_beta_counterexample_of_lt_one`, `n = 2`,
  `\alpha = \beta = 10^{-8}`) and when `1 \le \alpha, \beta` with `n < \alpha + \beta - 2`
  (`posterior_erase_dense_beta_counterexample_of_gt_n`, `n = 2`, `\alpha = 10^8`, `\beta = 1`),
  and holds under `1 \le \alpha`, `1 \le \beta`, and `\alpha + \beta - 2 \le n`
  (`posterior_erase_dense_beta`).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2105_08478

private lemma integrable_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) : Integrable f μ := by
  have h := IntegrableOn.of_finite (μ := μ) (f := f) (Set.finite_univ (α := α))
  rwa [IntegrableOn, Measure.restrict_univ] at h

private lemma tendsto_nat_mul_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(r * (n : ℝ)))) atTop (𝓝 0) := by
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 4 ≤ Real.exp x := fun x _ ↦ by
    have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
    have h2 : (1 + x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add, add_halves]
    linarith [show x ^ 2 / 4 ≤ (1 + x / 2) ^ 2 by nlinarith]
  have h_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_upper : Tendsto (fun n : ℕ ↦ 4 / (r ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
    convert h_inv.const_mul (4 / r ^ 2) using 1
    · ext n; ring
    · simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrx : (r * n) ^ 2 / 4 ≤ Real.exp (r * n) := hsq (r * n) (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 (b ^ 2), fun x hx ↦ ?_⟩
  rcases le_total b 0 with hb | hb
  · exact hb.trans (Real.sqrt_nonneg x)
  · rw [← Real.sqrt_sq hb]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)

private lemma tendsto_log_sq_div_atTop_zero :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / n) atTop (𝓝 0) := by
  have h_inv_sqrt : Tendsto (fun n : ℕ ↦ 16 / Real.sqrt n) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt).const_mul 16
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv_sqrt
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set u : ℝ := Real.sqrt (Real.sqrt n)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hsqrt_pos
  have hu2 : u ^ 2 = Real.sqrt n := Real.sq_sqrt hsqrt_pos.le
  have hu4 : (n : ℝ) = u ^ 4 := by
    calc
      (n : ℝ) = (Real.sqrt n) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      _ = (u ^ 2) ^ 2 := by rw [hu2]
      _ = u ^ 4 := by ring
  have hlog_le : Real.log n ≤ 4 * u := by
    have hlog_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    calc
      Real.log n = Real.log (u ^ 4) := by rw [hu4]
      _ = ((4 : ℕ) : ℝ) * Real.log u := Real.log_pow u 4
      _ ≤ 4 * u := by norm_num; linarith
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsq_le : (Real.log n) ^ 2 ≤ 16 * Real.sqrt n := by
    have hpow := pow_le_pow_left₀ hlog_nonneg hlog_le 2
    linarith [show (4 * u) ^ 2 = 16 * Real.sqrt n by rw [mul_pow, hu2]; ring]
  calc
    (Real.log n) ^ 2 / n ≤ (16 * Real.sqrt n) / n :=
      div_le_div_of_nonneg_right hsq_le hn_pos.le
    _ = (16 * Real.sqrt n) / (Real.sqrt n * Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
    _ = 16 / Real.sqrt n := by field_simp [hsqrt_pos.ne']

/-! ### Section 1: MAP Estimator and Exact Recovery Framework -/

/-- Maximum a posteriori (MAP) estimator choosing a parameter in `ParamSpace n` maximizing the
singleton posterior mass `posteriorMass p q π {η} G`. -/
noncomputable def posteriorMode (n : ℕ) (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) : ParamSpace n :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (ParamSpace n))
      (fun η ↦ posteriorMass p q π {η} G) Finset.univ_nonempty)

/-- Defining formula for `posteriorMode`. -/
theorem posteriorMode_def (n : ℕ) (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) :
    posteriorMode n p q π G =
      Classical.choose
        (Finset.exists_max_image (Finset.univ : Finset (ParamSpace n))
          (fun η ↦ posteriorMass p q π {η} G) Finset.univ_nonempty) := by rfl

/-- Maximality specification of `posteriorMode`. -/
theorem posteriorMode_spec {n : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) (η : ParamSpace n) :
    posteriorMass p q π {η} G ≤ posteriorMass p q π {posteriorMode n p q π G} G :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset (ParamSpace n))
      (fun ξ ↦ posteriorMass p q π {ξ} G) Finset.univ_nonempty)).2 η (Finset.mem_univ η)

/-- If `{θ}` carries strictly more than half the posterior mass on `G`, then `posteriorMode`
uniquely selects `θ`. -/
theorem posteriorMode_eq_of_half_lt {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    {θ : ParamSpace n} {G : SimpleGraph (Fin n)} (hgt : 1 / 2 < posteriorMass p q π {θ} G) :
    posteriorMode n p q π G = θ := by
  by_contra hne
  have h_le : posteriorMass p q π {θ} G ≤ posteriorMass p q π (Finset.univ.erase θ) G :=
    (posteriorMode_spec p q π G θ).trans (posteriorMass_mono (Set.Ioo_subset_Icc_self hp)
      (Set.Ioo_subset_Icc_self hq) hπ (Finset.singleton_subset_iff.mpr
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)) G)
  have h_sum := posteriorMass_add_compl hp hq hπ {θ} G
  rw [show ({θ} : Finset (ParamSpace n))ᶜ = Finset.univ.erase θ by ext ξ; simp] at h_sum
  linarith

private lemma prob_compl_le_div_of_integral_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (S : Finset (ParamSpace n)) {E : Set (SimpleGraph (Fin n))} {a c : ℝ}
    (hc : 0 < c)
    (hS : ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ.1) ≤ a)
    (hE : ∀ G ∉ E, c ≤ posteriorMass p q π S G) :
    1 - a / c ≤ (graphMeasure p q θ.1).real E := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have hprob := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
  let μ := graphMeasure p q θ.1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun G ↦ posteriorMass_nonneg hpIcc hqIcc hπ S G) (integrable_of_finite μ _) c
  have hmeas : μ.real Eᶜ ≤ μ.real {G | c ≤ posteriorMass p q π S G} :=
    measureReal_mono (fun G hG ↦ hE G hG) (measure_ne_top μ _)
  have hcompl_eq :=
    probReal_compl_eq_one_sub (μ := μ) (DiscreteMeasurableSpace.forall_measurableSet E)
  have hmul : c * μ.real Eᶜ ≤ a :=
    (mul_le_mul_of_nonneg_left hmeas hc.le).trans (hmarkov.trans hS)
  have hdiv : μ.real Eᶜ ≤ a / c := (le_div_iff₀' hc).mpr hmul
  linarith

/-- Frequentist exact-recovery lower bound for any MAP estimator `θhat`: if the expected posterior
mass outside `{θ}` is at most `a`, then `P_θ(θhat G = θ) ≥ 1 - 2 * a`. -/
theorem prob_map_eq_ge_one_sub_two_mul {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (θhat : SimpleGraph (Fin n) → ParamSpace n)
    (hMAP : ∀ G η, posteriorMass p q π {η} G ≤ posteriorMass p q π {θhat G} G)
    {a : ℝ} (ha : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ a) :
    1 - 2 * a ≤ (graphMeasure p q θ.1).real {G | θhat G = θ} := by
  have h := prob_compl_le_div_of_integral_le hp hq hπ θ (Finset.univ.erase θ)
    (by norm_num : (0 : ℝ) < 1 / 2) ha fun G hG ↦ by
      rw [Set.mem_ofPred_eq] at hG
      have h_le : posteriorMass p q π {θ} G ≤ posteriorMass p q π (Finset.univ.erase θ) G :=
        (hMAP G θ).trans (posteriorMass_mono (Set.Ioo_subset_Icc_self hp)
          (Set.Ioo_subset_Icc_self hq) hπ
          (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hG, Finset.mem_univ _⟩)) G)
      have h_sum := posteriorMass_add_compl hp hq hπ {θ} G
      rw [show ({θ} : Finset (ParamSpace n))ᶜ = Finset.univ.erase θ by ext ξ; simp] at h_sum
      linarith
  linarith [show a / (1 / 2 : ℝ) = 2 * a by ring]

/-- Frequentist exact-recovery lower bound for `posteriorMode`: if the expected posterior mass
outside `{θ}` is at most `a`, then `P_θ(posteriorMode n p q π G = θ) ≥ 1 - 2 * a`. -/
theorem prob_posteriorMode_eq_ge_one_sub_two_mul {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) {a : ℝ}
    (ha : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ a) :
    1 - 2 * a ≤ (graphMeasure p q θ.1).real {G | posteriorMode n p q π G = θ} :=
  prob_map_eq_ge_one_sub_two_mul hp hq hπ θ (posteriorMode n p q π)
    (fun G η ↦ posteriorMode_spec p q π G η) ha

/-- Any MAP estimator `θhat` achieves exact recovery (`RecoversExactly`) whenever `π n` is
eventually a prior and the expected posterior mass outside `{θ n}` converges to `0`. -/
theorem recoversExactly_of_tendsto_posterior_erase {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPrior (π n))
    {θ : ∀ n, ParamSpace n} {θhat : ∀ n, SimpleGraph (Fin n) → ParamSpace n}
    (hMAP : ∀ n G η, posteriorMass (p n) (q n) (π n) {η} G ≤
      posteriorMass (p n) (q n) (π n) {θhat n G} G)
    (htend : Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0)) :
    RecoversExactly p q θ θhat := by
  rw [RecoversExactly_def]
  have hlow : Tendsto (fun n ↦ 1 - 2 * ∫ G, posteriorMass (p n) (q n) (π n)
      (Finset.univ.erase (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (htend.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hπ.mono fun n hπn ↦ prob_map_eq_ge_one_sub_two_mul (hp n) (hq n) hπn (θ n) (θhat n)
      (hMAP n) le_rfl)
    (Eventually.of_forall fun n ↦ by
      have := isProbabilityMeasure_graphMeasure
        (Set.Ioo_subset_Icc_self (hp n)) (Set.Ioo_subset_Icc_self (hq n)) (θ n).1
      exact measureReal_le_one)

/-- `posteriorMode` achieves exact recovery (`RecoversExactly`) whenever `π n` is eventually a
prior and the expected posterior mass outside `{θ n}` converges to `0`. -/
theorem recoversExactly_posteriorMode_of_tendsto_posterior_erase {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPrior (π n))
    (θ : ∀ n, ParamSpace n)
    (htend : Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0)) :
    RecoversExactly p q θ (fun n ↦ posteriorMode n (p n) (q n) (π n)) :=
  recoversExactly_of_tendsto_posterior_erase hp hq hπ
    (fun n G η ↦ posteriorMode_spec (p n) (q n) (π n) G η) htend

/-- If the expected posterior mass outside `{θ n}` converges to `0`, then the expected posterior
mass of `{θ n}` converges to `1`. -/
theorem tendsto_integral_posteriorMass_singleton_of_tendsto_erase {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPrior (π n))
    (θ : ∀ n, ParamSpace n)
    (htend : Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) {θ n} G ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ 1 - ∫ G, posteriorMass (p n) (q n) (π n)
      (Finset.univ.erase (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · exact hπ.mono fun n hπn ↦ integral_posteriorMass_singleton_ge_of_erase_le (hp n) (hq n) hπn
      (θ n) le_rfl
  · exact hπ.mono fun n hπn ↦ integral_posteriorMass_le_one (Set.Ioo_subset_Icc_self (hp n))
      (Set.Ioo_subset_Icc_self (hq n)) hπn {θ n} (θ n).1

/-- Convergence in probability of singleton posterior mass: whenever expected posterior mass outside
`{θ n}` converges to `0`, `P_{θ n}(Π_n({θ n} | G) ≥ 1 - ε) → 1` for every `0 < ε`. -/
theorem tendsto_prob_posteriorMass_singleton_ge_of_tendsto_erase {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPrior (π n))
    (θ : ∀ n, ParamSpace n) {ε : ℝ} (hε : 0 < ε)
    (htend : Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (graphMeasure (p n) (q n) (θ n).1).real
        {G | 1 - ε ≤ posteriorMass (p n) (q n) (π n) {θ n} G})
      atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ 1 - (∫ G, posteriorMass (p n) (q n) (π n)
      (Finset.univ.erase (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1)) / ε) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (htend.div_const ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine hπ.mono fun n hπn ↦ prob_compl_le_div_of_integral_le (hp n) (hq n) hπn (θ n)
      (Finset.univ.erase (θ n)) hε le_rfl fun G hG ↦ ?_
    rw [Set.mem_ofPred_eq, not_le] at hG
    have h_sum := posteriorMass_add_compl (hp n) (hq n) hπn {θ n} G
    rw [show ({θ n} : Finset (ParamSpace n))ᶜ = Finset.univ.erase (θ n) by ext ξ; simp] at h_sum
    linarith
  · exact Eventually.of_forall fun n ↦ by
      have := isProbabilityMeasure_graphMeasure
        (Set.Ioo_subset_Icc_self (hp n)) (Set.Ioo_subset_Icc_self (hq n)) (θ n).1
      exact measureReal_le_one

/-! ### Section 2: Uniform Prior and Chernoff–Hellinger Exact Recovery -/

/-- Finite-sample exact-recovery bound for the uniform prior `bernoulliPrior n (1 / 2)`:
if `-log ρ(p, q) ≥ α * log n / n`, then
`P_θ Π_n(Θ_n \ {θ} | G) ≤ 2 * n ^ (1 - α / 2) * exp (n ^ (1 - α / 2))`. -/
theorem posterior_erase_uniform_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (θ : ParamSpace n) {α : ℝ}
    (hρ : α * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    ∫ G, posteriorMass p q (bernoulliPrior n (1 / 2)) (Finset.univ.erase θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2)) := by
  have hπ : IsPosPrior (bernoulliPrior n (1 / 2)) :=
    isPosPrior_bernoulliPrior hn ⟨by norm_num, by norm_num⟩
  have h1 := integral_posteriorMass_erase_le hp hq hπ θ
    (fun η _ ↦ by rw [bernoulliPrior_half_ratio])
  rw [Real.sqrt_one, one_mul] at h1
  have h2 := sum_choose_mul_pow_le_two_mul_exp n (bernoulliHellingerAffinity_nonneg p q)
    (bernoulliHellingerAffinity_le_one (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2) ≤ (n : ℝ) ^ (-α / 2) := by
    rw [Real.rpow_def_of_pos (bernoulliHellingerAffinity_pos hp hq), Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log (bernoulliHellingerAffinity p q) ≤ -(α * Real.log n / n) := by linarith
    calc
      Real.log (bernoulliHellingerAffinity p q) * ((n : ℝ) / 2)
          ≤ -(α * Real.log n / n) * ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = Real.log n * (-α / 2) := by field_simp
  have hmul_eq : (n : ℝ) * (n : ℝ) ^ (-α / 2) = (n : ℝ) ^ (1 - α / 2) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc
    ∫ G, posteriorMass p q (bernoulliPrior n (1 / 2)) (Finset.univ.erase θ) G
        ∂(graphMeasure p q θ.1)
        ≤ ∑ k ∈ Finset.Ico 1 n,
            (n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k)) := h1
    _ ≤ 2 * n * bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2) *
          Real.exp (n * bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2)) := h2
    _ ≤ 2 * n * (n : ℝ) ^ (-α / 2) * Real.exp (n * (n : ℝ) ^ (-α / 2)) := by gcongr
    _ = 2 * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2)) := by
      rw [mul_assoc 2 (n : ℝ), hmul_eq]

/-- Uniform prior posterior convergence under `(α n - 2) * log n → ∞` when
`-log ρ(p n, q n) ≥ α n * log n / n`. -/
theorem tendsto_posterior_erase_uniform {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (θ : ∀ n, ParamSpace n) (α : ℕ → ℝ)
    (hρ : ∀ᶠ n in atTop,
      α n * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n)))
    (hα : Tendsto (fun n ↦ (α n - 2) * Real.log n) atTop atTop) :
    Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (bernoulliPrior n (1 / 2))
          (Finset.univ.erase (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α n / 2)) atTop (𝓝 0) := by
    have hexp_neg : Tendsto (fun n : ℕ ↦ -((α n - 2) * Real.log n / 2)) atTop atBot :=
      tendsto_neg_atBot_iff.mpr (by
        simpa [div_eq_inv_mul, mul_comm] using
          hα.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2))
    refine (Real.tendsto_exp_atBot.comp hexp_neg).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_def]
    rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]
    congr 1; ring
  have h_upper : Tendsto
      (fun n : ℕ ↦ 2 * (n : ℝ) ^ (1 - α n / 2) * Real.exp ((n : ℝ) ^ (1 - α n / 2)))
      atTop (𝓝 0) := by
    have h_exp : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ (1 - α n / 2))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hu
    simpa using (hu.const_mul 2).mul h_exp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact integral_posteriorMass_nonneg (Set.Ioo_subset_Icc_self (hp n))
      (Set.Ioo_subset_Icc_self (hq n))
      (isPosPrior_bernoulliPrior hn ⟨by norm_num, by norm_num⟩).isPrior _ _
  · filter_upwards [eventually_ge_atTop 1, hρ] with n hn hρn
    exact posterior_erase_uniform_le hn (hp n) (hq n) (θ n) hρn

/-- Exact recovery of `posteriorMode` under the uniform prior when `(α n - 2) * log n → ∞`. -/
theorem recoversExactly_posteriorMode_uniform {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (θ : ∀ n, ParamSpace n) (α : ℕ → ℝ)
    (hρ : ∀ᶠ n in atTop,
      α n * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n)))
    (hα : Tendsto (fun n ↦ (α n - 2) * Real.log n) atTop atTop) :
    RecoversExactly p q θ (fun n ↦ posteriorMode n (p n) (q n) (bernoulliPrior n (1 / 2))) :=
  recoversExactly_posteriorMode_of_tendsto_posterior_erase hp hq
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦
      (isPosPrior_bernoulliPrior hn ⟨by norm_num, by norm_num⟩).isPrior)
    θ (tendsto_posterior_erase_uniform hp hq θ α hρ hα)

/-- Chernoff–Hellinger sufficient condition for posterior concentration under the uniform prior
when `p n = a n * log n / n` and `q n = b n * log n / n` eventually. -/
theorem tendsto_posterior_erase_uniform_chernoffHellinger {p q a b : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (hpn : ∀ᶠ n in atTop, p n = a n * Real.log n / n)
    (hqn : ∀ᶠ n in atTop, q n = b n * Real.log n / n)
    (θ : ∀ n, ParamSpace n)
    (hCH : Tendsto
      (fun n ↦ ((Real.sqrt (a n) - Real.sqrt (b n)) ^ 2 - 4 -
        (1 / (2 * (n : ℝ))) * a n * b n * Real.log n) * Real.log n)
      atTop atTop) :
    Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (bernoulliPrior n (1 / 2))
          (Finset.univ.erase (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun n ↦
    (1 / 2) * (Real.sqrt (a n) - Real.sqrt (b n)) ^ 2 -
      (1 / (4 * (n : ℝ))) * a n * b n * Real.log n
  have hα : Tendsto (fun n ↦ (α n - 2) * Real.log n) atTop atTop :=
    (hCH.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2)).congr fun n ↦ by
      simp only [α]; ring
  have hρ : ∀ᶠ n in atTop,
      α n * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n)) := by
    filter_upwards [eventually_ge_atTop 2, hpn, hqn] with n hn hpn' hqn'
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have ha0 : 0 ≤ a n := ((mul_pos_iff_of_pos_right hlog_pos).mp
      ((div_pos_iff_of_pos_right hn_pos).mp (hpn' ▸ (hp n).1))).le
    have hb0 : 0 ≤ b n := ((mul_pos_iff_of_pos_right hlog_pos).mp
      ((div_pos_iff_of_pos_right hn_pos).mp (hqn' ▸ (hq n).1))).le
    have hbd := neg_log_bernoulliHellingerAffinity_ge (hp n) (hq n)
    have h_eq : (1 / 2) * (Real.sqrt (p n) - Real.sqrt (q n)) ^ 2 - p n * q n / 4 =
        α n * Real.log n / n := by
      have hp' : p n = a n * (Real.log n / n) := by rw [hpn']; ring
      have hq' : q n = b n * (Real.log n / n) := by rw [hqn']; ring
      rw [hp', hq', Real.sqrt_mul ha0, Real.sqrt_mul hb0, ← sub_mul, mul_pow,
        Real.sq_sqrt (by positivity)]
      simp only [α]; field_simp
    linarith
  exact tendsto_posterior_erase_uniform hp hq θ α hρ hα

/-- Exact recovery of `posteriorMode` under the uniform prior in the Chernoff–Hellinger scaling
`p n = a n * log n / n`, `q n = b n * log n / n`. -/
theorem recoversExactly_posteriorMode_uniform_chernoffHellinger {p q a b : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (hpn : ∀ᶠ n in atTop, p n = a n * Real.log n / n)
    (hqn : ∀ᶠ n in atTop, q n = b n * Real.log n / n)
    (θ : ∀ n, ParamSpace n)
    (hCH : Tendsto
      (fun n ↦ ((Real.sqrt (a n) - Real.sqrt (b n)) ^ 2 - 4 -
        (1 / (2 * (n : ℝ))) * a n * b n * Real.log n) * Real.log n)
      atTop atTop) :
    RecoversExactly p q θ (fun n ↦ posteriorMode n (p n) (q n) (bernoulliPrior n (1 / 2))) :=
  recoversExactly_posteriorMode_of_tendsto_posterior_erase hp hq
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦
      (isPosPrior_bernoulliPrior hn ⟨by norm_num, by norm_num⟩).isPrior)
    θ (tendsto_posterior_erase_uniform_chernoffHellinger hp hq hpn hqn θ hCH)

/-- The bounded-coefficient Chernoff–Hellinger divergence condition
`(a n + b n - 2 * √(a n * b n) - 4) * log n → ∞` implies the Mossel–Neeman–Sly critical
condition `(a n + b n - 2 * √(a n * b n) - 2) * log n + log (log n) → ∞`. -/
theorem tendsto_mns_critical_of_bounded_chernoffHellinger {a b : ℕ → ℝ}
    (h : Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 4) * Real.log n)
      atTop atTop) :
    Tendsto
      (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 2) * Real.log n +
        Real.log (Real.log n))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : Real.exp 1 < (n : ℝ) := lt_trans Real.exp_one_lt_d9 (by linarith)
  have hlog1 : 1 < Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h3
  have hloglog : 0 < Real.log (Real.log n) := Real.log_pos hlog1
  linarith

private lemma bounded_chernoffHellinger_to_ch_condition {a b : ℕ → ℝ} {C : ℝ} (hC : 1 < C)
    (hab : ∀ᶠ n in atTop, C⁻¹ < a n ∧ a n < C ∧ C⁻¹ < b n ∧ b n < C)
    (h : Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 4) * Real.log n)
      atTop atTop) :
    Tendsto
      (fun n ↦ ((Real.sqrt (a n) - Real.sqrt (b n)) ^ 2 - 4 -
        (1 / (2 * (n : ℝ))) * a n * b n * Real.log n) * Real.log n)
      atTop atTop := by
  have hC0 : 0 < C := by linarith
  have herr_zero :
      Tendsto (fun n : ℕ ↦ (C ^ 2 / 2) * ((Real.log n) ^ 2 / n)) atTop (𝓝 0) := by
    simpa using tendsto_log_sq_div_atTop_zero.const_mul (C ^ 2 / 2)
  have herr_le : ∀ᶠ n : ℕ in atTop,
      (1 / (2 * (n : ℝ))) * a n * b n * (Real.log n) ^ 2 ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, hab, herr_zero.eventually (gt_mem_nhds one_pos)] with
      n hn habn hlt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have ha0 : 0 ≤ a n := (lt_trans (inv_pos.mpr hC0) habn.1).le
    have hb0 : 0 ≤ b n := (lt_trans (inv_pos.mpr hC0) habn.2.2.1).le
    have hab_le : a n * b n ≤ C ^ 2 := by
      calc
        a n * b n ≤ C * C := mul_le_mul habn.2.1.le habn.2.2.2.le hb0 hC0.le
        _ = C ^ 2 := by ring
    have h1 : (1 / (2 * (n : ℝ))) * a n * b n * (Real.log n) ^ 2 =
        (a n * b n / 2) * ((Real.log n) ^ 2 / n) := by ring
    have h2 : (a n * b n / 2) * ((Real.log n) ^ 2 / n) ≤
        (C ^ 2 / 2) * ((Real.log n) ^ 2 / n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h_sub :
      Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 4) * Real.log n - 1)
        atTop atTop := by
    rw [tendsto_atTop_atTop] at h ⊢
    intro M
    obtain ⟨N, hN⟩ := h (M + 1)
    exact ⟨N, fun n hn ↦ by linarith [hN n hn]⟩
  refine tendsto_atTop_mono' atTop ?_ h_sub
  filter_upwards [hab, herr_le] with n habn herr
  have ha0 : 0 ≤ a n := (lt_trans (inv_pos.mpr hC0) habn.1).le
  have hb0 : 0 ≤ b n := (lt_trans (inv_pos.mpr hC0) habn.2.2.1).le
  have hsq : (Real.sqrt (a n) - Real.sqrt (b n)) ^ 2 =
      a n + b n - 2 * Real.sqrt (a n * b n) := by
    rw [sub_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0, Real.sqrt_mul ha0]
    ring
  have h_eq : ((Real.sqrt (a n) - Real.sqrt (b n)) ^ 2 - 4 -
        (1 / (2 * (n : ℝ))) * a n * b n * Real.log n) * Real.log n =
      (a n + b n - 2 * Real.sqrt (a n * b n) - 4) * Real.log n -
        (1 / (2 * (n : ℝ))) * a n * b n * (Real.log n) ^ 2 := by
    rw [hsq]; ring
  linarith

/-- Posterior concentration for the uniform prior under bounded Chernoff–Hellinger scaling
`p n = a n * log n / n`, `q n = b n * log n / n` with `C⁻¹ < a n, b n < C` (`1 < C`) and
`(a n + b n - 2 * √(a n * b n) - 4) * log n → ∞`. -/
theorem tendsto_posterior_erase_uniform_bounded_chernoffHellinger {p q a b : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (hpn : ∀ᶠ n in atTop, p n = a n * Real.log n / n)
    (hqn : ∀ᶠ n in atTop, q n = b n * Real.log n / n)
    (θ : ∀ n, ParamSpace n) {C : ℝ} (hC : 1 < C)
    (hab : ∀ᶠ n in atTop, C⁻¹ < a n ∧ a n < C ∧ C⁻¹ < b n ∧ b n < C)
    (h : Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 4) * Real.log n)
      atTop atTop) :
    Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (bernoulliPrior n (1 / 2))
          (Finset.univ.erase (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0) :=
  tendsto_posterior_erase_uniform_chernoffHellinger hp hq hpn hqn θ
    (bounded_chernoffHellinger_to_ch_condition hC hab h)

/-- Exact recovery of `posteriorMode` under the uniform prior in the bounded Chernoff–Hellinger
scaling `p n = a n * log n / n`, `q n = b n * log n / n` with `C⁻¹ < a n, b n < C` (`1 < C`). -/
theorem recoversExactly_posteriorMode_uniform_bounded_chernoffHellinger {p q a b : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (hpn : ∀ᶠ n in atTop, p n = a n * Real.log n / n)
    (hqn : ∀ᶠ n in atTop, q n = b n * Real.log n / n)
    (θ : ∀ n, ParamSpace n) {C : ℝ} (hC : 1 < C)
    (hab : ∀ᶠ n in atTop, C⁻¹ < a n ∧ a n < C ∧ C⁻¹ < b n ∧ b n < C)
    (h : Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 4) * Real.log n)
      atTop atTop) :
    RecoversExactly p q θ (fun n ↦ posteriorMode n (p n) (q n) (bernoulliPrior n (1 / 2))) :=
  recoversExactly_posteriorMode_uniform_chernoffHellinger hp hq hpn hqn θ
    (bounded_chernoffHellinger_to_ch_condition hC hab h)

/-! ### Section 3: Dense-Phase Exact Recovery -/

/-- Repaired dense-phase exact-recovery bound: for any positive prior `π` satisfying
`HasPriorSqrtRatioBound n π g` and any `c ≤ -log ρ(p, q)`,
`P_θ Π_n(Θ_n \ {θ} | G) ≤ 2 √2 * n * exp (-(2 c - g) n / 4) * exp (n * exp (-c n / 2))`. -/
theorem posterior_erase_dense_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) {c g : ℝ}
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : HasPriorSqrtRatioBound n π g) :
    ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) := by
  let M : ℝ := Real.sqrt 2 * Real.exp (g * n / 4)
  have hM_nonneg : 0 ≤ M := by positivity
  have hC : ∀ η ∈ Finset.univ.erase θ, π η / π θ ≤ M ^ 2 := fun η _ ↦ by
    calc
      π η / π θ = (Real.sqrt (π η / π θ)) ^ 2 :=
        (Real.sq_sqrt (div_nonneg (hπ.pos η).le (hπ.pos θ).le)).symm
      _ ≤ M ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hasPriorSqrtRatioBound_def n π g).mp hg θ η) 2
  have h1 := integral_posteriorMass_erase_le hp hq hπ θ hC
  rw [Real.sqrt_sq hM_nonneg] at h1
  have h2 := sum_choose_mul_pow_le_two_mul_exp n (bernoulliHellingerAffinity_nonneg p q)
    (bernoulliHellingerAffinity_le_one (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq))
  have hpow : bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2) ≤ Real.exp (-c * n / 2) := by
    rw [Real.rpow_def_of_pos (bernoulliHellingerAffinity_pos hp hq)]
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log (bernoulliHellingerAffinity p q) ≤ -c := by linarith
    have hmul := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    linarith [show (-c) * ((n : ℝ) / 2) = -c * n / 2 by ring]
  have hexp_comb : Real.exp (g * n / 4) * Real.exp (-c * n / 2) =
      Real.exp (-(2 * c - g) * n / 4) := by rw [← Real.exp_add]; congr 1; ring
  calc
    ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1)
        ≤ M * ∑ k ∈ Finset.Ico 1 n,
            (n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k)) := h1
    _ ≤ M * (2 * n * bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2) *
          Real.exp (n * bernoulliHellingerAffinity p q ^ ((n : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left h2 hM_nonneg
    _ ≤ M * (2 * n * Real.exp (-c * n / 2) * Real.exp (n * Real.exp (-c * n / 2))) := by gcongr
    _ = 2 * Real.sqrt 2 * n * (Real.exp (g * n / 4) * Real.exp (-c * n / 2)) *
          Real.exp (n * Real.exp (-c * n / 2)) := by simp only [M]; ring
    _ = 2 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) := by rw [hexp_comb]

/-- Repaired dense-phase exact-recovery bound for the folded Bernoulli(`r`) prior when
`log (max (r / (1 - r)) ((1 - r) / r)) ≤ g` and `c ≤ -log ρ(p, q)`. -/
theorem posterior_erase_dense_bernoulli {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {c g : ℝ}
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    ∫ G, posteriorMass p q (bernoulliPrior n r) (Finset.univ.erase θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) :=
  posterior_erase_dense_le hp hq (isPosPrior_bernoulliPrior hn hr) θ hρ
    (hasPriorSqrtRatioBound_bernoulliPrior hr hg)

/-- Repaired dense-phase exact-recovery bound for the folded Bernoulli(`r`) prior when
`max (r / (1 - r)) ((1 - r) / r) ≤ exp g` and `c ≤ -log ρ(p, q)`. -/
theorem posterior_erase_dense_bernoulli_of_le_exp {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {c g : ℝ}
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : max (r / (1 - r)) ((1 - r) / r) ≤ Real.exp g) :
    ∫ G, posteriorMass p q (bernoulliPrior n r) (Finset.univ.erase θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) :=
  posterior_erase_dense_le hp hq (isPosPrior_bernoulliPrior hn hr) θ hρ
    (hasPriorSqrtRatioBound_bernoulliPrior_of_le_exp hr hg)

/-- Repaired dense-phase exact-recovery bound for the Beta-Bernoulli prior under `1 ≤ α`,
`1 ≤ β`, `α + β - 2 ≤ n`, and `c ≤ -log ρ(p, q)`, with `g = 2 + 2 * log 2`. -/
theorem posterior_erase_dense_beta {n : ℕ} (hn : 1 ≤ n) {p q α β : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α + β - 2 ≤ n)
    (θ : ParamSpace n) {c : ℝ}
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    ∫ G, posteriorMass p q (betaPrior n α β) (Finset.univ.erase θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * n * Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) :=
  posterior_erase_dense_le hp hq
    (isPosPrior_betaPrior hn (by linarith) (by linarith)) θ hρ
    (hasPriorSqrtRatioBound_betaPrior hα hβ hαβ)

/-- Repaired dense-phase exact-recovery bound for the uniform-on-class-size prior when
`c ≤ -log ρ(p, q)`, with `g = 1 + log 2`. -/
theorem posterior_erase_dense_uniformSize {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (θ : ParamSpace n) {c : ℝ}
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    ∫ G, posteriorMass p q (uniformSizePrior n) (Finset.univ.erase θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * n * Real.exp (-(2 * c - (1 + Real.log 2)) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) :=
  posterior_erase_dense_le hp hq (isPosPrior_uniformSizePrior n) θ hρ
    (hasPriorSqrtRatioBound_uniformSizePrior n)

/-- Asymptotic dense-phase posterior convergence when `0 ≤ g < 2 * c`, `c ≤ -log ρ(p n, q n)`,
and `HasPriorSqrtRatioBound n (π n) g` eventually hold. -/
theorem tendsto_posterior_erase_dense {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {c g : ℝ} (hg_nonneg : 0 ≤ g) (hgc : g < 2 * c)
    (hρ : ∀ᶠ n in atTop, c ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n)))
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g) :
    Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0) := by
  have hc_pos : 0 < c := by linarith
  have h1' : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(2 * c - g) * n / 4)) atTop (𝓝 0) :=
    (tendsto_nat_mul_exp_neg_mul (by linarith : 0 < (2 * c - g) / 4)).congr fun n ↦ by ring_nf
  have h2' : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * (n : ℝ) / 2)) atTop (𝓝 0) :=
    (tendsto_nat_mul_exp_neg_mul (by linarith : 0 < c / 2)).congr fun n ↦ by ring_nf
  have h_exp2 : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * Real.exp (-c * (n : ℝ) / 2)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h2'
  have h_upper : Tendsto
      (fun n : ℕ ↦ 2 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)))
      atTop (𝓝 0) := by simpa [mul_assoc] using (h1'.const_mul (2 * Real.sqrt 2)).mul h_exp2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [hπ] with n hπn
    exact integral_posteriorMass_nonneg (Set.Ioo_subset_Icc_self (hp n))
      (Set.Ioo_subset_Icc_self (hq n)) hπn.isPrior _ _
  · filter_upwards [hπ, hρ, hg] with n hπn hρn hgn
    exact posterior_erase_dense_le (hp n) (hq n) hπn (θ n) hρn hgn

/-- Exact recovery of `posteriorMode` in the dense phase when `0 ≤ g < 2 * c`. -/
theorem recoversExactly_posteriorMode_dense {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {c g : ℝ} (hg_nonneg : 0 ≤ g) (hgc : g < 2 * c)
    (hρ : ∀ᶠ n in atTop, c ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n)))
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g) :
    RecoversExactly p q θ (fun n ↦ posteriorMode n (p n) (q n) (π n)) :=
  recoversExactly_posteriorMode_of_tendsto_posterior_erase hp hq
    (hπ.mono fun _ h ↦ h.isPrior) θ
    (tendsto_posterior_erase_dense hp hq hπ θ hg_nonneg hgc hρ hg)

/-- Nonnegativity of `log (max (r / (1 - r)) ((1 - r) / r))` for `r ∈ (0, 1)`. -/
theorem max_ratio_log_nonneg {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    0 ≤ Real.log (max (r / (1 - r)) ((1 - r) / r)) := by
  refine Real.log_nonneg ?_
  rcases le_or_gt r (1 - r) with hle | hgt
  · exact le_trans ((one_le_div hr.1).mpr hle) (le_max_right _ _)
  · exact le_trans ((one_le_div (sub_pos.mpr hr.2)).mpr hgt.le) (le_max_left _ _)

/-- Dense-phase exact recovery of `posteriorMode` for the folded Bernoulli(`r`) prior when
`log (max (r / (1 - r)) ((1 - r) / r)) < 2 * c` and `c ≤ -log ρ(p n, q n)` eventually. -/
theorem recoversExactly_posteriorMode_dense_bernoulli {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (θ : ∀ n, ParamSpace n) {r c : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hgc : Real.log (max (r / (1 - r)) ((1 - r) / r)) < 2 * c)
    (hρ : ∀ᶠ n in atTop, c ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n))) :
    RecoversExactly p q θ (fun n ↦ posteriorMode n (p n) (q n) (bernoulliPrior n r)) :=
  recoversExactly_posteriorMode_dense hp hq
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦ isPosPrior_bernoulliPrior hn hr)
    θ (max_ratio_log_nonneg hr) hgc hρ
    (Eventually.of_forall fun _ ↦ hasPriorSqrtRatioBound_bernoulliPrior hr le_rfl)

/-- Dense-phase exact recovery of `posteriorMode` for the Beta-Bernoulli prior under `0 < α`,
`0 < β`, `1 + log 2 < c`, and `c ≤ -log ρ(p n, q n)` eventually. -/
theorem recoversExactly_posteriorMode_dense_beta {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (θ : ∀ n, ParamSpace n) {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : 1 + Real.log 2 < c)
    (hρ : ∀ᶠ n in atTop, c ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n))) :
    RecoversExactly p q θ (fun n ↦ posteriorMode n (p n) (q n) (betaPrior n α β)) := by
  have hg_nonneg : 0 ≤ 2 + 2 * Real.log 2 := by
    positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact recoversExactly_posteriorMode_dense hp hq
    (eventually_ge_atTop 1 |>.mono fun _ hn ↦ isPosPrior_betaPrior hn hα hβ)
    θ hg_nonneg (by linarith) hρ (eventually_hasPriorSqrtRatioBound_betaPrior hα hβ)

/-- Dense-phase exact recovery of `posteriorMode` for the uniform-on-class-size prior under
`1 + log 2 < 2 * c` and `c ≤ -log ρ(p n, q n)` eventually. -/
theorem recoversExactly_posteriorMode_dense_uniformSize {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (θ : ∀ n, ParamSpace n) {c : ℝ} (hc : 1 + Real.log 2 < 2 * c)
    (hρ : ∀ᶠ n in atTop, c ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n))) :
    RecoversExactly p q θ (fun n ↦ posteriorMode n (p n) (q n) (uniformSizePrior n)) :=
  recoversExactly_posteriorMode_dense hp hq
    (Eventually.of_forall isPosPrior_uniformSizePrior)
    θ (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) hc hρ
    (Eventually.of_forall hasPriorSqrtRatioBound_uniformSizePrior)

/-! ### Section 4: Shared `n = 2` Helpers and Discrepancy Counterexamples -/

private lemma exp_pow_ge_two_pow (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h := pow_le_pow_left₀ (by norm_num) he2 k
  simpa [← Real.exp_nat_mul] using h

/-- Elementary exponential upper bound `exp (-k) ≤ 1 / 2 ^ k` for `k : ℕ`. -/
theorem exp_neg_le_inv_two_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ 1 / (2 : ℝ) ^ k := by
  rw [Real.exp_neg, ← one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (exp_pow_ge_two_pow k)

/-- Lower bound on `∫ G, posteriorMass p q π {η} G ∂(graphMeasure p q θ.1)` on `Fin 2` via the
contribution of the empty graph `⊥`. -/
theorem n2_integral_posteriorMass_singleton_ge_bot {p q : ℝ} {π : ParamSpace 2 → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π) (θ η : ParamSpace 2) :
    graphLikelihood p q θ.1 (⊥ : SimpleGraph (Fin 2)) *
        posteriorMass p q π {η} (⊥ : SimpleGraph (Fin 2)) ≤
      ∫ G, posteriorMass p q π {η} G ∂(graphMeasure p q θ.1) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  rw [integral_graphMeasure hpIcc hqIcc]
  exact Finset.single_le_sum (fun G _ ↦ mul_nonneg (graphLikelihood_nonneg hpIcc hqIcc θ.1 G)
    (posteriorMass_nonneg hpIcc hqIcc hπ {η} G)) (Finset.mem_univ (⊥ : SimpleGraph (Fin 2)))

/-- Two-vertex Beta-Bernoulli counterexample lower bound at `θ = paramTwoOne` and `η = zeroParam 2`
via the empty-graph contribution. -/
theorem betaPrior_two_counterexample_lhs {p q a : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (ha : 0 < a)
    (hnum : (9 / 10 : ℝ) <
      (1 - q) * (((a + 1) / a * (1 - p)) / ((a + 1) / a * (1 - p) + (1 - q)))) :
    (9 / 10 : ℝ) <
      ∫ G, posteriorMass p q (betaPrior 2 a a) {zeroParam 2} G
        ∂(graphMeasure p q paramTwoOne.1) := by
  have hπ : IsPosPrior (betaPrior 2 a a) := isPosPrior_betaPrior (by norm_num) ha ha
  have hbot := n2_integral_posteriorMass_singleton_ge_bot hp hq hπ.isPrior
    paramTwoOne (zeroParam 2)
  rw [graphLikelihood_bot_two, posteriorMass_two_bot_eq,
    show edgeProb p q (zeroParam 2).1 0 1 = p by rw [edgeProb_def]; simp,
    show edgeProb p q paramTwoOne.1 0 1 = q by
      rw [edgeProb_def, paramTwoOne_apply_zero, paramTwoOne_apply_one]; simp] at hbot
  set π₁ := betaPrior 2 a a paramTwoOne
  have hπ₁_pos : 0 < π₁ := hπ.pos paramTwoOne
  have hπ₀_eq : betaPrior 2 a a (zeroParam 2) = ((a + 1) / a) * π₁ := by
    rw [← betaPrior_two_symm_ratio ha, div_mul_cancel₀ _ hπ₁_pos.ne']
  rw [hπ₀_eq] at hbot
  have h_simpl :
      (1 - q) * (((a + 1) / a * π₁ * (1 - p)) /
        ((a + 1) / a * π₁ * (1 - p) + π₁ * (1 - q))) =
      (1 - q) * (((a + 1) / a * (1 - p)) / ((a + 1) / a * (1 - p) + (1 - q))) := by
    congr 1
    rw [show (a + 1) / a * π₁ * (1 - p) + π₁ * (1 - q) =
      π₁ * ((a + 1) / a * (1 - p) + (1 - q)) by ring,
      show (a + 1) / a * π₁ * (1 - p) = π₁ * ((a + 1) / a * (1 - p)) by ring,
      mul_div_mul_left _ _ hπ₁_pos.ne']
  rw [h_simpl] at hbot; linarith

/-- Lower bound `N ≤ -log ρ(1 - q₀, q₀)` from `(1 - q₀) * q₀ < u ^ 2` and `exp N < (2 * u)⁻¹`. -/
theorem neg_log_bernoulliHellingerAffinity_one_sub_ge {q₀ u : ℝ} {N : ℕ}
    (hq0 : 0 < q₀) (hq1 : q₀ < 1) (hq_sq : (1 - q₀) * q₀ < u ^ 2) (hu0 : 0 < u)
    (hexp : Real.exp (N : ℝ) < (2 * u)⁻¹) :
    (N : ℝ) ≤ -Real.log (bernoulliHellingerAffinity (1 - q₀) q₀) := by
  have hρ_lt : bernoulliHellingerAffinity (1 - q₀) q₀ < 2 * u := by
    rw [bernoulliHellingerAffinity_def, show (1 - (1 - q₀)) * (1 - q₀) = (1 - q₀) * q₀ by ring]
    have hsqrt_lt : Real.sqrt ((1 - q₀) * q₀) < u := by
      rw [← Real.sqrt_sq hu0.le]
      exact Real.sqrt_lt_sqrt (mul_nonneg (sub_nonneg.mpr hq1.le) hq0.le) hq_sq
    linarith
  have hexp_neg : 2 * u < Real.exp (-(N : ℝ)) := by
    rw [Real.exp_neg, ← one_div]
    simpa [one_div] using one_div_lt_one_div_of_lt (Real.exp_pos (N : ℝ)) hexp
  have hρ_pos := bernoulliHellingerAffinity_pos ⟨sub_pos.mpr hq1, by linarith⟩ ⟨hq0, hq1⟩
  have hlog := Real.log_le_log hρ_pos (hρ_lt.trans hexp_neg).le
  rw [Real.log_exp] at hlog; linarith

private lemma neg_log_rho_one_sub_1e6_ge_5 :
    (5 : ℝ) ≤
      -Real.log (bernoulliHellingerAffinity (1 - 1 / (10 : ℝ) ^ 6) (1 / (10 : ℝ) ^ 6)) := by
  have hexp_lt : Real.exp ((5 : ℕ) : ℝ) < (2 * (1 / 1000 : ℝ))⁻¹ := by
    have hpow := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num) : Real.exp 1 < 3)
      (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
  have h5 := neg_log_bernoulliHellingerAffinity_one_sub_ge (q₀ := 1 / (10 : ℝ) ^ 6)
    (u := 1 / 1000) (N := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hexp_lt
  norm_num at h5 ⊢
  exact h5

private lemma n2_beta_rhs_lt_nine_tenths :
    2 * Real.sqrt 2 * (2 : ℕ) *
      Real.exp (-(2 * 5 - (2 + 2 * Real.log 2)) * (2 : ℕ) / 4) *
      Real.exp ((2 : ℕ) * Real.exp (-5 * (2 : ℕ) / 2)) < 9 / 10 := by
  have hexp_neg4 : Real.exp (-4) ≤ 1 / 16 := (exp_neg_le_inv_two_pow 4).trans (by norm_num)
  have hexp_neg5 : Real.exp (-5) ≤ 1 / 32 := (exp_neg_le_inv_two_pow 5).trans (by norm_num)
  have hexp_small : Real.exp (2 * Real.exp (-5)) ≤ 16 / 15 := by
    have h1 : 1 - (1 / 16 : ℝ) ≤ Real.exp (-(2 * Real.exp (-5))) := by
      linarith [Real.add_one_le_exp (-(2 * Real.exp (-5)))]
    rw [Real.exp_neg] at h1
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 15 / 16)
      (by linarith : 15 / 16 ≤ (Real.exp (2 * Real.exp (-5)))⁻¹)
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  rw [show -(2 * (5 : ℝ) - (2 + 2 * Real.log 2)) * (2 : ℕ) / 4 = Real.log 2 + (-4) by
      norm_num; ring, Real.exp_add, Real.exp_log (by norm_num),
    show -(5 : ℝ) * (2 : ℕ) / 2 = -5 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  have h1 : 2 * Real.sqrt 2 * 2 * (2 * Real.exp (-4)) * Real.exp (2 * Real.exp (-5)) <
      2 * (3 / 2) * 2 * (2 * (1 / 16)) * (16 / 15) := by
    calc
      2 * Real.sqrt 2 * 2 * (2 * Real.exp (-4)) * Real.exp (2 * Real.exp (-5))
          < 2 * (3 / 2) * 2 * (2 * Real.exp (-4)) * Real.exp (2 * Real.exp (-5)) := by gcongr
      _ ≤ 2 * (3 / 2) * 2 * (2 * (1 / 16)) * (16 / 15) := by gcongr
  norm_num at h1; linarith

/-- Counterexample showing that the dense-phase bound fails under the reversed inequality
`c ≥ -log ρ(p, q)` even for the uniform prior with `p ≠ q`
(`n = 2`, `p = 1/2`, `q = 1/4`, `r = 1/2`, `c = 10`, `g = 0`). -/
theorem dense_bound_counterexample_flipped_ineq :
    ∃ (n : ℕ) (p q r c g : ℝ) (θ : ParamSpace n),
      2 ≤ n ∧ p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧ r ∈ Set.Ioo 0 1 ∧
      0 ≤ g ∧ Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g ∧
      -Real.log (bernoulliHellingerAffinity p q) ≤ c ∧
      2 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) <
        ∫ G, posteriorMass p q (bernoulliPrior n r) (Finset.univ.erase θ) G
          ∂(graphMeasure p q θ.1) := by
  refine ⟨2, 1 / 2, 1 / 4, 1 / 2, 10, 0, zeroParam 2, le_rfl,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num, ?_, ?_⟩
  · have hexp_neg_le : Real.exp (-10) ≤ 1 / 1024 := (exp_neg_le_inv_two_pow 10).trans (by norm_num)
    have hρ_ge : (1 / 2 : ℝ) ≤ bernoulliHellingerAffinity (1 / 2) (1 / 4) := by
      rw [bernoulliHellingerAffinity_def]
      linarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * (1 / 4)),
        Real.le_sqrt_of_sq_le (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ (1 - 1 / 2) * (1 - 1 / 4))]
    have hlog := Real.log_le_log (Real.exp_pos (-10)) (by linarith : Real.exp (-10) ≤ _)
    rw [Real.log_exp] at hlog; linarith
  · have hπ := (isPosPrior_bernoulliPrior (n := 2) (by norm_num) (r := 1 / 2)
      ⟨by norm_num, by norm_num⟩).isPrior
    have h_lhs : (3 / 10 : ℝ) ≤
        ∫ G, posteriorMass (1 / 2) (1 / 4) (bernoulliPrior 2 (1 / 2))
          (Finset.univ.erase (zeroParam 2)) G ∂(graphMeasure (1 / 2) (1 / 4) (zeroParam 2).1) := by
      rw [erase_zeroParamTwo]
      have hbot := n2_integral_posteriorMass_singleton_ge_bot (p := 1 / 2) (q := 1 / 4)
        (π := bernoulliPrior 2 (1 / 2)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        hπ (zeroParam 2) paramTwoOne
      rw [graphLikelihood_bot_two, posteriorMass_two_bot_eq,
        show edgeProb (1 / 2) (1 / 4) (zeroParam 2).1 0 1 = 1 / 2 by rw [edgeProb_def]; simp,
        show edgeProb (1 / 2) (1 / 4) paramTwoOne.1 0 1 = 1 / 4 by
          rw [edgeProb_def, paramTwoOne_apply_zero, paramTwoOne_apply_one]; simp,
        show bernoulliPrior 2 (1 / 2) (zeroParam 2) = 1 / 2 by rw [bernoulliPrior_half]; norm_num,
        show bernoulliPrior 2 (1 / 2) paramTwoOne = 1 / 2 by
          rw [bernoulliPrior_half]; norm_num] at hbot
      norm_num at hbot; exact hbot
    have h_rhs : 2 * Real.sqrt 2 * (2 : ℕ) * Real.exp (-(2 * 10 - 0) * (2 : ℕ) / 4) *
        Real.exp ((2 : ℕ) * Real.exp (-10 * (2 : ℕ) / 2)) < 3 / 10 := by
      have hexp_neg : Real.exp (-10) ≤ 1 / 1024 := (exp_neg_le_inv_two_pow 10).trans (by norm_num)
      have hexp2 : Real.exp (2 * Real.exp (-10)) ≤ 3 :=
        (Real.exp_le_exp.mpr (by linarith)).trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
      have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [show -(2 * (10 : ℝ) - 0) * (2 : ℕ) / 4 = -10 by norm_num,
        show -(10 : ℝ) * (2 : ℕ) / 2 = -10 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num]
      have h_bound : 2 * Real.sqrt 2 * 2 * Real.exp (-10) *
          Real.exp (2 * Real.exp (-10)) ≤ 2 * 2 * 2 * (1 / 1024) * 3 := by gcongr
      norm_num at h_bound; linarith
    linarith

/-- Counterexample showing that the dense-phase Beta-Bernoulli bound fails when `0 < α, β < 1`,
even under the repaired inequality `c ≤ -log ρ(p, q)`
(`n = 2`, `p = 1 - 10^{-6}`, `q = 10^{-6}`, `α = β = 10^{-8}`, `c = 5`). -/
theorem posterior_erase_dense_beta_counterexample_of_lt_one :
    ∃ (n : ℕ) (p q α β c : ℝ) (θ : ParamSpace n),
      2 ≤ n ∧ p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ α + β - 2 ≤ n ∧
      c ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      2 * Real.sqrt 2 * n * Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) <
        ∫ G, posteriorMass p q (betaPrior n α β) (Finset.univ.erase θ) G
          ∂(graphMeasure p q θ.1) := by
  let q₀ : ℝ := 1 / 10 ^ 6
  let p₀ : ℝ := 1 - q₀
  let a₀ : ℝ := 1 / 10 ^ 8
  refine ⟨2, p₀, q₀, a₀, a₀, 5, paramTwoOne, le_rfl,
    ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩,
    ⟨by norm_num [q₀], by norm_num [q₀]⟩, by norm_num [p₀, q₀],
    by norm_num [a₀], by norm_num [a₀], by norm_num [a₀], by norm_num [a₀],
    by norm_num [a₀], neg_log_rho_one_sub_1e6_ge_5, ?_⟩
  have h_lhs : (9 / 10 : ℝ) <
      ∫ G, posteriorMass p₀ q₀ (betaPrior 2 a₀ a₀) (Finset.univ.erase paramTwoOne) G
        ∂(graphMeasure p₀ q₀ paramTwoOne.1) := by
    rw [erase_paramSpaceTwoOne]
    exact betaPrior_two_counterexample_lhs ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩
      ⟨by norm_num [q₀], by norm_num [q₀]⟩ (by norm_num [a₀]) (by norm_num [p₀, q₀, a₀])
  linarith [n2_beta_rhs_lt_nine_tenths]

/-- Counterexample showing that the dense-phase Beta-Bernoulli bound fails when `1 ≤ α, β` and
`n < α + β - 2`, even under the repaired inequality `c ≤ -log ρ(p, q)`
(`n = 2`, `p = 1 - 10^{-6}`, `q = 10^{-6}`, `α = 10^8`, `β = 1`, `c = 5`). -/
theorem posterior_erase_dense_beta_counterexample_of_gt_n :
    ∃ (n : ℕ) (p q α β c : ℝ) (θ : ParamSpace n),
      2 ≤ n ∧ p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      1 ≤ α ∧ 1 ≤ β ∧ (n : ℝ) < α + β - 2 ∧
      c ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      2 * Real.sqrt 2 * n * Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) <
        ∫ G, posteriorMass p q (betaPrior n α β) (Finset.univ.erase θ) G
          ∂(graphMeasure p q θ.1) := by
  let q₀ : ℝ := 1 / 10 ^ 6
  let p₀ : ℝ := 1 - q₀
  let a₀ : ℝ := 10 ^ 8
  have hp : p₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩
  have hq : q₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [q₀], by norm_num [q₀]⟩
  have ha : 0 < a₀ := by norm_num [a₀]
  refine ⟨2, p₀, q₀, a₀, 1, 5, paramTwoOne, le_rfl, hp, hq, by norm_num [p₀, q₀],
    by norm_num [a₀], le_rfl, by norm_num [a₀], neg_log_rho_one_sub_1e6_ge_5, ?_⟩
  have hπ : IsPosPrior (betaPrior 2 a₀ 1) := isPosPrior_betaPrior (by norm_num) ha one_pos
  have hratio : betaPrior 2 a₀ 1 (zeroParam 2) / betaPrior 2 a₀ 1 paramTwoOne =
      1 / a₀ + (a₀ + 1) / 2 := by
    rw [betaPrior_def, betaPrior_def,
      div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos ha one_pos).ne',
      classOneSize_zeroParam, classOneSize_paramTwoOne]
    simpa using betaFoldedRatio_two_beta_one ha
  have hbot := n2_integral_posteriorMass_singleton_ge_bot hp hq hπ.isPrior
    paramTwoOne (zeroParam 2)
  rw [graphLikelihood_bot_two, posteriorMass_two_bot_eq,
    show edgeProb p₀ q₀ (zeroParam 2).1 0 1 = p₀ by rw [edgeProb_def]; simp,
    show edgeProb p₀ q₀ paramTwoOne.1 0 1 = q₀ by
      rw [edgeProb_def, paramTwoOne_apply_zero, paramTwoOne_apply_one]; simp] at hbot
  set π₁ := betaPrior 2 a₀ 1 paramTwoOne
  have hπ₁_pos : 0 < π₁ := hπ.pos paramTwoOne
  have hπ₀_eq : betaPrior 2 a₀ 1 (zeroParam 2) = (1 / a₀ + (a₀ + 1) / 2) * π₁ := by
    rw [← hratio, div_mul_cancel₀ _ hπ₁_pos.ne']
  rw [hπ₀_eq] at hbot
  have h_simpl :
      (1 - q₀) * (((1 / a₀ + (a₀ + 1) / 2) * π₁ * (1 - p₀)) /
        ((1 / a₀ + (a₀ + 1) / 2) * π₁ * (1 - p₀) + π₁ * (1 - q₀))) =
      (1 - q₀) * (((1 / a₀ + (a₀ + 1) / 2) * (1 - p₀)) /
        ((1 / a₀ + (a₀ + 1) / 2) * (1 - p₀) + (1 - q₀))) := by
    congr 1
    rw [show (1 / a₀ + (a₀ + 1) / 2) * π₁ * (1 - p₀) + π₁ * (1 - q₀) =
        π₁ * ((1 / a₀ + (a₀ + 1) / 2) * (1 - p₀) + (1 - q₀)) by ring,
      show (1 / a₀ + (a₀ + 1) / 2) * π₁ * (1 - p₀) =
        π₁ * ((1 / a₀ + (a₀ + 1) / 2) * (1 - p₀)) by ring,
      mul_div_mul_left _ _ hπ₁_pos.ne']
  rw [h_simpl] at hbot
  have h_lhs : (9 / 10 : ℝ) <
      ∫ G, posteriorMass p₀ q₀ (betaPrior 2 a₀ 1) (Finset.univ.erase paramTwoOne) G
        ∂(graphMeasure p₀ q₀ paramTwoOne.1) := by
    rw [erase_paramSpaceTwoOne]
    have hnum : (9 / 10 : ℝ) <
        (1 - q₀) * (((1 / a₀ + (a₀ + 1) / 2) * (1 - p₀)) /
          ((1 / a₀ + (a₀ + 1) / 2) * (1 - p₀) + (1 - q₀))) := by
      norm_num [p₀, q₀, a₀]
    linarith
  linarith [n2_beta_rhs_lt_nine_tenths]

end Papers.arxiv_2105_08478
