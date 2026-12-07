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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Exact Recovery, Posterior Ball-Mode Estimator, and Kesten–Stigum Equivalence

Formalizes almost-exact recovery (Definition 2.2, `withmorepriors.tex:536-550`, Section 4.2, and
Appendix B.4–B.5) for the planted bi-section
stochastic block model (`arXiv:2105.08478v2`), including the posterior ball-mode estimator
`posteriorBallMode`, finite-sample and asymptotic almost-exact posterior concentration bounds across
all prior families, direct `(p, q)` Mossel–Neeman–Sly detectability recovery, and sharpness
counterexamples for Beta hyperparameters outside `1 ≤ α, β`
and `α + β - 2 ≤ n`, proved under standard Lean axioms.

## Main declarations

- **Posterior ball-mode estimator**:
  `posteriorBallMode`, `posteriorBallMode_def`, `posteriorBallMode_spec`,
  `prob_symmHammingDist_posteriorBallMode_le`,
  `recoversAlmostExactly_of_tendsto_posterior_compl_hammingBall`.
- **Finite-sample almost-exact recovery bounds**:
  `posterior_compl_hammingBall_le`, `posterior_compl_hammingBall_kestenStigum_le`,
  `posterior_compl_hammingBall_bernoulli_le`,
  `posterior_compl_hammingBall_kestenStigum_bernoulli_le`,
  `posterior_compl_hammingBall_beta_le`, `posterior_compl_hammingBall_kestenStigum_beta_le`,
  `posterior_compl_hammingBall_uniformSize_le`,
  `posterior_compl_hammingBall_kestenStigum_uniformSize_le`.
- **Asymptotic almost-exact recovery and Mossel–Neeman–Sly equivalence**:
  `tendsto_posterior_compl_hammingBall`, `tendsto_posterior_compl_hammingBall_kestenStigum`,
  `tendsto_posterior_compl_hammingBall_of_tendsto_sq_sqrt_sub`,
  `tendsto_posterior_compl_hammingBall_of_tendsto_sq_sub_div_add`,
  `recoversAlmostExactly_of_tendsto_sq_sub_div_add`,
  `tendsto_posterior_compl_hammingBall_of_MNS`, `recoversAlmostExactly_of_MNS`,
  `recoversAlmostExactly_bernoulli_of_MNS`, `recoversAlmostExactly_beta_of_MNS`,
  `recoversAlmostExactly_uniformSize_of_MNS`.
- **Beta hyperparameter counterexamples**:
  `posterior_compl_hammingBall_beta_counterexample_of_lt_one`,
  `posterior_compl_hammingBall_beta_counterexample_of_gt_n`.

## Source correspondence

- `withmorepriors.tex`, Section 1,
  Section 2, Section 4.2, and Appendix B.4–B.5,
  `arXiv:2105.08478v2`.

## Formalization Notes

- Beta prior domain in Theorem 4.2 (`withmorepriors.tex:835-845`, `arXiv:2105.08478v2`): the paper
  states the Beta-Bernoulli bound for `α, β > 0` (inherited from
  Lemma D.6, `withmorepriors.tex:2777-2792`), whereas it fails for `0 < α, β < 1`
  (`posterior_compl_hammingBall_beta_counterexample_of_lt_one`, `n = 2`, `α = β = 10^{-16}`) and
  for `n < α + β - 2` (`posterior_compl_hammingBall_beta_counterexample_of_gt_n`, `n = 2`,
  `α = 10^{16}`, `β = 1`), holding under `1 ≤ α`, `1 ≤ β`, and `α + β - 2 ≤ n`
  (`posterior_compl_hammingBall_beta_le`).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2105_08478

/-! ### Private Local Helpers -/

private lemma integrable_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) : Integrable f μ := by
  have h := IntegrableOn.of_finite (μ := μ) (f := f) (Set.finite_univ (α := α))
  rwa [IntegrableOn, Measure.restrict_univ] at h

private lemma tendsto_mul_atTop {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop atTop) : Tendsto (fun n ↦ f n * g n) atTop atTop := by
  rw [tendsto_atTop_atTop] at hf hg ⊢
  intro b
  obtain ⟨N₁, hN₁⟩ := hf 1
  obtain ⟨N₂, hN₂⟩ := hg (max 0 b)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  nlinarith [le_max_left (0 : ℝ) b, le_max_right (0 : ℝ) b]

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 (b ^ 2), fun x hx ↦ ?_⟩
  rcases le_total b 0 with hb | hb
  · exact hb.trans (Real.sqrt_nonneg x)
  · rw [← Real.sqrt_sq hb]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)

private lemma sqrt_sub_sqrt_div_sq {n : ℕ} (hn : 1 ≤ n) {p q c d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpc : p = c / n) (hqd : q = d / n) :
    (Real.sqrt p - Real.sqrt q) ^ 2 = (Real.sqrt c - Real.sqrt d) ^ 2 / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ c := ((div_pos_iff_of_pos_right hn_pos).mp (hpc ▸ hp)).le
  have hd : 0 ≤ d := ((div_pos_iff_of_pos_right hn_pos).mp (hqd ▸ hq)).le
  have hp' : p = c * (1 / n) := by rw [hpc]; ring
  have hq' : q = d * (1 / n) := by rw [hqd]; ring
  rw [hp', hq', Real.sqrt_mul hc, Real.sqrt_mul hd, ← sub_mul, mul_pow,
    Real.sq_sqrt (by positivity), one_div, ← div_eq_mul_inv]

private lemma prob_compl_le_two_mul_of_integral_le {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) (S : Finset (ParamSpace n)) {E : Set (SimpleGraph (Fin n))} {a : ℝ}
    (hS : ∫ G, posteriorMass p q π S G ∂(graphMeasure p q θ.1) ≤ a)
    (hE : ∀ G ∉ E, 1 / 2 ≤ posteriorMass p q π S G) :
    1 - 2 * a ≤ (graphMeasure p q θ.1).real E := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have hprob := isProbabilityMeasure_graphMeasure hpIcc hqIcc θ.1
  let μ := graphMeasure p q θ.1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun G ↦ posteriorMass_nonneg hpIcc hqIcc hπ S G) (integrable_of_finite μ _)
    (1 / 2)
  have hmeas : μ.real Eᶜ ≤ μ.real {G | (1 / 2 : ℝ) ≤ posteriorMass p q π S G} :=
    measureReal_mono (fun G hG ↦ hE G hG) (measure_ne_top μ _)
  have hcompl_eq :=
    probReal_compl_eq_one_sub (μ := μ) (DiscreteMeasurableSpace.forall_measurableSet E)
  linarith

private lemma max_ratio_log_nonneg {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    0 ≤ Real.log (max (r / (1 - r)) ((1 - r) / r)) := by
  refine Real.log_nonneg ?_
  rcases le_or_gt r (1 - r) with hle | hgt
  · exact le_trans ((one_le_div hr.1).mpr hle) (le_max_right _ _)
  · exact le_trans ((one_le_div (sub_pos.mpr hr.2)).mpr hgt.le) (le_max_left _ _)

/-! ### Posterior Ball-Mode Estimator -/

/-- Posterior ball-mode estimator choosing a parameter `η : ParamSpace n` maximizing the
posterior mass `posteriorMass p q π (hammingBall n k η) G` of its open symmetrized Hamming ball
of radius `k`. -/
noncomputable def posteriorBallMode (n k : ℕ) (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) : ParamSpace n :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (ParamSpace n))
      (fun η ↦ posteriorMass p q π (hammingBall n k η) G) Finset.univ_nonempty)

/-- Defining choice formula for `posteriorBallMode`. -/
theorem posteriorBallMode_def (n k : ℕ) (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) :
    posteriorBallMode n k p q π G =
      Classical.choose
        (Finset.exists_max_image (Finset.univ : Finset (ParamSpace n))
          (fun η ↦ posteriorMass p q π (hammingBall n k η) G) Finset.univ_nonempty) := by rfl

/-- Maximality specification of `posteriorBallMode`. -/
theorem posteriorBallMode_spec {n k : ℕ} (p q : ℝ) (π : ParamSpace n → ℝ)
    (G : SimpleGraph (Fin n)) (η : ParamSpace n) :
    posteriorMass p q π (hammingBall n k η) G ≤
      posteriorMass p q π (hammingBall n k (posteriorBallMode n k p q π G)) G := by
  rw [posteriorBallMode_def]
  exact (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset (ParamSpace n))
      (fun ξ ↦ posteriorMass p q π (hammingBall n k ξ) G) Finset.univ_nonempty)).2 η
    (Finset.mem_univ η)

/-- Frequentist almost-exact recovery lower bound for `posteriorBallMode`: if the expected
posterior mass outside `hammingBall n k₀ θ` is at most `a`, then
`P_θ(symmHammingDist (posteriorBallMode n k₀ p q π G).1 θ.1 ≤ 2 * k₀) ≥ 1 - 2 * a`. -/
theorem prob_symmHammingDist_posteriorBallMode_le {n k₀ : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π)
    (θ : ParamSpace n) {a : ℝ}
    (ha : ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G
      ∂(graphMeasure p q θ.1) ≤ a) :
    1 - 2 * a ≤ (graphMeasure p q θ.1).real
      {G | (symmHammingDist (posteriorBallMode n k₀ p q π G).1 θ.1 : ℝ) ≤ (2 * k₀ : ℕ)} := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  refine prob_compl_le_two_mul_of_integral_le hp hq hπ θ (Finset.univ \ hammingBall n k₀ θ) ha
    fun G hG ↦ ?_
  rw [Set.mem_ofPred_eq, not_le] at hG
  have hdist_gt : 2 * k₀ < symmHammingDist (posteriorBallMode n k₀ p q π G).1 θ.1 := by
    exact_mod_cast hG
  have hdisj : Disjoint (hammingBall n k₀ θ)
      (hammingBall n k₀ (posteriorBallMode n k₀ p q π G)) := by
    rw [Finset.disjoint_left]
    intro ξ hξ1 hξ2
    rw [mem_hammingBall] at hξ1 hξ2
    have htri := symmHammingDist_triangle (posteriorBallMode n k₀ p q π G).1 ξ.1 θ.1
    rw [symmHammingDist_comm θ.1 ξ.1] at hξ1
    omega
  have hadd := posteriorMass_add_of_disjoint p q π hdisj G
  have hle1 := posteriorMass_le_one hpIcc hqIcc hπ
    (hammingBall n k₀ θ ∪ hammingBall n k₀ (posteriorBallMode n k₀ p q π G)) G
  have hmode := posteriorBallMode_spec (k := k₀) p q π G θ
  have hsum := posteriorMass_add_compl hp hq hπ (hammingBall n k₀ θ) G
  rw [show (hammingBall n k₀ θ)ᶜ = Finset.univ \ hammingBall n k₀ θ by ext ξ; simp] at hsum
  linarith

/-- `posteriorBallMode` achieves almost-exact recovery (`RecoversAlmostExactly`) whenever
`π n` is eventually a prior, `k₀ n = o(n)`, and the expected posterior mass outside
`hammingBall n (k₀ n) (θ n)` converges to `0`. -/
theorem recoversAlmostExactly_of_tendsto_posterior_compl_hammingBall {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPrior (π n))
    (θ : ∀ n, ParamSpace n) (k₀ : ℕ → ℕ)
    (hk₀ : (fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ))
    (htend : Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n)
        (Finset.univ \ hammingBall n (k₀ n) (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0)) :
    RecoversAlmostExactly p q θ (fun n ↦ posteriorBallMode n (k₀ n) (p n) (q n) (π n)) := by
  rw [RecoversAlmostExactly_def]
  have h2 : (fun n ↦ ((2 * k₀ n : ℕ) : ℝ)) = fun n ↦ 2 * (k₀ n : ℝ) := by
    ext n; push_cast; ring
  refine ⟨fun n ↦ (2 * k₀ n : ℕ), by simpa [h2] using hk₀.const_mul_left 2, ?_⟩
  rw [RecoversWithErrorRate_def]
  have hlow : Tendsto (fun n ↦ 1 - 2 * ∫ G, posteriorMass (p n) (q n) (π n)
      (Finset.univ \ hammingBall n (k₀ n) (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (htend.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hπ.mono fun n hπn ↦ prob_symmHammingDist_posteriorBallMode_le (hp n) (hq n) hπn (θ n) le_rfl)
    (Eventually.of_forall fun n ↦ by
      have := isProbabilityMeasure_graphMeasure
        (Set.Ioo_subset_Icc_self (hp n)) (Set.Ioo_subset_Icc_self (hq n)) (θ n).1
      exact measureReal_le_one)

/-! ### Finite-Sample Almost-Exact Recovery Bounds -/

private lemma sum_Icc_choose_mul_pow_le_two_mul_half (n k₀ : ℕ) (hk₀ : k₀ ≤ n / 2)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ k ∈ Finset.Icc k₀ (n - k₀), (n.choose k : ℝ) * ρ ^ (k * (n - k)) ≤
      2 * ∑ k ∈ Finset.Icc k₀ (n / 2), (n.choose k : ℝ) * ρ ^ (k * (n - k)) := by
  let f : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * ρ ^ (k * (n - k))
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc k₀ (n - k₀))
    (fun k ↦ k ≤ n / 2) f
  have hs1 : ∑ k ∈ (Finset.Icc k₀ (n - k₀)).filter (fun k ↦ k ≤ n / 2), f k ≤
      ∑ k ∈ Finset.Icc k₀ (n / 2), f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩)
      (fun k _ _ ↦ hf_nonneg k)
  have h_img_sub : ((Finset.Icc k₀ (n - k₀)).filter (fun k ↦ ¬ k ≤ n / 2)).image (fun k ↦ n - k) ⊆
      Finset.Icc k₀ (n / 2) := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h_inj : Set.InjOn (fun k ↦ n - k)
      (((Finset.Icc k₀ (n - k₀)).filter (fun k ↦ ¬ k ≤ n / 2)) : Set ℕ) :=
    fun k₁ hk₁ k₂ hk₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at heq
      omega
  have h_symm : ∑ k ∈ (Finset.Icc k₀ (n - k₀)).filter (fun k ↦ ¬ k ≤ n / 2), f k =
      ∑ k ∈ (Finset.Icc k₀ (n - k₀)).filter (fun k ↦ ¬ k ≤ n / 2), f (n - k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hkn : k ≤ n := by omega
      simp only [f, Nat.choose_symm hkn, Nat.sub_sub_self hkn, mul_comm (n - k) k]
  have hs2 : ∑ k ∈ (Finset.Icc k₀ (n - k₀)).filter (fun k ↦ ¬ k ≤ n / 2), f k ≤
      ∑ k ∈ Finset.Icc k₀ (n / 2), f k := by
    rw [h_symm, ← Finset.sum_image h_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg h_img_sub fun k _ _ ↦ hf_nonneg k
  linarith

/-- General almost-exact recovery bound: for `1 ≤ n`, `0 < α`, `α * n ≤ k₀`,
`β / n ≤ -log ρ(p, q)`, and a positive prior `π` with `HasPriorSqrtRatioBound n π g` (`0 ≤ g`),
`P_θ Π_n(Θ_n \ B_{k₀}(θ) | G) ≤ 2 √2 * exp (-(α n (log α + β / 2 - 1 - g / α) / 4))`. -/
theorem posterior_compl_hammingBall_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) (θ : ParamSpace n) (k₀ : ℕ) {α β g : ℝ}
    (hα_pos : 0 < α) (hk₀ : α * n ≤ k₀)
    (hρ : β / n ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg_nonneg : 0 ≤ g) (hg : HasPriorSqrtRatioBound n π g) :
    ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * Real.exp (-(α * n * (Real.log α + β / 2 - 1 - g / α) / 4)) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hI_le_one := integral_posteriorMass_le_one hpIcc hqIcc hπ.isPrior
    (Finset.univ \ hammingBall n k₀ θ) θ.1
  rcases lt_or_ge (n / 2) k₀ with hk_gt | hk_le
  · rw [sdiff_hammingBall_eq_biUnion_hammingShell, Finset.Icc_eq_empty (by omega),
      Finset.biUnion_empty]
    simp only [posteriorMass_empty, integral_zero]
    positivity
  · by_cases hx : Real.log α + β / 2 - 1 < 0
    · have hexp_ge : 1 ≤ Real.exp (-(α * n * (Real.log α + β / 2 - 1 - g / α) / 4)) := by
        rw [Real.one_le_exp_iff]
        have hg_div : 0 ≤ g / α := div_nonneg hg_nonneg hα_pos.le
        linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα_pos.le hn_pos.le)
          (by linarith : Real.log α + β / 2 - 1 - g / α ≤ 0)]
      have hsqrt2 : 1 ≤ 2 * Real.sqrt 2 := by
        linarith [Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2)]
      exact hI_le_one.trans (by nlinarith)
    · rw [not_lt] at hx
      have hk₀_pos : 1 ≤ k₀ := by
        have hk_real : (0 : ℝ) < k₀ := lt_of_lt_of_le (mul_pos hα_pos hn_pos) hk₀
        exact_mod_cast Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk_real
      let M : ℝ := Real.sqrt 2 * Real.exp (g * n / 4)
      have hM_ge : Real.sqrt 2 ≤ M := by
        simpa [M] using mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity))
          (Real.sqrt_nonneg 2)
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
      have hC : ∀ η ∈ Finset.univ \ hammingBall n k₀ θ, π η / π θ ≤ M ^ 2 := fun η _ ↦ by
        rw [← Real.sq_sqrt (div_nonneg (hπ.pos η).le (hπ.pos θ).le)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
          ((hasPriorSqrtRatioBound_def n π g).mp hg θ η) 2
      have h1 := integral_posteriorMass_sdiff_hammingBall_le hp hq hπ θ k₀ hC
      rw [Real.sqrt_sq hM_pos.le] at h1
      have h2 := sum_Icc_choose_mul_pow_le_two_mul_half n k₀ hk_le
        (bernoulliHellingerAffinity_nonneg p q)
      have hρ_pos := bernoulliHellingerAffinity_pos hp hq
      let S : ℝ := ∑ k ∈ Finset.Icc k₀ (n / 2),
        (n.choose k : ℝ) * Real.exp (-(β * (k * (n - k) : ℕ) / n))
      have hS_bd : ∑ k ∈ Finset.Icc k₀ (n / 2),
          (n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k)) ≤ S := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : Real.log (bernoulliHellingerAffinity p q) ≤ -(β / n))
          (Nat.cast_nonneg (k * (n - k)))
        linarith [show ((k * (n - k) : ℕ) : ℝ) * (-(β / n)) = -(β * (k * (n - k) : ℕ) / n) by
          ring]
      have hI_S : ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G
          ∂(graphMeasure p q θ.1) ≤ (2 * M) * S := by
        calc
          ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G ∂(graphMeasure p q θ.1)
              ≤ M * ∑ k ∈ Finset.Icc k₀ (n - k₀),
                  (n.choose k : ℝ) * bernoulliHellingerAffinity p q ^ (k * (n - k)) := h1
          _ ≤ M * (2 * S) := mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left hS_bd (by norm_num))) hM_pos.le
          _ = (2 * M) * S := by ring
      have h1_le : (1 : ℝ) ≤ (2 * M) * (1 / (2 * Real.sqrt 2)) := by
        calc
          (1 : ℝ) = (2 * Real.sqrt 2) * (1 / (2 * Real.sqrt 2)) := by field_simp
          _ ≤ (2 * M) * (1 / (2 * Real.sqrt 2)) := by gcongr
      have h_min : ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G
          ∂(graphMeasure p q θ.1) ≤ (2 * M) * min (1 / (2 * Real.sqrt 2)) S := by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        exact le_min (hI_le_one.trans h1_le) hI_S
      calc
        ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G ∂(graphMeasure p q θ.1)
            ≤ (2 * M) * min (1 / (2 * Real.sqrt 2)) S := h_min
        _ ≤ (2 * M) * Real.exp (-(α * n * (Real.log α + β / 2 - 1) / 4)) :=
            mul_le_mul_of_nonneg_left (sum_choose_mul_exp_tail_le hk₀_pos hk_le hα_pos hk₀ hx)
              (by positivity)
        _ = 2 * Real.sqrt 2 * Real.exp (-(α * n * (Real.log α + β / 2 - 1 - g / α) / 4)) := by
            rw [show M = Real.sqrt 2 * Real.exp (g * n / 4) from rfl,
              show 2 * (Real.sqrt 2 * Real.exp (g * n / 4)) *
                Real.exp (-(α * n * (Real.log α + β / 2 - 1) / 4)) =
                2 * Real.sqrt 2 * (Real.exp (g * n / 4) *
                  Real.exp (-(α * n * (Real.log α + β / 2 - 1) / 4))) by ring, ← Real.exp_add]
            congr 2
            field_simp [hα_pos.ne']
            ring

/-- Kesten–Stigum finite-sample almost-exact recovery bound: when `p = c / n` and `q = d / n`
lie in `(0, 1)`, `P_θ Π_n(Θ_n \ B_{k₀}(θ) | G)` is bounded by
`2 √2 * exp (-(1/4) α n (log α + (1/4)(√c - √d)^2 - (1/(8n)) c d - 1 - g / α))`. -/
theorem posterior_compl_hammingBall_kestenStigum_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) (θ : ParamSpace n) (k₀ : ℕ) {α c d g : ℝ}
    (hα_pos : 0 < α) (hk₀ : α * n ≤ k₀) (hpc : p = c / n) (hqd : q = d / n)
    (hg_nonneg : 0 ≤ g) (hg : HasPriorSqrtRatioBound n π g) :
    ∫ G, posteriorMass p q π (Finset.univ \ hammingBall n k₀ θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * Real.exp (-(1 / 4) * α * n *
        (Real.log α + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
          (1 / (8 * n)) * c * d - 1 - g / α)) := by
  let β : ℝ := (1 / 2) * (Real.sqrt c - Real.sqrt d) ^ 2 - (1 / (4 * n)) * c * d
  have hρ : β / n ≤ -Real.log (bernoulliHellingerAffinity p q) := by
    have hbd := neg_log_bernoulliHellingerAffinity_ge hp hq
    have h_eq : (1 / 2) * (Real.sqrt p - Real.sqrt q) ^ 2 - p * q / 4 = β / n := by
      rw [sqrt_sub_sqrt_div_sq hn hp.1 hq.1 hpc hqd, hpc, hqd]
      simp only [β]
      field_simp
    linarith
  have hmain := posterior_compl_hammingBall_le hn hp hq hπ θ k₀ hα_pos hk₀ hρ hg_nonneg hg
  rwa [show -(α * n * (Real.log α + β / 2 - 1 - g / α) / 4) = -(1 / 4) * α * n *
    (Real.log α + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
      (1 / (8 * n)) * c * d - 1 - g / α) by simp only [β]; ring] at hmain

/-- Almost-exact recovery bound (`β / n ≤ -log ρ`) for the folded Bernoulli(`r`) prior. -/
theorem posterior_compl_hammingBall_bernoulli_le {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) (k₀ : ℕ) {α β g : ℝ}
    (hα_pos : 0 < α) (hk₀ : α * n ≤ k₀)
    (hρ : β / n ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    ∫ G, posteriorMass p q (bernoulliPrior n r) (Finset.univ \ hammingBall n k₀ θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * Real.exp (-(α * n * (Real.log α + β / 2 - 1 - g / α) / 4)) :=
  posterior_compl_hammingBall_le hn hp hq (isPosPrior_bernoulliPrior hn hr) θ k₀ hα_pos hk₀ hρ
    ((max_ratio_log_nonneg hr).trans hg) (hasPriorSqrtRatioBound_bernoulliPrior hr hg)

/-- Kesten–Stigum almost-exact recovery bound (`p = c / n`, `q = d / n`) for the folded
Bernoulli(`r`) prior. -/
theorem posterior_compl_hammingBall_kestenStigum_bernoulli_le {n : ℕ} (hn : 1 ≤ n)
    {p q r : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) (k₀ : ℕ) {α c d g : ℝ}
    (hα_pos : 0 < α) (hk₀ : α * n ≤ k₀) (hpc : p = c / n) (hqd : q = d / n)
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    ∫ G, posteriorMass p q (bernoulliPrior n r) (Finset.univ \ hammingBall n k₀ θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * Real.exp (-(1 / 4) * α * n *
        (Real.log α + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
          (1 / (8 * n)) * c * d - 1 - g / α)) :=
  posterior_compl_hammingBall_kestenStigum_le hn hp hq (isPosPrior_bernoulliPrior hn hr) θ k₀
    hα_pos hk₀ hpc hqd ((max_ratio_log_nonneg hr).trans hg)
    (hasPriorSqrtRatioBound_bernoulliPrior hr hg)

/-- Almost-exact recovery bound (`β / n ≤ -log ρ`) for the Beta-Bernoulli prior under `1 ≤ αₚ`,
`1 ≤ βₚ`, and `αₚ + βₚ - 2 ≤ n`, with `g = 2 + 2 * log 2`. -/
theorem posterior_compl_hammingBall_beta_le {n : ℕ} (hn : 1 ≤ n) {p q αₚ βₚ : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hαₚ : 1 ≤ αₚ) (hβₚ : 1 ≤ βₚ) (hαβ : αₚ + βₚ - 2 ≤ n)
    (θ : ParamSpace n) (k₀ : ℕ) {α β : ℝ}
    (hα_pos : 0 < α) (hk₀ : α * n ≤ k₀)
    (hρ : β / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    ∫ G, posteriorMass p q (betaPrior n αₚ βₚ) (Finset.univ \ hammingBall n k₀ θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * Real.exp
        (-(α * n * (Real.log α + β / 2 - 1 - (2 + 2 * Real.log 2) / α) / 4)) :=
  posterior_compl_hammingBall_le hn hp hq
    (isPosPrior_betaPrior hn (by linarith) (by linarith)) θ k₀ hα_pos hk₀ hρ
    (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (hasPriorSqrtRatioBound_betaPrior hαₚ hβₚ hαβ)

/-- Kesten–Stigum almost-exact recovery bound (`p = c / n`, `q = d / n`) for the Beta-Bernoulli
prior under `1 ≤ αₚ`, `1 ≤ βₚ`, and `αₚ + βₚ - 2 ≤ n`, with `g = 2 + 2 * log 2`. -/
theorem posterior_compl_hammingBall_kestenStigum_beta_le {n : ℕ} (hn : 1 ≤ n)
    {p q αₚ βₚ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hαₚ : 1 ≤ αₚ) (hβₚ : 1 ≤ βₚ) (hαβ : αₚ + βₚ - 2 ≤ n)
    (θ : ParamSpace n) (k₀ : ℕ) {α c d : ℝ}
    (hα_pos : 0 < α) (hk₀ : α * n ≤ k₀) (hpc : p = c / n) (hqd : q = d / n) :
    ∫ G, posteriorMass p q (betaPrior n αₚ βₚ) (Finset.univ \ hammingBall n k₀ θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * Real.exp (-(1 / 4) * α * n *
        (Real.log α + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
          (1 / (8 * n)) * c * d - 1 - (2 + 2 * Real.log 2) / α)) :=
  posterior_compl_hammingBall_kestenStigum_le hn hp hq
    (isPosPrior_betaPrior hn (by linarith) (by linarith)) θ k₀ hα_pos hk₀ hpc hqd
    (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (hasPriorSqrtRatioBound_betaPrior hαₚ hβₚ hαβ)

/-- Almost-exact recovery bound (`β / n ≤ -log ρ`) for the uniform-on-class-size prior, with
`g = 1 + log 2`. -/
theorem posterior_compl_hammingBall_uniformSize_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) (k₀ : ℕ) {α β : ℝ}
    (hα_pos : 0 < α) (hk₀ : α * n ≤ k₀)
    (hρ : β / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    ∫ G, posteriorMass p q (uniformSizePrior n) (Finset.univ \ hammingBall n k₀ θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * Real.exp
        (-(α * n * (Real.log α + β / 2 - 1 - (1 + Real.log 2) / α) / 4)) :=
  posterior_compl_hammingBall_le hn hp hq (isPosPrior_uniformSizePrior n) θ k₀ hα_pos hk₀ hρ
    (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (hasPriorSqrtRatioBound_uniformSizePrior n)

/-- Kesten–Stigum almost-exact recovery bound (`p = c / n`, `q = d / n`) for the
uniform-on-class-size prior, with `g = 1 + log 2`. -/
theorem posterior_compl_hammingBall_kestenStigum_uniformSize_le {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) (k₀ : ℕ) {α c d : ℝ}
    (hα_pos : 0 < α) (hk₀ : α * n ≤ k₀) (hpc : p = c / n) (hqd : q = d / n) :
    ∫ G, posteriorMass p q (uniformSizePrior n) (Finset.univ \ hammingBall n k₀ θ) G
        ∂(graphMeasure p q θ.1) ≤
      2 * Real.sqrt 2 * Real.exp (-(1 / 4) * α * n *
        (Real.log α + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
          (1 / (8 * n)) * c * d - 1 - (1 + Real.log 2) / α)) :=
  posterior_compl_hammingBall_kestenStigum_le hn hp hq (isPosPrior_uniformSizePrior n) θ k₀
    hα_pos hk₀ hpc hqd (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (hasPriorSqrtRatioBound_uniformSizePrior n)

/-! ### Asymptotic Almost-Exact Recovery and Mossel–Neeman–Sly Equivalence -/

private lemma tendsto_core_log_sqrt_bound (g : ℝ) :
    Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log t + t / 2 - 1 - g * Real.sqrt t)
      atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp tendsto_sqrt_atTop
    (max 2 (max (2 * (g + 1) + 2) (b + 1)))
  refine ⟨max 1 M, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 M).trans ht
  have hsqt := hM t ((le_max_right 1 M).trans ht)
  have hsqt_ge1 : 2 * (g + 1) + 2 ≤ Real.sqrt t :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsqt
  have hsqt_ge2 : b + 1 ≤ Real.sqrt t :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hsqt
  have ht_sq : t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    calc Real.log t = Real.log ((Real.sqrt t) ^ 2) := by nth_rw 1 [ht_sq]
      _ = 2 * Real.log (Real.sqrt t) := Real.log_pow _ 2
      _ ≤ 2 * Real.sqrt t := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < t))]
  have hprod : Real.sqrt t ≤ (Real.sqrt t / 2 - (g + 1)) * Real.sqrt t := by
    simpa using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ Real.sqrt t / 2 - (g + 1))
      (Real.sqrt_nonneg t)
  have ht_half : t / 2 = (Real.sqrt t) ^ 2 / 2 := by nth_rw 1 [ht_sq]
  linarith

/-- General asymptotic almost-exact posterior concentration: whenever `β n / n ≤ -log ρ(p n, q n)`
eventually with `β n → ∞`, `π n` is eventually a positive prior satisfying
`HasPriorSqrtRatioBound n (π n) g` (`0 ≤ g`), there exists a radius sequence `k₀ n = o(n)`
whose complementary expected posterior mass converges to `0`. -/
theorem tendsto_posterior_compl_hammingBall {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {g : ℝ} (hg_nonneg : 0 ≤ g)
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g)
    (β : ℕ → ℝ)
    (hρ : ∀ᶠ n in atTop, β n / n ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n)))
    (hβ : Tendsto β atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto
        (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n)
          (Finset.univ \ hammingBall n (k₀ n) (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
        atTop (𝓝 0) := by
  let β' : ℕ → ℝ := fun n ↦ min (β n) (n : ℝ)
  let α : ℕ → ℝ := fun n ↦ 1 / Real.sqrt (max 4 (β' n))
  let k₀ : ℕ → ℕ := fun n ↦ Nat.ceil (α n * n)
  have hβ'_top : Tendsto β' atTop atTop := by
    rw [tendsto_atTop_atTop] at hβ ⊢
    intro b
    obtain ⟨N₁, hN₁⟩ := hβ b
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp tendsto_natCast_atTop_atTop b
    exact ⟨max N₁ N₂, fun n hn ↦
      le_min (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ n ((le_max_right _ _).trans hn))⟩
  have hα_pos : ∀ n, 0 < α n := fun n ↦
    one_div_pos.mpr (Real.sqrt_pos.mpr (lt_max_of_lt_left (by norm_num)))
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    have hsqrt := tendsto_sqrt_atTop.comp
      (tendsto_atTop_mono (fun n ↦ le_max_right (4 : ℝ) (β' n)) hβ'_top)
    simpa [α, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt
  refine ⟨k₀, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h_sum : Tendsto (fun n : ℕ ↦ α n + (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hα_zero.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1, h_sum.eventually (gt_mem_nhds hε)] with n hn hlt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hceil : (k₀ n : ℝ) < α n * n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (hα_pos n).le hn_pos.le)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hn_pos.le]
    have h1 : (k₀ n : ℝ) ≤ (α n + (n : ℝ)⁻¹) * n := by
      rw [add_mul, inv_mul_cancel₀ hn_pos.ne']
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hlt.le hn_pos.le)
  · have h_inner_top : Tendsto
        (fun n ↦ Real.log (α n) + β' n / 2 - 1 - g / α n) atTop atTop := by
      refine ((tendsto_core_log_sqrt_bound g).comp hβ'_top).congr' ?_
      filter_upwards [hβ'_top.eventually (eventually_ge_atTop 4)] with n hn4
      have hα_eq : α n = (Real.sqrt (β' n))⁻¹ := by simp only [α, max_eq_right hn4, one_div]
      simp only [Function.comp_def, hα_eq, Real.log_inv, div_inv_eq_mul]
      rw [show β' n = (Real.sqrt (β' n)) ^ 2 from (Real.sq_sqrt (by linarith)).symm,
        Real.log_pow, Real.sq_sqrt (by linarith)]
      ring
    have h_an_top : Tendsto (fun n ↦ α n * n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 4, hβ'_top.eventually (eventually_ge_atTop 4)] with
        n hn4 hβ4
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h_eq : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', Real.mul_self_sqrt hn_pos.le]
      calc
        Real.sqrt n = (n : ℝ) / Real.sqrt n := h_eq.symm
        _ ≤ (n : ℝ) / Real.sqrt (β' n) := div_le_div_of_nonneg_left hn_pos.le
            (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (min_le_right _ _))
        _ = α n * n := by simp only [α, max_eq_right hβ4]; ring
    have h_exp_top : Tendsto
        (fun n ↦ α n * n * (Real.log (α n) + β' n / 2 - 1 - g / α n) / 4) atTop atTop :=
      ((tendsto_mul_atTop h_an_top h_inner_top).const_mul_atTop
        (by positivity : (0 : ℝ) < 1 / 4)).congr fun n ↦ by ring
    have h_upper : Tendsto (fun n ↦ 2 * Real.sqrt 2 *
        Real.exp (-(α n * n * (Real.log (α n) + β' n / 2 - 1 - g / α n) / 4)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr h_exp_top)).const_mul
        (2 * Real.sqrt 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (hπ.mono fun n hπn ↦ integral_posteriorMass_nonneg (Set.Ioo_subset_Icc_self (hp n))
        (Set.Ioo_subset_Icc_self (hq n)) hπn.isPrior _ _) ?_
    filter_upwards [eventually_ge_atTop 1, hπ, hρ, hg] with n hn hπn hρn hgn
    exact posterior_compl_hammingBall_le hn (hp n) (hq n) hπn (θ n) (k₀ n) (hα_pos n)
      (Nat.le_ceil _) ((div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans
        hρn) hg_nonneg hgn

/-- Asymptotic almost-exact posterior concentration in the Kesten–Stigum scaling
`p n = c n / n`, `q n = d n / n` when
`(1 / 4) * (√(c n) - √(d n)) ^ 2 - (1 / (8 * n)) * c n * d n → ∞`. -/
theorem tendsto_posterior_compl_hammingBall_kestenStigum {p q c d : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {g : ℝ} (hg_nonneg : 0 ≤ g)
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g)
    (hpc : ∀ᶠ n in atTop, p n = c n / n) (hqd : ∀ᶠ n in atTop, q n = d n / n)
    (hKS : Tendsto
      (fun n ↦ (1 / 4) * (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2 -
        (1 / (8 * (n : ℝ))) * c n * d n)
      atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto
        (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n)
          (Finset.univ \ hammingBall n (k₀ n) (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
        atTop (𝓝 0) := by
  let β : ℕ → ℝ := fun n ↦
    (1 / 2) * (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2 - (1 / (4 * (n : ℝ))) * c n * d n
  have hβ : Tendsto β atTop atTop :=
    (hKS.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr fun n ↦ by simp only [β]; ring
  have hρ : ∀ᶠ n in atTop, β n / n ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n)) := by
    filter_upwards [eventually_ge_atTop 1, hpc, hqd] with n hn hpn hqn
    have hbd := neg_log_bernoulliHellingerAffinity_ge (hp n) (hq n)
    have h_eq : (1 / 2) * (Real.sqrt (p n) - Real.sqrt (q n)) ^ 2 - p n * q n / 4 = β n / n := by
      rw [sqrt_sub_sqrt_div_sq hn (hp n).1 (hq n).1 hpn hqn, hpn, hqn]
      simp only [β]
      field_simp
    linarith
  exact tendsto_posterior_compl_hammingBall hp hq hπ θ hg_nonneg hg β hρ hβ

/-- Asymptotic almost-exact posterior concentration in the Kesten–Stigum scaling
`p n = c n / n`, `q n = d n / n` under the sharp condition `(√(c n) - √(d n)) ^ 2 → ∞`. -/
theorem tendsto_posterior_compl_hammingBall_of_tendsto_sq_sqrt_sub {p q c d : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {g : ℝ} (hg_nonneg : 0 ≤ g)
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g)
    (hpc : ∀ᶠ n in atTop, p n = c n / n) (hqd : ∀ᶠ n in atTop, q n = d n / n)
    (hdiv : Tendsto (fun n ↦ (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2) atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto
        (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n)
          (Finset.univ \ hammingBall n (k₀ n) (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
        atTop (𝓝 0) := by
  let β : ℕ → ℝ := fun n ↦ (1 / 2) * (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2
  have hβ : Tendsto β atTop atTop := hdiv.const_mul_atTop (by norm_num)
  have hρ : ∀ᶠ n in atTop, β n / n ≤ -Real.log (bernoulliHellingerAffinity (p n) (q n)) := by
    filter_upwards [eventually_ge_atTop 1, hpc, hqd] with n hn hpn hqn
    have hbd := neg_log_bernoulliHellingerAffinity_ge_half_sq (hp n) (hq n)
    have h_eq : (1 / 2) * (Real.sqrt (p n) - Real.sqrt (q n)) ^ 2 = β n / n := by
      rw [sqrt_sub_sqrt_div_sq hn (hp n).1 (hq n).1 hpn hqn]
      simp only [β]
      ring
    linarith
  exact tendsto_posterior_compl_hammingBall hp hq hπ θ hg_nonneg hg β hρ hβ

/-- Asymptotic almost-exact posterior concentration under the Mossel–Neeman–Sly detectability
condition `(c n - d n) ^ 2 / (c n + d n) → ∞` (with `p n = c n / n`, `q n = d n / n`). -/
theorem tendsto_posterior_compl_hammingBall_of_tendsto_sq_sub_div_add {p q c d : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {g : ℝ} (hg_nonneg : 0 ≤ g)
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g)
    (hpc : ∀ᶠ n in atTop, p n = c n / n) (hqd : ∀ᶠ n in atTop, q n = d n / n)
    (hMNS : Tendsto (fun n ↦ (c n - d n) ^ 2 / (c n + d n)) atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto
        (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n)
          (Finset.univ \ hammingBall n (k₀ n) (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
        atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n ↦ (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2) atTop atTop := by
    have h2 : Tendsto (fun n ↦ 2 * (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hMNS
      filter_upwards [eventually_ge_atTop 1, hpc, hqd] with n hn hpn hqn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hc_pos : 0 < c n := (div_pos_iff_of_pos_right hn_pos).mp (hpn ▸ (hp n).1)
      have hd_pos : 0 < d n := (div_pos_iff_of_pos_right hn_pos).mp (hqn ▸ (hq n).1)
      exact (sq_sqrt_sub_le_sq_sub_div_add hc_pos.le hd_pos.le (add_pos hc_pos hd_pos)).2
    rw [tendsto_atTop_atTop] at h2 ⊢
    intro b
    obtain ⟨N, hN⟩ := h2 (2 * b)
    exact ⟨N, fun n hn ↦ by linarith [hN n hn]⟩
  exact tendsto_posterior_compl_hammingBall_of_tendsto_sq_sqrt_sub hp hq hπ θ hg_nonneg hg
    hpc hqd hdiv

/-- Almost-exact recovery (`RecoversAlmostExactly`) of `posteriorBallMode` under the
Mossel–Neeman–Sly detectability condition `(c n - d n) ^ 2 / (c n + d n) → ∞`. -/
theorem recoversAlmostExactly_of_tendsto_sq_sub_div_add {p q c d : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {g : ℝ} (hg_nonneg : 0 ≤ g)
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g)
    (hpc : ∀ᶠ n in atTop, p n = c n / n) (hqd : ∀ᶠ n in atTop, q n = d n / n)
    (hMNS : Tendsto (fun n ↦ (c n - d n) ^ 2 / (c n + d n)) atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      RecoversAlmostExactly p q θ (fun n ↦ posteriorBallMode n (k₀ n) (p n) (q n) (π n)) := by
  obtain ⟨k₀, hk₀, htend⟩ :=
    tendsto_posterior_compl_hammingBall_of_tendsto_sq_sub_div_add hp hq hπ θ hg_nonneg hg
      hpc hqd hMNS
  exact ⟨k₀, hk₀, recoversAlmostExactly_of_tendsto_posterior_compl_hammingBall hp hq
    (hπ.mono fun _ h ↦ h.isPrior) θ k₀ hk₀ htend⟩

/-- Direct `(p, q)` Mossel–Neeman–Sly posterior concentration: whenever
`n * (p n - q n) ^ 2 / (p n + q n) → ∞`, `π n` is eventually a positive prior satisfying
`HasPriorSqrtRatioBound n (π n) g` (`0 ≤ g`), there exists a radius sequence `k₀ n = o(n)`
whose complementary expected posterior mass converges to `0`. -/
theorem tendsto_posterior_compl_hammingBall_of_MNS {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {g : ℝ} (hg_nonneg : 0 ≤ g)
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g)
    (hMNS : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n - q n) ^ 2 / (p n + q n)) atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto
        (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n)
          (Finset.univ \ hammingBall n (k₀ n) (θ n)) G ∂(graphMeasure (p n) (q n) (θ n).1))
        atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun n ↦ (n : ℝ) * p n
  let d : ℕ → ℝ := fun n ↦ (n : ℝ) * q n
  have hpc : ∀ᶠ n in atTop, p n = c n / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [c]
    field_simp
  have hqd : ∀ᶠ n in atTop, q n = d n / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [d]
    field_simp
  have hdiv : Tendsto (fun n ↦ (Real.sqrt (c n) - Real.sqrt (d n)) ^ 2) atTop atTop :=
    (tendsto_mul_sq_sub_div_add_iff_sq_sqrt_sub hp hq hpc hqd).mp hMNS
  exact tendsto_posterior_compl_hammingBall_of_tendsto_sq_sqrt_sub hp hq hπ θ hg_nonneg hg
    hpc hqd hdiv

/-- Direct `(p, q)` Mossel–Neeman–Sly almost-exact recovery (`RecoversAlmostExactly`) of
`posteriorBallMode` under `n * (p n - q n) ^ 2 / (p n + q n) → ∞` for any positive prior
family eventually satisfying `HasPriorSqrtRatioBound n (π n) g` (`0 ≤ g`). -/
theorem recoversAlmostExactly_of_MNS {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    (θ : ∀ n, ParamSpace n) {g : ℝ} (hg_nonneg : 0 ≤ g)
    (hg : ∀ᶠ n in atTop, HasPriorSqrtRatioBound n (π n) g)
    (hMNS : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n - q n) ^ 2 / (p n + q n)) atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      RecoversAlmostExactly p q θ (fun n ↦ posteriorBallMode n (k₀ n) (p n) (q n) (π n)) := by
  obtain ⟨k₀, hk₀, htend⟩ :=
    tendsto_posterior_compl_hammingBall_of_MNS hp hq hπ θ hg_nonneg hg hMNS
  exact ⟨k₀, hk₀, recoversAlmostExactly_of_tendsto_posterior_compl_hammingBall hp hq
    (hπ.mono fun _ h ↦ h.isPrior) θ k₀ hk₀ htend⟩

/-- Direct `(p, q)` Mossel–Neeman–Sly almost-exact recovery for the folded Bernoulli(`r`)
prior (`r ∈ (0, 1)`). -/
theorem recoversAlmostExactly_bernoulli_of_MNS {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (θ : ∀ n, ParamSpace n)
    (hMNS : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n - q n) ^ 2 / (p n + q n)) atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      RecoversAlmostExactly p q θ
        (fun n ↦ posteriorBallMode n (k₀ n) (p n) (q n) (bernoulliPrior n r)) :=
  recoversAlmostExactly_of_MNS hp hq
    ((eventually_ge_atTop 1).mono fun _ hn ↦ isPosPrior_bernoulliPrior hn hr) θ
    (max_ratio_log_nonneg hr)
    (Eventually.of_forall fun _ ↦ hasPriorSqrtRatioBound_bernoulliPrior hr le_rfl) hMNS

/-- Direct `(p, q)` Mossel–Neeman–Sly almost-exact recovery for the Beta-Bernoulli prior under
`0 < α` and `0 < β`. -/
theorem recoversAlmostExactly_beta_of_MNS {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ∀ n, ParamSpace n)
    (hMNS : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n - q n) ^ 2 / (p n + q n)) atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      RecoversAlmostExactly p q θ
        (fun n ↦ posteriorBallMode n (k₀ n) (p n) (q n) (betaPrior n α β)) :=
  recoversAlmostExactly_of_MNS hp hq
    ((eventually_ge_atTop 1).mono fun _ hn ↦ isPosPrior_betaPrior hn hα hβ)
    θ (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (eventually_hasPriorSqrtRatioBound_betaPrior hα hβ)
    hMNS

/-- Direct `(p, q)` Mossel–Neeman–Sly almost-exact recovery for the uniform-on-class-size
prior. -/
theorem recoversAlmostExactly_uniformSize_of_MNS {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    (θ : ∀ n, ParamSpace n)
    (hMNS : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n - q n) ^ 2 / (p n + q n)) atTop atTop) :
    ∃ k₀ : ℕ → ℕ,
      ((fun n ↦ (k₀ n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      RecoversAlmostExactly p q θ
        (fun n ↦ posteriorBallMode n (k₀ n) (p n) (q n) (uniformSizePrior n)) :=
  recoversAlmostExactly_of_MNS hp hq
    (Eventually.of_forall fun n ↦ isPosPrior_uniformSizePrior n) θ
    (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (Eventually.of_forall fun n ↦ hasPriorSqrtRatioBound_uniformSizePrior n) hMNS

/-! ### Beta Hyperparameter Counterexamples -/

private lemma n2_integral_posteriorMass_singleton_ge_bot {p q : ℝ} {π : ParamSpace 2 → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPrior π) (θ η : ParamSpace 2) :
    graphLikelihood p q θ.1 (⊥ : SimpleGraph (Fin 2)) *
        posteriorMass p q π {η} (⊥ : SimpleGraph (Fin 2)) ≤
      ∫ G, posteriorMass p q π {η} G ∂(graphMeasure p q θ.1) := by
  have hpIcc := Set.Ioo_subset_Icc_self hp
  have hqIcc := Set.Ioo_subset_Icc_self hq
  rw [integral_graphMeasure hpIcc hqIcc]
  exact Finset.single_le_sum (fun G _ ↦ mul_nonneg (graphLikelihood_nonneg hpIcc hqIcc θ.1 G)
    (posteriorMass_nonneg hpIcc hqIcc hπ {η} G)) (Finset.mem_univ (⊥ : SimpleGraph (Fin 2)))

private lemma n2_betaPrior_counterexample_lhs {p q a b R : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (ha : 0 < a) (hb : 0 < b)
    (hratio : betaPrior 2 a b (zeroParam 2) / betaPrior 2 a b paramTwoOne = R)
    (hnum : (9 / 10 : ℝ) < (1 - q) * ((R * (1 - p)) / (R * (1 - p) + (1 - q)))) :
    (9 / 10 : ℝ) <
      ∫ G, posteriorMass p q (betaPrior 2 a b) {zeroParam 2} G
        ∂(graphMeasure p q paramTwoOne.1) := by
  have hπ : IsPosPrior (betaPrior 2 a b) := isPosPrior_betaPrior (by norm_num) ha hb
  have hbot := n2_integral_posteriorMass_singleton_ge_bot hp hq hπ.isPrior
    paramTwoOne (zeroParam 2)
  rw [graphLikelihood_bot_two, posteriorMass_two_bot_eq,
    show edgeProb p q (zeroParam 2).1 0 1 = p by rw [edgeProb_def]; simp,
    show edgeProb p q paramTwoOne.1 0 1 = q by
      rw [edgeProb_def, paramTwoOne_apply_zero, paramTwoOne_apply_one]; simp] at hbot
  set π₁ := betaPrior 2 a b paramTwoOne
  have hπ₁_pos : 0 < π₁ := hπ.pos paramTwoOne
  have hπ₀_eq : betaPrior 2 a b (zeroParam 2) = R * π₁ := by
    rw [← hratio, div_mul_cancel₀ _ hπ₁_pos.ne']
  rw [hπ₀_eq] at hbot
  have h_simpl :
      (1 - q) * ((R * π₁ * (1 - p)) / (R * π₁ * (1 - p) + π₁ * (1 - q))) =
      (1 - q) * ((R * (1 - p)) / (R * (1 - p) + (1 - q))) := by
    congr 1
    rw [show R * π₁ * (1 - p) + π₁ * (1 - q) = π₁ * (R * (1 - p) + (1 - q)) by ring,
      show R * π₁ * (1 - p) = π₁ * (R * (1 - p)) by ring,
      mul_div_mul_left _ _ hπ₁_pos.ne']
  rw [h_simpl] at hbot
  linarith

private lemma betaPrior_two_one_ratio {a : ℝ} (ha : 0 < a) :
    betaPrior 2 a 1 (zeroParam 2) / betaPrior 2 a 1 paramTwoOne = (a ^ 2 + a + 2) / (2 * a) := by
  have hG0_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hG3_pos : 0 < Real.Gamma (3 + a) := Real.Gamma_pos_of_pos (by positivity)
  have hG1 : Real.Gamma (1 + a) = a * Real.Gamma a := by
    rw [add_comm 1 a]
    exact Real.Gamma_add_one ha.ne'
  have hG2 : Real.Gamma (2 + a) = (a + 1) * a * Real.Gamma a := by
    rw [show (2 : ℝ) + a = (a + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      add_comm a 1, hG1]
    ring
  have hG3 : Real.Gamma (3 + a) = (a + 2) * (a + 1) * a * Real.Gamma a := by
    rw [show (3 : ℝ) + a = (a + 2) + 1 by ring, Real.Gamma_add_one (by positivity),
      add_comm a 2, hG2]
    ring
  have hG_nat2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG_nat3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [betaPrior_def, betaPrior_def,
    div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos ha one_pos).ne',
    classOneSize_zeroParam, classOneSize_paramTwoOne]
  simp only [ProbabilityTheory.beta, Nat.sub_zero, Nat.reduceSub, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
    show a + 3 = 3 + a by ring, show 2 + a + 1 = 3 + a by ring,
    show 1 + a + 2 = 3 + a by ring, Real.Gamma_one, hG_nat2, hG_nat3, hG1, hG2, hG3]
  field_simp [hG0_pos.ne', hG3_pos.ne', ha.ne']
  ring

private lemma neg_log_bernoulliHellingerAffinity_one_sub_ge {q₀ u : ℝ} {N : ℕ}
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
  rw [Real.log_exp] at hlog
  linarith

private lemma n2_neg_log_rho_one_sub_1e14_ge :
    (30 : ℝ) / (2 : ℕ) ≤
      -Real.log (bernoulliHellingerAffinity (1 - 1 / (10 : ℝ) ^ 14) (1 / (10 : ℝ) ^ 14)) := by
  have hexp_lt : Real.exp ((15 : ℕ) : ℝ) < (2 * (1 / 10 ^ 7 : ℝ))⁻¹ := by
    have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : 15 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have h15 := neg_log_bernoulliHellingerAffinity_one_sub_ge (q₀ := 1 / (10 : ℝ) ^ 14)
    (u := 1 / 10 ^ 7) (N := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hexp_lt
  rw [show (30 : ℝ) / (2 : ℕ) = ((15 : ℕ) : ℝ) by norm_num]
  exact h15

private lemma n2_beta_almostExact_rhs_lt_nine_tenths :
    2 * Real.sqrt 2 * Real.exp (-((1 / 2 : ℝ) * (2 : ℕ) *
        (Real.log (1 / 2) + 30 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4)) < 9 / 10 := by
  have he_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h7 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : 7 ≠ 0)
    rw [← Real.exp_nat_mul] at h7
    have hlog := Real.log_lt_log (by positivity) (by norm_num at h7 ⊢; linarith :
      (2 : ℝ) ^ 10 < Real.exp 7)
    rw [Real.log_pow, Real.log_exp] at hlog
    norm_num at hlog
    linarith
  have hexp_neg138 : Real.exp (-(13 / 8 : ℝ)) < 1 / 5 := by
    have h13 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : 13 ≠ 0)
    rw [← Real.exp_nat_mul] at h13
    have hpow : (5 : ℝ) ^ 8 < (Real.exp (13 / 8 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul]
      norm_num at h13 ⊢
      linarith
    have h5_lt : (5 : ℝ) < Real.exp (13 / 8 : ℝ) := by
      by_contra hle
      rw [not_lt] at hle
      linarith [pow_le_pow_left₀ (Real.exp_pos _).le hle 8]
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h5_lt
  have hexp_le : Real.exp (-((1 / 2 : ℝ) * (2 : ℕ) *
      (Real.log (1 / 2) + 30 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4)) ≤
      Real.exp (-(13 / 8 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [one_div, Real.log_inv]
    norm_num
    linarith
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h_mul : 2 * Real.sqrt 2 * Real.exp (-((1 / 2 : ℝ) * (2 : ℕ) *
      (Real.log (1 / 2) + 30 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4)) <
      2 * (3 / 2) * (1 / 5) := by
    have : 0 < Real.exp (-(13 / 8 : ℝ)) := Real.exp_pos _
    calc
      2 * Real.sqrt 2 * Real.exp (-((1 / 2 : ℝ) * (2 : ℕ) *
          (Real.log (1 / 2) + 30 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4))
          ≤ 2 * Real.sqrt 2 * Real.exp (-(13 / 8 : ℝ)) := by gcongr
      _ < 2 * (3 / 2) * Real.exp (-(13 / 8 : ℝ)) := by gcongr
      _ < 2 * (3 / 2) * (1 / 5) := by gcongr
  linarith [show (2 * (3 / 2 : ℝ) * (1 / 5) : ℝ) < 9 / 10 by norm_num]

/-- Counterexample showing that the Beta-Bernoulli almost-exact recovery bound fails when
`0 < α, β < 1` (`n = 2`, `k₀ = 1`, `α₀ = 1 / 2`, `β₀ = 30`, `p = 1 - 10^{-14}`, `q = 10^{-14}`,
`α = β = 10^{-16}`). -/
theorem posterior_compl_hammingBall_beta_counterexample_of_lt_one :
    ∃ (n k₀ : ℕ) (p q α β α₀ β₀ : ℝ) (θ : ParamSpace n),
      2 ≤ n ∧ 1 ≤ k₀ ∧ 0 < α₀ ∧ α₀ * n ≤ k₀ ∧
      p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ α + β - 2 ≤ n ∧
      β₀ / n ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      2 * Real.sqrt 2 * Real.exp
          (-(α₀ * n * (Real.log α₀ + β₀ / 2 - 1 - (2 + 2 * Real.log 2) / α₀) / 4)) <
        ∫ G, posteriorMass p q (betaPrior n α β) (Finset.univ \ hammingBall n k₀ θ) G
          ∂(graphMeasure p q θ.1) := by
  let q₀ : ℝ := 1 / 10 ^ 14
  let p₀ : ℝ := 1 - q₀
  let a₀ : ℝ := 1 / 10 ^ 16
  refine ⟨2, 1, p₀, q₀, a₀, a₀, 1 / 2, 30, paramTwoOne, le_rfl, le_rfl,
    by norm_num, by norm_num, ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩,
    ⟨by norm_num [q₀], by norm_num [q₀]⟩, by norm_num [p₀, q₀],
    by norm_num [a₀], by norm_num [a₀], by norm_num [a₀], by norm_num [a₀],
    by norm_num [a₀], n2_neg_log_rho_one_sub_1e14_ge, ?_⟩
  have h_lhs : (9 / 10 : ℝ) <
      ∫ G, posteriorMass p₀ q₀ (betaPrior 2 a₀ a₀)
          (Finset.univ \ hammingBall 2 1 paramTwoOne) G
        ∂(graphMeasure p₀ q₀ paramTwoOne.1) := by
    rw [sdiff_hammingBall_one_paramTwoOne]
    exact n2_betaPrior_counterexample_lhs ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩
      ⟨by norm_num [q₀], by norm_num [q₀]⟩ (by norm_num [a₀]) (by norm_num [a₀])
      (betaPrior_two_symm_ratio (by norm_num [a₀])) (by norm_num [p₀, q₀, a₀])
  linarith [n2_beta_almostExact_rhs_lt_nine_tenths]

/-- Counterexample showing that the Beta-Bernoulli almost-exact recovery bound fails when
`1 ≤ α, β` and `n < α + β - 2` (`n = 2`, `k₀ = 1`, `α₀ = 1 / 2`, `β₀ = 30`, `p = 1 - 10^{-14}`,
`q = 10^{-14}`, `α = 10^{16}`, `β = 1`). -/
theorem posterior_compl_hammingBall_beta_counterexample_of_gt_n :
    ∃ (n k₀ : ℕ) (p q α β α₀ β₀ : ℝ) (θ : ParamSpace n),
      2 ≤ n ∧ 1 ≤ k₀ ∧ 0 < α₀ ∧ α₀ * n ≤ k₀ ∧
      p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      1 ≤ α ∧ 1 ≤ β ∧ (n : ℝ) < α + β - 2 ∧
      β₀ / n ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      2 * Real.sqrt 2 * Real.exp
          (-(α₀ * n * (Real.log α₀ + β₀ / 2 - 1 - (2 + 2 * Real.log 2) / α₀) / 4)) <
        ∫ G, posteriorMass p q (betaPrior n α β) (Finset.univ \ hammingBall n k₀ θ) G
          ∂(graphMeasure p q θ.1) := by
  let q₀ : ℝ := 1 / 10 ^ 14
  let p₀ : ℝ := 1 - q₀
  let a₀ : ℝ := 10 ^ 16
  refine ⟨2, 1, p₀, q₀, a₀, 1, 1 / 2, 30, paramTwoOne, le_rfl, le_rfl,
    by norm_num, by norm_num, ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩,
    ⟨by norm_num [q₀], by norm_num [q₀]⟩, by norm_num [p₀, q₀],
    by norm_num [a₀], le_rfl, by norm_num [a₀], n2_neg_log_rho_one_sub_1e14_ge, ?_⟩
  have h_lhs : (9 / 10 : ℝ) <
      ∫ G, posteriorMass p₀ q₀ (betaPrior 2 a₀ 1)
          (Finset.univ \ hammingBall 2 1 paramTwoOne) G
        ∂(graphMeasure p₀ q₀ paramTwoOne.1) := by
    rw [sdiff_hammingBall_one_paramTwoOne]
    exact n2_betaPrior_counterexample_lhs ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩
      ⟨by norm_num [q₀], by norm_num [q₀]⟩ (by norm_num [a₀]) one_pos
      (betaPrior_two_one_ratio (by norm_num [a₀])) (by norm_num [p₀, q₀, a₀])
  linarith [n2_beta_almostExact_rhs_lt_nine_tenths]

end Papers.arxiv_2105_08478
