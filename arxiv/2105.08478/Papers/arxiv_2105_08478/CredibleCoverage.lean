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

public import Papers.arxiv_2105_08478.AlmostExactRecovery
public import Papers.arxiv_2105_08478.ExactRecovery
public import Papers.arxiv_2105_08478.Uncertainty

import Papers.arxiv_2105_08478.PriorRatioBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequentist Coverage of Credible Sets and Enlarged Credible Sets

Specializes the general credible-set and enlarged credible-set frequentist coverage bounds from
`Papers.arxiv_2105_08478.Uncertainty` to the uniform, folded Bernoulli, Beta-Bernoulli, and
uniform-on-class-size priors in the sparse exact-recovery, repaired dense exact-recovery,
general almost-exact, and Kesten–Stigum regimes (`arXiv:2105.08478v2`), together with sharpness
counterexamples for the reversed Hellinger-affinity inequality and the Beta-Bernoulli
hyperparameter boundaries (`0 < α, β < 1` and `n < α + β - 2`), under standard Lean axioms.

## Main declarations

- **Confidence level of credible sets**:
  - `credibleSet_coverage_uniform`, `credibleSet_coverage_dense`,
    `credibleSet_coverage_dense_bernoulli`, `credibleSet_coverage_dense_bernoulli_of_le_exp`,
    `credibleSet_coverage_dense_beta`, `credibleSet_coverage_dense_uniformSize`
- **Confidence level of `⌈γ n⌉`-enlarged credible sets**:
  - `enlargedCredibleSet_coverage_le`, `enlargedCredibleSet_coverage_bernoulli`,
    `enlargedCredibleSet_coverage_beta`, `enlargedCredibleSet_coverage_uniformSize`
  - `enlargedCredibleSet_coverage_kestenStigum`,
    `enlargedCredibleSet_coverage_kestenStigum_bernoulli`,
    `enlargedCredibleSet_coverage_kestenStigum_beta`,
    `enlargedCredibleSet_coverage_kestenStigum_uniformSize`
- **Shared `n = 2` and numerical bounds**:
  - `log_two_lt_seven_tenths`, `neg_log_rho_one_sub_1e6_ge_5`,
    `neg_log_rho_half_quarter_le_10`, `n2_flipped_exp_bound`, `n2_half_quarter_bot_vals`,
    `n2_beta_rhs_lt_one`, `betaPrior_two_half_lt_zeroParam`, `betaPrior_two_credibleSet_and_odds`,
    `betaPrior_two_one_ratio`, `betaPrior_two_one_credibleSet_and_odds`
- **Statement-discrepancy counterexamples**:
  - `credibleSet_coverage_dense_counterexample_flipped_ineq`
  - `credibleSet_coverage_dense_beta_counterexample_of_lt_one`,
    `credibleSet_coverage_dense_beta_counterexample_of_gt_n`
  - `enlargedCredibleSet_coverage_beta_counterexample_of_lt_one`,
    `enlargedCredibleSet_coverage_beta_counterexample_of_gt_n`

## Source correspondence

- `withmorepriors.tex`, Section 5
  (`withmorepriors.tex:852-930`, and Corollary 5.4
  following Lemma 5.3), `arXiv:2105.08478v2`.

## Formalization Notes

- Dense-phase credible-set coverage inherits the reversed Hellinger-affinity inequality from
  Theorem 4.1 (`withmorepriors.tex:788-791`; counterexample
  `credibleSet_coverage_dense_counterexample_flipped_ineq`).
- Beta-Bernoulli credible-set and enlarged credible-set coverage bounds require `1 ≤ α`, `1 ≤ β`,
  and `α + β - 2 ≤ n` (counterexamples `credibleSet_coverage_dense_beta_counterexample_of_lt_one`,
  `credibleSet_coverage_dense_beta_counterexample_of_gt_n`,
  `enlargedCredibleSet_coverage_beta_counterexample_of_lt_one`, and
  `enlargedCredibleSet_coverage_beta_counterexample_of_gt_n`).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2105_08478

/-! ### Section 1: Confidence Level of Credible Sets -/

/-- Frequentist coverage lower bound for any `(1 - γ)`-credible set under the uniform prior
`bernoulliPrior n (1 / 2)` when `α * log n / n ≤ -log ρ(p, q)`. -/
theorem credibleSet_coverage_uniform {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (θ : ParamSpace n) {α γ : ℝ}
    (hγ1 : γ < 1) (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (bernoulliPrior n (1 / 2)) γ D)
    (hρ : α * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    1 - (2 / (1 - γ)) * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ D G} := by
  have hπ : IsPrior (bernoulliPrior n (1 / 2)) :=
    (isPosPrior_bernoulliPrior hn ⟨by norm_num, by norm_num⟩).isPrior
  have hpost := integral_posteriorMass_singleton_ge_of_erase_le hp hq hπ θ
    (posterior_erase_uniform_le hn hp hq θ hρ)
  have hcov := credibleSet_coverage hp hq hπ θ
    (2 * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2))) γ hγ1 D hpost hD
  rwa [show 1 - (2 * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2))) / (1 - γ) =
      1 - (2 / (1 - γ)) * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2)) by
    ring] at hcov

/-- Repaired dense-phase coverage lower bound for any `(1 - γ)`-credible set under a positive
prior `π` satisfying `HasPriorSqrtRatioBound n π g`, assuming `c ≤ -log ρ(p, q)`. -/
theorem credibleSet_coverage_dense {n : ℕ} {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) {c g γ : ℝ} (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q π γ D)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : HasPriorSqrtRatioBound n π g) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ D G} := by
  have hpost := integral_posteriorMass_singleton_ge_of_erase_le hp hq hπ.isPrior θ
    (posterior_erase_dense_le hp hq hπ θ hρ hg)
  have hcov := credibleSet_coverage hp hq hπ.isPrior θ
    (2 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
      Real.exp (n * Real.exp (-c * n / 2))) γ hγ1 D hpost hD
  rwa [show 1 - (2 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
      Real.exp (n * Real.exp (-c * n / 2))) / (1 - γ) =
    1 - (2 * Real.sqrt 2 / (1 - γ)) * n * Real.exp (-(2 * c - g) * n / 4) *
      Real.exp (n * Real.exp (-c * n / 2)) by ring] at hcov

/-- Repaired dense-phase credible-set coverage bound for the folded Bernoulli(`r`) prior when
`log (max (r / (1 - r)) ((1 - r) / r)) ≤ g` and `c ≤ -log ρ(p, q)`. -/
theorem credibleSet_coverage_dense_bernoulli {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {c g γ : ℝ} (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (bernoulliPrior n r) γ D)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ D G} :=
  credibleSet_coverage_dense hp hq (isPosPrior_bernoulliPrior hn hr) θ hγ1 D hD hρ
    (hasPriorSqrtRatioBound_bernoulliPrior hr hg)

/-- Repaired dense-phase credible-set coverage bound for the folded Bernoulli(`r`) prior when
`max (r / (1 - r)) ((1 - r) / r) ≤ exp g` and `c ≤ -log ρ(p, q)`. -/
theorem credibleSet_coverage_dense_bernoulli_of_le_exp {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {c g γ : ℝ} (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (bernoulliPrior n r) γ D)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : max (r / (1 - r)) ((1 - r) / r) ≤ Real.exp g) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ D G} :=
  credibleSet_coverage_dense hp hq (isPosPrior_bernoulliPrior hn hr) θ hγ1 D hD hρ
    (hasPriorSqrtRatioBound_bernoulliPrior_of_le_exp hr hg)

/-- Repaired dense-phase credible-set coverage bound for the Beta-Bernoulli prior under `1 ≤ α`,
`1 ≤ β`, `α + β - 2 ≤ n`, and `c ≤ -log ρ(p, q)`, with `g = 2 + 2 * log 2`. -/
theorem credibleSet_coverage_dense_beta {n : ℕ} (hn : 1 ≤ n) {p q α β : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α + β - 2 ≤ n)
    (θ : ParamSpace n) {c γ : ℝ} (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (betaPrior n α β) γ D)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) * n *
        Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ D G} :=
  credibleSet_coverage_dense hp hq (isPosPrior_betaPrior hn (by linarith) (by linarith)) θ hγ1 D
    hD hρ (hasPriorSqrtRatioBound_betaPrior hα hβ hαβ)

/-- Repaired dense-phase credible-set coverage bound for the uniform-on-class-size prior when
`c ≤ -log ρ(p, q)`, with `g = 1 + log 2`. -/
theorem credibleSet_coverage_dense_uniformSize {n : ℕ} {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {c γ : ℝ} (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (uniformSizePrior n) γ D)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) * n *
        Real.exp (-(2 * c - (1 + Real.log 2)) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ D G} :=
  credibleSet_coverage_dense hp hq (isPosPrior_uniformSizePrior n) θ hγ1 D hD hρ
    (hasPriorSqrtRatioBound_uniformSizePrior n)

/-! ### Section 2: Coverage of `⌈γ n⌉`-Enlarged Credible Sets -/

/-- General coverage lower bound for the `⌈γ n⌉`-enlargement of a `(1 - γ)`-credible set
when `β / n ≤ -log ρ(p, q)` and `π` satisfies `HasPriorSqrtRatioBound n π g` (`0 ≤ g`). -/
theorem enlargedCredibleSet_coverage_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (θ : ParamSpace n) {β γ g : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q π γ D)
    (hρ : β / n ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg_nonneg : 0 ≤ g) (hg : HasPriorSqrtRatioBound n π g) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
        Real.exp (-(γ * n * (Real.log γ + β / 2 - 1 - g / γ) / 4)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} := by
  have hpost := integral_posteriorMass_hammingBall_ge_of_sdiff_le hp hq hπ.isPrior θ
    (Nat.ceil (γ * n))
    (posterior_compl_hammingBall_le hn hp hq hπ θ (Nat.ceil (γ * n)) hγ0 (Nat.le_ceil _)
      hρ hg_nonneg hg)
  have hcov := enlargedCredibleSet_coverage hp hq hπ.isPrior θ (Nat.ceil (γ * n))
    (2 * Real.sqrt 2 * Real.exp (-(γ * n * (Real.log γ + β / 2 - 1 - g / γ) / 4)))
    γ hγ1 D hpost hD
  rwa [show 1 - (2 * Real.sqrt 2 *
      Real.exp (-(γ * n * (Real.log γ + β / 2 - 1 - g / γ) / 4))) / (1 - γ) =
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
      Real.exp (-(γ * n * (Real.log γ + β / 2 - 1 - g / γ) / 4)) by ring] at hcov

/-- Enlarged credible-set coverage bound (`β / n ≤ -log ρ`) for the folded Bernoulli(`r`)
prior. -/
theorem enlargedCredibleSet_coverage_bernoulli {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {β γ g : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (bernoulliPrior n r) γ D)
    (hρ : β / n ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
        Real.exp (-(γ * n * (Real.log γ + β / 2 - 1 - g / γ) / 4)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} :=
  enlargedCredibleSet_coverage_le hn hp hq (isPosPrior_bernoulliPrior hn hr) θ hγ0 hγ1 D hD hρ
    ((max_ratio_log_nonneg hr).trans hg) (hasPriorSqrtRatioBound_bernoulliPrior hr hg)

/-- Enlarged credible-set coverage bound (`β₀ / n ≤ -log ρ`) for the Beta-Bernoulli prior under
`1 ≤ α`, `1 ≤ β`, and `α + β - 2 ≤ n`, with `g = 2 + 2 * log 2`. -/
theorem enlargedCredibleSet_coverage_beta {n : ℕ} (hn : 1 ≤ n) {p q α β : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α + β - 2 ≤ n)
    (θ : ParamSpace n) {β₀ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (betaPrior n α β) γ D)
    (hρ : β₀ / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
        Real.exp (-(γ * n * (Real.log γ + β₀ / 2 - 1 - (2 + 2 * Real.log 2) / γ) / 4)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} :=
  enlargedCredibleSet_coverage_le hn hp hq
    (isPosPrior_betaPrior hn (by linarith) (by linarith)) θ hγ0 hγ1 D hD hρ
    (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (hasPriorSqrtRatioBound_betaPrior hα hβ hαβ)

/-- Enlarged credible-set coverage bound (`β / n ≤ -log ρ`) for the uniform-on-class-size prior,
with `g = 1 + log 2`. -/
theorem enlargedCredibleSet_coverage_uniformSize {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {β γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (uniformSizePrior n) γ D)
    (hρ : β / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
        Real.exp (-(γ * n * (Real.log γ + β / 2 - 1 - (1 + Real.log 2) / γ) / 4)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} :=
  enlargedCredibleSet_coverage_le hn hp hq (isPosPrior_uniformSizePrior n) θ hγ0 hγ1 D hD hρ
    (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (hasPriorSqrtRatioBound_uniformSizePrior n)

/-- Kesten–Stigum coverage lower bound for the `⌈γ n⌉`-enlargement of a `(1 - γ)`-credible set
when `p = c / n` and `q = d / n`. -/
theorem enlargedCredibleSet_coverage_kestenStigum {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) (θ : ParamSpace n) {c d γ g : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q π γ D)
    (hpc : p = c / n) (hqd : q = d / n)
    (hg_nonneg : 0 ≤ g) (hg : HasPriorSqrtRatioBound n π g) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
        Real.exp (-(1 / 4) * γ * n *
          (Real.log γ + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
            (1 / (8 * n)) * c * d - 1 - g / γ)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} := by
  have hpost := integral_posteriorMass_hammingBall_ge_of_sdiff_le hp hq hπ.isPrior θ
    (Nat.ceil (γ * n))
    (posterior_compl_hammingBall_kestenStigum_le hn hp hq hπ θ (Nat.ceil (γ * n)) hγ0
      (Nat.le_ceil _) hpc hqd hg_nonneg hg)
  have hcov := enlargedCredibleSet_coverage hp hq hπ.isPrior θ (Nat.ceil (γ * n))
    (2 * Real.sqrt 2 * Real.exp (-(1 / 4) * γ * n *
      (Real.log γ + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
        (1 / (8 * n)) * c * d - 1 - g / γ)))
    γ hγ1 D hpost hD
  rwa [show 1 - (2 * Real.sqrt 2 * Real.exp (-(1 / 4) * γ * n *
      (Real.log γ + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
        (1 / (8 * n)) * c * d - 1 - g / γ))) / (1 - γ) =
    1 - (2 * Real.sqrt 2 / (1 - γ)) * Real.exp (-(1 / 4) * γ * n *
      (Real.log γ + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
        (1 / (8 * n)) * c * d - 1 - g / γ)) by ring] at hcov

/-- Kesten–Stigum enlarged credible-set coverage bound for the folded Bernoulli(`r`) prior. -/
theorem enlargedCredibleSet_coverage_kestenStigum_bernoulli {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {c d γ g : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (bernoulliPrior n r) γ D)
    (hpc : p = c / n) (hqd : q = d / n)
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
        Real.exp (-(1 / 4) * γ * n *
          (Real.log γ + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
            (1 / (8 * n)) * c * d - 1 - g / γ)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} :=
  enlargedCredibleSet_coverage_kestenStigum hn hp hq (isPosPrior_bernoulliPrior hn hr) θ hγ0
    hγ1 D hD hpc hqd ((max_ratio_log_nonneg hr).trans hg)
    (hasPriorSqrtRatioBound_bernoulliPrior hr hg)

/-- Kesten–Stigum enlarged credible-set coverage bound for the Beta-Bernoulli prior under `1 ≤ α`,
`1 ≤ β`, and `α + β - 2 ≤ n`, with `g = 2 + 2 * log 2`. -/
theorem enlargedCredibleSet_coverage_kestenStigum_beta {n : ℕ} (hn : 1 ≤ n) {p q α β : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α + β - 2 ≤ n)
    (θ : ParamSpace n) {c d γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (betaPrior n α β) γ D)
    (hpc : p = c / n) (hqd : q = d / n) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
        Real.exp (-(1 / 4) * γ * n *
          (Real.log γ + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
            (1 / (8 * n)) * c * d - 1 - (2 + 2 * Real.log 2) / γ)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} :=
  enlargedCredibleSet_coverage_kestenStigum hn hp hq
    (isPosPrior_betaPrior hn (by linarith) (by linarith)) θ hγ0 hγ1 D hD hpc hqd
    (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (hasPriorSqrtRatioBound_betaPrior hα hβ hαβ)

/-- Kesten–Stigum enlarged credible-set coverage bound for the uniform-on-class-size prior, with
`g = 1 + log 2`. -/
theorem enlargedCredibleSet_coverage_kestenStigum_uniformSize {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (θ : ParamSpace n) {c d γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : SimpleGraph (Fin n) → Finset (ParamSpace n))
    (hD : IsCredibleSet p q (uniformSizePrior n) γ D)
    (hpc : p = c / n) (hqd : q = d / n) :
    1 - (2 * Real.sqrt 2 / (1 - γ)) *
        Real.exp (-(1 / 4) * γ * n *
          (Real.log γ + (1 / 4) * (Real.sqrt c - Real.sqrt d) ^ 2 -
            (1 / (8 * n)) * c * d - 1 - (1 + Real.log 2) / γ)) ≤
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} :=
  enlargedCredibleSet_coverage_kestenStigum hn hp hq (isPosPrior_uniformSizePrior n) θ hγ0 hγ1
    D hD hpc hqd (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    (hasPriorSqrtRatioBound_uniformSizePrior n)

/-! ### Section 3: Shared `n = 2` and Numerical Helpers -/

/-- Elementary upper bound `log 2 < 7 / 10`. -/
theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have he_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h7 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : 7 ≠ 0)
  rw [← Real.exp_nat_mul] at h7
  have hlog := Real.log_lt_log (by positivity)
    (by norm_num at h7 ⊢; linarith : (2 : ℝ) ^ 10 < Real.exp 7)
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

/-- Lower bound `5 ≤ -log ρ(1 - 10^{-6}, 10^{-6})`. -/
theorem neg_log_rho_one_sub_1e6_ge_5 :
    (5 : ℝ) ≤
      -Real.log (bernoulliHellingerAffinity (1 - 1 / (10 : ℝ) ^ 6) (1 / (10 : ℝ) ^ 6)) := by
  have hexp_lt : Real.exp ((5 : ℕ) : ℝ) < (2 * (1 / 1000 : ℝ))⁻¹ := by
    have hpow := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num) : Real.exp 1 < 3)
      (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have h5 := neg_log_bernoulliHellingerAffinity_one_sub_ge (q₀ := 1 / (10 : ℝ) ^ 6)
    (u := 1 / 1000) (N := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hexp_lt
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
  exact h5

/-- Upper bound `-log ρ(1 / 2, 1 / 4) ≤ 10`. -/
theorem neg_log_rho_half_quarter_le_10 :
    -Real.log (bernoulliHellingerAffinity (1 / 2) (1 / 4)) ≤ 10 := by
  have hexp_neg_le : Real.exp (-10) ≤ 1 / 1024 :=
    (exp_neg_le_inv_two_pow 10).trans (by norm_num)
  have hρ_ge : (1 / 2 : ℝ) ≤ bernoulliHellingerAffinity (1 / 2) (1 / 4) := by
    rw [bernoulliHellingerAffinity_def]
    linarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * (1 / 4)),
      Real.le_sqrt_of_sq_le (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ (1 - 1 / 2) * (1 - 1 / 4))]
  have hlog := Real.log_le_log (Real.exp_pos (-10)) (by linarith : Real.exp (-10) ≤ _)
  rw [Real.log_exp] at hlog
  linarith

/-- Numerical bound `16 * sqrt 2 * exp (-10) * exp (2 * exp (-10)) < 1 / 2`. -/
theorem n2_flipped_exp_bound :
    16 * Real.sqrt 2 * Real.exp (-10) * Real.exp (2 * Real.exp (-10)) < 1 / 2 := by
  have hexp_neg : Real.exp (-10) ≤ 1 / 1024 :=
    (exp_neg_le_inv_two_pow 10).trans (by norm_num)
  have hexp2 : Real.exp (2 * Real.exp (-10)) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith)).trans
      (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hbound : 16 * Real.sqrt 2 * Real.exp (-10) * Real.exp (2 * Real.exp (-10)) ≤
      16 * 2 * (1 / 1024) * 3 := by gcongr
  norm_num at hbound
  linarith

/-- Exact empty-graph posterior masses and likelihood on `Fin 2` at `p = 1 / 2`, `q = 1 / 4`
under the uniform prior `bernoulliPrior 2 (1 / 2)`. -/
theorem n2_half_quarter_bot_vals :
    posteriorMass (1 / 2) (1 / 4) (bernoulliPrior 2 (1 / 2))
        {zeroParam 2} (⊥ : SimpleGraph (Fin 2)) = 2 / 5 ∧
      posteriorMass (1 / 2) (1 / 4) (bernoulliPrior 2 (1 / 2))
          {paramTwoOne} (⊥ : SimpleGraph (Fin 2)) = 3 / 5 ∧
        (graphMeasure (1 / 2) (1 / 4) (zeroParam 2).1).real
          {(⊥ : SimpleGraph (Fin 2))} = 1 / 2 := by
  have hbadj : ¬ (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  have hp0 : bernoulliPrior 2 (1 / 2) (zeroParam 2) = 1 / 2 := by
    rw [bernoulliPrior_half]; norm_num
  have hp1 : bernoulliPrior 2 (1 / 2) paramTwoOne = 1 / 2 := by
    rw [bernoulliPrior_half]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [posteriorMass_two_singleton_eq]
    simp only [hbadj, ↓reduceIte,
      show edgeProb (1 / 2) (1 / 4) (zeroParam 2).1 0 1 = 1 / 2 by rw [edgeProb_def]; simp,
      hp0, hp1]
    norm_num
  · rw [posteriorMass_two_singleton_eq]
    simp only [hbadj, ↓reduceIte,
      show edgeProb (1 / 2) (1 / 4) paramTwoOne.1 0 1 = 1 / 4 by
        rw [edgeProb_def, paramTwoOne_apply_zero, paramTwoOne_apply_one]; simp,
      hp0, hp1]
    norm_num
  · rw [graphMeasure_real_singleton (by norm_num) (by norm_num), graphLikelihood_two_eq]
    simp [hbadj, edgeProb_def]
    norm_num

private lemma exp_neg_four_lt_inv_53 : Real.exp (-4) < 1 / 53 := by
  have he_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : 4 ≠ 0)
  rw [← Real.exp_nat_mul] at h4
  have h53 : (53 : ℝ) < Real.exp 4 := by norm_num at h4 ⊢; linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h53

private lemma exp_two_exp_neg_five_le : Real.exp (2 * Real.exp (-5)) ≤ 16 / 15 := by
  have hexp_neg5 : Real.exp (-5) ≤ 1 / 32 := (exp_neg_le_inv_two_pow 5).trans (by norm_num)
  have h1 : 1 - (1 / 16 : ℝ) ≤ Real.exp (-(2 * Real.exp (-5))) := by
    linarith [Real.add_one_le_exp (-(2 * Real.exp (-5)))]
  rw [Real.exp_neg] at h1
  simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 15 / 16)
    (by linarith : 15 / 16 ≤ (Real.exp (2 * Real.exp (-5)))⁻¹)

/-- Numerical bound `32 * sqrt 2 * exp (-4) * exp (2 * exp (-5)) < 1`. -/
theorem n2_beta_rhs_lt_one :
    32 * Real.sqrt 2 * Real.exp (-4) * Real.exp (2 * Real.exp (-5)) < 1 := by
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hexp4 := exp_neg_four_lt_inv_53
  have hexp5 := exp_two_exp_neg_five_le
  have h_prod : 32 * Real.sqrt 2 * Real.exp (-4) * Real.exp (2 * Real.exp (-5)) <
      32 * (3 / 2) * (1 / 53) * (16 / 15) := by
    have hpos4 : 0 < Real.exp (-4) := Real.exp_pos _
    have hpos5 : 0 < Real.exp (2 * Real.exp (-5)) := Real.exp_pos _
    calc
      32 * Real.sqrt 2 * Real.exp (-4) * Real.exp (2 * Real.exp (-5))
          < 32 * (3 / 2) * Real.exp (-4) * Real.exp (2 * Real.exp (-5)) := by gcongr
      _ < 32 * (3 / 2) * (1 / 53) * Real.exp (2 * Real.exp (-5)) := by gcongr
      _ ≤ 32 * (3 / 2) * (1 / 53) * (16 / 15) := by gcongr
  linarith [show (32 * (3 / 2 : ℝ) * (1 / 53) * (16 / 15) : ℝ) < 1 by norm_num]

private lemma prior_two_half_lt_zeroParam {p q R : ℝ} {π : ParamSpace 2 → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (hratio : π (zeroParam 2) / π paramTwoOne = R)
    (h1 : q < R * p) (h2 : 1 - q < R * (1 - p)) (G : SimpleGraph (Fin 2)) :
    (1 / 2 : ℝ) < posteriorMass p q π {zeroParam 2} G := by
  classical
  set π₁ := π paramTwoOne
  have hπ₁_pos : 0 < π₁ := hπ.pos paramTwoOne
  have hπ₀_eq : π (zeroParam 2) = R * π₁ := by
    rw [← hratio, div_mul_cancel₀ _ hπ₁_pos.ne']
  have hR_pos : 0 < R := by
    rw [← hratio]
    exact div_pos (hπ.pos (zeroParam 2)) hπ₁_pos
  rw [posteriorMass_two_singleton_eq, hπ₀_eq,
    show edgeProb p q (zeroParam 2).1 0 1 = p by rw [edgeProb_def]; simp]
  by_cases h01 : G.Adj 0 1
  · simp only [h01, ↓reduceIte]
    have hp0 := hp.1
    have hq0 := hq.1
    have hden_pos : 0 < R * π₁ * p + π₁ * q := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hmul := mul_lt_mul_of_pos_right h1 hπ₁_pos
    linarith
  · simp only [h01, ↓reduceIte]
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have h1q : 0 < 1 - q := sub_pos.mpr hq.2
    have hden_pos : 0 < R * π₁ * (1 - p) + π₁ * (1 - q) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hmul := mul_lt_mul_of_pos_right h2 hπ₁_pos
    linarith

private lemma prior_two_credibleSet_and_odds {p q R : ℝ} {π : ParamSpace 2 → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    (hratio : π (zeroParam 2) / π paramTwoOne = R)
    (h1 : q < R * p) (h2 : 1 - q < R * (1 - p)) :
    IsCredibleSet p q π (1 / 2) (fun _ ↦ {zeroParam 2}) ∧
      ∀ G : SimpleGraph (Fin 2),
        (1 : ℝ) < posteriorOdds p q π (paramStratum 2 1) (paramStratum 2 0) G := by
  refine ⟨isCredibleSet_iff.mpr fun G ↦ ?_, fun G ↦ ?_⟩
  · linarith [prior_two_half_lt_zeroParam hp hq hπ hratio h1 h2 G]
  · rw [posteriorOdds_def, paramStratum_zero, paramStratum_two_one]
    have hsum := posteriorMass_two_add hp hq hπ.isPrior G
    have h0 := prior_two_half_lt_zeroParam hp hq hπ hratio h1 h2 G
    have h1_pos : 0 < posteriorMass p q π {paramTwoOne} G :=
      posteriorMass_pos_of_nonempty hp hq hπ (Finset.singleton_nonempty _) G
    rw [lt_div_iff₀ h1_pos]
    linarith

/-- On `Fin 2`, if `q < ((a + 1) / a) * p` and `1 - q < ((a + 1) / a) * (1 - p)`, then the
symmetric Beta-Bernoulli posterior puts strictly more than `1 / 2` mass on `zeroParam 2` for
every graph `G`. -/
theorem betaPrior_two_half_lt_zeroParam {p q a : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (ha : 0 < a)
    (h1 : q < (a + 1) / a * p) (h2 : 1 - q < (a + 1) / a * (1 - p))
    (G : SimpleGraph (Fin 2)) :
    (1 / 2 : ℝ) < posteriorMass p q (betaPrior 2 a a) {zeroParam 2} G :=
  prior_two_half_lt_zeroParam hp hq (isPosPrior_betaPrior (by norm_num) ha ha)
    (betaPrior_two_symm_ratio ha) h1 h2 G

/-- On `Fin 2`, if `q < ((a + 1) / a) * p` and `1 - q < ((a + 1) / a) * (1 - p)`, then the
constant singleton `{zeroParam 2}` is a `1 / 2`-credible set and the stratum posterior odds of
`m₁ = 0` against `m₀ = 1` exceed `1` for every graph `G`. -/
theorem betaPrior_two_credibleSet_and_odds {p q : ℝ} (a : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (ha : 0 < a)
    (h1 : q < (a + 1) / a * p) (h2 : 1 - q < (a + 1) / a * (1 - p)) :
    IsCredibleSet p q (betaPrior 2 a a) (1 / 2) (fun _ ↦ {zeroParam 2}) ∧
      ∀ G : SimpleGraph (Fin 2),
        (1 : ℝ) < posteriorOdds p q (betaPrior 2 a a)
          (paramStratum 2 1) (paramStratum 2 0) G :=
  prior_two_credibleSet_and_odds hp hq (isPosPrior_betaPrior (by norm_num) ha ha)
    (betaPrior_two_symm_ratio ha) h1 h2

/-- Closed-form `n = 2` asymmetric Beta-Bernoulli prior ratio at `β = 1`:
`betaPrior 2 a 1 (zeroParam 2) / betaPrior 2 a 1 paramTwoOne = 1 / a + (a + 1) / 2` for `0 < a`. -/
theorem betaPrior_two_one_ratio {a : ℝ} (ha : 0 < a) :
    betaPrior 2 a 1 (zeroParam 2) / betaPrior 2 a 1 paramTwoOne = 1 / a + (a + 1) / 2 := by
  rw [betaPrior_def, betaPrior_def,
    div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos ha one_pos).ne',
    classOneSize_zeroParam, classOneSize_paramTwoOne]
  simpa using betaFoldedRatio_two_beta_one ha

/-- On `Fin 2` with `β = 1`, if `q < (1 / a + (a + 1) / 2) * p` and
`1 - q < (1 / a + (a + 1) / 2) * (1 - p)`, then `{zeroParam 2}` is a `1 / 2`-credible set and
the stratum posterior odds of `m₁ = 0` against `m₀ = 1` exceed `1` for every graph `G`. -/
theorem betaPrior_two_one_credibleSet_and_odds {p q : ℝ} (a : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (ha : 0 < a)
    (h1 : q < (1 / a + (a + 1) / 2) * p) (h2 : 1 - q < (1 / a + (a + 1) / 2) * (1 - p)) :
    IsCredibleSet p q (betaPrior 2 a 1) (1 / 2) (fun _ ↦ {zeroParam 2}) ∧
      ∀ G : SimpleGraph (Fin 2),
        (1 : ℝ) < posteriorOdds p q (betaPrior 2 a 1)
          (paramStratum 2 1) (paramStratum 2 0) G :=
  prior_two_credibleSet_and_odds hp hq (isPosPrior_betaPrior (by norm_num) ha one_pos)
    (betaPrior_two_one_ratio ha) h1 h2

/-! ### Section 4: Statement-Discrepancy Counterexamples -/

/-- Counterexample showing that the dense-phase credible-set coverage bound fails under the
reversed inequality `-log ρ(p, q) ≤ c` even for the uniform prior with `p ≠ q` and minimal-size
MAP credible set (`n = 2`, `p = 1 / 2`, `q = 1 / 4`, `r = 1 / 2`, `c = 10`, `g = 0`,
`γ = 1 / 2`). -/
theorem credibleSet_coverage_dense_counterexample_flipped_ineq :
    ∃ (n : ℕ) (p q r c g γ : ℝ) (θ : ParamSpace n)
      (D : SimpleGraph (Fin n) → Finset (ParamSpace n)),
      2 ≤ n ∧ p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧ r ∈ Set.Ioo 0 1 ∧
      0 ≤ g ∧ Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g ∧
      0 < γ ∧ γ < 1 ∧ IsCredibleSet p q (bernoulliPrior n r) γ D ∧
      -Real.log (bernoulliHellingerAffinity p q) ≤ c ∧
      (graphMeasure p q θ.1).real {G | θ ∈ D G} <
        1 - (2 * Real.sqrt 2 / (1 - γ)) * n * Real.exp (-(2 * c - g) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) := by
  let π := bernoulliPrior 2 (1 / 2)
  let D : SimpleGraph (Fin 2) → Finset (ParamSpace 2) :=
    fun G ↦ {posteriorMode 2 (1 / 2) (1 / 4) π G}
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hq : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hπ := isPosPrior_bernoulliPrior (n := 2) (by norm_num) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  refine ⟨2, 1 / 2, 1 / 4, 1 / 2, 10, 0, 1 / 2, zeroParam 2, D, le_rfl,
    hp, hq, by norm_num, ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num,
    by norm_num, by norm_num, ?_, neg_log_rho_half_quarter_le_10, ?_⟩
  · rw [isCredibleSet_iff]
    intro G
    have hu := posteriorMass_two_add hp hq hπ.isPrior G
    have h1 := posteriorMode_spec (1 / 2) (1 / 4) π G (zeroParam 2)
    have h2 := posteriorMode_spec (1 / 2) (1 / 4) π G paramTwoOne
    dsimp only [D]
    linarith
  · obtain ⟨_, hm1, hsing⟩ := n2_half_quarter_bot_vals
    have hmode_bot : posteriorMode 2 (1 / 2) (1 / 4) π (⊥ : SimpleGraph (Fin 2)) = paramTwoOne :=
      posteriorMode_eq_of_half_lt hp hq hπ.isPrior (by linarith)
    have hnot_mem : (⊥ : SimpleGraph (Fin 2)) ∈
        {G : SimpleGraph (Fin 2) | zeroParam 2 ∈ D G}ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, D, Finset.mem_singleton, hmode_bot]
      exact zeroParamTwo_ne_paramTwoOne
    have hprob := isProbabilityMeasure_graphMeasure
      (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) (zeroParam 2).1
    have hmono := measureReal_mono (Set.singleton_subset_iff.mpr hnot_mem)
      (measure_ne_top (graphMeasure (1 / 2) (1 / 4) (zeroParam 2).1) _)
    have hcompl_eq := probReal_compl_eq_one_sub
      (μ := graphMeasure (1 / 2) (1 / 4) (zeroParam 2).1)
      (DiscreteMeasurableSpace.forall_measurableSet
        {G : SimpleGraph (Fin 2) | zeroParam 2 ∈ D G})
    have h_rhs :
        (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) * (2 : ℕ) *
            Real.exp (-(2 * 10 - 0) * (2 : ℕ) / 4) *
            Real.exp ((2 : ℕ) * Real.exp (-10 * (2 : ℕ) / 2)) < 1 / 2 := by
      rw [show -(2 * (10 : ℝ) - 0) * (2 : ℕ) / 4 = -10 by norm_num,
        show -(10 : ℝ) * (2 : ℕ) / 2 = -10 by norm_num,
        show ((2 : ℕ) : ℝ) = 2 by norm_num,
        show 2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ)) * 2 * Real.exp (-10) *
          Real.exp (2 * Real.exp (-10)) =
          (16 * Real.sqrt 2 * Real.exp (-10) * Real.exp (2 * Real.exp (-10))) / 2 by ring]
      linarith [n2_flipped_exp_bound]
    linarith

private lemma n2_beta_dense_zero_lt_rhs (p q : ℝ) :
    (graphMeasure p q paramTwoOne.1).real
        {G | paramTwoOne ∈ (fun _ : SimpleGraph (Fin 2) ↦ ({zeroParam 2} : Finset (ParamSpace 2)))
          G} <
      1 - (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) * (2 : ℕ) *
        Real.exp (-(2 * 5 - (2 + 2 * Real.log 2)) * (2 : ℕ) / 4) *
        Real.exp ((2 : ℕ) * Real.exp (-5 * (2 : ℕ) / 2)) := by
  have hemp :
      {G : SimpleGraph (Fin 2) | paramTwoOne ∈ ({zeroParam 2} : Finset (ParamSpace 2))} = ∅ := by
    ext G
    simp [zeroParamTwo_ne_paramTwoOne.symm]
  rw [hemp, measureReal_empty]
  rw [show -(2 * (5 : ℝ) - (2 + 2 * Real.log 2)) * (2 : ℕ) / 4 = Real.log 2 + (-4) by
      norm_num; ring,
    Real.exp_add, Real.exp_log (by norm_num),
    show -(5 : ℝ) * (2 : ℕ) / 2 = -5 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) * 2 * (2 * Real.exp (-4)) *
      Real.exp (2 * Real.exp (-5)) =
      (32 * Real.sqrt 2 * Real.exp (-4) * Real.exp (2 * Real.exp (-5))) / 2 by ring]
  linarith [n2_beta_rhs_lt_one]

private lemma beta_symm_n2_credibleSet_witness (m : ℕ) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hp : (1 - 1 / (10 : ℝ) ^ m) ∈ Set.Ioo 0 1)
    (hq : (1 / (10 : ℝ) ^ m) ∈ Set.Ioo 0 1)
    (hcond1 : 1 / (10 : ℝ) ^ m < (a₀ + 1) / a₀ * (1 - 1 / (10 : ℝ) ^ m))
    (hcond2 : 1 - 1 / (10 : ℝ) ^ m < (a₀ + 1) / a₀ * (1 - (1 - 1 / (10 : ℝ) ^ m))) :
    IsCredibleSet (1 - 1 / (10 : ℝ) ^ m) (1 / (10 : ℝ) ^ m)
      (betaPrior 2 a₀ a₀) (1 / 2) (fun _ ↦ {zeroParam 2}) :=
  (betaPrior_two_credibleSet_and_odds a₀ hp hq ha₀ hcond1 hcond2).1

private lemma beta_one_n2_credibleSet_witness (m : ℕ) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hp : (1 - 1 / (10 : ℝ) ^ m) ∈ Set.Ioo 0 1)
    (hq : (1 / (10 : ℝ) ^ m) ∈ Set.Ioo 0 1)
    (hcond1 : 1 / (10 : ℝ) ^ m < (1 / a₀ + (a₀ + 1) / 2) * (1 - 1 / (10 : ℝ) ^ m))
    (hcond2 :
      1 - 1 / (10 : ℝ) ^ m < (1 / a₀ + (a₀ + 1) / 2) * (1 - (1 - 1 / (10 : ℝ) ^ m))) :
    IsCredibleSet (1 - 1 / (10 : ℝ) ^ m) (1 / (10 : ℝ) ^ m)
      (betaPrior 2 a₀ 1) (1 / 2) (fun _ ↦ {zeroParam 2}) :=
  (betaPrior_two_one_credibleSet_and_odds a₀ hp hq ha₀ hcond1 hcond2).1

/-- Counterexample showing that the Beta-Bernoulli dense-phase credible-set coverage bound fails
when `0 < α, β < 1` (`n = 2`, `p = 1 - 10^{-6}`, `q = 10^{-6}`, `α = β = 10^{-8}`, `c = 5`,
`γ = 1 / 2`). -/
theorem credibleSet_coverage_dense_beta_counterexample_of_lt_one :
    ∃ (n : ℕ) (p q α β c γ : ℝ) (θ : ParamSpace n)
      (D : SimpleGraph (Fin n) → Finset (ParamSpace n)),
      2 ≤ n ∧ p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ α + β - 2 ≤ n ∧
      0 < γ ∧ γ < 1 ∧ IsCredibleSet p q (betaPrior n α β) γ D ∧
      c ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      (graphMeasure p q θ.1).real {G | θ ∈ D G} <
        1 - (2 * Real.sqrt 2 / (1 - γ)) * n *
          Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) := by
  have hp : (1 - 1 / (10 : ℝ) ^ 6) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hq : (1 / (10 : ℝ) ^ 6) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  exact ⟨2, 1 - 1 / (10 : ℝ) ^ 6, 1 / (10 : ℝ) ^ 6, 1 / (10 : ℝ) ^ 8, 1 / (10 : ℝ) ^ 8, 5, 1 / 2,
    paramTwoOne, fun _ ↦ {zeroParam 2}, le_rfl, hp, hq, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    beta_symm_n2_credibleSet_witness 6 (1 / 10 ^ 8) (by norm_num) hp hq (by norm_num)
      (by norm_num),
    neg_log_rho_one_sub_1e6_ge_5, n2_beta_dense_zero_lt_rhs _ _⟩

/-- Counterexample showing that the Beta-Bernoulli dense-phase credible-set coverage bound fails
when `1 ≤ α, β` and `n < α + β - 2` (`n = 2`, `p = 1 - 10^{-6}`, `q = 10^{-6}`, `α = 10^8`,
`β = 1`, `c = 5`, `γ = 1 / 2`). -/
theorem credibleSet_coverage_dense_beta_counterexample_of_gt_n :
    ∃ (n : ℕ) (p q α β c γ : ℝ) (θ : ParamSpace n)
      (D : SimpleGraph (Fin n) → Finset (ParamSpace n)),
      2 ≤ n ∧ p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      1 ≤ α ∧ 1 ≤ β ∧ (n : ℝ) < α + β - 2 ∧
      0 < γ ∧ γ < 1 ∧ IsCredibleSet p q (betaPrior n α β) γ D ∧
      c ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      (graphMeasure p q θ.1).real {G | θ ∈ D G} <
        1 - (2 * Real.sqrt 2 / (1 - γ)) * n *
          Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) := by
  have hp : (1 - 1 / (10 : ℝ) ^ 6) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hq : (1 / (10 : ℝ) ^ 6) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  exact ⟨2, 1 - 1 / (10 : ℝ) ^ 6, 1 / (10 : ℝ) ^ 6, (10 : ℝ) ^ 8, 1, 5, 1 / 2, paramTwoOne,
    fun _ ↦ {zeroParam 2}, le_rfl, hp, hq, by norm_num, by norm_num, le_rfl, by norm_num,
    by norm_num, by norm_num,
    beta_one_n2_credibleSet_witness 6 ((10 : ℝ) ^ 8) (by norm_num) hp hq (by norm_num)
      (by norm_num),
    neg_log_rho_one_sub_1e6_ge_5, n2_beta_dense_zero_lt_rhs _ _⟩

private lemma neg_log_rho_one_sub_1e18_ge_18 :
    (36 : ℝ) / (2 : ℕ) ≤
      -Real.log (bernoulliHellingerAffinity (1 - 1 / (10 : ℝ) ^ 18) (1 / (10 : ℝ) ^ 18)) := by
  have hexp_lt : Real.exp ((18 : ℕ) : ℝ) < (2 * (1 / 10 ^ 9 : ℝ))⁻¹ := by
    have hpow := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num) : Real.exp 1 < 3)
      (Real.exp_pos 1).le (by norm_num : 18 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have h18 := neg_log_bernoulliHellingerAffinity_one_sub_ge (q₀ := 1 / (10 : ℝ) ^ 18)
    (u := 1 / 10 ^ 9) (N := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hexp_lt
  rw [show (36 : ℝ) / (2 : ℕ) = ((18 : ℕ) : ℝ) by norm_num]
  exact h18

private lemma n2_beta_enlarged_zero_lt_rhs (p q : ℝ) :
    (graphMeasure p q paramTwoOne.1).real
        {G | paramTwoOne ∈
          enlargeSet (Nat.ceil ((1 / 2 : ℝ) * (2 : ℕ)))
            ((fun _ : SimpleGraph (Fin 2) ↦ ({zeroParam 2} : Finset (ParamSpace 2))) G)} <
      1 - (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) * Real.exp
        (-((1 / 2 : ℝ) * (2 : ℕ) *
          (Real.log (1 / 2) + 36 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4)) := by
  have hne_zero : symmHammingDist paramTwoOne.1 (zeroParam 2).1 ≠ 0 := by
    have hmem : zeroParam 2 ∈ Finset.univ \ hammingBall 2 1 paramTwoOne := by
      rw [sdiff_hammingBall_one_paramTwoOne]
      exact Finset.mem_singleton_self _
    simpa [mem_hammingBall] using (Finset.mem_sdiff.mp hmem).2
  have hemp : {G : SimpleGraph (Fin 2) |
      paramTwoOne ∈ enlargeSet (Nat.ceil ((1 / 2 : ℝ) * (2 : ℕ)))
        ({zeroParam 2} : Finset (ParamSpace 2))} = ∅ := by
    ext G
    simp [mem_enlargeSet, hne_zero]
  rw [hemp, measureReal_empty]
  have hlog2_lt := log_two_lt_seven_tenths
  have hexp_neg198 : Real.exp (-(19 / 8 : ℝ)) < 1 / 10 := by
    have he_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h19 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : 19 ≠ 0)
    rw [← Real.exp_nat_mul] at h19
    have hpow : (10 : ℝ) ^ 8 < (Real.exp (19 / 8 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul]
      norm_num at h19 ⊢
      linarith
    have h10_lt : (10 : ℝ) < Real.exp (19 / 8 : ℝ) := by
      by_contra hle
      rw [not_lt] at hle
      linarith [pow_le_pow_left₀ (Real.exp_pos _).le hle 8]
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h10_lt
  have hexp_le : Real.exp (-((1 / 2 : ℝ) * (2 : ℕ) *
      (Real.log (1 / 2) + 36 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4)) ≤
      Real.exp (-(19 / 8 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [one_div, Real.log_inv]
    norm_num
    linarith
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h_mul : (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) * Real.exp (-((1 / 2 : ℝ) * (2 : ℕ) *
      (Real.log (1 / 2) + 36 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4)) <
      4 * (3 / 2) * (1 / 10) := by
    rw [show (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) = 4 * Real.sqrt 2 by ring]
    calc
      4 * Real.sqrt 2 * Real.exp (-((1 / 2 : ℝ) * (2 : ℕ) *
          (Real.log (1 / 2) + 36 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4))
          ≤ 4 * Real.sqrt 2 * Real.exp (-(19 / 8 : ℝ)) := by gcongr
      _ < 4 * (3 / 2) * Real.exp (-(19 / 8 : ℝ)) := by gcongr
      _ < 4 * (3 / 2) * (1 / 10) := by gcongr
  linarith [show (4 * (3 / 2 : ℝ) * (1 / 10) : ℝ) < 1 by norm_num]

/-- Counterexample showing that the Beta-Bernoulli enlarged credible-set coverage bound fails when
`0 < α, β < 1` (`n = 2`, `p = 1 - 10^{-18}`, `q = 10^{-18}`, `α = β = 10^{-20}`, `β₀ = 36`,
`γ = 1 / 2`). -/
theorem enlargedCredibleSet_coverage_beta_counterexample_of_lt_one :
    ∃ (n : ℕ) (p q α β β₀ γ : ℝ) (θ : ParamSpace n)
      (D : SimpleGraph (Fin n) → Finset (ParamSpace n)),
      2 ≤ n ∧ p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ α + β - 2 ≤ n ∧
      0 < γ ∧ γ < 1 ∧ IsCredibleSet p q (betaPrior n α β) γ D ∧
      β₀ / n ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} <
        1 - (2 * Real.sqrt 2 / (1 - γ)) * Real.exp
          (-(γ * n * (Real.log γ + β₀ / 2 - 1 - (2 + 2 * Real.log 2) / γ) / 4)) := by
  have hp : (1 - 1 / (10 : ℝ) ^ 18) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hq : (1 / (10 : ℝ) ^ 18) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  exact ⟨2, 1 - 1 / (10 : ℝ) ^ 18, 1 / (10 : ℝ) ^ 18, 1 / (10 : ℝ) ^ 20, 1 / (10 : ℝ) ^ 20,
    36, 1 / 2, paramTwoOne, fun _ ↦ {zeroParam 2}, le_rfl, hp, hq, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    beta_symm_n2_credibleSet_witness 18 (1 / 10 ^ 20) (by norm_num) hp hq (by norm_num)
      (by norm_num),
    neg_log_rho_one_sub_1e18_ge_18, n2_beta_enlarged_zero_lt_rhs _ _⟩

/-- Counterexample showing that the Beta-Bernoulli enlarged credible-set coverage bound fails when
`1 ≤ α, β` and `n < α + β - 2` (`n = 2`, `p = 1 - 10^{-18}`, `q = 10^{-18}`, `α = 10^{20}`,
`β = 1`, `β₀ = 36`, `γ = 1 / 2`). -/
theorem enlargedCredibleSet_coverage_beta_counterexample_of_gt_n :
    ∃ (n : ℕ) (p q α β β₀ γ : ℝ) (θ : ParamSpace n)
      (D : SimpleGraph (Fin n) → Finset (ParamSpace n)),
      2 ≤ n ∧ p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      1 ≤ α ∧ 1 ≤ β ∧ (n : ℝ) < α + β - 2 ∧
      0 < γ ∧ γ < 1 ∧ IsCredibleSet p q (betaPrior n α β) γ D ∧
      β₀ / n ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)} <
        1 - (2 * Real.sqrt 2 / (1 - γ)) * Real.exp
          (-(γ * n * (Real.log γ + β₀ / 2 - 1 - (2 + 2 * Real.log 2) / γ) / 4)) := by
  have hp : (1 - 1 / (10 : ℝ) ^ 18) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hq : (1 / (10 : ℝ) ^ 18) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  exact ⟨2, 1 - 1 / (10 : ℝ) ^ 18, 1 / (10 : ℝ) ^ 18, (10 : ℝ) ^ 20, 1, 36, 1 / 2, paramTwoOne,
    fun _ ↦ {zeroParam 2}, le_rfl, hp, hq, by norm_num, by norm_num, le_rfl, by norm_num,
    by norm_num, by norm_num,
    beta_one_n2_credibleSet_witness 18 ((10 : ℝ) ^ 20) (by norm_num) hp hq (by norm_num)
      (by norm_num),
    neg_log_rho_one_sub_1e18_ge_18, n2_beta_enlarged_zero_lt_rhs _ _⟩

end Papers.arxiv_2105_08478
