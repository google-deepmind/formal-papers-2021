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

public import Papers.arxiv_2105_08478.CredibleCoverage
public import Papers.arxiv_2105_08478.ExactRecovery
public import Papers.arxiv_2105_08478.Uncertainty

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Posterior-Odds Hypothesis Testing Between Class-Size Strata

Specializes the frequentist posterior-odds testing bounds from
`Papers.arxiv_2105_08478.Uncertainty` to hypothesis tests between community-size strata
$\Theta_{n, m_0}$ and $\Theta_{n, m_1}$ (as well as the complement alternative
$\Theta_n \setminus \Theta_{n, m_0}$, including the Erdős–Rényi null $m_0 = 0$) in the planted
bi-section stochastic block model (`arXiv:2105.08478v2`). Covers Type I error bounds in the
uniform sparse and repaired dense regimes across the folded Bernoulli, Beta-Bernoulli, and
uniform-on-class-size priors, Type II error and power complements, asymptotic testing consistency,
counterexamples to the two inherited dense-phase statement discrepancies, and a joint non-vacuity
witness on a non-trivial unequal-community model (`n = 5`), under standard Lean axioms.

## Main declarations

- **Type I error bounds between class-size strata (Corollary 6.2 after Theorem 6.1)**:
  - `posteriorOdds_paramStratum_uniform_le`, `posteriorOdds_paramStratum_compl_uniform_le`
  - `posteriorOdds_paramStratum_dense_le`, `posteriorOdds_paramStratum_compl_dense_le`
  - `posteriorOdds_paramStratum_dense_bernoulli_le`,
    `posteriorOdds_paramStratum_compl_dense_bernoulli_le`
  - `posteriorOdds_paramStratum_dense_beta_le`, `posteriorOdds_paramStratum_compl_dense_beta_le`
  - `posteriorOdds_paramStratum_dense_uniformSize_le`,
    `posteriorOdds_paramStratum_compl_dense_uniformSize_le`
- **Type II error, power, and asymptotic testing consistency**:
  - `posteriorOdds_paramStratum_lt_of_erase_le`,
    `posteriorOdds_paramStratum_compl_lt_of_erase_le`,
    `prob_gt_posteriorOdds_paramStratum_ge_of_erase_le`,
    `prob_gt_posteriorOdds_paramStratum_compl_ge_of_erase_le`
  - `posteriorOdds_paramStratum_lt_uniform_le`, `prob_gt_posteriorOdds_paramStratum_uniform_ge`
  - `posteriorOdds_paramStratum_lt_dense_le`, `prob_gt_posteriorOdds_paramStratum_dense_ge`
  - `tendsto_posteriorOdds_paramStratum_typeI_zero`,
    `tendsto_posteriorOdds_paramStratum_typeII_zero`,
    `tendsto_prob_gt_posteriorOdds_paramStratum_one`
- **Statement-discrepancy counterexamples**:
  - `posteriorOdds_paramStratum_dense_counterexample_flipped_ineq`
  - `posteriorOdds_paramStratum_dense_beta_counterexample_of_lt_one`
  - `posteriorOdds_paramStratum_dense_beta_counterexample_of_gt_n`
- **Joint intended-domain non-vacuity witness**:
  - `intended_domain_nonvacuity_witness`

## Source correspondence

- `withmorepriors.tex`, Section 6
  (`withmorepriors.tex:1299-1365`, and Corollary 6.2
  following Theorem 6.1), `arXiv:2105.08478v2`.

## Formalization Notes

- Dense-phase affinity inequality in Corollary 6.2 following Theorem 6.1
  (`withmorepriors.tex:1346-1358`, `arXiv:2105.08478v2`): the source writes
  `c \ge -\log \rho(p_n, q_n)`, under which the claimed
  posterior-odds bound fails even for the uniform prior
  (`posteriorOdds_paramStratum_dense_counterexample_flipped_ineq`). Under the repaired inequality
  `c \le -\log \rho(p_n, q_n)`, the corollary holds (`posteriorOdds_paramStratum_dense_le`).
- Beta-Bernoulli hyperparameter domain in Corollary 6.2 following Theorem 6.1
  (`withmorepriors.tex:1346-1358`, `arXiv:2105.08478v2`): the Beta specialization inherits
  `\alpha, \beta > 0` without `\alpha + \beta - 2 \le n`, whereas it fails both when
  `0 < \alpha, \beta < 1` (`posteriorOdds_paramStratum_dense_beta_counterexample_of_lt_one`) and
  `1 \le \alpha, \beta` with `n < \alpha + \beta - 2`
  (`posteriorOdds_paramStratum_dense_beta_counterexample_of_gt_n`), holding under `1 \le \alpha`,
  `1 \le \beta`, and `\alpha + \beta - 2 \le n` (`posteriorOdds_paramStratum_dense_beta_le`).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2105_08478

/-! ### Section 1: Posterior-Odds Type I Error Bounds Between Class Sizes -/

private lemma posteriorOdds_paramStratum_le_of_erase_le {n m₀ m₁ : ℕ} (hne : m₀ ≠ m₁)
    {p q : ℝ} {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPrior π) {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {a t : ℝ} (ht : 0 < t)
    (ha : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ a) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₁) G} ≤
      2 * a * (1 + 1 / t) :=
  posteriorOdds_tail_bound hp hq hπ θ (paramStratum n m₀) (paramStratum n m₁)
    (pairwiseDisjoint_paramStratum n (Set.mem_univ m₀) (Set.mem_univ m₁) hne)
    a t ht (integral_posteriorMass_paramStratum_ge_of_erase_le hp hq hπ hθ ha)

private lemma posteriorOdds_paramStratum_compl_le_of_erase_le {n m₀ : ℕ}
    {p q : ℝ} {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPrior π) {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {a t : ℝ} (ht : 0 < t)
    (ha : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ a) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₀)ᶜ G} ≤
      2 * a * (1 + 1 / t) :=
  posteriorOdds_tail_bound hp hq hπ θ (paramStratum n m₀) (paramStratum n m₀)ᶜ
    disjoint_compl_right a t ht
    (integral_posteriorMass_paramStratum_ge_of_erase_le hp hq hπ hθ ha)

/-- Frequentist Type I error bound for testing `H₀ : θ ∈ Θ_{n, m₀}` against
`H₁ : θ ∈ Θ_{n, m₁}` (`m₀ ≠ m₁`, including `m₀ = 0`) using posterior odds under the uniform
prior `bernoulliPrior n (1 / 2)` when `α * log n / n ≤ -log ρ(p, q)`. -/
theorem posteriorOdds_paramStratum_uniform_le {n : ℕ} (hn : 1 ≤ n) {m₀ m₁ : ℕ}
    (hne : m₀ ≠ m₁) {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {α t : ℝ} (ht : 0 < t)
    (hρ : α * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (bernoulliPrior n (1 / 2))
          (paramStratum n m₀) (paramStratum n m₁) G} ≤
      4 * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2)) * (1 + 1 / t) := by
  have hπ := (isPosPrior_bernoulliPrior hn (r := 1 / 2) ⟨by norm_num, by norm_num⟩).isPrior
  exact (posteriorOdds_paramStratum_le_of_erase_le hne hp hq hπ hθ ht
    (posterior_erase_uniform_le hn hp hq θ hρ)).trans_eq (by ring)

/-- Complement-alternative version of `posteriorOdds_paramStratum_uniform_le` for testing
`H₀ : θ ∈ Θ_{n, m₀}` against `H₁ : θ ∉ Θ_{n, m₀}` (including the Erdős–Rényi null `m₀ = 0`). -/
theorem posteriorOdds_paramStratum_compl_uniform_le {n : ℕ} (hn : 1 ≤ n) {m₀ : ℕ}
    {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {α t : ℝ} (ht : 0 < t)
    (hρ : α * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (bernoulliPrior n (1 / 2))
          (paramStratum n m₀) (paramStratum n m₀)ᶜ G} ≤
      4 * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2)) * (1 + 1 / t) := by
  have hπ := (isPosPrior_bernoulliPrior hn (r := 1 / 2) ⟨by norm_num, by norm_num⟩).isPrior
  exact (posteriorOdds_paramStratum_compl_le_of_erase_le hp hq hπ hθ ht
    (posterior_erase_uniform_le hn hp hq θ hρ)).trans_eq (by ring)

/-- Repaired dense-phase Type I error bound for testing `H₀ : θ ∈ Θ_{n, m₀}` against
`H₁ : θ ∈ Θ_{n, m₁}` (`m₀ ≠ m₁`, including `m₀ = 0`) using posterior odds under a positive prior
`π` satisfying `HasPriorSqrtRatioBound n π g`, assuming `c ≤ -log ρ(p, q)`. -/
theorem posteriorOdds_paramStratum_dense_le {n m₀ m₁ : ℕ} (hne : m₀ ≠ m₁)
    {p q : ℝ} {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {c g t : ℝ}
    (ht : 0 < t) (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : HasPriorSqrtRatioBound n π g) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₁) G} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) :=
  (posteriorOdds_paramStratum_le_of_erase_le hne hp hq hπ.isPrior hθ ht
    (posterior_erase_dense_le hp hq hπ θ hρ hg)).trans_eq (by ring)

/-- Complement-alternative version of `posteriorOdds_paramStratum_dense_le` for testing
`H₀ : θ ∈ Θ_{n, m₀}` against `H₁ : θ ∉ Θ_{n, m₀}` (including the Erdős–Rényi null `m₀ = 0`). -/
theorem posteriorOdds_paramStratum_compl_dense_le {n m₀ : ℕ}
    {p q : ℝ} {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {c g t : ℝ}
    (ht : 0 < t) (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : HasPriorSqrtRatioBound n π g) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₀)ᶜ G} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) :=
  (posteriorOdds_paramStratum_compl_le_of_erase_le hp hq hπ.isPrior hθ ht
    (posterior_erase_dense_le hp hq hπ θ hρ hg)).trans_eq (by ring)

/-- Dense-phase posterior-odds bound for `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∈ Θ_{n, m₁}` under
the folded Bernoulli(`r`) prior. -/
theorem posteriorOdds_paramStratum_dense_bernoulli_le {n : ℕ} (hn : 1 ≤ n) {m₀ m₁ : ℕ}
    (hne : m₀ ≠ m₁) {p q r : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hr : r ∈ Set.Ioo 0 1) {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {c g t : ℝ}
    (ht : 0 < t) (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (bernoulliPrior n r)
          (paramStratum n m₀) (paramStratum n m₁) G} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) :=
  posteriorOdds_paramStratum_dense_le hne hp hq (isPosPrior_bernoulliPrior hn hr) hθ ht hρ
    (hasPriorSqrtRatioBound_bernoulliPrior hr hg)

/-- Dense-phase posterior-odds bound for `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∉ Θ_{n, m₀}` under
the folded Bernoulli(`r`) prior. -/
theorem posteriorOdds_paramStratum_compl_dense_bernoulli_le {n : ℕ} (hn : 1 ≤ n) {m₀ : ℕ}
    {p q r : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {c g t : ℝ} (ht : 0 < t)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (bernoulliPrior n r)
          (paramStratum n m₀) (paramStratum n m₀)ᶜ G} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) :=
  posteriorOdds_paramStratum_compl_dense_le hp hq (isPosPrior_bernoulliPrior hn hr) hθ ht hρ
    (hasPriorSqrtRatioBound_bernoulliPrior hr hg)

/-- Repaired dense-phase posterior-odds bound for `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∈ Θ_{n, m₁}`
under the Beta-Bernoulli prior with `1 ≤ α`, `1 ≤ β`, and `α + β - 2 ≤ n`. -/
theorem posteriorOdds_paramStratum_dense_beta_le {n : ℕ} (hn : 1 ≤ n) {m₀ m₁ : ℕ}
    (hne : m₀ ≠ m₁) {p q α β : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α + β - 2 ≤ n)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {c t : ℝ} (ht : 0 < t)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (betaPrior n α β)
          (paramStratum n m₀) (paramStratum n m₁) G} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) :=
  posteriorOdds_paramStratum_dense_le hne hp hq
    (isPosPrior_betaPrior hn (by linarith) (by linarith)) hθ ht hρ
    (hasPriorSqrtRatioBound_betaPrior hα hβ hαβ)

/-- Repaired dense-phase posterior-odds bound for `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∉ Θ_{n, m₀}`
under the Beta-Bernoulli prior with `1 ≤ α`, `1 ≤ β`, and `α + β - 2 ≤ n`. -/
theorem posteriorOdds_paramStratum_compl_dense_beta_le {n : ℕ} (hn : 1 ≤ n) {m₀ : ℕ}
    {p q α β : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α + β - 2 ≤ n)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {c t : ℝ} (ht : 0 < t)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (betaPrior n α β)
          (paramStratum n m₀) (paramStratum n m₀)ᶜ G} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) :=
  posteriorOdds_paramStratum_compl_dense_le hp hq
    (isPosPrior_betaPrior hn (by linarith) (by linarith)) hθ ht hρ
    (hasPriorSqrtRatioBound_betaPrior hα hβ hαβ)

/-- Dense-phase posterior-odds bound for `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∈ Θ_{n, m₁}` under
the uniform-on-class-size prior. -/
theorem posteriorOdds_paramStratum_dense_uniformSize_le {n m₀ m₁ : ℕ} (hne : m₀ ≠ m₁)
    {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {c t : ℝ} (ht : 0 < t)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (uniformSizePrior n)
          (paramStratum n m₀) (paramStratum n m₁) G} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - (1 + Real.log 2)) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) :=
  posteriorOdds_paramStratum_dense_le hne hp hq (isPosPrior_uniformSizePrior n) hθ ht hρ
    (hasPriorSqrtRatioBound_uniformSizePrior n)

/-- Dense-phase posterior-odds bound for `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∉ Θ_{n, m₀}` under
the uniform-on-class-size prior. -/
theorem posteriorOdds_paramStratum_compl_dense_uniformSize_le {n m₀ : ℕ}
    {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₀) {c t : ℝ} (ht : 0 < t)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (uniformSizePrior n)
          (paramStratum n m₀) (paramStratum n m₀)ᶜ G} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - (1 + Real.log 2)) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) :=
  posteriorOdds_paramStratum_compl_dense_le hp hq (isPosPrior_uniformSizePrior n) hθ ht hρ
    (hasPriorSqrtRatioBound_uniformSizePrior n)

/-! ### Section 2: Type II Error, Power, and Asymptotic Testing Consistency -/

/-- General Type II error upper bound for testing `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∈ Θ_{n, m₁}`
(`m₀ ≤ n / 2`, `m₀ ≠ m₁`) when `θ ∈ Θ_{n, m₁}` under a strictly positive prior `π`. -/
theorem posteriorOdds_paramStratum_lt_of_erase_le {n m₀ m₁ : ℕ} (hm₀ : m₀ ≤ n / 2)
    (hne : m₀ ≠ m₁) {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₁) {b t : ℝ} (ht : 0 < t)
    (hb : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ b) :
    (graphMeasure p q θ.1).real
        {G | posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₁) G < t} ≤
      2 * b * (1 + t) :=
  posteriorOdds_lt_tail_bound hp hq hπ θ (paramStratum n m₀) (paramStratum n m₁)
    (Finset.card_pos.mp (card_paramStratum_pos hm₀))
    (pairwiseDisjoint_paramStratum n (Set.mem_univ m₀) (Set.mem_univ m₁) hne)
    b t ht (integral_posteriorMass_paramStratum_ge_of_erase_le hp hq hπ.isPrior hθ hb)

/-- General Type II error upper bound for testing `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∉ Θ_{n, m₀}`
(`m₀ ≤ n / 2`) when `θ ∉ Θ_{n, m₀}` under a strictly positive prior `π`. -/
theorem posteriorOdds_paramStratum_compl_lt_of_erase_le {n m₀ : ℕ} (hm₀ : m₀ ≤ n / 2)
    {p q : ℝ} {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) {θ : ParamSpace n} (hθ : θ ∉ paramStratum n m₀) {b t : ℝ} (ht : 0 < t)
    (hb : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ b) :
    (graphMeasure p q θ.1).real
        {G | posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₀)ᶜ G < t} ≤
      2 * b * (1 + t) :=
  posteriorOdds_lt_tail_bound hp hq hπ θ (paramStratum n m₀) (paramStratum n m₀)ᶜ
    (Finset.card_pos.mp (card_paramStratum_pos hm₀)) disjoint_compl_right b t ht
    ((integral_posteriorMass_singleton_ge_of_erase_le hp hq hπ.isPrior θ hb).trans
      (integral_posteriorMass_mono (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq)
        hπ.isPrior (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hθ)) θ.1))

/-- General power lower bound for testing `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∈ Θ_{n, m₁}`
(`m₀ ≤ n / 2`, `m₀ ≠ m₁`) when `θ ∈ Θ_{n, m₁}` under a strictly positive prior `π`. -/
theorem prob_gt_posteriorOdds_paramStratum_ge_of_erase_le {n m₀ m₁ : ℕ} (hm₀ : m₀ ≤ n / 2)
    (hne : m₀ ≠ m₁) {p q : ℝ} {π : ParamSpace n → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₁) {b t : ℝ} (ht : 0 < t)
    (hb : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ b) :
    1 - 2 * b * (1 + t) ≤
      (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₁) G} :=
  prob_gt_posteriorOdds_ge hp hq hπ θ (paramStratum n m₀) (paramStratum n m₁)
    (Finset.card_pos.mp (card_paramStratum_pos hm₀))
    (pairwiseDisjoint_paramStratum n (Set.mem_univ m₀) (Set.mem_univ m₁) hne)
    b t ht (integral_posteriorMass_paramStratum_ge_of_erase_le hp hq hπ.isPrior hθ hb)

/-- General power lower bound for testing `H₀ : θ ∈ Θ_{n, m₀}` vs `H₁ : θ ∉ Θ_{n, m₀}`
(`m₀ ≤ n / 2`) when `θ ∉ Θ_{n, m₀}` under a strictly positive prior `π`. -/
theorem prob_gt_posteriorOdds_paramStratum_compl_ge_of_erase_le {n m₀ : ℕ} (hm₀ : m₀ ≤ n / 2)
    {p q : ℝ} {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) {θ : ParamSpace n} (hθ : θ ∉ paramStratum n m₀) {b t : ℝ} (ht : 0 < t)
    (hb : ∫ G, posteriorMass p q π (Finset.univ.erase θ) G ∂(graphMeasure p q θ.1) ≤ b) :
    1 - 2 * b * (1 + t) ≤
      (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₀)ᶜ G} :=
  prob_gt_posteriorOdds_ge hp hq hπ θ (paramStratum n m₀) (paramStratum n m₀)ᶜ
    (Finset.card_pos.mp (card_paramStratum_pos hm₀)) disjoint_compl_right b t ht
    ((integral_posteriorMass_singleton_ge_of_erase_le hp hq hπ.isPrior θ hb).trans
      (integral_posteriorMass_mono (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq)
        hπ.isPrior (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hθ)) θ.1))

/-- Type II error upper bound under the uniform prior `bernoulliPrior n (1 / 2)` when
`θ ∈ Θ_{n, m₁}` (`m₀ ≤ n / 2`, `m₀ ≠ m₁`). -/
theorem posteriorOdds_paramStratum_lt_uniform_le {n : ℕ} (hn : 1 ≤ n) {m₀ m₁ : ℕ}
    (hm₀ : m₀ ≤ n / 2) (hne : m₀ ≠ m₁) {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₁) {α t : ℝ} (ht : 0 < t)
    (hρ : α * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    (graphMeasure p q θ.1).real
        {G | posteriorOdds p q (bernoulliPrior n (1 / 2))
          (paramStratum n m₀) (paramStratum n m₁) G < t} ≤
      4 * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2)) * (1 + t) := by
  have hπ := isPosPrior_bernoulliPrior hn (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact (posteriorOdds_paramStratum_lt_of_erase_le hm₀ hne hp hq hπ hθ ht
    (posterior_erase_uniform_le hn hp hq θ hρ)).trans_eq (by ring)

/-- Power lower bound under the uniform prior `bernoulliPrior n (1 / 2)` when
`θ ∈ Θ_{n, m₁}` (`m₀ ≤ n / 2`, `m₀ ≠ m₁`). -/
theorem prob_gt_posteriorOdds_paramStratum_uniform_ge {n : ℕ} (hn : 1 ≤ n) {m₀ m₁ : ℕ}
    (hm₀ : m₀ ≤ n / 2) (hne : m₀ ≠ m₁) {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₁) {α t : ℝ} (ht : 0 < t)
    (hρ : α * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity p q)) :
    1 - 4 * (n : ℝ) ^ (1 - α / 2) * Real.exp ((n : ℝ) ^ (1 - α / 2)) * (1 + t) ≤
      (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q (bernoulliPrior n (1 / 2))
          (paramStratum n m₀) (paramStratum n m₁) G} := by
  have hπ := isPosPrior_bernoulliPrior hn (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hge := prob_gt_posteriorOdds_paramStratum_ge_of_erase_le hm₀ hne hp hq hπ hθ ht
    (posterior_erase_uniform_le hn hp hq θ hρ)
  linarith

/-- Repaired dense-phase Type II error bound under a positive prior `π` satisfying
`HasPriorSqrtRatioBound n π g` when `θ ∈ Θ_{n, m₁}` (`m₀ ≤ n / 2`, `m₀ ≠ m₁`). -/
theorem posteriorOdds_paramStratum_lt_dense_le {n m₀ m₁ : ℕ} (hm₀ : m₀ ≤ n / 2) (hne : m₀ ≠ m₁)
    {p q : ℝ} {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hπ : IsPosPrior π) {θ : ParamSpace n} (hθ : θ ∈ paramStratum n m₁) {c g t : ℝ}
    (ht : 0 < t) (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q))
    (hg : HasPriorSqrtRatioBound n π g) :
    (graphMeasure p q θ.1).real
        {G | posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₁) G < t} ≤
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + t) :=
  (posteriorOdds_paramStratum_lt_of_erase_le hm₀ hne hp hq hπ hθ ht
    (posterior_erase_dense_le hp hq hπ θ hρ hg)).trans_eq (by ring)

/-- Repaired dense-phase power lower bound under a positive prior `π` satisfying
`HasPriorSqrtRatioBound n π g` when `θ ∈ Θ_{n, m₁}` (`m₀ ≤ n / 2`, `m₀ ≠ m₁`). -/
theorem prob_gt_posteriorOdds_paramStratum_dense_ge {n m₀ m₁ : ℕ} (hm₀ : m₀ ≤ n / 2)
    (hne : m₀ ≠ m₁) {p q : ℝ} {π : ParamSpace n → ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) (hπ : IsPosPrior π) {θ : ParamSpace n}
    (hθ : θ ∈ paramStratum n m₁) {c g t : ℝ} (ht : 0 < t)
    (hρ : c ≤ -Real.log (bernoulliHellingerAffinity p q)) (hg : HasPriorSqrtRatioBound n π g) :
    1 - 4 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
        Real.exp (n * Real.exp (-c * n / 2)) * (1 + t) ≤
      (graphMeasure p q θ.1).real
        {G | t < posteriorOdds p q π (paramStratum n m₀) (paramStratum n m₁) G} := by
  have hge := prob_gt_posteriorOdds_paramStratum_ge_of_erase_le hm₀ hne hp hq hπ hθ ht
    (posterior_erase_dense_le hp hq hπ θ hρ hg)
  linarith

/-- Asymptotic Type I error consistency: whenever expected posterior mass outside `{θ n}` tends
to `0` and the test thresholds `t n` stay bounded below by `t₀ > 0`, the Type I error probability
for testing `H₀ : θ ∈ Θ_{n, m₀ n}` against `H₁ : θ ∈ Θ_{n, m₁ n}` tends to `0`. -/
theorem tendsto_posteriorOdds_paramStratum_typeI_zero {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPrior (π n))
    {m₀ m₁ : ℕ → ℕ} (hne : ∀ᶠ n in atTop, m₀ n ≠ m₁ n)
    {θ : ∀ n, ParamSpace n} (hθ : ∀ᶠ n in atTop, θ n ∈ paramStratum n (m₀ n))
    {t : ℕ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ht : ∀ᶠ n in atTop, t₀ ≤ t n)
    (htend : Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (graphMeasure (p n) (q n) (θ n).1).real
        {G | t n < posteriorOdds (p n) (q n) (π n)
          (paramStratum n (m₀ n)) (paramStratum n (m₁ n)) G})
      atTop (𝓝 0) := by
  have hup : Tendsto
      (fun n ↦ 2 * (∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1)) * (1 + 1 / t₀))
      atTop (𝓝 0) := by
    simpa using (htend.const_mul 2).mul_const (1 + 1 / t₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hπ, hne, hθ, ht] with n hπn hnen hθn htn
  have htn_pos : 0 < t n := lt_of_lt_of_le ht₀ htn
  have h1 := posteriorOdds_paramStratum_le_of_erase_le hnen (hp n) (hq n) hπn hθn htn_pos le_rfl
  have ha_nonneg : 0 ≤ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
      ∂(graphMeasure (p n) (q n) (θ n).1) :=
    integral_posteriorMass_nonneg (Set.Ioo_subset_Icc_self (hp n))
      (Set.Ioo_subset_Icc_self (hq n)) hπn _ _
  have hinv : 1 + 1 / t n ≤ 1 + 1 / t₀ := by gcongr
  exact h1.trans (mul_le_mul_of_nonneg_left hinv (by positivity))

/-- Asymptotic Type II error consistency: whenever expected posterior mass outside `{θ n}` tends
to `0` and the test thresholds satisfy `0 < t n ≤ T`, the Type II error probability for testing
`H₀ : θ ∈ Θ_{n, m₀ n}` against `H₁ : θ ∈ Θ_{n, m₁ n}` (`θ n ∈ Θ_{n, m₁ n}`) tends to `0`. -/
theorem tendsto_posteriorOdds_paramStratum_typeII_zero {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    {m₀ m₁ : ℕ → ℕ} (hm₀ : ∀ᶠ n in atTop, m₀ n ≤ n / 2) (hne : ∀ᶠ n in atTop, m₀ n ≠ m₁ n)
    {θ : ∀ n, ParamSpace n} (hθ : ∀ᶠ n in atTop, θ n ∈ paramStratum n (m₁ n))
    {t : ℕ → ℝ} {T : ℝ} (ht_pos : ∀ᶠ n in atTop, 0 < t n) (ht_le : ∀ᶠ n in atTop, t n ≤ T)
    (htend : Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (graphMeasure (p n) (q n) (θ n).1).real
        {G | posteriorOdds (p n) (q n) (π n)
          (paramStratum n (m₀ n)) (paramStratum n (m₁ n)) G < t n})
      atTop (𝓝 0) := by
  have hup : Tendsto
      (fun n ↦ 2 * (∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1)) * (1 + T))
      atTop (𝓝 0) := by
    simpa using (htend.const_mul 2).mul_const (1 + T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hπ, hm₀, hne, hθ, ht_pos, ht_le] with n hπn hm₀n hnen hθn htp htl
  have h1 := posteriorOdds_paramStratum_lt_of_erase_le hm₀n hnen (hp n) (hq n) hπn hθn htp le_rfl
  have ha_nonneg : 0 ≤ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
      ∂(graphMeasure (p n) (q n) (θ n).1) :=
    integral_posteriorMass_nonneg (Set.Ioo_subset_Icc_self (hp n))
      (Set.Ioo_subset_Icc_self (hq n)) hπn.isPrior _ _
  have hmul : 1 + t n ≤ 1 + T := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hmul (by positivity))

/-- Asymptotic power consistency: under the hypotheses of
`tendsto_posteriorOdds_paramStratum_typeII_zero`, the power tends to `1`. -/
theorem tendsto_prob_gt_posteriorOdds_paramStratum_one {p q : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Ioo 0 1) (hq : ∀ n, q n ∈ Set.Ioo 0 1)
    {π : ∀ n, ParamSpace n → ℝ} (hπ : ∀ᶠ n in atTop, IsPosPrior (π n))
    {m₀ m₁ : ℕ → ℕ} (hm₀ : ∀ᶠ n in atTop, m₀ n ≤ n / 2) (hne : ∀ᶠ n in atTop, m₀ n ≠ m₁ n)
    {θ : ∀ n, ParamSpace n} (hθ : ∀ᶠ n in atTop, θ n ∈ paramStratum n (m₁ n))
    {t : ℕ → ℝ} {T : ℝ} (ht_pos : ∀ᶠ n in atTop, 0 < t n) (ht_le : ∀ᶠ n in atTop, t n ≤ T)
    (htend : Tendsto
      (fun n ↦ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1))
      atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (graphMeasure (p n) (q n) (θ n).1).real
        {G | t n < posteriorOdds (p n) (q n) (π n)
          (paramStratum n (m₀ n)) (paramStratum n (m₁ n)) G})
      atTop (𝓝 1) := by
  have hlow : Tendsto
      (fun n ↦ 1 - 2 * (∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1)) * (1 + T))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((htend.const_mul 2).mul_const (1 + T))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hπ, hm₀, hne, hθ, ht_pos, ht_le] with n hπn hm₀n hnen hθn htp htl
    have h1 := prob_gt_posteriorOdds_paramStratum_ge_of_erase_le hm₀n hnen
      (hp n) (hq n) hπn hθn htp le_rfl
    have ha_nonneg : 0 ≤ ∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
        ∂(graphMeasure (p n) (q n) (θ n).1) :=
      integral_posteriorMass_nonneg (Set.Ioo_subset_Icc_self (hp n))
        (Set.Ioo_subset_Icc_self (hq n)) hπn.isPrior _ _
    have hbd : 2 * (∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
          ∂(graphMeasure (p n) (q n) (θ n).1)) * (1 + t n) ≤
        2 * (∫ G, posteriorMass (p n) (q n) (π n) (Finset.univ.erase (θ n)) G
          ∂(graphMeasure (p n) (q n) (θ n).1)) * (1 + T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · exact Eventually.of_forall fun n ↦ by
      have := isProbabilityMeasure_graphMeasure
        (Set.Ioo_subset_Icc_self (hp n)) (Set.Ioo_subset_Icc_self (hq n)) (θ n).1
      exact measureReal_le_one

/-! ### Section 3: Statement-Discrepancy Counterexamples -/

/-- Counterexample showing that the dense-phase posterior-odds Type I error bound fails under the
reversed inequality `-log ρ(p, q) ≤ c` even for the uniform prior with `p ≠ q`
(`n = 2`, `m₀ = 0`, `m₁ = 1`, `p = 1/2`, `q = 1/4`, `r = 1/2`, `c = 10`, `g = 0`, `t = 1`). -/
theorem posteriorOdds_paramStratum_dense_counterexample_flipped_ineq :
    ∃ (n m₀ m₁ : ℕ) (p q r c g t : ℝ) (θ : ParamSpace n),
      2 ≤ n ∧ m₀ ≤ n / 2 ∧ m₁ ≤ n / 2 ∧ m₀ ≠ m₁ ∧ θ ∈ paramStratum n m₀ ∧
      p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧ r ∈ Set.Ioo 0 1 ∧
      0 ≤ g ∧ Real.log (max (r / (1 - r)) ((1 - r) / r)) ≤ g ∧ 0 < t ∧
      -Real.log (bernoulliHellingerAffinity p q) ≤ c ∧
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - g) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) <
        (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (bernoulliPrior n r)
            (paramStratum n m₀) (paramStratum n m₁) G} := by
  let π := bernoulliPrior 2 (1 / 2)
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hq : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨2, 0, 1, 1 / 2, 1 / 4, 1 / 2, 10, 0, 1, zeroParam 2, le_rfl,
    by norm_num, by norm_num, by norm_num, mem_paramStratum.mpr (classOneSize_zeroParam 2),
    hp, hq, by norm_num, ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num, by norm_num,
    neg_log_rho_half_quarter_le_10, ?_⟩
  obtain ⟨hm0, hm1, hsing⟩ := n2_half_quarter_bot_vals
  have hbot_mem : (⊥ : SimpleGraph (Fin 2)) ∈
      {G | (1 : ℝ) < posteriorOdds (1 / 2) (1 / 4) π
        (paramStratum 2 0) (paramStratum 2 1) G} := by
    rw [Set.mem_ofPred_eq, posteriorOdds_def, paramStratum_zero, paramStratum_two_one]
    dsimp only [π]
    rw [hm0, hm1]
    norm_num
  have hprob := isProbabilityMeasure_graphMeasure
    (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) (zeroParam 2).1
  have hmono := measureReal_mono (Set.singleton_subset_iff.mpr hbot_mem)
    (measure_ne_top (graphMeasure (1 / 2) (1 / 4) (zeroParam 2).1) _)
  have h_rhs :
      4 * Real.sqrt 2 * (2 : ℕ) * Real.exp (-(2 * 10 - 0) * (2 : ℕ) / 4) *
          Real.exp ((2 : ℕ) * Real.exp (-10 * (2 : ℕ) / 2)) * (1 + 1 / (1 : ℝ)) < 1 / 2 := by
    rw [show -(2 * (10 : ℝ) - 0) * (2 : ℕ) / 4 = -10 by norm_num,
      show -(10 : ℝ) * (2 : ℕ) / 2 = -10 by norm_num,
      show ((2 : ℕ) : ℝ) = 2 by norm_num,
      show 4 * Real.sqrt 2 * 2 * Real.exp (-10) *
        Real.exp (2 * Real.exp (-10)) * (1 + 1 / (1 : ℝ)) =
        16 * Real.sqrt 2 * Real.exp (-10) * Real.exp (2 * Real.exp (-10)) by ring]
    exact n2_flipped_exp_bound
  linarith

private lemma n2_beta_odds_counterexample_ineq {p q : ℝ} {π : ParamSpace 2 → ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hodds : ∀ G : SimpleGraph (Fin 2),
      (1 : ℝ) < posteriorOdds p q π (paramStratum 2 1) (paramStratum 2 0) G) :
    4 * Real.sqrt 2 * (2 : ℕ) *
        Real.exp (-(2 * 5 - (2 + 2 * Real.log 2)) * (2 : ℕ) / 4) *
        Real.exp ((2 : ℕ) * Real.exp (-5 * (2 : ℕ) / 2)) * (1 + 1 / (1 : ℝ)) <
      (graphMeasure p q paramTwoOne.1).real
        {G | (1 : ℝ) < posteriorOdds p q π (paramStratum 2 1) (paramStratum 2 0) G} := by
  have huniv :
      {G : SimpleGraph (Fin 2) | (1 : ℝ) <
        posteriorOdds p q π (paramStratum 2 1) (paramStratum 2 0) G} = Set.univ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hodds G
  have hprob := isProbabilityMeasure_graphMeasure
    (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq) paramTwoOne.1
  rw [huniv, probReal_univ,
    show -(2 * (5 : ℝ) - (2 + 2 * Real.log 2)) * (2 : ℕ) / 4 = Real.log 2 + (-4) by
      norm_num; ring,
    Real.exp_add, Real.exp_log (by norm_num),
    show -(5 : ℝ) * (2 : ℕ) / 2 = -5 by norm_num,
    show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show 4 * Real.sqrt 2 * 2 * (2 * Real.exp (-4)) * Real.exp (2 * Real.exp (-5)) *
        (1 + 1 / (1 : ℝ)) =
      32 * Real.sqrt 2 * Real.exp (-4) * Real.exp (2 * Real.exp (-5)) by ring]
  exact n2_beta_rhs_lt_one

/-- Counterexample showing that the Beta-Bernoulli dense-phase posterior-odds bound fails when
`0 < α, β < 1` (`n = 2`, `m₀ = 1`, `m₁ = 0`, `p = 1 - 10^{-6}`, `q = 10^{-6}`,
`α = β = 10^{-8}`, `c = 5`, `t = 1`). -/
theorem posteriorOdds_paramStratum_dense_beta_counterexample_of_lt_one :
    ∃ (n m₀ m₁ : ℕ) (p q α β c t : ℝ) (θ : ParamSpace n),
      2 ≤ n ∧ m₀ ≤ n / 2 ∧ m₁ ≤ n / 2 ∧ m₀ ≠ m₁ ∧ θ ∈ paramStratum n m₀ ∧
      p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ α + β - 2 ≤ n ∧ 0 < t ∧
      c ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) <
        (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (betaPrior n α β)
            (paramStratum n m₀) (paramStratum n m₁) G} := by
  let q₀ : ℝ := 1 / (10 : ℝ) ^ 6
  let p₀ : ℝ := 1 - q₀
  let a₀ : ℝ := 1 / (10 : ℝ) ^ 8
  have hp : p₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩
  have hq : q₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [q₀], by norm_num [q₀]⟩
  have hodds := (betaPrior_two_credibleSet_and_odds a₀ hp hq (by norm_num [a₀])
    (by norm_num [p₀, q₀, a₀]) (by norm_num [p₀, q₀, a₀])).2
  exact ⟨2, 1, 0, p₀, q₀, a₀, a₀, 5, 1, paramTwoOne, le_rfl,
    by norm_num, by norm_num, by norm_num,
    mem_paramStratum.mpr classOneSize_paramTwoOne, hp, hq,
    by norm_num [p₀, q₀], by norm_num [a₀], by norm_num [a₀], by norm_num [a₀],
    by norm_num [a₀], by norm_num [a₀], by norm_num, neg_log_rho_one_sub_1e6_ge_5,
    n2_beta_odds_counterexample_ineq hp hq hodds⟩

/-- Counterexample showing that the Beta-Bernoulli dense-phase posterior-odds bound fails when
`1 ≤ α, β` and `n < α + β - 2` (`n = 2`, `m₀ = 1`, `m₁ = 0`, `p = 1 - 10^{-6}`, `q = 10^{-6}`,
`α = 10^8`, `β = 1`, `c = 5`, `t = 1`). -/
theorem posteriorOdds_paramStratum_dense_beta_counterexample_of_gt_n :
    ∃ (n m₀ m₁ : ℕ) (p q α β c t : ℝ) (θ : ParamSpace n),
      2 ≤ n ∧ m₀ ≤ n / 2 ∧ m₁ ≤ n / 2 ∧ m₀ ≠ m₁ ∧ θ ∈ paramStratum n m₀ ∧
      p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      1 ≤ α ∧ 1 ≤ β ∧ (n : ℝ) < α + β - 2 ∧ 0 < t ∧
      c ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      4 * Real.sqrt 2 * n * Real.exp (-(2 * c - (2 + 2 * Real.log 2)) * n / 4) *
          Real.exp (n * Real.exp (-c * n / 2)) * (1 + 1 / t) <
        (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (betaPrior n α β)
            (paramStratum n m₀) (paramStratum n m₁) G} := by
  let q₀ : ℝ := 1 / (10 : ℝ) ^ 6
  let p₀ : ℝ := 1 - q₀
  let a₀ : ℝ := (10 : ℝ) ^ 8
  have hp : p₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩
  have hq : q₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [q₀], by norm_num [q₀]⟩
  have hodds := (betaPrior_two_one_credibleSet_and_odds a₀ hp hq (by norm_num [a₀])
    (by norm_num [p₀, q₀, a₀]) (by norm_num [p₀, q₀, a₀])).2
  exact ⟨2, 1, 0, p₀, q₀, a₀, 1, 5, 1, paramTwoOne, le_rfl,
    by norm_num, by norm_num, by norm_num,
    mem_paramStratum.mpr classOneSize_paramTwoOne, hp, hq,
    by norm_num [p₀, q₀], by norm_num [a₀], le_rfl, by norm_num [a₀],
    by norm_num, neg_log_rho_one_sub_1e6_ge_5,
    n2_beta_odds_counterexample_ineq hp hq hodds⟩

/-! ### Section 4: Joint Intended-Domain Non-Vacuity Witness -/

private lemma n5_dense_bound_lt_three_fourths {g : ℝ} (hg : g ≤ 2 + 2 * Real.log 2) :
    4 * Real.sqrt 2 * (5 : ℕ) * Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) *
        Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) * (1 + 1 / (1 : ℝ)) <
      3 / 4 := by
  have hlog2_lt := log_two_lt_seven_tenths
  have hexp_neg8 : Real.exp (-8) ≤ 1 / 256 := (exp_neg_le_inv_two_pow 8).trans (by norm_num)
  have hexp_main : Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) ≤ Real.exp (-8) := by
    refine Real.exp_le_exp.mpr ?_
    norm_num
    linarith
  have hexp_inner : (5 : ℝ) * Real.exp (-5 * (5 : ℕ) / 2) ≤ 1 := by
    have hle : Real.exp (-5 * (5 : ℕ) / 2) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by norm_num)
    linarith [hle, hexp_neg8]
  have hexp_tail : Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) ≤ 3 := by
    have hle : Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) ≤ Real.exp 1 := by
      refine Real.exp_le_exp.mpr ?_
      norm_num at hexp_inner ⊢
      exact hexp_inner
    exact hle.trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h_prod :
      4 * Real.sqrt 2 * (5 : ℕ) * Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) *
          Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) * (1 + 1 / (1 : ℝ)) <
        4 * (3 / 2) * 5 * (1 / 256) * 3 * 2 := by
    have hexp_pos1 : 0 < Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) := Real.exp_pos _
    have hexp_pos2 : 0 < Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) := Real.exp_pos _
    calc
      4 * Real.sqrt 2 * (5 : ℕ) * Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) *
            Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) * (1 + 1 / (1 : ℝ))
          = 4 * Real.sqrt 2 * 5 * Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) *
              Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) * 2 := by norm_num
      _ < 4 * (3 / 2) * 5 * Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) *
            Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) * 2 := by gcongr
      _ ≤ 4 * (3 / 2) * 5 * Real.exp (-8) *
            Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) * 2 := by gcongr
      _ ≤ 4 * (3 / 2) * 5 * (1 / 256) *
            Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) * 2 := by gcongr
      _ ≤ 4 * (3 / 2) * 5 * (1 / 256) * 3 * 2 := by gcongr
  linarith [show (4 * (3 / 2 : ℝ) * 5 * (1 / 256) * 3 * 2 : ℝ) < 3 / 4 by norm_num]

private lemma n5_dense_coverage_ge_half {g : ℝ} (hg : g ≤ 2 + 2 * Real.log 2) :
    (1 / 2 : ℝ) ≤
      1 - (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) * (5 : ℕ) *
        Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) *
        Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) := by
  have hbd := n5_dense_bound_lt_three_fourths hg
  have heq : (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) * (5 : ℕ) *
        Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) *
        Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) =
      (4 * Real.sqrt 2 * (5 : ℕ) * Real.exp (-(2 * 5 - g) * (5 : ℕ) / 4) *
        Real.exp ((5 : ℕ) * Real.exp (-5 * (5 : ℕ) / 2)) * (1 + 1 / (1 : ℝ))) / 2 := by
    ring
  linarith

/-- Non-degenerate intended-domain sanity and joint-non-vacuity witness on an unequal-community
planted bi-section model (`n = 5`, `m₀ = 2` vs `m₁ = 0`, `p = 1 - 10^{-6}`, `q = 10^{-6}`):
simultaneously instantiates the uniform sparse, dense (across folded Bernoulli, Beta-Bernoulli,
and uniform-on-class-size priors), enlarged credible-set, and posterior-odds bounds with strictly
non-trivial coverage (`> 0`) and Type I error (`< 1`) bounds. -/
theorem intended_domain_nonvacuity_witness :
    ∃ (n m₀ m₁ : ℕ) (p q c γ t α β₀ : ℝ) (θ : ParamSpace n),
      3 ≤ n ∧ m₀ ≠ 0 ∧ m₀ ≤ n / 2 ∧ m₁ ≤ n / 2 ∧ m₀ ≠ m₁ ∧
      θ ∈ paramStratum n m₀ ∧
      p ∈ Set.Ioo 0 1 ∧ q ∈ Set.Ioo 0 1 ∧ p ≠ q ∧
      0 < γ ∧ γ < 1 ∧ 0 < t ∧
      α * Real.log n / n ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      c ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      β₀ / n ≤ -Real.log (bernoulliHellingerAffinity p q) ∧
      IsPosPrior (bernoulliPrior n (1 / 3)) ∧
      HasPriorSqrtRatioBound n (bernoulliPrior n (1 / 3)) (Real.log 2) ∧
      IsPosPrior (betaPrior n 2 2) ∧
      HasPriorSqrtRatioBound n (betaPrior n 2 2) (2 + 2 * Real.log 2) ∧
      IsPosPrior (uniformSizePrior n) ∧
      HasPriorSqrtRatioBound n (uniformSizePrior n) (1 + Real.log 2) ∧
      IsCredibleSet p q (bernoulliPrior n (1 / 2)) γ (fun _ ↦ Finset.univ) ∧
      IsCredibleSet p q (bernoulliPrior n (1 / 3)) γ (fun _ ↦ Finset.univ) ∧
      IsCredibleSet p q (betaPrior n 2 2) γ (fun _ ↦ Finset.univ) ∧
      IsCredibleSet p q (uniformSizePrior n) γ (fun _ ↦ Finset.univ) ∧
      (∀ D, IsCredibleSet p q (bernoulliPrior n (1 / 2)) γ D →
        (1 / 2 : ℝ) ≤ (graphMeasure p q θ.1).real {G | θ ∈ D G}) ∧
      (∀ D, IsCredibleSet p q (bernoulliPrior n (1 / 3)) γ D →
        (1 / 2 : ℝ) ≤ (graphMeasure p q θ.1).real {G | θ ∈ D G}) ∧
      (∀ D, IsCredibleSet p q (betaPrior n 2 2) γ D →
        (1 / 2 : ℝ) ≤ (graphMeasure p q θ.1).real {G | θ ∈ D G}) ∧
      (∀ D, IsCredibleSet p q (uniformSizePrior n) γ D →
        (1 / 2 : ℝ) ≤ (graphMeasure p q θ.1).real {G | θ ∈ D G}) ∧
      (∀ D, IsCredibleSet p q (betaPrior n 2 2) γ D →
        (1 / 2 : ℝ) ≤
          (graphMeasure p q θ.1).real {G | θ ∈ enlargeSet (Nat.ceil (γ * n)) (D G)}) ∧
      (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (bernoulliPrior n (1 / 2))
            (paramStratum n m₀) (paramStratum n m₁) G} < 4 / 5 ∧
      (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (bernoulliPrior n (1 / 3))
            (paramStratum n m₀) (paramStratum n m₁) G} < 3 / 4 ∧
      (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (betaPrior n 2 2)
            (paramStratum n m₀) (paramStratum n m₁) G} < 3 / 4 ∧
      (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (uniformSizePrior n)
            (paramStratum n m₀) (paramStratum n m₁) G} < 3 / 4 ∧
      (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (bernoulliPrior n (1 / 2))
            (paramStratum n m₀) (paramStratum n m₀)ᶜ G} < 4 / 5 ∧
      (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (bernoulliPrior n (1 / 3))
            (paramStratum n m₀) (paramStratum n m₀)ᶜ G} < 3 / 4 ∧
      (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (betaPrior n 2 2)
            (paramStratum n m₀) (paramStratum n m₀)ᶜ G} < 3 / 4 ∧
      (graphMeasure p q θ.1).real
          {G | t < posteriorOdds p q (uniformSizePrior n)
            (paramStratum n m₀) (paramStratum n m₀)ᶜ G} < 3 / 4 := by
  let q₀ : ℝ := 1 / (10 : ℝ) ^ 6
  let p₀ : ℝ := 1 - q₀
  let θ₅ : ParamSpace 5 := ⟨fun i : Fin 5 ↦ decide (i.1 < 2), by
    rw [isIdentifiable_def, classOneSize_def]
    left
    decide⟩
  have hp : p₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [p₀, q₀], by norm_num [p₀, q₀]⟩
  have hq : q₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [q₀], by norm_num [q₀]⟩
  have hθ₅ : θ₅ ∈ paramStratum 5 2 := by
    rw [mem_paramStratum, classOneSize_def]
    decide
  have hρ5 : (5 : ℝ) ≤ -Real.log (bernoulliHellingerAffinity p₀ q₀) :=
    neg_log_rho_one_sub_1e6_ge_5
  have hρ_unif : (5 : ℝ) * Real.log (5 : ℕ) / (5 : ℕ) ≤
      -Real.log (bernoulliHellingerAffinity p₀ q₀) := by
    have hlog5 : Real.log (5 : ℝ) ≤ 5 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    rw [show (5 : ℝ) * Real.log ((5 : ℕ) : ℝ) / (5 : ℕ) = Real.log 5 by norm_num]
    exact hlog5.trans hρ5
  have hρ_25 : (25 : ℝ) / (5 : ℕ) ≤ -Real.log (bernoulliHellingerAffinity p₀ q₀) := by
    rw [show (25 : ℝ) / (5 : ℕ) = 5 by norm_num]
    exact hρ5
  have hr13 : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hr12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hmax13 : max ((1 / 3 : ℝ) / (1 - 1 / 3)) ((1 - 1 / 3) / (1 / 3)) = 2 := by norm_num
  have hbern_g : Real.log (max ((1 / 3 : ℝ) / (1 - 1 / 3)) ((1 - 1 / 3) / (1 / 3))) ≤
      Real.log 2 := by rw [hmax13]
  have hπ12 := isPosPrior_bernoulliPrior (n := 5) (by norm_num) hr12
  have hπ13 := isPosPrior_bernoulliPrior (n := 5) (by norm_num) hr13
  have hπ_beta := isPosPrior_betaPrior (n := 5) (α := 2) (β := 2) (by norm_num)
    (by norm_num) (by norm_num)
  have hπ_unif := isPosPrior_uniformSizePrior 5
  have hg13 := hasPriorSqrtRatioBound_bernoulliPrior (n := 5) hr13 hbern_g
  have hg_beta := hasPriorSqrtRatioBound_betaPrior (n := 5) (α := 2) (β := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hg_unif := hasPriorSqrtRatioBound_uniformSizePrior 5
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hg_bern_le : Real.log 2 ≤ 2 + 2 * Real.log 2 := by linarith
  have hg_unif_le : 1 + Real.log 2 ≤ 2 + 2 * Real.log 2 := by linarith
  have h5_rpow : ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) < 1 / 11 := by
    have hpow_eq : ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) = (5 * Real.sqrt 5)⁻¹ := by
      rw [show (1 - (5 : ℝ) / 2) = -((1 : ℝ) + 1 / 2) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      norm_num
    have h11_lt : 11 < 5 * Real.sqrt 5 := by
      have hsq : (11 : ℝ) ^ 2 < (5 * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 5]
    rw [hpow_eq, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h11_lt
  have hexp_11 : Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) < 11 / 10 := by
    have h_le : Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) < Real.exp (1 / 11) :=
      Real.exp_lt_exp.mpr h5_rpow
    have h1 : (10 / 11 : ℝ) ≤ Real.exp (-(1 / 11 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 11 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (1 / 11) ≤ 11 / 10 := by
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10 / 11) h1
    linarith
  have h_unif_prod :
      ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) * Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) <
        1 / 10 := by
    have hpos1 : 0 < ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hpos2 : 0 < Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) := Real.exp_pos _
    calc
      ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) * Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2))
          < (1 / 11) * Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) := by gcongr
      _ < (1 / 11) * (11 / 10) := by gcongr
      _ = 1 / 10 := by norm_num
  have h_unif_odds_lt :
      4 * ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) *
        Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) * (1 + 1 / (1 : ℝ)) < 4 / 5 := by
    rw [show 4 * ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) *
        Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) * (1 + 1 / (1 : ℝ)) =
      8 * (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) *
        Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2))) by ring]
    linarith
  refine ⟨5, 2, 0, p₀, q₀, 5, 1 / 2, 1, 5, 25, θ₅,
    by decide, by decide, by decide, by decide, by decide, hθ₅, hp, hq,
    by norm_num [p₀, q₀], by norm_num, by norm_num, by norm_num, hρ_unif, hρ5, hρ_25,
    hπ13, hg13, hπ_beta, hg_beta, hπ_unif, hg_unif, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCredibleSet_iff.mpr fun G ↦ by rw [posteriorMass_univ hp hq hπ12.isPrior G]; norm_num
  · exact isCredibleSet_iff.mpr fun G ↦ by rw [posteriorMass_univ hp hq hπ13.isPrior G]; norm_num
  · exact isCredibleSet_iff.mpr fun G ↦ by
      rw [posteriorMass_univ hp hq hπ_beta.isPrior G]; norm_num
  · exact isCredibleSet_iff.mpr fun G ↦ by
      rw [posteriorMass_univ hp hq hπ_unif.isPrior G]; norm_num
  · intro D hD
    have hcov := credibleSet_coverage_uniform (by norm_num : 1 ≤ 5) hp hq θ₅
      (by norm_num : (1 / 2 : ℝ) < 1) D hD hρ_unif
    have hnum : (1 / 2 : ℝ) ≤
        1 - (2 / (1 - (1 / 2 : ℝ))) * ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) *
          Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) := by
      rw [show (2 / (1 - (1 / 2 : ℝ))) * ((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) *
          Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2)) =
        4 * (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2) *
          Real.exp (((5 : ℕ) : ℝ) ^ (1 - (5 : ℝ) / 2))) by ring]
      linarith
    exact hnum.trans hcov
  · intro D hD
    exact (n5_dense_coverage_ge_half hg_bern_le).trans
      (credibleSet_coverage_dense_bernoulli (by norm_num : 1 ≤ 5) hp hq hr13 θ₅
        (by norm_num) D hD hρ5 hbern_g)
  · intro D hD
    exact (n5_dense_coverage_ge_half le_rfl).trans
      (credibleSet_coverage_dense_beta (by norm_num : 1 ≤ 5) hp hq (by norm_num)
        (by norm_num) (by norm_num) θ₅ (by norm_num) D hD hρ5)
  · intro D hD
    exact (n5_dense_coverage_ge_half hg_unif_le).trans
      (credibleSet_coverage_dense_uniformSize hp hq θ₅ (by norm_num) D hD hρ5)
  · intro D hD
    have hcov := enlargedCredibleSet_coverage_beta (by norm_num : 1 ≤ 5) hp hq
      (by norm_num) (by norm_num) (by norm_num) θ₅ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) D hD hρ_25
    have hlog2_lt := log_two_lt_seven_tenths
    have he_gt : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h5 := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at h5
    have h12_lt : (12 : ℝ) < Real.exp (5 / 2 : ℝ) := by
      have hpow : (12 : ℝ) ^ 2 < (Real.exp (5 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num at h5 ⊢
        linarith
      nlinarith [Real.exp_pos (5 / 2 : ℝ)]
    have hexp_52 : Real.exp (-(5 / 2 : ℝ)) < 1 / 12 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h12_lt
    have hexp_le : Real.exp (-((1 / 2 : ℝ) * (5 : ℕ) *
        (Real.log (1 / 2) + 25 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4)) ≤
        Real.exp (-(5 / 2 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [one_div, Real.log_inv]
      norm_num
      linarith
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have h_bd : (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) * Real.exp (-((1 / 2 : ℝ) * (5 : ℕ) *
        (Real.log (1 / 2) + 25 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4)) < 1 / 2 := by
      rw [show (2 * Real.sqrt 2 / (1 - (1 / 2 : ℝ))) = 4 * Real.sqrt 2 by ring]
      calc
        4 * Real.sqrt 2 * Real.exp (-((1 / 2 : ℝ) * (5 : ℕ) *
            (Real.log (1 / 2) + 25 / 2 - 1 - (2 + 2 * Real.log 2) / (1 / 2)) / 4))
            ≤ 4 * Real.sqrt 2 * Real.exp (-(5 / 2 : ℝ)) := by gcongr
        _ < 4 * (3 / 2) * Real.exp (-(5 / 2 : ℝ)) := by gcongr
        _ < 4 * (3 / 2) * (1 / 12) := by gcongr
        _ = 1 / 2 := by norm_num
    linarith
  · exact (posteriorOdds_paramStratum_uniform_le (by norm_num : 1 ≤ 5) (by decide : 2 ≠ 0)
      hp hq hθ₅ (by norm_num : (0 : ℝ) < 1) hρ_unif).trans_lt h_unif_odds_lt
  · exact (posteriorOdds_paramStratum_dense_bernoulli_le (by norm_num : 1 ≤ 5)
      (by decide : 2 ≠ 0) hp hq hr13 hθ₅ (by norm_num : (0 : ℝ) < 1) hρ5 hbern_g).trans_lt
      (n5_dense_bound_lt_three_fourths hg_bern_le)
  · exact (posteriorOdds_paramStratum_dense_beta_le (by norm_num : 1 ≤ 5)
      (by decide : 2 ≠ 0) hp hq (by norm_num) (by norm_num) (by norm_num) hθ₅
      (by norm_num : (0 : ℝ) < 1) hρ5).trans_lt (n5_dense_bound_lt_three_fourths le_rfl)
  · exact (posteriorOdds_paramStratum_dense_uniformSize_le (by decide : 2 ≠ 0) hp hq hθ₅
      (by norm_num : (0 : ℝ) < 1) hρ5).trans_lt (n5_dense_bound_lt_three_fourths hg_unif_le)
  · exact (posteriorOdds_paramStratum_compl_uniform_le (by norm_num : 1 ≤ 5)
      hp hq hθ₅ (by norm_num : (0 : ℝ) < 1) hρ_unif).trans_lt h_unif_odds_lt
  · exact (posteriorOdds_paramStratum_compl_dense_bernoulli_le (by norm_num : 1 ≤ 5)
      hp hq hr13 hθ₅ (by norm_num : (0 : ℝ) < 1) hρ5 hbern_g).trans_lt
      (n5_dense_bound_lt_three_fourths hg_bern_le)
  · exact (posteriorOdds_paramStratum_compl_dense_beta_le (by norm_num : 1 ≤ 5)
      hp hq (by norm_num) (by norm_num) (by norm_num) hθ₅
      (by norm_num : (0 : ℝ) < 1) hρ5).trans_lt (n5_dense_bound_lt_three_fourths le_rfl)
  · exact (posteriorOdds_paramStratum_compl_dense_uniformSize_le hp hq hθ₅
      (by norm_num : (0 : ℝ) < 1) hρ5).trans_lt (n5_dense_bound_lt_three_fourths hg_unif_le)

end Papers.arxiv_2105_08478
