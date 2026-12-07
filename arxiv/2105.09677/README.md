# Formalization of *On rate of convergence estimates for homogeneous discrete-time nonlinear Markov chains*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Aleksandr Shchegolev, *"On rate of convergence estimates for homogeneous discrete-time nonlinear
Markov chains"* (`arXiv:2105.09677`, `main.tex`).

### 1. Critical-Case Denominator in Theorem 1 and Theorem 2 (`\eqref{pi_lambda=alpha}`, `\eqref{lambda=alpha}`)

- **Source location**: `main.tex` (`arXiv:2105.09677`), Theorem 1
  (``, `\eqref{pi_lambda=alpha}`, line 95), Theorem 2 (``,
  `\eqref{lambda=alpha}`, line 112), and lines 258 and 268 in the proofs.
- **Note**: In the critical case `λ₂ = α₂`, the printed inequalities read
  $$\|\mu_n - \pi\|_{TV} \le \frac{\|\mu_0 - \pi\|_{TV}}{1 + \frac{\lambda_2 n}{2}\|\mu_0 - \pi\|_{TV}} \bigl((1 + \lambda_1)\mathbf{1}(n\text{ is odd}) \vee 1\bigr)$$
  (and analogously `\|\mu_n - \nu_n\|_{TV}` in Theorem 2). Applying Lemma 1 at step `2m` gives
  `p_{2m} \le p_0 / (1 + p_0 \lambda_2 m)` where `p_k = \|\mu_k - \nu_k\|_{TV} / 2` (line 252).
  Substituting `p_0 = \|\mu_0 - \nu_0\|_{TV} / 2` and `m = \lfloor n / 2 \rfloor` introduces an
  additional factor of `1 / 2` and replaces `n / 2` by `\lfloor n / 2 \rfloor`, yielding the
  denominator `1 + \frac{\lambda_2 \lfloor n / 2 \rfloor}{2}\|\mu_0 - \nu_0\|_{TV}` (which equals
  `1 + \frac{\lambda_2 n}{4}\|\mu_0 - \nu_0\|_{TV}` for even `n`, rather than
  `1 + \frac{\lambda_2 n}{2}\|\mu_0 - \nu_0\|_{TV}`).
- **Counterexample**: [`erratum_th1_th2_lambda_eq_alpha_counterexample`](Papers/arxiv_2105_09677/ErrataCounterexamples.lean)
  constructs a two-state nonlinear Markov kernel `erratumCriticalKernel` on `Fin 2` with transition
  rows `(1/7 + 4/7 * μ{0}, 6/7 - 4/7 * μ{0})` and `(4/7 * μ{0}, 1 - 4/7 * μ{0})`. It satisfies
  all hypotheses of Theorems 1 and 2 with `α₂ = λ₂ = 24/49 ∈ (0, 1)` and `λ₁ = 4/7`, and admits
  the unique invariant measure `π = δ₁`. For `μ₀ = δ₀` at `n = 2`,
  `tvDist (chainLaw P μ₀ 2) π = 50 / 49`, which strictly exceeds the printed upper bound `98 / 97`.
- **Formalized statement**: `two_initial_measures_sublinear_bound`, `theorem2_convergence`, and
  `theorem1_existsUnique_invariant_and_rate` in [`MainTheorems.lean`](Papers/arxiv_2105_09677/MainTheorems.lean) prove the
  sharp bound with denominator `1 + (λ₂ * ⌊n / 2⌋ / 2) * tvDist μ ν`.

### 2. One-Step Lipschitz Constant in Section 3.1

- **Source location**: `main.tex` (`arXiv:2105.09677`), Section 3.1,
  line 316.
- **Note**: The text states that conditions `\eqref{NonlinearDobrushinAnalog}` and
  `\eqref{ButkovskyLambda}` hold for `γ ≤ 0.004` with `α = 0.004` and `λ = γ`. Under the paper's
  total variation normalization `\|\mu - \nu\|_{TV} = \int_E |\mu(dx) - \nu(dx)|` (line 41), taking
  `μ = δ₁` and `ν = δ₂` yields `\|\mu - \nu\|_{TV} = 2` and
  `\|P_μ(1, ·) - P_ν(1, ·)\|_{TV} = 4γ = 2γ \|\mu - \nu\|_{TV}`. Hence the sharp one-step
  Lipschitz constant is `λ = 2γ` rather than `λ = γ`, and `λ ≤ α = 0.004` holds only for
  `γ ≤ 0.002`.
- **Counterexample**: [`erratum_sec31_oneStep_lambda_counterexample`](Papers/arxiv_2105_09677/ErrataCounterexamples.lean)
  evaluates `example1Kernel` at `γ = 3 / 1000 ≤ 0.004` with `μ = δ₀` and `ν = δ₁`, giving
  `tvDist (P μ 0) (P ν 0) = 3 / 250 > 0.004 * 2`.
- **Formalized statement**: `example1_oneStep_lambda` in [`Examples.lean`](Papers/arxiv_2105_09677/Examples.lean) establishes
  the sharp constant `λ = 2γ`.

### 3. Sign of `ζ` in Entries `(1, 3)` and `(1, 4)` of `P_{μ₂}` in Section 3.1

- **Source location**: `main.tex` (`arXiv:2105.09677`), Section 3.1,
  lines 338–339.
- **Note**: The displayed matrix for the two-step transition probabilities lists the `(1, 3)`
  and `(1, 4)` entries (0-indexed `(0, 2)` and `(0, 3)`) as
  `δ(γ, μ, -0.499, -0.499) + 0.249501`, where
  `δ(γ, μ, x, y) = y γ μ₁ + ζ(μ, γ, x)` and `ζ(μ, γ, x) = (γ μ₁ + 0.001)(γ ξ(μ, γ) + x)`.
  Direct matrix multiplication `P_μ P_{μ₁}` instead produces
  `-ζ(μ, γ, -0.499) - 0.499 γ μ₁ + 0.249501 = 0.5 - Q_μ(0, 0)`. With `+ζ`, the first row does
  not sum to `1`.
- **Counterexample**: [`erratum_sec31_matrix_sign_counterexample`](Papers/arxiv_2105_09677/ErrataCounterexamples.lean) checks
  `γ = 1 / 5` at the uniform distribution on `Fin 4`, where the printed `(0, 2)` expression differs
  from `(twoStepKernel (example1Kernel γ ...) μ 0).real {2}` and the printed first row sums to
  `454457 / 500000 ≠ 1`.
- **Formalized statement**: `example1_twoStepKernel_entries` in [`Examples.lean`](Papers/arxiv_2105_09677/Examples.lean)
  verifies the exact two-step matrix entries with the corrected sign.

### Routine Formalization Notes

- In Theorem 2 (``), the constant `λ₁` appearing in the odd-`n` factor and proof (line
  198) comes from condition `\eqref{Lambda1}` of Theorem 1; the Lean formalization passes
  `\eqref{Lambda1}` as an explicit hypothesis to `two_initial_measures_exp_bound`,
  `two_initial_measures_sublinear_bound`, and `theorem2_convergence`.
- Theorem 1 (`existsUnique_invariant_of_twoStep`, `theorem1_existsUnique_invariant_and_rate`)
  explicitly includes `[Nonempty E]`, matching the standard standing assumption that the state space
  admits probability measures.

## Source & Attribution

- **Title**: *On rate of convergence estimates for homogeneous discrete-time nonlinear Markov chains*
- **Author(s)**: Aleksandr Shchegolev
- **Copyright**: Copyright © 2021 Aleksandr Shchegolev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09677 (`arXiv:2105.09677v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, lemmas, convergence theorems, and concrete four-state examples of Aleksandr Shchegolev's preprint `arXiv:2105.09677`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Nonlinear Markov chain framework (`Basic.lean`)**: On an arbitrary measurable state space `(E, ℰ)`, a nonlinear Markov kernel `P : ProbabilityMeasure E → Kernel E E` generates the marginal evolution `chainLaw P μ n` (`μ_{n+1} = μ_n P_{μ_n}`), the two-step kernel `twoStepKernel P μ = P_{μ_1(μ)} ∘ₖ P_μ`, invariant distributions `IsInvariant P π`, and the canonical trajectory measure `nonlinearMarkovChainLaw P μ` on `ℕ → E` via Ionescu–Tulcea (`Kernel.trajMeasure`), with marginal agreement `nonlinearMarkovChainLaw_map_eval` and one-step transition law `nonlinearMarkovChainLaw_map_pair`.
- **Total-variation contraction and completeness (`Contraction.lean`)**: Kernel pushforward bounds via the measure lattice meet `μ ⊓ ν` give the one-step Lipschitz estimate (`tvDist_oneStepLaw_le`), the two-step quadratic contraction inequality (`tvDist_twoStep_div_two_le`), and Cauchy completeness of `(ProbabilityMeasure E, MeasureTheory.tvDist)` (`exists_tvDist_limit_probabilityMeasure`).
- **Discrete integral decay lemma (`Lemma1.lean`)**: Formalization of Lemma 1 (`le_invIntegralTime_of_rec_le`) for positive sequences satisfying `a_{n+1} ≤ a_n (1 - ψ(a_n))`, together with the specialization `ψ(t) = λ₂ t` (`le_div_of_rec_le_mul`).
- **Main convergence theorems (`MainTheorems.lean`)**: Formalization of Theorem 2 (`theorem2_convergence`, two initial distributions) and Theorem 1 (`theorem1_existsUnique_invariant_and_rate`, existence and uniqueness of the invariant probability measure on a nonempty state space with convergence rates). In the critical case `λ₂ = α₂`, the formalization proves the sharp repaired denominator `1 + (λ₂ * ⌊n / 2⌋ / 2) * tvDist μ ν`, and in Theorem 2 the one-step Lipschitz hypothesis (`λ₁`) is passed explicitly.
- **Concrete four-state examples (`Examples.lean`)**: Exact two-step kernel formulas, one-step and two-step Dobrushin/Lipschitz constants, and exponential convergence via Theorem 1 for both examples in Section 3 (`example1Kernel` for `0 < γ < 1/4` and `example2Kernel` for `0 < γ < 1/2`).
- **Formalization notes witnesses (`ErrataCounterexamples.lean`)**: Compiling Lean counterexamples on concrete finite-state nonlinear Markov chains for the three discrepancies documented in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (setting & kernels) | [`Basic.lean`](Papers/arxiv_2105_09677/Basic.lean) | `NonlinearMarkovKernel`, `oneStepLaw`, `twoStepKernel`, `chainLaw`, `IsInvariant`, `nonlinearMarkovChainLaw` |
| Section 2 (TV proof estimates) | [`Contraction.lean`](Papers/arxiv_2105_09677/Contraction.lean) | `tvDist_oneStepLaw_le`, `tvDist_twoStep_div_two_le`, `tvDist_twoStep_le_mul`, `exists_tvDist_limit_probabilityMeasure` |
| Section 2, Lemma 1 | [`Lemma1.lean`](Papers/arxiv_2105_09677/Lemma1.lean) | `integralTime`, `invIntegralTime`, `le_invIntegralTime_of_rec_le`, `le_div_of_rec_le_mul` |
| Section 2, Theorems 1 & 2 | [`MainTheorems.lean`](Papers/arxiv_2105_09677/MainTheorems.lean) | `two_initial_measures_exp_bound`, `two_initial_measures_sublinear_bound`, `theorem2_convergence`, `existsUnique_invariant_of_twoStep`, `theorem1_existsUnique_invariant_and_rate` |
| Section 3.1 & 3.2 | [`Examples.lean`](Papers/arxiv_2105_09677/Examples.lean) | `example1Kernel`, `example1_twoStepKernel_entries`, `example1_converges`, `example2Kernel`, `example2_twoStepKernel_entries`, `example2_converges` |
| Formalization notes witnesses | [`ErrataCounterexamples.lean`](Papers/arxiv_2105_09677/ErrataCounterexamples.lean) | `erratum_th1_th2_lambda_eq_alpha_counterexample`, `erratum_sec31_oneStep_lambda_counterexample`, `erratum_sec31_matrix_sign_counterexample` |
| Umbrella export | [`../arxiv-2105.09677.lean`](Papers/arxiv_2105_09677/) | Re-exports all submodules under `Papers.arxiv_2105_09677` |
