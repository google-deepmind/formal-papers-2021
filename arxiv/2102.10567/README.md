# Dynamical Analysis of the EIP-1559 Ethereum Fee Market (`arXiv:2102.10567v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, theorems,
and analytical examples in `arXiv:2102.10567v3`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or conditional hypotheses. All paper
declarations reside inside `namespace Papers.arxiv_2102_10567` and are exported by
`Papers/arxiv-2102.10567.lean`.

## Formalization Notes

All notes below refer to the compiled LaTeX source of **Stefanos Leonardos, Barnabé Monnot, Daniël
Reijsbergen, Stratis Skoulakis, and Georgios Piliouras**, *Dynamical Analysis of the EIP-1559
Ethereum Fee Market*, `arXiv:2102.10567v3`. Each item records a concrete domain condition or
algebraic/typographical discrepancy encountered during formalization, together with the repaired
statement and a machine-checked counterexample witness inside `namespace Papers.arxiv_2102_10567`.

---

### 1. Nonnegativity of Base Fees in Lemma 3.1 (`theoretical_analysis.tex:9-40`)

- **Source location**: `arXiv:2102.10567v3`, Section 3.1, Lemma 3.1, Eq. (5).
- **Note**: In the proof of Lemma 3.1, the upper bound
  $\mathbb{E}[g_t \mid b_t] \le \min\{T, \lambda T \overline{F}(b_t + \varepsilon)\}$ (Eq. (6)) is
  multiplied by $b_t \cdot \frac{d}{T/2}$ to obtain Eq. (5):
  $$\mathbb{E}[b_{t+1} \mid b_t] \le b_t + b_t d \min\{1, 2\lambda \overline{F}(b_t + \varepsilon) - 1\}.$$
  Preserving this inequality direction requires $b_t \ge 0$ (which holds almost surely for all
  $t \ge 0$ whenever $b_0 \ge 0$ and $0 \le d \le 1$). When $b_0 < 0$, the strict concavity of
  $x \mapsto \min\{T, x\}$ over non-constant Poisson arrivals reverses the inequality after
  multiplication by $b_0 < 0$.
- **Formalization & counterexample**:
  - Amended statements: `preliminary_markov_and_condExp_le` (`hb₀ : 0 ≤ b₀`, `hd0 : 0 < d`,
    `hd1 : d ≤ 1`) and `integral_baseFeeMarkovKernel_le` (`hb : 0 ≤ b`) in
    `Papers/arxiv-2102.10567/StochasticModel.lean`.
  - Counterexample witnesses: `integral_baseFeeMarkovKernel_neg_gt_nonAtomicMap` and
    `not_condExp_le_nonAtomicMap_of_neg` (`b₀ = -1 < 0`, `μ = uniformMeasure 1 2`, `d = 1 / 2`,
    `lam = 1`, `T = 2`, `eps = 0`).

---

### 2. Positivity and Step-Size Conditions in Lemma 3.4 (`theoretical_analysis.tex:57-97`)

- **Source location**: `arXiv:2102.10567v3`, Section 3.1, Lemma 3.4, Eq. (7).
- **Note**:
  1. **Zero fixed point**: Because $g(b) = b + b d \min\{1, 2\lambda \overline{F}(b + \varepsilon) - 1\}$
     has a factor of $b$, $b = 0$ is always a fixed point (`isFixedPt_nonAtomicMap_zero`);
     uniqueness of $b^* = F^{-1}(1 - 1/(2\lambda)) - \varepsilon$ holds on the positive half-line
     $b > 0$ when $d \ne 0$.
  2. **Step-size bound $0 < d < 1$**: For $d = 1$, a trajectory starting above the valuation
     support satisfies $\overline{F}(b_0 + \varepsilon) = 0$ and maps in one step to
     $b_1 = b_0(1 - 1) = 0 \ne b^*$, where $(g(b_1) - b_1)/(b_1 - b^*) = 0 \not< 0$. For $d > 1$,
     such a trajectory overshoots into $(-\infty, 0)$ and diverges to $-\infty$, violating both
     directional stability and attraction to $[(1 - d)b^*, (1 + d)b^*]$.
  3. **Positivity $b^* > 0$**: Even when $F$ has positive support, if $\varepsilon \ge
     F^{-1}(1 - 1/(2\lambda))$ then $b^* \le 0$. When $b^* < 0$ and $d > 0$, $(1 - d)b^* > (1 + d)b^*$
     so the interval $[(1 - d)b^*, (1 + d)b^*]$ is empty; when $b^* = 0$ and $0 \le d < 1$, every
     orbit with $b_0 > 0$ remains strictly positive and never enters $[0, 0] = \{0\}$.
- **Formalization & counterexamples**:
  - Amended statements: `eq_equilibriumBaseFee_of_isFixedPt_pos`, `isDirectionallyStable_nonAtomicMap`,
    `eventually_mem_Icc_nonAtomicMap`, and `lemma_fixed` (`0 < d`, `d < 1`, `0 < bStar`) in
    `Papers/arxiv-2102.10567/DirectionalStability.lean`.
  - Counterexample witnesses (`DirectionalStability.lean`):
    - $d = 2 > 1$: `erratum_stepSize_gt_one_not_directionallyStable`,
      `erratum_stepSize_gt_one_escapes`.
    - $d = 1$: `erratum_stepSize_eq_one_not_directionallyStable`,
      `erratum_stepSize_eq_one_not_tendsto`.
    - $b^* < 0$ and $b^* = 0$: `erratum_equilibriumBaseFee_neg_empty_band`,
      `erratum_equilibriumBaseFee_neg_not_mem_band`,
      `erratum_equilibriumBaseFee_zero_not_mem_band`.

---

### 3. Domain and Endpoint Conditions in Theorem 3.6 (`theoretical_analysis.tex:126-156`)

- **Source location**: `arXiv:2102.10567v3`, Section 3.2, Theorem 3.6.
- **Note**:
  1. **Domain $b > 0$ in $d_F$**: Theorem 3.6 writes
     $d_F = \inf_{b \ne b^*} \frac{(b^*/b)^2 - 1}{1 - 2F(b)}$, while the proof explicitly defines
     $g : \mathbb{R}_+ \to \mathbb{R}_+$. If negative values $b < 0$ are included in the infimum
     for a distribution supported on $[L, U]$ with $L > 0$, then $F(-2b^*) = 0$ and
     $\frac{(b^*/(-2b^*))^2 - 1}{1 - 0} = -3/4 < 0$, making $(0, d_F]$ empty.
  2. **Strict step-size bound $d \in (0, d_F)$**: At the closed upper endpoint $d = d_F$, the
     potential difference $(\ln g(b) - \ln b^*)^2 - (\ln b - \ln b^*)^2$ can vanish at a pair of
     points $b \ne b^*$ forming a period-$2$ cycle $b_1 \leftrightarrow b_2$ with $b_1 b_2 =
     (b^*)^2$, preventing convergence to $b^*$. (Example 3.7 at line 152 already states
     convergence for $d < 3/4$.)
- **Formalization & counterexamples**:
  - Amended definitions & statements: `thresholdStepSize` (`0 < b` in `Model.lean`) and
    `threshold_convergence` (`0 < d`, `d < thresholdStepSize μ`) in
    `Papers/arxiv-2102.10567/ThresholdConvergence.lean`.
  - Counterexample witnesses (`ThresholdConvergence.lean`):
    - Negative $b$ in $d_F$: `unrestricted_ratio_at_neg_two_quantile` and
      `unrestricted_thresholdStepSize_neg_witness`.
    - Closed endpoint $d = d_F = 11/25$: `closedEndpointCounterexampleMeasure` (continuous,
      strictly increasing on $[5/6, 7/5]$ with $b^* = 1$, period-$2$ orbit $5/6 \leftrightarrow
      6/5$), `thresholdStepSize_closedEndpointCounterexampleMeasure`, and
      `closedEndpointCounterexample_not_tendsto`.

---

### 4. Periodic Qualifier, Uniform Construction Domain, and Period-3 Example in Section 3.3 (`theoretical_analysis.tex:189-328`)

- **Source location**: `arXiv:2102.10567v3`, Section 3.3, Definition 3.10, Theorem 3.12, and
  Example 3.13 (`theoretical_analysis.tex:326-328`).
- **Note**:
  1. **Missing "periodic" in Definition 3.10 item 2(b)**: Line 201 states *"For every
     point $x \in S$ and point $y \in X$, $\limsup_{t \to \infty} |g^n(x) - g^n(y)| > 0$"* (omitting
     the word *periodic* before *point $y \in X$*, which is standard in Li–Yorke (1975)). Since
     $S \subseteq X$, choosing $y = x \in S$ gives $|g^n(x) - g^n(x)| = 0$, making the literal text
     unsatisfiable for every nonempty $S$.
  2. **$\mathrm{Uniform}[\mu - 1/2, \mu + 1/2]$ construction in Theorem 3.12**: In the proof of
     Theorem 3.12 (`theoretical_analysis.tex:297-311`), evaluating
     $F(\mu - \delta) = 1/2 - \delta$ requires $\delta \le 1/2$ (not implied by `(C3)` alone when
     $d$ is close to $1$), and `(C3)` ($\delta \le \frac{d}{2(1 - d^2)}$) together with forward
     invariance of $[(1 - d)\mu, (1 + d)\mu]$ holds only for $0 < d < 1$. Nevertheless, the theorem
     statement itself holds for **every** $d > 0$, $\lambda > 1/2$, and $\varepsilon \in \mathbb{R}$
     via a continuous piecewise-uniform valuation distribution whose CDF is strictly increasing on
     its support (`chaos_of_pos`).
  3. **Example 3.13 (`theoretical_analysis.tex:326-328`)**: Line 327 specifies $F(b_0) = 11/18$,
     so $\overline{F}(b_0) = 1 - 11/18 = 7/18$, and writes $b_1 = b_0(1 + (9/10)(2(1 - 7/18) - 1)) =
     0.8 b_0$; literally $1 + (9/10)(2(1 - 7/18) - 1) = 6/5$ ($1.2$), whereas replacing $1 - 7/18$ with
     $\overline{F}(b_0) = 7/18$ gives $0.8$. In addition, $F(0.8 b_0) = F(b_0) = 11/18 < 1 =
     F(1)$ requires $0 < b_0 < 1$ (since $F$ is nondecreasing) and makes $F$ constant on
     $[0.8 b_0, b_0]$.
- **Formalization & counterexamples**:
  - Amended definitions & statements (`Papers/arxiv-2102.10567/Chaos.lean`):
    - `IsLiYorkeChaoticOnIcc` and `isLiYorkeChaoticOnIcc_iff_liminf_limsup` (quantifying item 2(b)
      over periodic points $p \in X$).
    - `chaos_uniform_of_lt_one` (`0 < d < 1`, $\delta = \min(1/4, d/(2(1 - d^2)))$) and
      `chaos_of_pos` (all `d > 0`, `lam > 1 / 2`, `eps : ℝ`, with continuous CDF strictly
      increasing on `(cdf μ)⁻¹' Ioo 0 1`).
    - `period_three_example` (`0 < b₀ < 1`).
  - Counterexample witnesses (`Chaos.lean`):
    - `erratum_def_liyorke_unperiodic`
    - `erratum_thm_chaos_uniform_delta_gt_half` and `erratum_thm_chaos_uniform_gt_one`
    - `erratum_period_three_example_discrepancies`

## Source & Attribution

- **Title**: *Dynamical Analysis of the EIP-1559 Ethereum Fee Market*
- **Author(s)**: Stefanos Leonardos, Barnabé Monnot, Daniël Reijsbergen, Stratis Skoulakis, Georgios Piliouras
- **Copyright**: Copyright © 2021 Stefanos Leonardos, Barnabé Monnot, Daniël Reijsbergen, Stratis Skoulakis, Georgios Piliouras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10567 (`arXiv:2102.10567v3`); arXiv cs.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, remarks, lemmas, theorems, and analytical
  examples in Section 2 (`model.tex`) and Section 3 (`theoretical_analysis.tex`, including
  Subsections 3.1–3.3). Section 1 (`introduction.tex`), Section 3.4 (numerical bifurcation plots),
  Section 4 (`experiments.tex`, empirical agent-based wallet and transaction-pool simulations), and
  Section 5 (`conclusions.tex`) contain no mathematical theorems, propositions, or lemmas.
- **Shared mathematical carriers**:
  - Cumulative distribution functions (`ProbabilityTheory.cdf`) and generalized quantiles
    (`MeasureTheory.Measure.quantile`).
  - Continuous uniform and Poisson distributions (`TauCeti.Probability.uniformMeasure`,
    `ProbabilityTheory.poissonMeasure`) and countable product measures
    (`MeasureTheory.Measure.infinitePi`).
  - Discrete-time Markov kernels, canonical path laws, and filtered Markov chains
    (`ProbabilityTheory.Kernel`, `TauCeti.Probability.markovChainLaw`,
    `TauCeti.Probability.IsMarkovChain`, `MeasureTheory.condExp`).
  - Interval Li–Yorke chaos and period-three forcing (`Dynamics.IsLiYorkeChaosOn`,
    `Dynamics.IsMetricLiYorkePair`, `Dynamics.IsScrambledSet`,
    `Dynamics.isLiYorkeChaosOn_of_liYorkeTriple` in
    `PaperLib/Dynamics/Interval/LiYorkeChaos.lean`).

## Module Guide & Source Correspondence

| Module | Source Section / References (`arXiv:2102.10567v3`) | Principal Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2102.10567/Model.lean` | §2.1–2.3 (Eqs. (1)–(4)); §3.1–3.2 (Definition 3.3, Eqs. (7)–(8)) | `minerTip`, `InclusionReq`, `survivalFun`, `baseFeeStep`, `nonAtomicMap`, `fluid_model_eq_nonAtomicMap`, `equilibriumBaseFee`, `IsStrictLyapunovFn`, `IsDirectionallyStable`, `thresholdStepSize` |
| `Papers/arxiv-2102.10567/StochasticModel.lean` | §2.3 (Remark 1); §3.1 (Lemma 3.1, Eqs. (5)–(6)) | `includedTxCount`, `arrivalValuationLaw`, `baseFeeMarkovKernel`, `baseFeeProcessLaw`, `isMarkovChain_baseFeeProcess`, `integral_includedTxCount_le`, `preliminary_markov_and_condExp_le`, `baseFeeStep_fluid_eq_nonAtomicMap` |
| `Papers/arxiv-2102.10567/DirectionalStability.lean` | §3.1 (Lemma 3.4, Eq. (7), Eq. (*), Example 3.5) | `isFixedPt_equilibriumBaseFee`, `eq_equilibriumBaseFee_of_isFixedPt_pos`, `isDirectionallyStable_nonAtomicMap`, `mapsTo_nonAtomicMap_Icc`, `eventually_mem_Icc_nonAtomicMap`, `lemma_fixed`, `edgeMap_iterate_mem_Icc`, `edgeIncludedLoad_iterate_nine`, `edgeIncludedLoad_iterate_ten` |
| `Papers/arxiv-2102.10567/ThresholdConvergence.lean` | §3.2 (Theorem 3.6, Example 3.7) | `logPotential`, `logPotential_sub_logPotential`, `isStrictLyapunovFn_logPotential`, `threshold_convergence`, `thresholdStepSize_uniform_zero_one`, `uniform_zero_one_convergence`, `thresholdStepSize_uniform_symm`, `uniform_symm_convergence` |
| `Papers/arxiv-2102.10567/Chaos.lean` | §3.3 (Definition 3.10, Theorems 3.11–3.12, (PO), Example 3.13) | `IsPeriodicOrbitList`, `IsLiYorkePair`, `IsLiYorkeChaoticOnIcc`, `isLiYorkeChaoticOnIcc_iff_liminf_limsup`, `li_yorke_period_three`, `li_yorke_of_minimalPeriod_three`, `chaos_uniform_of_lt_one`, `chaos_of_pos`, `period_three_example` |

See `## Formalization Notes` for statement refinements and counterexample witnesses corresponding
to `arXiv:2102.10567v3`.
