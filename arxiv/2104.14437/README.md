# Overlap Times in the Infinite Server Queue (`arXiv:2104.14437`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergio Palomo and Jamol Pender, *Overlap Times in the Infinite Server Queue* (`arXiv:2104.14437`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Sergio Palomo and Jamol Pender, *Overlap Times in the Infinite Server Queue* (`arXiv:2104.14437`, compiled from `main.tex`; no separate version suffix is recorded in `SOURCE_LICENSE.txt`), eight formula discrepancies and one regularity hypothesis were identified between the compiled LaTeX expressions and the underlying mathematical derivations. Each formula discrepancy below is accompanied by a formally verified counterexample on canonical carriers and a proved theorem establishing the corrected formula under standard Lean axioms.

### 1. Section 2.2 (`main.tex` line 177): Lower Limit in Shifted Upper Incomplete Gamma Identity

- **Source statement**: For $a > 0$ and $x \ge 0$, the second unnumbered display in Section 2.2 writes
  $$\Gamma(a, x) = \int_x^\infty t^{a-1} e^{-t}\,dt = e^{-x} \int_x^\infty (t + x)^{a-1} e^{-t}\,dt.$$
- **Note**: Substituting $u = t - x$ maps the integration interval $(x, \infty)$ to $(0, \infty)$, so the shifted integral has lower limit $0$ rather than $x$:
  $$\Gamma(a, x) = e^{-x} \int_0^\infty (t + x)^{a-1} e^{-t}\,dt.$$
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2104_14437.not_upperIncompleteGamma_shift_lower_x` shows that at $(a, x) = (1, 1)$, $\Gamma(1, 1) = e^{-1} \ne e^{-2} = e^{-1}\int_1^\infty (t+1)^0 e^{-t}\,dt$.
  - Corrected theorem: `Papers.arxiv_2104_14437.upperIncompleteGamma_eq_exp_mul_integral`.

### 2. Section 2.3, Lemma 2.2 (Eq. (14), `main.tex` lines 209–217): Density of $\mathrm{Exp}(\mu) - \mathrm{Erlang}(k, \lambda)$ for $z \le 0$

- **Source statement**: For independent $X \sim \mathrm{Exp}(\mu)$ and $Y \sim \mathrm{Erlang}(k, \lambda)$, Eq. (14) states for $z \le 0$:
  $$f_Z(z) = 1 - \frac{\mu \lambda^k}{(\lambda + \mu)^k} e^{-\lambda z} \sum_{j=0}^{k-1} \frac{[(\lambda + \mu) z]^j}{j!}.$$
- **Note**: Integrating the joint density over $y \ge \max(0, -z)$ yields, for $z \le 0$ and $k \ge 1$,
  $$f_Z(z) = \frac{\mu \lambda^k}{(\lambda + \mu)^k} e^{\lambda z} \sum_{j=0}^{k-1} \frac{[-(\lambda + \mu) z]^j}{j!},$$
  without the leading $1 -$, with exponent $+\lambda z$ instead of $-\lambda z$, and with $[-(\lambda + \mu) z]^j \ge 0$ in place of $[(\lambda + \mu) z]^j$.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2104_14437.not_source_expSubErlangDensity_eq` shows that at $(\lambda, \mu, k, z) = (1, 1, 1, -1)$, the printed expression evaluates to $1 - e/2 < 0$, whereas the true density is $\frac{1}{2}e^{-1} > 0$.
  - Corrected theorem: `Papers.arxiv_2104_14437.map_sub_expMeasure_gammaMeasure_eq_withDensity` and `Papers.arxiv_2104_14437.hasLaw_sub_expMeasure_gammaMeasure`.

### 3. Section 2.3, Theorem 2.4 (`main.tex` lines 317–327): No-Atom Hypothesis for the Right-Continuous CDF Form

- **Source statement**: Theorem 2.4 (`main.tex` line 322) derives $\mathbb{P}(O_k > t) = \mathbb{P}(\mathcal{A}_k < \Delta - t)$ and writes this as $F^{(k)}((\Delta - t)^+)$, where $F^{(k)}$ is the $k$-fold convolution CDF of the inter-arrival distribution $F$.
- **Note**: The strict-inequality identity $\mathbb{P}(O_{n,n+k} > t) = F^{(k)}((-\infty, \Delta - t))$ holds unconditionally (`Papers.arxiv_2104_14437.measureReal_overlapTime_gt_giDInf`). Equating $(-\infty, \Delta - t)$ to the right-continuous CDF `cdf (convPow F k) (max (Δ - t) 0)` (`Papers.arxiv_2104_14437.measureReal_overlapTime_gt_giDInf_eq_cdf`) requires the continuity/no-atom hypothesis `(convPow F k) {max (Δ - t) 0} = 0`, which holds automatically when $F$ is atomless and $k \ge 1$ (`nullSingletonClass_convPow`), but fails for atomic inter-arrival laws (for instance, $F = \delta_1$, $\Delta = 2$, $k = 1$, $t = 1$, where $\mathbb{P}(O_{n,n+1} > 1) = 0 \ne 1 = F^{(1)}(1)$).

### 4. Section 3.1, Proposition 3.4 (`main.tex` lines 491–506): Arrivals During a Truncated-Normal Service Time

- **Source statement**: The displayed equation in Proposition 3.4 (`main.tex` line 494, Eq. (60)) writes for $\mathcal{S} \sim \mathrm{TruncatedNormal}(a, b, \mu, \sigma^2)$:
  $$\mathbb{P}(N(t + \mathcal{S}) - N(t) = k) = \frac{\gamma(k + 1, \lambda b) - \gamma(k + 1, \lambda a)}{\lambda(b - a) k!},$$
  which repeats the Uniform$(a, b)$ formula from Proposition 3.3 (`main.tex` line 477), and line 503 writes $\mu - \lambda\sigma^2/2$ inside $M(k, a, b, \cdot, \sigma^2)$.
- **Note**: Completing the square in the proof (`main.tex` lines 499–502) yields the exponentially tilted truncated-normal $k$-th moment with shifted mean $\mu - \lambda\sigma^2$:
  $$\mathbb{P}(N(t + \mathcal{S}) - N(t) = k) = \frac{\lambda^k e^{\lambda^2 \sigma^2 / 2 - \lambda \mu}}{k!} \frac{\Phi\!\left(\frac{b - (\mu - \lambda\sigma^2)}{\sigma}\right) - \Phi\!\left(\frac{a - (\mu - \lambda\sigma^2)}{\sigma}\right)}{\Phi\!\left(\frac{b - \mu}{\sigma}\right) - \Phi\!\left(\frac{a - \mu}{\sigma}\right)} M(k, a, b, \mu - \lambda\sigma^2, \sigma^2),$$
  equivalently $\frac{\lambda^k}{k!} \mathbb{E}[\mathcal{S}^k e^{-\lambda \mathcal{S}}]$ under $\mathcal{S} \sim \mathrm{TruncatedNormal}(a, b, \mu, \sigma^2)$.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2104_14437.not_source_arrivalsDuringService_truncatedNormal` and `Papers.arxiv_2104_14437.exists_counterexample_source_arrivalsDuringService_truncatedNormal` prove that for $(a, b, \mu, \sigma) = (0, 1, 0, 1)$, $\lambda = 1$, and $k = 0$, the Uniform formula evaluates to $1 - e^{-1}$ whereas $\mathbb{P}(N(t + \mathcal{S}) - N(t) = 0) = \mathbb{E}[e^{-\mathcal{S}}] > 1 - e^{-1}$.
  - Corrected theorem: `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_truncatedNormal`.

### 5. Section 3.1, Corollary 3.8 (`main.tex` lines 594–602, Eq. (79)): Overlap Count Distribution in $M_t/D(\ell)/\infty$

- **Source statement**: Corollary 3.8 states that for an $M_t/D(\ell)/\infty$ queue with discrete service durations $\Delta_1, \ldots, \Delta_\ell$ and probabilities $p_1, \ldots, p_\ell$,
  $$O(t) \stackrel{D}{=} \mathrm{Poisson}\!\left(\sum_{j=1}^\ell \int_{(t - \Delta_j)^+}^{t + \Delta_j} p_j \lambda(u)\,du\right).$$
- **Note**: Conditioning on the tagged customer's discrete service duration $\Delta_j$ (drawn with probability $p_j$) produces a finite mixture of Poisson distributions rather than a single Poisson distribution:
  $$O(t) \sim \sum_{j=1}^\ell p_j \, \mathrm{Poisson}\!\left(\int_t^{t + \Delta_j} \lambda(u)\,du + \sum_{i=1}^\ell p_i \int_{(t - \Delta_i)^+}^t \lambda(u)\,du\right).$$
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2104_14437.not_hasLaw_overlapCount_mtDiscreteInf_single_poisson` refutes the single-Poisson law for $\lambda(u) \equiv 1$, $t = 1$, and equiprobable $\Delta = (0, 1)$ (giving component Poisson rates $1/2$ and $3/2$) at $k = 0$ (where $\frac{1}{2}e^{-1/2} + \frac{1}{2}e^{-3/2} > e^{-1}$).
  - Corrected theorem: `Papers.arxiv_2104_14437.hasLaw_overlapCount_mtDiscreteInf`.

### 6. Section 3.1, Theorem 3.9 (`main.tex` lines 604–650, Eq. (82)): Variance of $O(t)$ in $M/M/\infty$

- **Source statement**: Equation (82) (`main.tex` line 619) states
  $$\mathrm{Var}[O(t)] = \frac{\lambda^2}{\mu^2} + \frac{\lambda}{\mu}(1 - e^{-\mu t}),$$
  whereas the proof's final line (`main.tex` line 646) obtains $\frac{\lambda^2}{\mu^2} + \frac{\lambda}{\mu}(2 - e^{-\mu t})$.
- **Note**: Because $O(t) \stackrel{D}{=} \mathrm{Geometric}(\mu/(\lambda+\mu)) + \mathrm{Poisson}(q^\infty(t))$ is a sum of independent geometric and Poisson variables,
  $$\mathrm{Var}[O(t)] = \left(\frac{\lambda^2}{\mu^2} + \frac{\lambda}{\mu}\right) + \frac{\lambda}{\mu}(1 - e^{-\mu t}) = \frac{\lambda^2}{\mu^2} + \frac{\lambda}{\mu}(2 - e^{-\mu t}).$$
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2104_14437.not_source_variance_overlapCount_mmInf` refutes Eq. (82) at $(\lambda, \mu, t) = (1, 1, 1)$ (where $\mathrm{Var}[O(1)] = 3 - e^{-1} \ne 2 - e^{-1}$).
  - Corrected theorem: `Papers.arxiv_2104_14437.variance_overlapCount_mmInf`.

### 7. Section 3.1, Proposition 3.10 (`main.tex` lines 668–685, Eq. (95)): Overlap Count PMF in $M/H_\ell/\infty$

- **Source statement**: Equation (95) (`main.tex` line 671) prints
  $$\mathbb{P}(O(t) = k) = \sum_{j=0}^\ell \rho_j^k (1 - \rho_j) e^{\frac{\mu_j}{\lambda} q_j^\infty(t)} \frac{\Gamma\!\left(k + 1, \frac{\lambda + \mu_j}{\lambda} q_j^\infty(t)\right)}{\Gamma(k + 1)}.$$
- **Note**: Conditioning on the tagged customer's hyperexponential phase $j \in \{1, \ldots, \ell\}$ weights each term by $p_j$, indexes $j$ over the $\ell$ mixture phases, and evaluates at the common pre-arrival mean queue length $q^\infty(t) = \sum_{i=1}^\ell p_i \frac{\lambda}{\mu_i}(1 - e^{-\mu_i t})$ rather than the phase-$j$ mean $q_j^\infty(t)$:
  $$\mathbb{P}(O(t) = k) = \sum_{j=1}^\ell p_j \rho_j^k (1 - \rho_j) e^{\frac{\mu_j}{\lambda} q^\infty(t)} \frac{\Gamma\!\left(k + 1, \frac{\lambda + \mu_j}{\lambda} q^\infty(t)\right)}{\Gamma(k + 1)}.$$
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2104_14437.not_source_measureReal_overlapCount_mHyperExpInf` refutes Eq. (95) at $k = 0$, $\lambda = 1$, $t = 1$, and equiprobable phase rates $(1, 2)$.
  - Corrected theorem: `Papers.arxiv_2104_14437.measureReal_overlapCount_mHyperExpInf`.

### 8. Section 4, Theorem 4.1 (`main.tex` lines 723–754, Eq. (99)): Variance of the Residual Overlap Count $O(t, \delta)$

- **Source statement**: Equation (99) (`main.tex` lines 727–729) decomposes $\mathrm{Var}[O(t, \delta)]$ as the sum of the variances of the post-arrival and pre-arrival residual overlap counts:
  $$\begin{aligned}
  \mathrm{Var}[O(t, \delta)] &= \left(\lambda^2 \mathrm{Var}[(\mathcal{S} - \delta)^+] + \lambda \mathbb{E}[(\mathcal{S} - \delta)^+]\right)\overline{G}(\delta)^2 + \overline{G}(\delta) G(\delta) \lambda \mathbb{E}[(\mathcal{S} - \delta)^+] \\
  &\quad + m_Q \left(\overline{G}(\delta) G(\delta) + \overline{G}(\delta)^2\right) + \overline{G}(\delta) G(\delta) m_Q^2,
  \end{aligned}$$
  where $m_Q = \lambda \int_0^t \overline{G}(t + \delta - u)\,du$.
- **Note**: Both $Z(t, \delta)$ and $Q^\infty(t, \delta)\mathbf{1}_{\{\mathcal{S} \ge \delta\}}$ depend on the tagged customer's service time $\mathcal{S}$. Conditioning on $\mathcal{S}$ adds $2\,\mathrm{Cov}(Z(t, \delta), Q^\infty(t, \delta)\mathbf{1}_{\{\mathcal{S} \ge \delta\}}) = 2 \lambda m_Q \overline{G}(\delta) G(\delta) \mathbb{E}[(\mathcal{S} - \delta)^+]$ (since $(\mathcal{S} - \delta)^+ \mathbf{1}_{\{\mathcal{S} \ge \delta\}} = (\mathcal{S} - \delta)^+$).
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2104_14437.not_source_variance_residualOverlapCount` refutes Eq. (99) for unit-rate Poisson arrivals and unit-rate exponential service times at $(t, \delta) = (1, 1)$.
  - Corrected theorem: `Papers.arxiv_2104_14437.variance_residualOverlapCount`.

### 9. Section 4, Proposition 4.4 (`main.tex` lines 830–850, unnumbered display at lines 836–837): Zero-Count Probability $\mathbb{P}(Z(t, \delta) = 0)$

- **Source statement**: Proposition 4.4 states for all $k \ge 0$ (without restricting $k \ge 1$) in the unnumbered `eqnarray*` display at `main.tex` lines 836–837 (following Eq. (102) at line 833) that when $\mathcal{S} \sim \mathrm{Exp}(\mu)$,
  $$\mathbb{P}(Z(t, \delta) = k) = (1 - \rho)\rho^k e^{-\mu \delta} \overline{G}(\delta)^k \frac{1}{(1 - \rho G(\delta))^{k + 1}}.$$
- **Note**: In the mixture expansion over $\ell = N^{(b)}((\mathcal{S} - \delta)^+)$ (`main.tex` line 842), Corollary 4.3's formula $\mathbb{P}(N((\mathcal{S} - \delta)^+) = \ell) = (1 - \rho)\rho^\ell e^{-\mu\delta}$ holds for $\ell \ge 1$, whereas $\mathbb{P}(N((\mathcal{S} - \delta)^+) = 0) = 1 - \rho e^{-\mu\delta}$. Consequently, the unnumbered PMF display holds for all $k \ge 1$, while for $k = 0$ the $\ell = 0$ term contributes an additional $1 - e^{-\mu\delta}$:
  $$\mathbb{P}(Z(t, \delta) = 0) = 1 - \frac{\rho \overline{G}(\delta) e^{-\mu\delta}}{1 - \rho G(\delta)}.$$
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2104_14437.not_source_arrivalsDuringResidual_exp_zero` refutes the unnumbered PMF display at $k = 0$ for unit-rate Poisson arrivals, unit-rate exponential service times, $t = 1$, and $\delta = 1$.
  - Corrected theorems: `Papers.arxiv_2104_14437.measureReal_arrivalsDuringResidual_exp_pos` ($k \ge 1$) and `Papers.arxiv_2104_14437.measureReal_arrivalsDuringResidual_exp_zero` ($k = 0$).

## Source & Attribution

- **Title**: *Overlap Times in the Infinite Server Queue*
- **Author(s)**: Sergio Palomo and Jamol Pender (listed in arXiv metadata as Jamol Pender, Sergio Palomo)
- **Copyright**: Copyright © 2021 Sergio Palomo and Jamol Pender (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14437v1 (`arXiv:2104.14437v1`; arXiv `math.PR`, submitted 2021-04-29; compiled from `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, integral and differential identities, pairwise overlap distributions, total customer overlap count distributions, residual overlap moments and distributions, and triple-overlap algebraic decompositions in Sections 2–5 of `main.tex` are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). In addition, the formalization provides:

- Canonical probability-space realizations (`exists_iid_renewal_and_service_process`, `exists_marked_poisson_process_with_tag`, `exists_mmInf_pairwise_overlap`, `exists_mmInf_overlapCount`, `exists_mmInf_residualOverlap`) demonstrating joint satisfiability of all hypotheses on non-degenerate infinite-server queue models.
- Formal counterexamples and amended theorems for eight formula discrepancies in the compiled source, detailed in `## Formalization Notes`.

Out of scope:

- Numerical Monte Carlo simulation histograms and empirical CDF plots (Figures 1–8).
- Open future-work research problems sketched in Section 5 (`G/G/\infty` with dependent arrivals/service times, Erlang-A queues with abandonment, batch-arrival queues, spatial point processes, and three-customer overlap distributions beyond the algebraic decomposition).

## Module Overview

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2104_14437.Defs` | Sec. 2.1–2.3 (Eqs. (1)–(11), Lemma 2.1), Sec. 3, Sec. 4, Sec. 5 | $M_t/G/\infty$ mean queue length (`mtGInfMean`, `mtGInfMeanZero`), stationary excess CDF (`excessCdf`), ODE uniqueness (`ode_solution_unique`), incomplete Gamma identities, pairwise and triple overlap algebraic identities (`overlapTime`, `tripleOverlapTime`), and marked point-process count definitions. |
| `Papers.arxiv_2104_14437.PointProcessBridge` | Sec. 2, Sec. 3, Sec. 4 | Giry measurability of point-process counts, conditional Poisson disintegration into `mixedPoissonMeasure`, moment and variance transfer formulas, product-intensity evaluations, ordered finite-configuration decompositions, and canonical probability-space realizations. |
| `Papers.arxiv_2104_14437.PairwiseOverlap` | Sec. 2.3 (Lemma 2.2, Theorems 2.3–2.4, Corollary 2.5) | Density of $\mathrm{Exp}(\mu) - \mathrm{Erlang}(k, \lambda)$ (`expSubErlangDensity`), $M/M/\infty$ pairwise overlap tail and zero atom (`measureReal_overlapTime_gt_mmInf`, `measureReal_overlapTime_eq_zero_mmInf`), $GI/D/\infty$ overlap tail (`measureReal_overlapTime_gt_giDInf`), and $\Gamma(\alpha, \lambda)/D/\infty$ overlap tail (`measureReal_overlapTime_gt_gammaDInf`). |
| `Papers.arxiv_2104_14437.OverlapCounts` | Sec. 3 (Theorem 3.1) & Sec. 3.1 (Propositions 3.2–3.6) | Finite Dirac representations of $Q^\infty(t)$ and $O(t)$, mixed-Poisson law and transient PMF of $O(t)$ in $M_t/G/\infty$ (`hasLaw_overlapCount_mtGInf`, `measureReal_overlapCount_eq_mtGInf`), and arrivals-during-service distributions for Erlang (negative binomial), Uniform, Truncated Normal (tilted moment formula), Hyperexponential (mixed geometric), and general continuous service times (Laplace-transform derivative formula). |
| `Papers.arxiv_2104_14437.SpecialQueues` | Sec. 3.1 (Proposition 3.7, Corollary 3.8, Theorem 3.9, Proposition 3.10) & non-vacuity realizations | $M_t/D/\infty$ Poisson overlap law (`hasLaw_overlapCount_mtDInf`), $M_t/D(\ell)/\infty$ finite Poisson mixture law (`hasLaw_overlapCount_mtDiscreteInf`), $M/M/\infty$ PMF, mean, variance, and $\mathrm{Geometric} + \mathrm{Poisson}$ decomposition (`measureReal_overlapCount_mmInf`, `integral_overlapCount_mmInf`, `variance_overlapCount_mmInf`, `law_overlapCount_mmInf_eq_map_add`), $M/H_\ell/\infty$ PMF and mean (`measureReal_overlapCount_mHyperExpInf`, `integral_overlapCount_mHyperExpInf`), and intended-domain realizations. |
| `Papers.arxiv_2104_14437.ResidualOverlap` | Sec. 4 (Theorem 4.1, Proposition 4.2, Corollary 4.3, Proposition 4.4) | Finite-configuration formula for $O(t, \delta)$ (`residualOverlapCount_sum_dirac`), exact mean and covariance-corrected variance of $O(t, \delta)$ (`integral_residualOverlapCount`, `variance_residualOverlapCount`), distribution of $N((\mathcal{S} - \delta)^+)$ for general and exponential service times, and distribution of $Z(t, \delta)$ for $k \ge 1$ and $k = 0$ under exponential tagged service. |

## Canonical Mathematical Carriers

- **Probability spaces, laws, and moments**: `MeasureTheory.Measure`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.variance`, `ProbabilityTheory.cond`, `MeasureTheory.Measure.infinitePi`, `MeasureTheory.Measure.withDensity`, and `MeasureTheory.Measure.prod`.
- **Standard distributions and point processes**: `TauCeti.Probability.expMeasure`, `TauCeti.Probability.gammaMeasure`, `TauCeti.Probability.geometricMeasure`, `TauCeti.Probability.poissonMeasure`, `TauCeti.Probability.mixedPoissonMeasure`, `TauCeti.Probability.hyperexponentialMeasure`, `TauCeti.Probability.truncatedNormalMeasure`, `TauCeti.Probability.IsPoissonRandomMeasure`, and `TauCeti.Probability.Measure.equilibriumExcessLaw`.
- **Special functions**: `Real.Gamma`, `Real.upperIncompleteGamma`, and `TauCeti.Analysis.SpecialFunctions.lowerIncompleteGamma`.
