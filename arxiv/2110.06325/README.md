# As Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Sudeep Salgia, Qing Zhao, and Lang Tong,
*"As Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing"* (`arXiv:2110.06325v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Sudeep Salgia, Qing Zhao, and Lang Tong, *"As Easy as ABC: Adaptive Binning Coincidence Test
for Uniformity Testing"* (`arXiv:2110.06325v1`), together with compiling counterexamples and
verified repairs in [`Errata.lean`](Papers/arxiv_2110_06325/Errata.lean).

### 1. Inclusion of $m_0(\varepsilon, \delta)$ in $c_0$ breaks ABC sample complexity (`continuous_distributions.tex`, line 53; Theorem 2, lines 61–67)

- **Compiled statement**: In `continuous_distributions.tex` (line 53), the bin-count scaling
  parameter of Algorithm 2 (ABC) is constrained by
  $$c_0 \ge \max\{28212, m_0, 2L\},$$
  where $m_0 = m_0(\varepsilon, \delta) = \min\{l \ge 1 : 1123 l^{1/4} e^{-0.25\sqrt{l}} \le \delta \varepsilon^2\}$
  from Theorem 1, while Theorem 2 (`continuous_distributions.tex`, lines 61–67) claims
  expected sample complexity $O(\gamma^{-6}\log(1/\gamma + 1/\delta))$ under $H_1$ and
  $O(\varepsilon^{-6}\log(1/\varepsilon + 1/\delta))$ under $H_0$.
- **Why it fails**: Because any $l \ge 1$ in the defining set of $m_0(\varepsilon, \delta)$
  satisfies $1123 e^{-0.25\sqrt{l}} \le \delta \varepsilon^2$, we have
  $m_0(\varepsilon, \delta) \ge 16 \left(\log\frac{1123}{\delta\varepsilon^2}\right)^2$
  whenever $\delta\varepsilon^2 \le 1$ (`erratum_abc_m0_lower_bound`). Setting
  $c_0 \ge m_0(\varepsilon, \delta)$ therefore forces the first-epoch sample count
  $n_1 = \lceil \sqrt{c_0} \log(1 + 2/\delta) \rceil$ to grow as
  $\Omega(\log(1/(\delta\varepsilon^2))\log(1/\delta))$:
  - Under $H_1$, fixing $L = 2$, $f(x) = 2x$ ($\gamma = 1/2$), and $\delta = 1/2$ while sending
    $\varepsilon \to 0^+$, the claimed bound $O(\gamma^{-6}\log(1/\gamma + 1/\delta))$ stays
    constant whereas the ABC expected sample count diverges (`erratum_abc_breaks_h1_bound`).
  - Under $H_0$, fixing $L = 2$ and $\varepsilon = 1/2$ while sending $\delta \to 0^+$, the ABC
    expected sample count grows at least as $\Omega((\log(1/\delta))^2)$ rather than
    $O(\varepsilon^{-6}\log(1/\varepsilon + 1/\delta)) = O(\log(1/\delta))$
    (`erratum_abc_breaks_h0_bound`).
- **Formalization**: Omit $m_0$ and take $c_0 \ge \max\{28212, 2L\}$. Because ABC uses
  $n_k \ge 180$ and $e^{-0.25 n_k}$ decays much faster than $(k + 2/\delta)^{-3}$ with no
  support-size dependence on $m_0$, Theorem 2 holds unconditionally under $c_0 \ge \max\{28212, 2L\}$
  (`ContinuousABC.lean`, `abc_sample_complexity`).

### 2. Lower bound in Eq. (4) and real-logarithm step (`appendix.tex`, lines 42 and 97)

- **Compiled statements**:
  - Line 42 (Eq. (4)) asserts for $u = \lambda_0 p_j > 0$ and $\theta < 0$
    with $l(\theta) = \frac{1}{6}(6 e^{3\theta} - 9 e^\theta + 3)$ that
    $$u e^\theta + u^2(1 - e^{2\theta}) + l(\theta) u^3 \le \frac{u(e^\theta - 1 + e^u)}{u(e^\theta - 1) + e^u}.$$
  - Line 97 bounds $\operatorname{Re}\log(1 + u(e^\theta - 1)e^{i\psi} e^{-u e^{i\psi}})$ above
    by $\log(1 + u e^{-u \cos\psi}(e^\theta - 1))$.
- **Counterexamples**:
  - At $\theta = -0.4$ and $u = 0.1$ (and for small $u > 0$ generally), the LHS of line 42
    strictly exceeds the middle quotient (`erratum_bounds_for_W_bar_counterexample`).
  - At $\theta = -0.4$, $u = 4$, and $\psi = \pi/2$, the argument
    $1 + u e^{-u \cos\psi}(e^\theta - 1) = 1 + 4(e^{-0.4} - 1) < 0$ is negative, so the real
    logarithm expression on line 97 does not represent $\log|1 + \cdots|$
    (`erratum_real_log_arg_neg`).
- **Formalization**: For $\theta \le 0$ and $u \ge 0$, the linear lower bound
  $u e^\theta \le \frac{u(e^\theta - 1 + e^u)}{u(e^\theta - 1) + e^u}$ holds
  (`erratum_bounds_for_W_bar_linear_lower`), and on line 97 replacing $(e^\theta - 1)$ inside
  the modulus step by $|e^\theta - 1|$ yields a positive argument (`erratum_real_log_arg_repair`).
  Our proof in `CoincidenceMGF.lean` and `CalculusBounds.lean` evaluates the Fourier contour at
  explicit $\lambda = n e^{-\theta}$ and bounds the complex modulus directly on
  $[-\pi/2, \pi/2]$ and $[-\pi, -\pi/2] \cup [\pi/2, \pi]$.

### 3. Sample-to-support ratio inequality at small $\delta$ (`appendix.tex`, line 176)

- **Compiled statement**: Under $n \ge \sqrt{m}$ (`appendix.tex`, line 10), line 176 asserts
  $$\frac{n}{m} + \frac{n^3}{2m^2} \le \frac{n^3}{m^2}.$$
- **Counterexample**: The inequality holds if and only if $n^2 \ge 2m$
  (`erratum_sample_ratio_ineq_repair`). It fails for $\sqrt{m} \le n < \sqrt{2m}$, e.g. $m = 100$,
  $n = 11$, and specifically in SCT epoch $k = 1$ at $m = 10000, \delta = 0.99$, where
  $n_1 = \lceil \sqrt{10000 \log(1 + 2/0.99)} \rceil \in [\sqrt{10000}, \sqrt{20000})$
  (`erratum_sample_ratio_ineq_counterexample`).
- **Formalization**: Retaining $(3/2)(n^3/m^2)$—or avoiding the $n^3/m^2$ bound altogether via the
  closed-form $\lambda = n e^{-\theta}$ bound in `CalculusBounds.lean`—completes the proof
  without assuming $n^2 \ge 2m$.

### 4. Bin mass factor $1/2$ vs. $1/4$ in lower-bound density integral (`appendix.tex`, lines 479–480)

- **Compiled statement**: Lines 479–480 write
  $p_{+1} = \int_0^\Delta f_1(x)\,dx = \Delta + \frac{L\Delta^2}{2}$ and
  $p_{-1} = \int_0^\Delta f_{-1}(x)\,dx = \Delta - \frac{L\Delta^2}{2}$.
- **Counterexample**: By direct integration of the piecewise triangle bumps $f_{\pm 1}$ of height
  $L\Delta/2$ over $[0, \Delta]$ (consistent with line 449 of `appendix.tex`, which correctly finds
  $\int_0^\Delta |f_{\pm 1}(x) - 1|\,dx = \frac{L\Delta^2}{4}$), the exact integrals are
  $\Delta \pm \frac{L\Delta^2}{4}$, which differ from $\Delta \pm \frac{L\Delta^2}{2}$ whenever
  $L > 0$ and $\Delta > 0$ (`erratum_bumpDensity_integral_repair`,
  `erratum_bumpDensity_integral_discrepancy`).
- **Impact**: Downstream cancellation in $p_{+1} + p_{-1} = 2\Delta$ and in the $\chi^2$ product
  bound remains valid once the exact values $\Delta \pm \frac{L\Delta^2}{4}$ are used
  (`LowerBound.lean`).

## Source & Attribution

- **Title**: *As Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing*
- **Author(s)**: Sudeep Salgia, Qing Zhao, Lang Tong
- **Copyright**: Copyright © 2021 Sudeep Salgia, Qing Zhao, Lang Tong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.06325 (`arXiv:2110.06325v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lemmas, and theorems across all eight modules are formally verified
with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Discrete Uniformity Testing (`discrete_distributions.tex`)**: Formalizes the discrete
  composite uniformity testing problem, coincidence statistic $K_1(S)$, exact expected uniform
  coincidence $c_u(n) = n(1 - 1/m)^{n-1}$, Algorithm 1 (Sequential Coincidence Test, SCT), and
  Theorem 1 (`sct_sample_complexity` and explicit-constant `sct_sample_complexity_explicit`).
- **Continuous Uniformity Testing (`continuous_distributions.tex`, `appendix.tex`)**: Formalizes
  $L$-Lipschitz density classes $\mathcal{P}([0,1]; L)$ and $\mathcal{C}_L(\varepsilon)$, uniform
  binning `binnedPMF`, Algorithm 2 (Adaptive Binning Coincidence test, ABC), Lemma 1
  (`lemma_l1_distance`, plus the sharp $\gamma - L/(4m)$ bound `tvDist_binnedPMF_ge_sub_div_four`),
  and Theorem 2 (`abc_sample_complexity`) under the sharp bin-count threshold repair
  $c_0 \ge \max\{28212, 2L\}$ documented in `## Formalization Notes`.
- **Minimax Lower Bound (`continuous_distributions.tex`, `appendix.tex`)**: Formalizes the
  piecewise-linear adversarial family $\mathcal{Q}$, Poissonization via $\mathrm{Po}(2n)$,
  product $\chi^2$-divergence calculation, Le Cam two-point reduction, and Theorem 3
  (`continuous_uniformity_lower_bound` for randomized tests and
  `continuous_uniformity_lower_bound_bool` for deterministic tests, proving the $\Omega(\varepsilon^{-2.5})$
  sample complexity lower bound).
- **Simulations (`simulations.tex`)**: Formalizes the alternating distribution family $p^\gamma$
  (`simAltPMF`) and proves $\|p^\gamma - u\|_1 = \gamma$ (`tvDist_simAltPMF_eq`). The empirical
  Monte Carlo simulation plot (Figure 1) is an experimental evaluation outside the mathematical
  theorem statements.
- **Formalization Notes & Counterexamples (`## Formalization Notes`, `Errata.lean`)**: Documents and formally proves four
  compiled-source discrepancies in `arXiv:2110.06325v1` together with their adjusted formulations.

## Module Inventory

| Module | Contents | Main Declarations |
| --- | --- | --- |
| [`DiscreteDefs.lean`](Papers/arxiv_2110_06325/DiscreteDefs.lean) | Discrete formulation, SCT (Algorithm 1), `simAltPMF` | `discreteAltSet`, `coincidenceCount`, `sctDecision`, `sctSampleCount`, `tvDist_simAltPMF_eq` |
| [`ContinuousDefs.lean`](Papers/arxiv_2110_06325/ContinuousDefs.lean) | Lipschitz densities, binning, ABC (Algorithm 2) | `IsUnitIntervalLipDensity`, `continuousAltSet`, `binnedPMF`, `abcDecision`, `abcSampleCount` |
| [`CoincidenceMGF.lean`](Papers/arxiv_2110_06325/CoincidenceMGF.lean) | Exact `c_u(n)`, Fourier MGF identity, Laplace & Stirling bounds | `integral_coincidenceCount_eq`, `expectedUniformCoincidence_eq`, `integral_exp_coincidenceCount_sub_le` |
| [`CalculusBounds.lean`](Papers/arxiv_2110_06325/CalculusBounds.lean) | Closed-form $\lambda = n e^{-\theta}$ exponent bounds & tail sums | `h0_exponent_bound_pmf`, `h1_exponent_bound`, `sctMinSupport_spec`, `sctEpochSamples_div_le_of_params` |
| [`DiscreteSCT.lean`](Papers/arxiv_2110_06325/DiscreteSCT.lean) | SCT error & expected sample complexity (Theorem 1) | `sct_false_alarm_le`, `sct_miss_detection_le`, `sct_sample_complexity` |
| [`ContinuousABC.lean`](Papers/arxiv_2110_06325/ContinuousABC.lean) | Binning $\ell_1$ preservation (Lemma 1) & ABC (Theorem 2) | `lemma_l1_distance`, `tvDist_binnedPMF_ge_sub_div_four`, `abc_sample_complexity` |
| [`LowerBound.lean`](Papers/arxiv_2110_06325/LowerBound.lean) | Adversarial family $\mathcal{Q}$, Poissonized $\chi^2$, Theorem 3 | `chiSqDiv_poissonizedMix_le`, `continuous_uniformity_lower_bound` |
| [`Errata.lean`](Papers/arxiv_2110_06325/Errata.lean) | Counterexamples & repairs for `arXiv:2110.06325v1` formalization notes | `erratum_abc_breaks_h1_bound`, `erratum_abc_breaks_h0_bound`, `erratum_bounds_for_W_bar_counterexample` |
