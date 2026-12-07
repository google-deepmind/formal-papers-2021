# Online Stochastic Gradient Methods Under Sub-Weibull Noise and the Polyak-Łojasiewicz Condition

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies encountered while formalizing Seunghyun Kim, Liam Madden, and Emiliano Dall'Anese, *"Online Stochastic Gradient Methods Under Sub-Weibull Noise and the Polyak-{\L}ojasiewicz Condition"* (`arXiv:2108.03285v2`, `paper_CDC.tex`).

### 1. Lemma 2.4 (`paper_CDC.tex`, lines 440–447)

- **Source statement**: For $X \sim \mathrm{subW}(\theta, K)$ under Definition 3(ii) ($\|X\|_p \le K p^\theta$ for all $p \ge 1$) with $\theta, K > 0$, the bound
  $$|X| \le K \log^\theta(2\delta^{-1})\left(\frac{2e}{\theta}\right)^\theta$$
  holds with probability $1 - \delta$ for every $\delta \in (0, 1)$.
- **Note**: In the standard Markov-inequality derivation from $\|X\|_p \le K p^\theta$, the exponent $p = \frac{2}{\theta}\log(2\delta^{-1})$ satisfies $p \ge 1$ if and only if $\delta \le 2 e^{-\theta/2}$. When $\theta \le 2 \log 2$ (covering sub-Gaussian $\theta = 1/2$ and sub-exponential $\theta = 1$ variables), $2 e^{-\theta/2} \ge 1$ so the inequality holds for all $\delta \in (0, 1)$. For larger $\theta$ and $\delta$ sufficiently close to $1$, the inequality fails. Note that $0 < \delta \le 2 e^{-\theta/2}$ is the exact Markov $p \ge 1$ threshold rather than the tight failure boundary for a specific distribution (e.g., for the deterministic variable $X \equiv 1$, the bound fails whenever $K \log^\theta(2\delta^{-1})(2e/\theta)^\theta < 1$).
- **Counterexample (`Papers.arxiv_2108_03285.erratum_lemma4_counterexample`)**: Take the deterministic random variable $X \equiv 1$ on a singleton probability space with $\theta = 10$, $K = 1$, and $\delta = 1/2$. Then $\|X\|_p = 1 \le p^{10}$ for all $p \ge 1$, so $X \sim \mathrm{subW}(10, 1)$, whereas
  $$K \log^{10}(2\delta^{-1})\left(\frac{2e}{10}\right)^{10} = \left(\frac{2e \log 4}{10}\right)^{10} < 1 = |X|,$$
  so $\mathbb{P}[|X| \le \varepsilon] = 0 < 1 - \delta = 1/2$.
- **Amended formalization**: `IsSubWeibullMoment.prob_abs_le` proves the bound under the exact Markov $p \ge 1$ range $0 < \delta \le 2 e^{-\theta/2}$ (distinguished from the constant-rv failure boundary), and `IsSubWeibullMoment.prob_abs_le_of_theta_le` deduces the unrestricted range $\delta \in (0, 1)$ whenever $\theta \le 2 \log 2$. Inheriting this restriction from Lemma 2.4, Theorem 3.1(2) (`ogd_high_prob_regret_le`) and Remark 1 (`ogd_static_high_prob_regret_le`) apply Lemma 2.4 at exponent $2\theta$ and therefore require $0 < \delta \le 2 e^{-\theta}$ (with `ogd_high_prob_regret_le_of_theta_le` covering all $\delta \in (0, 1)$ when $\theta \le \log 2$), while Theorem 4.1(2) (`opgm_high_prob_regret_le`) requires $0 < \delta \le 2 e^{-\theta/2}$ (with `opgm_high_prob_regret_le_of_theta_le` covering all $\delta \in (0, 1)$ when $\theta \le 2 \log 2$).

### 2. Corollary 3.2 (`paper_CDC.tex`, lines 511–518)

- **Source statement**: Under the hypotheses of Theorem 3.1,
  $$\limsup_{t \to \infty} r_t \le \frac{1}{2\mu} \bar{e} + \frac{L}{\mu} \bar{\psi} \quad \text{a.s.}$$
  where $\bar{e} = \sup_t \mathbb{E}[\|\mathbf{e}_t\|^2]$.
- **Note**: The quantity $\bar{e} = \sup_t \mathbb{E}[\|\mathbf{e}_t\|^2]$ controls the expected squared gradient noise, whereas the almost-sure trajectory $r_t(\omega)$ can persistently exceed $\frac{1}{2\mu}\bar{e} + \frac{L}{\mu}\bar{\psi}$ on events of positive probability whenever $\|\mathbf{e}_t(\omega)\|^2$ exceeds its expectation infinitely often.
- **Counterexample (`Papers.arxiv_2108_03285.erratum_corollary1_counterexample`)**: On $\Omega = \{\mathrm{true}, \mathrm{false}\}$ with fair probability measure $\mathbb{P}(\{\mathrm{true}\}) = \mathbb{P}(\{\mathrm{false}\}) = 1/2$, take the static quadratic $f_t(x) = \frac{1}{2}x^2$ on $\mathbb{R}$ ($L = 1$, $\mu = 1$, $f_t^* = 0$, $\bar{\psi} = 0$) initialized at $x_0 = 0$ with gradient noise $e_t(\mathrm{true}) = 1$ and $e_t(\mathrm{false}) = 0$. All assumptions of Theorem 3.1 hold with $\bar{e} = \sup_t \mathbb{E}[\|e_t\|^2] = 1/2$, so the stated right-hand side equals $1/4$, while for $\omega = \mathrm{true}$ (an event of probability $1/2 > 0$) we have $x_t(\mathrm{true}) = -1$ and $r_t(\mathrm{true}) = 1/2$ for every $t \ge 1$, giving $\limsup_{t \to \infty} r_t(\mathrm{true}) = 1/2 > 1/4$.
- **Amended formalization**: `ogd_limsup_expected_regret_le` establishes the bound for expected asymptotic regret $\limsup_{t \to \infty} \mathbb{E}[r_t] \le \frac{1}{2\mu}\bar{e} + \frac{L}{\mu}\bar{\psi}$, and `ogd_ae_limsup_regret_le` establishes the almost-sure bound $\limsup_{t \to \infty} r_t \le \frac{1}{2\mu}\bar{e} + \frac{L}{\mu}\bar{\psi}$ a.s. when $\|\mathbf{e}_t\|^2 \le \bar{e}$ holds almost surely for all $t$.

### 3. Proof Step and Hypotheses in Theorem 4.1 (`paper_CDC.tex`, lines 768–778)

- **Source step**: To bound $\frac{1}{2L}|\mathcal{A}_{g_t}(\mathbf{x}_t, 1/L) - \tilde{\mathcal{A}}_{g_t}(\mathbf{x}_t, 1/L)| \le \|\mathbf{e}_t\| D$, lines 768–772 substitute the one-sided upper bound $\mathcal{A}_{g_t}(\mathbf{x}_t, 1/L) \le -2L \Phi(\mathbf{x}_{t+1})$ directly inside the absolute value $|\mathcal{A}_{g_t} - \tilde{\mathcal{A}}_{g_t}|$, which only bounds $\tilde{\mathcal{A}}_{g_t} - \mathcal{A}_{g_t}$ from above without bounding $\mathcal{A}_{g_t} - \tilde{\mathcal{A}}_{g_t}$ from above.
- **Resolution (`Papers.arxiv_2108_03285.opgm_perturbation_le`)**: Applying minimality symmetrically at both the inexact proximal iterate $\mathbf{x}_{t+1} = \mathrm{prox}_{g_t/L}(\mathbf{x}_t - \frac{1}{L}\mathbf{v}_t)$ and the exact proximal point $\mathbf{y}^* = \mathrm{prox}_{g_t/L}(\mathbf{x}_t - \frac{1}{L}\nabla f_t(\mathbf{x}_t))$ yields both $\Phi(\mathbf{x}_{t+1}) - \Phi^* \le \|\mathbf{e}_t\| \|\mathbf{x}_{t+1} - \mathbf{x}_t\|$ and $\Phi^* - \Phi(\mathbf{x}_{t+1}) \le \|\mathbf{e}_t\| \|\mathbf{y}^* - \mathbf{x}_t\|$, proving `opgm_perturbation_le` unconditionally with bound $\|\mathbf{e}_t\| \max(\|\mathbf{x}_{t+1} - \mathbf{x}_t\|, \|\mathbf{y}^* - \mathbf{x}_t\|)$ and completing the proof of Theorem 4.1 (`opgm_expected_regret_le` and `opgm_high_prob_regret_le`), subject to three explicit clarifications in the formalization:
  1. **Sharp exact proximal-step distance ($\|\mathbf{y}^* - \mathbf{x}_t\| \le D$)**: Bounding $\Phi^* - \Phi(\mathbf{x}_{t+1}) \le \|\mathbf{e}_t\| D$ in `opgm_regret_unravel_le` and Theorem 4.1 requires $\|\mathbf{y}^* - \mathbf{x}_t\| \le D$ (where $D$ is the diameter of $\mathcal{D}$). While `IsStochasticOPGM` matches the algorithm definition directly and `opgm_perturbation_le` needs no containment assumption, `opgm_regret_unravel_le`, `opgm_expected_regret_le`, `opgm_high_prob_regret_le`, and `opgm_high_prob_regret_le_of_theta_le` take $\|\mathbf{y}^* - \mathbf{x}_t\| \le D$ explicitly; this holds automatically whenever $\mathrm{dom}(g_t) \subseteq \mathcal{D}$ (as when $g_t : \mathcal{D} \to \mathbb{R} \cup \{+\infty\}$ is extended by $+\infty$ outside $\mathcal{D}$), captured in `opgm_expected_regret_le_of_dom_subset` and `opgm_high_prob_regret_le_of_dom_subset`.
  2. **Totalization in `totalVariation` for composite objectives**: `totalVariation` evaluates $F_t(\mathbf{z}) = f_t(\mathbf{z}) + (g_t(\mathbf{z})).\mathrm{toReal}$ over $\mathcal{D}$, matching the source paper verbatim whenever $g_t$ is finite on $\mathcal{D}$ (as in Definition 2), while mapping $g_t(\mathbf{z}) = +\infty$ to $0$ via `EReal.toReal` if $g_t$ takes $+\infty$ on proper subsets of $\mathcal{D}$ (in the proof, $g_t(\mathbf{x}_{t+1}), g_{t+1}(\mathbf{x}_{t+1}) < +\infty$ always hold at the iterates).
  3. **Inherited tail-probability range**: `opgm_high_prob_regret_le` (Theorem 4.1(2)) inherits the Markov $p \ge 1$ restriction $0 < \delta \le 2 e^{-\theta/2}$ from Lemma 2.4, with `opgm_high_prob_regret_le_of_theta_le` establishing the unrestricted range $\delta \in (0, 1)$ whenever $\theta \le 2 \log 2$.

## Source & Attribution

- **Title**: *Online Stochastic Gradient Methods Under Sub-Weibull Noise and the Polyak-{\L}ojasiewicz Condition*
- **Author(s)**: Seunghyun Kim, Liam Madden, Emiliano Dall'Anese
- **Copyright**: Copyright © 2021 Seunghyun Kim, Liam Madden, Emiliano Dall'Anese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03285 (`arXiv:2108.03285v2`); DOI: https://doi.org/10.1109/CDC51059.2022.9993166; 2022 IEEE 61st Conference on Decision and Control (CDC), 3499–3506, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Lean 4 Modules**: `Papers/arxiv_2108_03285/*.lean` (`Papers.arxiv_2108_03285.{SubWeibull,OnlinePL,OnlineOGD,OnlineOPGM}`)
- **Axiom Profile**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers all mathematical definitions, assumptions, lemmas, propositions, theorems, and remarks in Sections 2–4 of `arXiv:2108.03285v2`:

- **Section 2.1 (Modeling and Definitions)**: Smoothness with Lipschitz gradient (`HasSmoothGradOn`) and the convex-domain descent inequality (`HasSmoothGradOn.descent_le`), proper convex lower semicontinuous regularizers (`IsProperConvexLsc`), optimal value attainment (`HasBoundedOptimalOn`), temporal variability metrics (`optimalVariation`, `pointwiseVariation`, `uniformVariation`, `totalVariation`, `pointwiseTotalVariation`, `supTotalVariation`), the Polyak–Łojasiewicz inequality (`IsPolyakLojasiewiczOn`), and the proximal-Polyak–Łojasiewicz condition (`proxPLQuantity`, `IsProximalPLOn`).
- **Section 2.2 (Sub-Weibull Random Variables)**: Tail and polynomial $L^p$-moment characterizations (`IsSubWeibullTailDef`, `IsSubWeibullMoment`), closure under scalar multiplication, translation, sums, monotonicity, and positive powers (Lemmas 2.1–2.3), and exponential high-probability tail bounds (Lemma 2.4).
- **Section 3 (Online Stochastic Gradient Descent)**: Sub-Weibull gradient error model (`HasSubWeibullGradNoise`), inexact online gradient descent (`IsStochasticOGD`), expected and high-probability regret bounds (Theorem 3.1), asymptotic convergence bounds (Corollary 3.2; see `## Formalization Notes`), static optimization and pointwise-variation refinements (Remarks 1–2), and multiplicative error models (Section 3.2).
- **Section 4 (Stochastic Proximal-Gradient Method)**: Stochastic online proximal-gradient iteration (`IsStochasticOPGM`), perturbed proximal curvature functional (`inexactProxPLQuantity`), expected and high-probability regret bounds (Theorem 4.1), and an instantiation for $\ell_1$-regularized least squares (`isProximalPLOn_l1_leastSquares`).

Section 5 contains Monte Carlo numerical simulations and is outside the theorem-proving scope.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Modeling and Definitions) | `Papers/arxiv_2108_03285/OnlinePL.lean` | `HasSmoothGradOn`, `HasSmoothGradOn.descent_le`, `IsProperConvexLsc`, `HasBoundedOptimalOn`, `totalVariation`, `IsPolyakLojasiewiczOn`, `proxPLQuantity`, `IsProximalPLOn`, `ogd_regret_unravel_le`, `opgm_perturbation_le`, `opgm_regret_unravel_le` |
| Section 2.2 (Sub-Weibull random variables) | `Papers/arxiv_2108_03285/SubWeibull.lean` | `IsSubWeibullMoment`, `IsSubWeibullTailDef`, `IsSubWeibullMoment.const_mul`, `IsSubWeibullMoment.const_add`, `IsSubWeibullMoment.add`, `IsSubWeibullMoment.mono`, `IsSubWeibullMoment.abs_rpow`, `IsSubWeibullMoment.sq`, `IsSubWeibullMoment.prob_abs_le`, `IsSubWeibullMoment.prob_abs_le_of_theta_le` |
| Section 3 (Online Stochastic Gradient Descent) | `Papers/arxiv_2108_03285/OnlineOGD.lean` | `HasSubWeibullGradNoise`, `IsStochasticOGD`, `ogd_expected_regret_le`, `ogd_high_prob_regret_le`, `ogd_high_prob_regret_le_of_theta_le`, `ogd_expected_regret_envelope_le`, `ogd_limsup_expected_regret_le`, `ogd_ae_limsup_regret_le`, `ogd_static_high_prob_regret_le`, `ogd_expected_regret_pointwise_variation_le`, `ogd_multiplicative_error_subWeibull` |
| Section 4 (Stochastic Proximal-Gradient Method) | `Papers/arxiv_2108_03285/OnlineOPGM.lean` | `IsStochasticOPGM`, `inexactProxPLQuantity`, `opgm_expected_regret_le`, `opgm_high_prob_regret_le`, `opgm_high_prob_regret_le_of_theta_le`, `opgm_expected_regret_le_of_dom_subset`, `opgm_high_prob_regret_le_of_dom_subset`, `isProperConvexLsc_abs_ereal`, `isProximalPLOn_l1_leastSquares` |
