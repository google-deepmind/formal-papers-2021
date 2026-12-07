# Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous Bandit

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Vasilii Novitskii and Alexander Gasnikov, *Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous Bandit* (`arXiv:2101.03821v2`, 2021).

## Formalization Notes

The notes below record two minor mathematical discrepancies and two statement tightenings identified in the compiled source `main.tex` (`arXiv:2101.03821v2`) during formalization, together with their formal counterexamples and repairs.

### 1. Kernel $L^2$-Energy Upper Bound (`eq. (7)`, `main.tex` line 401)

- **Source statement**: For the Legendre smoothing kernel $K_\beta$ ($\beta > 2$), `eq. (7)` states
  $$\kappa = \int_{-1}^{1} K_\beta(u)^2\,du \le \sqrt{3}\,\beta^{3/2}.$$
- **Note**: The classical estimate from Bach and Perchet (2016) bounds the $L^2([-1,1])$ norm $\sqrt{\kappa} \le \sqrt{3}\,\beta^{3/2}$ (equivalently $\kappa \le 3\beta^3$) rather than $\kappa$ itself. For every $\beta \in [2, 9/4]$ (in particular for $\beta = 9/4 > 2$), $K_\beta(u) = 3u$ satisfies
  $$\kappa(K_\beta) = \int_{-1}^{1} (3u)^2\,du = 6 > \sqrt{3}\,\beta^{3/2}$$
  (at $\beta = 9/4$, $\sqrt{3}\,(9/4)^{3/2} = 27\sqrt{3}/8 \approx 5.846 < 6$).
- **Formalization & counterexample**: Both the corrected bound $\sqrt{\kappa(K_\beta)} \le \sqrt{3}\,\beta^{3/2}$ (`Polynomial.sqrt_polyakTsybakovKappaSq_polyakTsybakovKernel_le`) and the strict violation on $\beta \in [2, 9/4]$ (`Polynomial.lt_polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Icc`) are proved in `PaperLib/Analysis/OrthogonalPolynomials/PolyakTsybakovKernel.lean`. Note that neither Theorem 1 nor Theorem 2 relies on `eq. (7)`, as both are stated directly in terms of $\kappa$ and $\kappa_\beta$.

### 2. Iteration Complexity Constants in Theorem 2 (`main.tex` lines 597 and 620–635)

- **Source statement**: Theorem 2 applies Algorithm 1 to the regularized objective $f_\gamma(x) = f(x) + \frac{\gamma}{2}\|x - x_0\|^2$ with $\gamma = \varepsilon / R^2$ ($R = \|x_0 - x^*\|$) and states the iteration complexity threshold
  $$N(\varepsilon) = \max\left\{\left(R\sqrt{2A_1}\right)^{\frac{2\beta}{\beta-1}} \frac{n^{2 + \frac{1}{\beta-1}}}{\varepsilon^{2 + \frac{2}{\beta-1}}},\ \left(R\sqrt{2c'A_2}\right)^{2(1+\rho)} \frac{n^{1+\rho}}{\varepsilon^{2(1+\rho)}}\right\},$$
  where $A_2 = c^* \kappa G^2$ and $1 + \ln N \le c' N^{\rho/(\rho+1)}$.
- **Discrepancies**:
  1. **Sum vs. maximum of the two error terms (`eqs. (38)–(39)`, `main.tex` lines 622–630)**: In Step 2, requiring each of the two terms in `eq. (38)` to be at most $\frac{\gamma\varepsilon}{2} = \frac{\varepsilon^2}{2R^2}$ bounds their sum by $\gamma\varepsilon$ rather than $\frac{\gamma\varepsilon}{2}$ (after dividing by $\gamma$, the first term alone already equals $\varepsilon/2$ at $N = N_1$, so adding the positive second term makes the combined upper bound strictly exceed $\varepsilon/2$, yielding $\mathbb{E}[f(\overline{x}_N) - f(x^*)] \le \frac{3}{2}\varepsilon$ when combined with the $\frac{\varepsilon}{2}$ regularization bias in `eq. (37)`). Replacing the factor $2$ under the square roots in $N(\varepsilon)$ by $4$ ensures each term is at most $\frac{\gamma\varepsilon}{4}$, so their sum is at most $\frac{\gamma\varepsilon}{2}$.
  2. **Lipschitz constant of the regularized objective (`main.tex` lines 620–622)**: Applying Theorem 1 to $f_\gamma(x) = f(x) + \frac{\gamma}{2}\|x - x_0\|^2$ on $U_{\tau_1}(Q)$ requires a Lipschitz constant for $f_\gamma$ on $U_{\tau_1}(Q)$, namely $G_\gamma = G + \gamma(\mathrm{diam}(Q) + \tau_1)$, rather than the Lipschitz constant $G$ of $f$ alone (for example, when $f \equiv 0$, $G = 0$ gives $A_2 = 0$, whereas $f_\gamma$ is not $0$-Lipschitz on $Q = [0,1]$).
- **Formalization & counterexamples**: `Papers.arxiv_2101_03821.theorem2IterationBound` and `Papers.arxiv_2101_03821.theorem_2` in [`Papers/arxiv_2101_03821/Convex.lean`](Papers/arxiv_2101_03821/Convex.lean) incorporate the factor $4$, the regularized Lipschitz constant $G_\gamma$, and the explicit constant $c' = (\rho + 1)/\rho$ (`one_add_log_le_mul_rpow`) to establish $\mathbb{E}[f(\overline{x}_N) - f(x^*)] \le \varepsilon$. The counterexample `Papers.arxiv_2101_03821.theorem2_unadjusted_intermediate_bound_counterexample` proves that with factor $2$ in the first branch, the first error term equals $\varepsilon/2$ at $N = N_1$ and the combined two-term bound strictly exceeds $\varepsilon/2$ whenever $N_1 \ge 1$; `Papers.arxiv_2101_03821.regularizedObj_zero_not_zero_lipschitz` proves that $f \equiv 0$ is $0$-Lipschitz while $f_1(x) = \frac{1}{2}x^2$ is not $0$-Lipschitz on $[0, 1]$; and `Papers.arxiv_2101_03821.theorem2_G_without_diam_counterexample` in [`Papers/arxiv_2101_03821/Witnesses.lean`](Papers/arxiv_2101_03821/Witnesses.lean) proves a full joint-hypothesis counterexample showing that using $G$ instead of $G_\gamma$ in $N(\varepsilon)$ breaks $\mathbb{E}[f(\overline{x}_N) - f(x^*)] \le \varepsilon$.

### 3. Statement Tightenings Matching the Source Proofs

- **Strict positivity of the noise parameter ($0 < \sigma$) in Theorems 1 and 2 (`main.tex` lines 323 and 571)**: Assumption 1 states $\sigma \ge 0$, whereas the proof of Theorem 1 explicitly restricts to $\sigma > 0$ (`main.tex` line 571, "If $\sigma > 0$") when substituting the smoothing schedule $\tau_k = \bigl(\frac{3\kappa\sigma^2 n}{2(\beta-1)(\kappa_\beta L)^2}\bigr)^{1/(2\beta)} k^{-1/(2\beta)}$. At $\sigma = 0$, the schedule collapses to $\tau_k = 0$ (`Papers.arxiv_2101_03821.theorem1Tau_sigma_zero` in [`Papers/arxiv_2101_03821/StronglyConvex.lean`](Papers/arxiv_2101_03821/StronglyConvex.lean)), making Algorithm 1's gradient estimator (which divides by $2\tau_k$ at `main.tex` line 225) undefined due to division by zero. Both `theorem_1` and `theorem_2` therefore assume `0 < σ`.
- **Exact regularization parameter ($\gamma = \varepsilon / R^2$) in Theorem 2 (`main.tex` lines 594, 605, and 625)**: The statement of Theorem 2 writes $\gamma \le \varepsilon / R^2$, whereas Steps 1 and 2 of the proof fix $\gamma = \varepsilon / R^2$ (`main.tex` lines 605 and 625). Choosing a strictly smaller $\gamma < \varepsilon / R^2$ inflates the $\alpha_k = 2/(\gamma k)$ step sizes and $1/\gamma$ prefactor without increasing the stated iteration threshold $N(\varepsilon)$, breaking both the Step 2 inequality and the Theorem 2 conclusion. Accordingly, `theorem_2` fixes `γ = ε / R ^ 2`, witnessed by the formal counterexample `Papers.arxiv_2101_03821.theorem2_gamma_lt_counterexample` in [`Papers/arxiv_2101_03821/Convex.lean`](Papers/arxiv_2101_03821/Convex.lean).

## Source & Attribution

- **Title**: *Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous Bandit*
- **Author(s)**: Vasilii Novitskii, Alexander Gasnikov
- **Copyright**: Copyright © 2021 Vasilii Novitskii, Alexander Gasnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03821 (`arXiv:2101.03821v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, assumptions, intermediate bounds, and main theoretical results of `arXiv:2101.03821v2` (Sections 1–3, Algorithm 1, Assumption 1, Theorem 1, and Theorem 2) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Strongly convex case (`Theorem 1`)**: For a $\gamma$-strongly convex objective $f \in \mathcal{F}_{\gamma,\beta}(L)$ ($\beta > 2$, $\gamma, L > 0$) that is $G$-Lipschitz on the Euclidean $\tau_1$-neighborhood of a nonempty convex compact set $Q \subset E$ ($\dim E = n \ge 1$), Algorithm 1 with Polyak–Tsybakov smoothing kernel $K$, smoothing radii $\tau_k = \bigl(\frac{3\kappa\sigma^2 n}{2(\beta-1)(\kappa_\beta L)^2}\bigr)^{1/(2\beta)} k^{-1/(2\beta)}$, and step sizes $\alpha_k = \frac{2}{\gamma k}$ achieves
  $$\mathbb{E}\bigl[f(\overline{x}_N) - f(x^*)\bigr] \le \frac{1}{\gamma}\left(n^{2 - 1/\beta}\frac{A_1}{N^{(\beta-1)/\beta}} + A_2 \frac{n(1 + \ln N)}{N}\right)$$
  under adversarial noise with second moments bounded by $\sigma^2$ ($\sigma > 0$; `theorem_1` and `theorem_1_legendreKernel`).
- **Convex case (`Theorem 2`)**: Applying Algorithm 1 with the settings of Theorem 1 to the quadratically regularized objective $f_\gamma(x) = f(x) + \frac{\gamma}{2}\|x - x_0\|^2$ with $\gamma = \varepsilon / R^2$ ($R \ge \|x_0 - x^*\| > 0$) achieves $\mathbb{E}[f(\overline{x}_N) - f(x^*)] \le \varepsilon$ after $N \ge N(\varepsilon)$ iterations (`theorem_2` and `theorem_2_legendreKernel`).

Two minor constant discrepancies in the source preprint (`eq. (7)` and the constant factors in `Theorem 2`'s iteration threshold) and two proof-aligned statement tightenings (`0 < σ` and `γ = ε / R^2`) are documented with formal counterexamples and repairs in `## Formalization Notes`. The empirical simulation plot in Section 4 (`Figure 2`) is outside the scope of formal proof, while its 3-dimensional quadratic test function is instantiated as a non-vacuity check in `Papers/arxiv_2101_03821/Convex.lean` and fully invoked on `theorem_1_legendreKernel` and `theorem_2_legendreKernel` in `Papers/arxiv_2101_03821/Witnesses.lean`.

## Module Map

- [`Papers/arxiv_2101_03821/Definitions.lean`](Papers/arxiv_2101_03821/Definitions.lean): Higher-order Hölder smoothness (`IsHigherOrderHolderSmoothOn`), quadratic regularization (`regularizedObj`), admissible smoothing kernels (`IsPolyakTsybakovKernel`), Algorithm 1 (`gradientEstimator`, `algorithm1Iterate`, `averagedIterate` via `GameTheory.hilbertProjection`), and adversarial noise assumptions (`AdversarialNoiseAssumptions`).
- [`Papers/arxiv_2101_03821/GradientEstimator.lean`](Papers/arxiv_2101_03821/GradientEstimator.lean): One-step projected strong-convex descent (`one_step_projected_strongConvex_bound`), Jensen averaging (`convexOn_averagedIterate_sub_le`), spherical expectations, and deterministic bias and second-moment bounds (`deterministic_bias_inner_bound`, `deterministic_second_moment_bound`).
- [`Papers/arxiv_2101_03821/ProbabilisticBounds.lean`](Papers/arxiv_2101_03821/ProbabilisticBounds.lean): Expected gradient bias bound (`expected_bias_inner_bound`) and expected squared gradient estimator norm bound (`expected_gradientEstimator_norm_sq_le`) under `AdversarialNoiseAssumptions`.
- [`Papers/arxiv_2101_03821/StronglyConvex.lean`](Papers/arxiv_2101_03821/StronglyConvex.lean): Schedules and constants (`theorem1Tau`, `theorem1Alpha`, `theorem1ConstA1`, `theorem1ConstA2`), telescoping potential bound (`telescoping_distance_sum_nonpos`), harmonic and power sum bounds, Theorem 1 (`theorem_1`, `theorem_1_legendreKernel`), and `σ = 0` schedule degeneracy (`theorem1Tau_sigma_zero`).
- [`Papers/arxiv_2101_03821/Convex.lean`](Papers/arxiv_2101_03821/Convex.lean): Logarithmic-polynomial bound (`one_add_log_le_mul_rpow`), regularized Lipschitz constant (`regularizedLipschitzConst`), iteration complexity threshold (`theorem2IterationBound`), Theorem 2 (`theorem_2`, `theorem_2_legendreKernel`), discrepancy witnesses (`theorem2_unadjusted_intermediate_bound_counterexample`, `regularizedObj_zero_not_zero_lipschitz`, `theorem2_gamma_lt_counterexample`), and Section 4 non-vacuity check (`section4QuadraticObj_joint_hypotheses`).
- [`Papers/arxiv_2101_03821/Witnesses.lean`](Papers/arxiv_2101_03821/Witnesses.lean): Full joint-hypothesis counterexample for `G` vs. `G_γ` in Theorem 2 (`theorem2_G_without_diam_counterexample`) and full 3-dimensional joint-hypothesis witness invoking `theorem_1_legendreKernel` and `theorem_2_legendreKernel` (`section4QuadraticObj_joint_theorem1_and_theorem2_witness`).

## Building

```bash
lake build
```
