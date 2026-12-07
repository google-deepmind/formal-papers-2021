# Formalization of `arXiv:2106.07991v1`: Value-Function-Based Interior-Point Method for Non-Convex Bi-Level Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Large-Slack Divergence in Proposition 2 and Theorem 1

- **Source location**: `arXiv:2106.07991v1` (`BIM0611.tex`), Section 4, Proposition 2 (lines 441–446) and Theorem 1 (lines 450–467), together with Appendix B.4 (Proof of Proposition 2, lines 745–769) and Appendix B.5 (Proof of Theorem 1, lines 771–778).
- **Note**:
  In Eq. (13) (Section 3), the smoothed log-barrier value function is defined as
  $$\varphi_{\mu,\theta,\tau}(x) = \inf_{y \in \mathbb{R}^n} \left\{ F(x, y) + \frac{\theta}{2}\|y\|^2 - \tau \ln\bigl(f^*_\mu(x) - f(x, y)\bigr) \right\},$$
  implicitly restricted to the strict interior domain $f^*_\mu(x) - f(x, y) > 0$, whereas the relaxed value function in Eq. (25) is defined over the bounded-slack band
  $$\psi_\mu(x) = \inf \left\{ F(x, y) \;\middle|\; -1 \le f(x, y) - f^*_\mu(x) \le 0 \right\}.$$
  In Appendix B.4 (lines 748–754), the proof invokes the inequality
  $$F(x, y) \le F(x, y) + \frac{\theta_k}{2}\|y\|^2 - \tau_k \ln\bigl(f^*_{\mu_k}(x) - f(x, y)\bigr)$$
  on the strip $-1 \le f(x, y) - f^*_{\mu_k}(x) < 0$ (where $-\tau_k \ln(f^*_{\mu_k}(x) - f(x, y)) > 0$) to conclude that $\psi_{\mu_k}(x_k) \le \varphi_k(x_k)$ for all $k$. However, $\varphi_k(x_k)$ takes its infimum over all $y$ with $f^*_{\mu_k}(x_k) - f(x_k, y) > 0$, including points with $f^*_{\mu_k}(x_k) - f(x_k, y) > 1$ where $-\tau_k \ln(f^*_{\mu_k}(x_k) - f(x_k, y)) < 0$.

  Under Assumption 1, it is permitted that *only* the upper-level objective $F(x, y)$ (and not the lower-level objective $f(x, y)$) is locally uniformly level-bounded in $y$. When $f(x_k, y_k)$ diverges to $-\infty$ along a sequence $x_k \to \bar{x}$ while $F(x_k, y_k)$ grows sub-logarithmically in $f^*_{\mu_k}(x_k) - f(x_k, y_k)$, the negative barrier term $-\tau_k \ln(f^*_{\mu_k}(x_k) - f(x_k, y_k))$ can drive $\varphi_k(x_k) \to -\infty$ even though $F(x, y)$ is locally uniformly level-bounded in $y$ and $\mathcal{S}(x) \ne \emptyset$ everywhere. Consequently, both $\varphi_k + \delta_{\mathcal{X}} \xrightarrow{e} \varphi + \delta_{\mathcal{X}}$ (Proposition 2) and $\inf_{x \in \mathcal{X}} \varphi_k(x) \to \inf_{x \in \mathcal{X}} \varphi(x)$ (Theorem 1) can fail without an additional lower bound on $f$ or a slack cutoff $f^*_{\mu_k}(x) - f(x, y) \le 1$.

- **Compiling Lean counterexample** (`Papers/arxiv_2106_07991/WitnessesAndErrata.lean`):
  On $\mathcal{X} = [-1, 1] \subset \mathbb{R}^1$ (`erratumConstraintSet`) with $C^\infty$ objectives
  $$F(x, y) = \ln\bigl(1 + \ln(1 + y^2)\bigr), \qquad f(x, y) = x^4 y^4 - 2 x y^2,$$
  and parameter sequence $\mu_{k,1} = \mu_{k,2} = \tau_k = \frac{1}{k+1}$, $\theta_k = \exp\bigl(-8(k+1)^4\bigr)$ (`erratumParamSeq`):
  - `erratum_standingAssumptions` proves that $(F, f)$ satisfies every hypothesis of Assumption 1 (`BVFIMStandingAssumptions`): both $F$ and $f$ are $C^1$, $\mathcal{S}(x)$ is nonempty for all $x \in \mathbb{R}^1$, and $F(x, y)$ is level-bounded in $y$ uniformly in $x$.
  - `erratum_bilevelValue_zero` proves $\varphi(0) = 0$.
  - `erratum_counterexample_refutation` proves that along $x_k = \exp\bigl(-2(k+1)^4\bigr) \in \mathcal{X}$ ($x_k \to 0$),
    $$\liminf_{k \to \infty} \bigl(\varphi_k(x_k) + \delta_{\mathcal{X}}(x_k)\bigr) = -\infty < 0 = \varphi(0) + \delta_{\mathcal{X}}(0)$$
    and
    $$\lim_{k \to \infty} \inf_{x \in \mathcal{X}} \varphi_k(x) = -\infty \ne 0 = \inf_{x \in \mathcal{X}} \varphi(x).$$

- **Sharp amended statements** (`Papers/arxiv_2106_07991/Epiconvergence.lean`):
  Proposition 2 and Theorem 1 hold under any one of the following three sharp conditions:
  1. **Local uniform lower boundedness of $f$** (`epiconverges_barrierValue_add_indicator_of_boundedBelow`, `bvfi_convergence_of_boundedBelow`): adding `IsLocallyUniformlyBoundedBelowOn f X` (for every $\bar{x} \in \mathcal{X}$, there exist $\delta > 0$ and $M \in \mathbb{R}$ such that $f(x, y) \ge M$ for all $x \in B_\delta(\bar{x}) \cap \mathcal{X}$ and $y \in \mathbb{R}^n$), which holds in all standard applications including Section 6.1 (`toyExample_standingAssumptions`) and Section 6.2.
  2. **Level-boundedness of $f$** (`epiconverges_barrierValue_add_indicator_of_f_levelBounded`, `bvfi_convergence_of_f_levelBounded`): under the second branch of Assumption 1 where $f$ itself is locally uniformly level-bounded in $y$ on $\mathcal{X}$, which automatically implies `IsLocallyUniformlyBoundedBelowOn f X`.
  3. **Slack-restricted barrier subproblem** (`epiconverges_constrainedBarrierValue_add_indicator`, `bvfi_constrained_convergence`): retaining Assumption 1 (`BVFIMStandingAssumptions`) verbatim with no extra assumptions on $f$, and restricting the inner barrier subproblem to $-1 \le f(x, y) - f^*_{\mu_k}(x) < 0$ (`constrainedBarrierValue`).

### 2. Regularity and Minimizer-Selection Hypotheses in Proposition 1

- **Source location**: `arXiv:2106.07991v1` (`BIM0611.tex`), Section 3, Proposition 1 (Eqs. (14)–(17)) and Appendix A.1 (Proof of Proposition 1).
- **Note**: The paper's proof of Proposition 1 applies Bonnans–Shapiro Theorem 4.13 and Remark 4.14 assuming pointwise uniqueness of $z^*_\mu(x_0)$ and $y^*_{\mu,\theta,\tau}(x_0)$. To verify envelope differentiability rigorously in `Papers/arxiv_2106_07991/DanskinGradient.lean` (`hasGradientAt_regLLValue` and `hasGradientAt_barrierValue`), the formalization explicitly states the standard Bonnans–Shapiro local regularity conditions: closed-ball local uniqueness of the minimizers at $x_0$, locally bounded minimizer selections $z_{\mathrm{sel}}(x)$ and $y_{\mathrm{sel}}(x)$ on a neighborhood of $x_0$, and strict interior feasibility $f(x_0, y_0) < f^*_\mu(x_0)$ ensuring positivity of the log-barrier denominator $f^*_\mu(x_0) - f(x_0, y_0)$.

### 3. Feasibility Guard $x_k \in \mathcal{X}$ in Lemma 2

- **Source location**: `arXiv:2106.07991v1` (`BIM0611.tex`), Section 4, Lemma 2 (Eq. (26)) and Appendix B.2 (Proof of Lemma 2).
- **Note**: Because locally uniform level-boundedness of $F$ or $f$ is assumed on $\mathcal{X}$ (Definition 2 and Assumption 1(3)), applying that bound along a sequence $x_k \to \bar{x} \in \mathcal{X}$ requires $x_k \in \mathcal{X}$. While the statement of Lemma 2 leaves $x_k \in \mathcal{X}$ implicit (it is automatically enforced via $\delta_{\mathcal{X}}(x_k)$ when Lemma 2 is invoked in the proof of Proposition 2), the formalization in `Papers/arxiv_2106_07991/Epiconvergence.lean` (`le_liminf_relaxedValue`) includes the explicit feasibility guard `hxMem : ∀ k, xSeq k ∈ X`.

## Source & Attribution

- **Title**: *A Value-Function-based Interior-point Method for Non-convex Bi-level Optimization*
- **Author(s)**: Risheng Liu, Xuan Liu, Xiaoming Yuan, Shangzhi Zeng, Jin Zhang
- **Copyright**: Copyright © 2021 Risheng Liu, Xuan Liu, Xiaoming Yuan, Shangzhi Zeng, Jin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07991 (`arXiv:2106.07991v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This repository directory provides a Lean 4 formalization of the mathematical theory in Risheng Liu, Xuan Liu, Xiaoming Yuan, Shangzhi Zeng, and Jin Zhang, *"A Value-Function-based Interior-point Method for Non-convex Bi-level Optimization"* (`arXiv:2106.07991v1`, `BIM0611.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included in scope**: All mathematical definitions, first-order update formulas, differential identities, epiconvergence lemmas, and convergence theorems in Sections 2–4 and Appendices A–B (Proposition 1, Lemmas 1–3, Proposition 2, Theorem 1, and the unified EGBM/IGBM hypergradient identities), together with a complete instantiation of the Section 6.1 non-convex bi-level benchmark problem (Eq. (30)).
- **Excluded from scope**: Empirical numerical simulations and deep-learning benchmark tables/plots on MNIST, FashionMNIST, CIFAR10, Omniglot, and MiniImageNet in Section 6 and Appendices C–D.
- **Disclosed source refinement**: As documented in `## Formalization Notes`, Proposition 2 and Theorem 1 in `arXiv:2106.07991v1` require either local uniform lower boundedness of the lower-level objective $f(x, \cdot)$ (automatic when $f$ is locally uniformly level-bounded) or restricting the log-barrier subproblem to the slack region $-1 \le f(x, y) - f^*_\mu(x) < 0$. Both a counterexample without that slack bound and all three sharp versions of the theorems are formalized.

---

## Source-to-Module Mapping

| Source Reference (`BIM0611.tex`, `arXiv:2106.07991v1`) | Lean 4 Module | Key Declarations (`Papers.arxiv_2106_07991`) |
|:--- |:--- |:--- |
| Sec. 1–2 (Eq. (1), Eq. (3), Eq. (5)) | [`Defs.lean`](Papers/arxiv_2106_07991/Defs.lean) | `llSolSet`, `llValue`, `llValueEReal`, `bilevelValue`, `egbmIterate` |
| Sec. 2 (Eq. (4), Eq. (6), Eq. (7), Eq. (9)) | [`DanskinGradient.lean`](Papers/arxiv_2106_07991/DanskinGradient.lean) | `egbmJacobian`, `egbm_iterate_hasFDerivAt`, `egbm_hasFDerivAt`, `igbm_hypergradient_eq` |
| Sec. 3 (Eq. (12), Eq. (13), Eqs. (18)–(20), Algorithm 1) | [`Defs.lean`](Papers/arxiv_2106_07991/Defs.lean) | `regLLObj`, `regLLValue`, `barrierObj`, `barrierValue`, `bvfiZStep`, `bvfiYStep`, `bvfiGradApprox`, `bvfiOuterStep`, `bvfiOuterIterate` |
| Sec. 3 & App. A, Proposition 1 (Eqs. (16)–(17)) | [`DanskinGradient.lean`](Papers/arxiv_2106_07991/DanskinGradient.lean) | `tendsto_of_unique_isMinOn`, `hasFDerivAt_of_unique_min_selection`, `hasGradientAt_regLLValue`, `hasGradientAt_barrierValue`, `bvfiGradApprox_eq_gradient_formula` |
| Sec. 4 (Definitions 1–2, Assumption 1, Eq. (25)) | [`Defs.lean`](Papers/arxiv_2106_07991/Defs.lean) | `indicatorEReal`, `addIndicatorEReal`, `Epiconverges`, `IsLevelBoundedLocallyUniformlyAt`, `IsLevelBoundedLocallyUniformlyOn`, `IsLocallyUniformlyBoundedBelowOn`, `BVFIMStandingAssumptions`, `BVFIParameterSeq`, `relaxedValue` |
| Sec. 4 & App. B.1, Lemma 1 | [`Epiconvergence.lean`](Papers/arxiv_2106_07991/Epiconvergence.lean) | `limsup_regLLValueEReal_le`, `eventually_regLLValue_le_add` |
| Sec. 4 & App. B.2, Lemma 2 | [`Epiconvergence.lean`](Papers/arxiv_2106_07991/Epiconvergence.lean) | `le_liminf_relaxedValue` |
| Sec. 4 & App. B.3, Lemma 3 | [`Epiconvergence.lean`](Papers/arxiv_2106_07991/Epiconvergence.lean) | `limsup_barrierValue_le`, `limsup_constrainedBarrierValue_le` |
| Sec. 4 & App. B.4, Proposition 2 | [`Epiconvergence.lean`](Papers/arxiv_2106_07991/Epiconvergence.lean) | `epiconverges_barrierValue_add_indicator_of_boundedBelow`, `epiconverges_barrierValue_add_indicator_of_f_levelBounded`, `epiconverges_constrainedBarrierValue_add_indicator` |
| Sec. 4 & App. B.5, Theorem 1 | [`Epiconvergence.lean`](Papers/arxiv_2106_07991/Epiconvergence.lean) | `tendsto_argmin_of_epiconverges`, `bvfi_convergence_of_boundedBelow`, `bvfi_convergence_of_f_levelBounded`, `bvfi_constrained_convergence` |
| Sec. 6.1 (Eq. (30)) & Sec. 4 formalization note witness | [`WitnessesAndErrata.lean`](Papers/arxiv_2106_07991/WitnessesAndErrata.lean) | `toyUpperObj`, `toyLowerObj`, `toyLowerObj_nonSingleton_llSolSet`, `toyExample_standingAssumptions`, `toyExample_optimal_value_zero`, `toyExample_bvfi_convergence`, `erratum_counterexample_refutation` |
