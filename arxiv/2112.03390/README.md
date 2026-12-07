# On the Computation of a Non-Parametric Estimator by Convex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Akshay Seshadri and Stephen Becker, *"On the computation of a non-parametric estimator by convex optimization"* (`arXiv:2112.03390v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source of Akshay Seshadri and Stephen Becker, *"On the computation of a non-parametric estimator by convex optimization"* (`arXiv:2112.03390v1`).

### 1. Nonnegativity of $\Phi_r(x, y; \phi, \alpha)$ (Section 1, line 107)

- **Source statement**: After defining $\Phi_r(x, y; \phi, \alpha)$ for $r \ge 0$ in Eq. `\label{eqn:Phi_r}`, Section 1 (line 107) writes that *"we have $\Phi_r \ge 0$"*.
- **Note**: Pointwise nonnegativity on $(\mathcal{X} \times \mathcal{X}) \times (\mathcal{F} \times \mathbb{R}_+)$ does not hold off the diagonal $x = y$. Whenever $g^T x < g^T y$ and $\phi = 0$, the log-moment-generating terms vanish ($F_0(A(x)) = F_0(A(y)) = 0$), leaving $\Phi_r(x, y; 0, \alpha) = g^T x - g^T y + 2\alpha r < 0$ for $0 < \alpha < (g^T y - g^T x) / (2r)$ (or for all $\alpha > 0$ when $r = 0$).
- **Counterexample and repair (`Papers.arxiv_2112_03390.SaddlePoint`)**:
  - `exists_bernoulli_phiObj_neg` exhibits an explicit Bernoulli good pair with $r \ge 0$, $x, y \in \mathcal{X}$, $\phi = 0 \in \mathcal{F}$, and $\alpha > 0$ such that $\Phi_r(x, y; \phi, \alpha) < 0$.
  - `two_mul_alpha_mul_r_le_phiObj_diag`, `phiBarObj_nonneg`, and `phiStar_nonneg` establish the intended nonnegativity statements used in the remainder of the paper: $\Phi_r(x, x; \phi, \alpha) \ge 2\alpha r \ge 0$ along the diagonal, $\overline{\Phi}_r(\phi, \alpha) = \sup_{x, y \in \mathcal{X}} \Phi_r(x, y; \phi, \alpha) \ge 0$, and $\Phi_*(r) \ge 0$.

### 2. Coercivity of $\Theta^{x, y}$ and $\Phi_r^\alpha(x, y; \cdot)$ on $\mathcal{F}$ (Section 2, lines 238–242)

- **Source statement**: In the proof of Lemma 1 (`\label{lemma:xy_phi_saddle_point_existence}`, lines 238–242), the text states that $\Theta^{x, y}(\phi)$ and $\Phi_r^\alpha(x, y; \phi)$ are coercive in $\phi \in \mathcal{F}$, i.e., $\lim_{\|\phi\| \to \infty} \Phi_r^\alpha(x, y; \phi) = \infty$.
- **Note**: By hypothesis, the finite-dimensional estimator space $\mathcal{F}$ contains all constant functions (for any nontrivial model, $\dim \mathcal{F} \ge 1$). Because $\Theta^{x, y}(\phi + s) = \Theta^{x, y}(\phi)$ and $\Phi_r^\alpha(x, y; \phi + s) = \Phi_r^\alpha(x, y; \phi)$ for every $s \in \mathbb{R}$, both functionals are constant along the line of constant functions and therefore cannot tend to $+\infty$ along `Filter.cocompact ℱ`.
- **Counterexample and repair (`Papers.arxiv_2112_03390.SaddlePoint`)**:
  - `not_tendsto_thetaObj_cocompact` and `not_tendsto_phiAlphaObj_cocompact` prove that whenever $\mathbb{P} \neq 0$, neither $\Theta^{x, y}$ nor $\Phi_r^\alpha(x, y; \cdot)$ tends to $+\infty$ along `Filter.cocompact ℱ`.
  - `tendsto_thetaObj_cocompact_of_isCompl` and `tendsto_phiAlphaObj_cocompact_of_isCompl` prove coercivity on any linear complement $\mathcal{F}_0$ of `aeConstSubmodule P ℱ` in $\mathcal{F}$. By shift invariance, the infimum over $\mathcal{F}$ equals the infimum over $\mathcal{F}_0$, which suffices for saddle-point existence (`exists_isSaddlePointOn_phiAlphaObj`).

## Source & Attribution

- **Title**: *On the computation of a non-parametric estimator by convex optimization*
- **Author(s)**: Akshay Seshadri, Stephen Becker
- **Copyright**: Copyright © 2021 Akshay Seshadri, Stephen Becker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.03390 (`arXiv:2112.03390v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, constructions, intermediate lemmas, propositions, and examples proved in Sections 1 and 2 of `arXiv:2112.03390v1` under standard Lean axioms:

- **Good pairs, Hellinger variational duality, and $\epsilon$-risk** (`Papers.arxiv_2112_03390.GoodPair`): formalizes parametric probability density families $p_\mu$ with respect to a $\sigma$-finite reference measure $\mathbb{P}$, the log-moment-generating functional $F_\phi(\mu)$, Juditsky–Nemirovski good pairs $(\mathcal{D}, \mathcal{F})$ (Definition 1), Hellinger affinity $\mathrm{AffH}(\mu, \nu)$ and its log-MGF variational identity, and worst-case $\epsilon$-risk $\mathcal{R}(\widehat{g}; \epsilon)$, minimax risk $\mathcal{R}_*(\epsilon)$, and affine risk $\mathcal{R}_{\mathrm{aff}}(\epsilon)$ (Definition 2).
- **Direct product of good pairs, repeated outcomes, and discrete distributions** (`Papers.arxiv_2112_03390.DirectProduct`): proves closure of good pairs under finite nonempty direct products (Definition 3), formalizes the reduction for $R_l$ repeated observations per measurement type, and constructs the discrete distribution good pair on the relatively open standard simplex (Example 1).
- **Saddle-point structure, coercivity, and dual characterization** (`Papers.arxiv_2112_03390.SaddlePoint`): establishes convexity/concavity and continuity of $\Phi_r(x, y; \phi, \alpha)$ and $\Phi_r^\alpha(x, y; \phi)$, proves Sion–Kakutani minimax duality for $\Phi_*(r)$, proves coercivity modulo $\mathbb{P}$-almost-everywhere constants, and proves saddle-point existence and canonical dual characterization $\phi_* = \frac{\alpha}{2} \ln(p_{A(x^*)} / p_{A(y^*)})$ at fixed $\alpha > 0$ (Lemma 1).
- **Hellinger-affinity reduction and $\epsilon$-risk bound** (`Papers.arxiv_2112_03390.EstimatorRisk`): proves the reduced Hellinger-affinity formula for $2\Phi_*(r)$ (Proposition 1), defines the closed-form canonical estimator $\widehat{g}_* = \phi_* + \frac{1}{2}(g^T x^* + g^T y^*)$, verifies agreement of its shift constant with the Juditsky–Nemirovski constant at a saddle point, and proves the exponential Chernoff/Markov tail bound yielding $\mathcal{R}(\widehat{g}_*; \epsilon) \le \Phi_*(\ln(2/\epsilon)) + \delta$ (Proposition 2).

Background near-minimax optimality bounds from Juditsky & Nemirovski (2009) cited in Section 1 for motivational context are not proved in `arXiv:2112.03390v1` and are not required for Lemma 1 or Propositions 1–2. Two minor statement discrepancies in `arXiv:2112.03390v1` (global vs. minimax nonnegativity of $\Phi_r$, and coercivity on $\mathcal{F}$ vs. modulo $\mathbb{P}$-almost-everywhere constants) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Source-to-Lean Mapping

| Source item (`arXiv:2112.03390v1`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Definition 1 | `GoodPair` | `IsProbabilityDensity`, `logMgf`, `IsGoodPair` |
| Definition 2 ($\epsilon$-risk, minimax & affine risk) | `GoodPair` | `worstCaseTailProb`, `epsRisk`, `minimaxEpsRisk`, `affineEpsRisk` |
| Eqs. `\label{eqn:JN_estimator}`, `\label{eqn:JN_estimator_constant}` | `EstimatorRisk` | `jnEstimatorConstant`, `jnEstimator`, `jnEstimatorConstant_canonicalPhi_eq` |
| Definition 3 | `DirectProduct` | `directProductParamSet`, `directProductDensity`, `directProductSubmodule`, `IsGoodPair.directProduct` |
| Multiple-outcomes reduction | `DirectProduct` | `repeatedDirectProductEstimator`, `IsGoodPair.repeatedDirectProduct`, `log_hellingerAffinity_repeatedDirectProduct` |
| Section 1.1, Example 1 (Discrete distributions) | `DirectProduct` | `openStdSimplex`, `discreteDensity`, `isGoodPair_discrete`, `hellingerAffinity_discrete` |
| Eqs. `\label{eqn:affH}`, `\label{eqn:canonical_estimator}` | `GoodPair`, `SaddlePoint`, `EstimatorRisk` | `hellingerAffinity`, `canonicalPhi`, `canonicalEstimator` |
| Lemma 1 | `SaddlePoint` | `exists_isSaddlePointOn_phiAlphaObj`, `eq_canonicalPhi_add_const_ae_of_isSaddlePointOn`, `isSaddlePointOn_canonicalPhi_of_isSaddlePointOn`, `isSaddlePointOn_canonicalPhi_of_isMaxOn` |
| Proposition 1 | `EstimatorRisk` | `exists_isMaxOn_hellingerObj`, `bddBelow_hellingerAlphaSet`, `two_mul_phiStar_eq_sInf_hellingerAffinity` |
| Proposition 2 | `EstimatorRisk` | `worstCaseTailProb_canonicalEstimator_le`, `epsRisk_canonicalEstimator_le`, `affineEpsRisk_le_phiStar_add_delta` |
