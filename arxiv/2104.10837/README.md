# Formalization of *Robust Certification for Laplace Learning on Geometric Graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in *Robust Certification for Laplace Learning on Geometric Graphs* by Matthew Thorpe and Bao Wang (`arXiv:2104.10837v1`).

## Formalization Notes

The notes below record the statement discrepancies encountered while formalizing Matthew Thorpe and Bao Wang, *Robust Certification for Laplace Learning on Geometric Graphs* (`arXiv:2104.10837v1`, compiled `main.tex`), together with the compiling Lean 4 counterexamples and amended statements.

### 1. Vanishing of $\log(\sqrt{\beta}/\varepsilon)$ at the lower endpoint $\beta = \varepsilon^2$

- **Source location**: `arXiv:2104.10837v1`, `main.tex` lines 534–547 (Theorem 1, Equation (3)), lines 572–580 (Corollary 1), lines 594–597 (Theorem 2), and lines 1262–1282 (Theorem 3).
- **Note**: The parameter range allows $\beta \in [\varepsilon^2, 1]$, including the lower endpoint $\beta = \varepsilon^2$ where $\sqrt{\beta}/\varepsilon = 1$ and hence $\log(\sqrt{\beta}/\varepsilon) = 0$. At that endpoint, both the error tolerance $\delta = (C\varepsilon/\sqrt{\beta})\log(\sqrt{\beta}/\varepsilon)$ and the interior margin $\tau = (C_0\varepsilon/\sqrt{\beta})\log(\sqrt{\beta}/\varepsilon)$ vanish. The literal conclusions then force exact interpolation $u'(x') = \ell(x')$ everywhere in Theorem 3, $0$-robustness of continuous Laplace regression in Theorem 1, and exact recovery $u(\hat{x}_i; \hat{D}_N) = \ell(x_i)$ in Theorem 2, all of which fail for non-constant Lipschitz label functions.
- **Lean counterexamples**:
  - `Papers.arxiv_2104_10837.exists_counterexample_theorem_app_Conv_at_eps_sq` (`Convergence.lean`): on the admissible ball $\Omega = B(0, 2) \subset \mathbb{R}^3$ with uniform probability density, indicator kernel $\eta = \mathbf{1}_{[0,1]}$, Lipschitz label function $\ell(x) = \|x\|$, and parameters $\varepsilon = 1/2$, $\beta = \varepsilon^2 = 1/4$, constructs a $3$-point dataset satisfying all standing and local hypotheses of Theorem 3 for which $|u'(x'_0) - \ell(x'_0)| = 1/2 > 0$.
  - `Papers.arxiv_2104_10837.exists_counterexample_RobRadCorDat_at_eps_sq` (`Main.lean`): on $\Omega = B(0, 2) \subset \mathbb{R}^3$ with uniform probability density, admissible Lipschitz tent kernel $\eta(t) = \max(0, 2 - t)$, and $\ell(x) = x_0$, shows that for any constants $C_0, \varepsilon_0, C, c > 0$ with $c < C$, there exist $N$, $\varepsilon \in (0, \varepsilon_0)$, $\beta = \varepsilon^2$, $r \in (0, c\sqrt{\beta}\varepsilon)$, and $\Omega' = B(0, 1) \subseteq \Omega \setminus \partial_\tau \Omega$ such that both the literal $\delta$-robustness radius event and the literal perturbed accuracy event fail with probability strictly greater than $C N e^{-c N \beta \varepsilon^3}$.
- **Amended statements**: `theorem_app_Conv` (`Convergence.lean`), `theorem_Setting_Robust_RobRadCorDat`, `theorem_MainRes_LargeDataLimit`, and `corollary_MainRes_LapClass` (`Main.lean`) replace $\log(\sqrt{\beta}/\varepsilon)$ by $1 + \log(\sqrt{\beta}/\varepsilon)$, which stays strictly positive at $\beta = \varepsilon^2$ and matches $\log(\sqrt{\beta}/\varepsilon)$ up to a constant factor whenever $\sqrt{\beta}/\varepsilon$ is bounded away from $1$.

### 2. Evaluation domain in the displayed $\delta$-robustness radius formula

- **Source location**: `arXiv:2104.10837v1`, `main.tex` lines 505–518 (Definition 1), invoked in Theorem 1 (lines 534–547) and Corollary 1 (lines 572–580).
- **Note**: The displayed formula in Definition 1 writes
  $$\mathcal{R}_\delta(\Omega', u, D_N) = \inf_{r > 0}\left\{ \forall x_i \in \Omega_N \cap \Omega'\,\exists \hat{x}_i \in B(x_i, r)\text{ s.t. }\sup_{x \in \Omega_N} |u(x; D_N) - u(\hat{x}; \hat{D}_N)| > \delta \right\},$$
  taking the inner supremum over all $x \in \Omega_N$ rather than $x \in \Omega_N \cap \Omega'$ (and placing $\forall x_i \in \Omega_N \cap \Omega'$ outside the choice of perturbation). Consequently, instabilities at sample points outside $\Omega'$—such as points near $\partial\Omega$ or near the decision boundary $\ell = 1/2$ that $\Omega'$ or $\Omega_\delta$ is explicitly constructed to exclude—force the literal radius to vanish even when predictions on $\Omega'$ are completely invariant. In Appendix A (`main.tex` lines 1557–1558), the proof of Corollary 1 indeed evaluates $|v(x) - \hat{v}(\hat{x})|$ only for $x \in \Omega_N \cap \Omega_\delta$.
- **Lean counterexample**: `Papers.arxiv_2104_10837.exists_paperLiteralRobustnessRadius_zero_lt_robustnessRadius` (`Defs.lean`) constructs a $3$-point dataset on $\Omega = B(0, 2) \subset \mathbb{R}^3$ with the admissible tent kernel and binary Graph Laplacian classifier such that predictions on $\Omega' = B(0, 1/2)$ are unconditionally invariant (`robustnessRadius = ⊤`), while the literal formula `paperLiteralRobustnessRadius` evaluates to $0$ due to an unlabeled point outside $\Omega'$ lying on the $1/2$ classification threshold.
- **Amended definition and statements**: `robustnessRadius` (`Defs.lean`) restricts the evaluation supremum to $x_j \in \Omega'$ (with the perturbation ranging over all $\hat{x}$ satisfying $\mathrm{dist}(x_k, \hat{x}_k) < r$ for all $k$), and is used in `theorem_Setting_Robust_RobRadCorDat` and `corollary_MainRes_LapClass` (`Main.lean`).

### Formalization alignment notes

- In Theorem 2 (`main.tex` lines 594–597), the statement assumes the hypotheses of Theorem 1 (including the interior subset $\Omega' \subseteq \Omega \setminus \partial_\tau \Omega$) and the Appendix A proof (`main.tex` lines 1524–1539) derives the error bound via Theorem 3 on $\Omega_N \cap \Omega'$, although the displayed maximum writes $\max_{\hat{x} \in \hat{\Omega}_N}$. Accordingly, `theorem_MainRes_LargeDataLimit` (`Main.lean`) states the uniform error bound over $x_i \in \Omega_N \cap \Omega'$.
- In the Appendix A proof of Corollary 1 (`main.tex` line 1549), the displayed definition of $\Omega_\delta$ omits intersecting with the interior region $\Omega \setminus \partial_\tau \Omega$ where Theorem 1 applies. Intersecting with `interiorRegion Ω τ` in `corollary_MainRes_LapClass` (`Main.lean`) closes the proof while preserving the stated bound $\mu(\Omega \setminus \Omega_\delta) \le C\delta$ via the bounded Lipschitz domain collar volume bound.
- In Lemma 1 (`Defs.lean`), `laplaceRegression_sub_le_of_connected` makes explicit the tacit semi-supervised assumption `Z.Nonempty` (needed for uniqueness on connected graphs) and extends `LipschitzOnWith L ℓ Ω` to a global `LipschitzWith L` function via the McShane–Whitney extension `mcShaneExtend` so that $\ell(\hat{x}_z)$ is well-defined on perturbed labeled points $\hat{x}_z$.

## Source & Attribution

- **Title**: *Robust Certification for Laplace Learning on Geometric Graphs*
- **Author(s)**: Matthew Thorpe, Bao Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.10837 (`arXiv:2104.10837v1`); arXiv cs.LG (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Formalized content**: All formal mathematical definitions, lemmas, theorems, and corollaries in Sections 1–2 and Appendix A of `arXiv:2104.10837v1` (compiled `main.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- **Out of scope**: Sections 3–4 and Appendices B–D (computational complexity tables, numerical experiments on MNIST, Halfmoon, and Abalone, and empirical plots) are empirical rather than formal theorem-proving content and are not formalized.
- **Statement adjustments and alignment**:
  - Two discrepancies in the compiled statements of `arXiv:2104.10837v1` — the vanishing of $\log(\sqrt{\beta}/\varepsilon)$ at the endpoint $\beta = \varepsilon^2$ and the evaluation supremum in Definition 1 — are repaired with compiling Lean counterexamples documented in `## Formalization Notes`.
  - In `theorem_MainRes_LargeDataLimit` (Theorem 2), the uniform perturbed accuracy bound is proved over interior sample points $x_i \in \Omega_N \cap \Omega'$ where $\Omega' \subseteq \Omega \setminus \partial_\tau \Omega$, matching the proof in Appendix A via Theorem 3 (the authors note in Section 2.2 that extending pointwise rates to $\partial\Omega$ remains open).
  - `IsAdmissibleDensity` formalizes Assumption (A2)'s $\rho \in C^2(\Omega)$ as $C^2(\Omega)$ with uniformly bounded $\rho, D\rho, D^2\rho$ and Lipschitz $\rho$ on $\Omega$, matching the standing regularity used in the Appendix A proofs.
- **Reusable supporting libraries**: The formalization draws on general-purpose modules for weighted-graph Dirichlet problems (`PaperLib.Combinatorics.WeightedGraph.DirichletProblem`), bounded Lipschitz domain interior density and boundary collar volume bounds (`PaperLib.Analysis.EllipticBoundaryContinuity.InteriorDensity`), and maximal Hoeffding / stopped Markov chain estimates (`PaperLib.Probability.MarkovChain.MaximalHoeffding`).

## Module Structure

All paper-specific declarations live under `namespace Papers.arxiv_2104_10837`.

| Module | Mathematical content | Source sections / statements |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2104_10837/Defs.lean) | Admissible domains (A1), $C^2$ densities (A2), geometric random graph kernels (A4), Dirichlet energy, Laplace regression, binary GL classifier, thickened boundary, $\delta$-robustness radius (`robustnessRadius` and `paperLiteralRobustnessRadius`), McShane Lipschitz extension, and perturbation stability | Sections 1, 2.1, 2.2, Appendix A (Definition 1, Lemma 1) |
| [`ContinuumOperator.lean`](Papers/arxiv_2104_10837/ContinuumOperator.lean) | Kernel constants $C_\eta$ and $\sigma_\eta$, radial symmetry identities, partial derivatives, continuum weighted Laplacian $\mathcal{L}\varphi$, $C^3(\overline{\Omega})$ norm, and directional Taylor bounds | Appendix A |
| [`KernelEstimates.lean`](Papers/arxiv_2104_10837/KernelEstimates.lean) | Local first-moment, second-moment, and $L^2$ variance estimates for scaled radial kernels $\varepsilon^{-d}\eta(\|x - y\|/\varepsilon)$ over $\Omega$ | Appendix A |
| [`SampleSpace.lean`](Papers/arxiv_2104_10837/SampleSpace.lean) | Product Bernoulli–density sample space $(\Omega \times \{0,1\})^N$, sample points and labeled indices, ball-count definitions, and finite-sample Bernstein/Hoeffding helpers | Section 2.1, Appendix A |
| [`BallConcentration.lean`](Papers/arxiv_2104_10837/BallConcentration.lean) | High-probability concentration for ball counts and uniform $\Theta(N\alpha\tau^d)$ degree bounds | Appendix A (Lemma 3) |
| [`IIDConcentration.lean`](Papers/arxiv_2104_10837/IIDConcentration.lean) | High-probability degree, labeled-degree, and graph-to-continuum Laplacian operator concentration on unperturbed i.i.d. samples | Appendix A (Lemma 2) |
| [`Concentration.lean`](Papers/arxiv_2104_10837/Concentration.lean) | Perturbation estimates for Lipschitz and indicator kernels and uniform adversarial concentration bounds over all $r$-bounded attacks $\hat{x}$ | Appendix A (Lemma 4) |
| [`Convergence.lean`](Papers/arxiv_2104_10837/Convergence.lean) | Lazy random walk on the geometric graph, stopped maximal Hoeffding bounds, deterministic interior convergence of Laplace learning, and deterministic counterexample at $\beta = \varepsilon^2$ | Appendix A (Theorem 3) |
| [`Main.lean`](Papers/arxiv_2104_10837/Main.lean) | Main certified robustness, large-data accuracy, and binary classifier robustness theorems, probabilistic counterexample at $\beta = \varepsilon^2$, and joint intended-domain witness on $B(0, 1) \subset \mathbb{R}^3$ | Section 2.2, Appendix A (Theorem 1, Corollary 1, Theorem 2) |

## Main Results

- **Variational problem and stability**: `isLaplaceRegression_iff_isMinOn_constrainedDirichletEnergy`, `exists_isLaplaceRegression`, `laplaceRegression_sub_le_of_connected` (Lemma 1).
- **$\delta$-robustness radius**: `robustnessRadius`, `le_robustnessRadius_iff`, `exists_paperLiteralRobustnessRadius_zero_lt_robustnessRadius` (Definition 1).
- **Concentration bounds**: `lemma_app_BallBound`, `lemma_app_BallBound_uniform` (Lemma 3), `lemma_app_iidAss` (Lemma 2), and `lemma_app_AdvAss` (Lemma 4).
- **Deterministic interior convergence**: `theorem_app_Conv`, `theorem_app_Conv_of_neighborhood`, and `exists_counterexample_theorem_app_Conv_at_eps_sq` (Theorem 3).
- **Headline certification theorems**: `theorem_Setting_Robust_RobRadCorDat` (Theorem 1), `theorem_MainRes_LargeDataLimit` (Theorem 2), `corollary_MainRes_LapClass` (Corollary 1), `exists_counterexample_RobRadCorDat_at_eps_sq`, and `exists_joint_intended_domain_witness`.
