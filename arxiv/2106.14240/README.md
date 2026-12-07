# New copulas and their applications to symmetrizations of bivariate copulas

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, examples, and remarks in Mohamed El Maazouz and Ahmed Sani, *New copulas and their applications to symmetrizations of bivariate copulas* ([arXiv:2106.14240v1](https://arxiv.org/abs/2106.14240v1), submitted June 27, 2021).

## Formalization Notes

Formalization notes comparing compiled LaTeX statements in Mohamed El Maazouz and Ahmed Sani, *New copulas and their applications to symmetrizations of bivariate copulas* (`arXiv:2106.14240v1`, `main.tex`) with the Lean 4 formalization.

### 1. Survival Copula of the Symmetrized Copula (Proposition 2.9(1), `main.tex:331`)

- **Compiled statement**: Proposition 2.9(1) (`main.tex:330-331`) states
  $$\left(C^T\right)_S = C_S, \quad \left(\widehat{C}\right)_R = C_R, \quad \widehat{C_S} = \left(\widehat{C}\right), \quad (C_R)^T = (C^T)_R.$$
- **Note**: The third identity $\widehat{C_S} = \widehat{C}$ omits the subscript $S$ on the right-hand side and does not hold for non-symmetric copulas. Expanding the definitions gives
  $$\widehat{C_S}(u, v) = u + v - 1 + \frac{C(1 - u, 1 - v) + C(1 - v, 1 - u)}{2} = \frac{\widehat{C}(u, v) + \widehat{C}(v, u)}{2} = \left(\widehat{C}\right)_S(u, v).$$
  Because $\widehat{C_S}$ is always symmetric whereas $\widehat{C}$ is symmetric if and only if $C$ is symmetric, $\widehat{C_S} = \widehat{C}$ fails whenever $C \notin \mathcal{S}$ (for example, for the Marshall–Olkin copula $C_{1/2, 1/4}$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2106_14240.widehat_symmetrize_ne_survival` in [`Papers/arxiv_2106_14240/Symmetrization.lean`](Papers/arxiv_2106_14240/Symmetrization.lean) proves `∃ C : Copula, (symmetrize C).survival ≠ C.survival` using $C_{1/2, 1/4}$.
  - Amended statement: `Papers.arxiv_2106_14240.survival_symmetrize` proves `(symmetrize C).survival = symmetrize C.survival` for every bivariate copula `C`, and `survival_symmetrize_eq_survival_iff` proves `(symmetrize C).survival = C.survival ↔ C ∈ symmetricSet`.

### 2. Partial Derivative Formulas in the Proof of Theorem 3.10 (`main.tex:459-461`)

- **Compiled proof step**: In the proof of Theorem 3.10 (`main.tex:457-461`), the partial derivatives of $C(u, v) = u v + (u - v)\min(u, v)\min(1 - u, 1 - v)$ on $\Delta^- = \{v \le u\}$ and $\Delta^+ = \{u \le v\}$ are written with typos in three of the four components (carrying over terms from the $\Omega^+$ formulas of $\Pi + Q$).
- **Exact formulas**:
  - On $\Delta^-$ ($v < u$), where $C(u, v) = u v + v(1 - u)(u - v)$:
    $$\frac{\partial C}{\partial u}(u, v) = v(2 - 2u + v), \qquad \frac{\partial C}{\partial v}(u, v) = 2u - 2v + 2uv - u^2.$$
  - On $\Delta^+$ ($u < v$), where $C(u, v) = u v + u(1 - v)(u - v)$:
    $$\frac{\partial C}{\partial u}(u, v) = 2u - 2uv + v^2, \qquad \frac{\partial C}{\partial v}(u, v) = 2uv - u^2.$$
- **Lean 4 formalization**: `hasDerivAt_perturbedCopulaP_fst_lower`, `hasDerivAt_perturbedCopulaP_snd_lower`, `hasDerivAt_perturbedCopulaP_fst_upper`, and `hasDerivAt_perturbedCopulaP_snd_upper` in [`Papers/arxiv_2106_14240/PerturbedCopulas.lean`](Papers/arxiv_2106_14240/PerturbedCopulas.lean) establish the exact `HasDerivAt` identities, while `isCopula_perturbedIndepP` proves 2-increasingness algebraically via rectangle subdivision across the diagonal.

## Source & Attribution

- **Title**: *New copulas and their applications to symmetrizations of bivariate copulas*
- **Author(s)**: Mohamed El Maazouz, Ahmed Sani
- **Copyright**: Copyright © 2021 Mohamed El Maazouz, Ahmed Sani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14240v1 (`arXiv:2106.14240v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, examples, remarks, propositions, and theorems from Sections 1–3 of `arXiv:2106.14240v1` are formalized inside `namespace Papers.arxiv_2106_14240` over `ProbabilityTheory.Copula` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- One typographical slip in a compiled statement (Proposition 2.9(1), $\widehat{C_S} = (\widehat{C})$) and a derivative formula typo in the proof of Theorem 3.10 are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2106_14240.lean`](Papers/arxiv_2106_14240/): Top-level umbrella module exporting the formalization.
- [`Papers/arxiv_2106_14240/Defs.lean`](Papers/arxiv_2106_14240/Defs.lean): Sets $\mathcal{S}$ and $\mathcal{R}$ of symmetric and radially symmetric copulas (`symmetricSet`, `radiallySymmetricSet`), symmetrized and radially symmetrized copulas $C_S$ and $C_R$ (`symmetrize`, `radialSymmetrize`), uniform-norm asymmetry measures $\mu(C)$ and $\nu(C)$ (`asymmetryMeasure`, `radialAsymmetryMeasure`), concordance functional $\mathcal{Q}(C_1, C_2)$ (`concordanceQ`) and concordance measures $\tau, \rho, \gamma, \beta$, tail-dependence limit characterizations (Theorem 1.3), and the Marshall–Olkin copula family $C_{\alpha, \beta}$ (`marshallOlkinCopula`).
- [`Papers/arxiv_2106_14240/Symmetrization.lean`](Papers/arxiv_2106_14240/Symmetrization.lean): Symmetry and radial symmetry of $M, W, \Pi$ and asymmetry of Marshall–Olkin copulas $C_{\alpha, \beta}$ for $\alpha \ne \beta$ (Example 2.5), convexity and uniform-norm compactness/closedness of $\mathcal{S}$ and $\mathcal{R}$ (Proposition 2.6), uniform-norm best approximation properties of $C_S$ and $C_R$ (Proposition 2.7 and Remark 2.8), algebraic commutation identities (Proposition 2.9(1)), and counterexample/repair for $\widehat{C_S} = (\widehat{C})_S$.
- [`Papers/arxiv_2106_14240/ConcordanceAndTail.lean`](Papers/arxiv_2106_14240/ConcordanceAndTail.lean): Invariance of Spearman's $\rho$, Gini's $\gamma$, and Blomqvist's $\beta$ under $C \mapsto C_S$, $C \mapsto C_R$, and convex combinations of $\{C, C_S, C_R\}$ (Proposition 2.9(2)–(3) and Section 2 convex-envelope remark), explicit counterexamples showing Kendall's $\tau$ is not preserved by $C_S$ or $C_R$, and preservation/averaging of lower and upper tail-dependence coefficients (Proposition 2.9(4)–(5)).
- [`Papers/arxiv_2106_14240/PerturbedCopulas.lean`](Papers/arxiv_2106_14240/PerturbedCopulas.lean): Asymmetric perturbation $P(u, v) = (u - v)\min(u, v)\min(1 - u, 1 - v)$ and radially asymmetric perturbation $Q(u, v) = (u + v - 1)\min(1 - u, v)\min(u, 1 - v)$, copula membership and partial derivatives of $\Pi + \theta P$ and $\Pi + \theta Q$ for all $\theta \in [-1, 1]$ (Theorems 3.10 and 3.12, Remark 3.14), uniqueness of $M$ and $W$ as preimages under $C \mapsto C_S$ and $C \mapsto C_R$, and infinitude of copulas with $C_S = \Pi$ or $C_R = \Pi$ (Propositions 3.11 and 3.13).
