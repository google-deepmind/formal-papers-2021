# WaRIance: Wavefield Reconstruction Inversion with Stochastic Variable Projection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gabrio Rizzuti and Tristan van Leeuwen, *"WaRIance: wavefield reconstruction inversion with stochastic variable projection"* (`arXiv:2112.10550`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on minor typographical discrepancies identified in the source preprint (`arXiv:2112.10550`) during formalization:

### 1. Gaussian Covariance Parameter in Equations (6) and (8)

- **Source statement**: Equation (6) writes
  $$\Sigma_{\mathrm{q}} = \mathrm{diag}(\boldsymbol{\sigma}^2) = \mathbb{E}_{\mathbf{z}}\ \mathbf{z}\mathbf{z}^*, \quad \mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathrm{diag}\,\boldsymbol{\sigma}) \implies \mathcal{L}(\mathbf{m}, \mathbf{y}) = \mathbb{E}_{\mathbf{z}}\ \mathcal{L}(\mathbf{m}, \mathbf{y}; \mathbf{z}),$$
  and Equation (8) likewise writes $\mathbf{z}_i \sim \mathcal{N}(\mathbf{0}, \mathrm{diag}\,\boldsymbol{\sigma})$, passing the standard deviation vector $\boldsymbol{\sigma}$ rather than the variance vector $\boldsymbol{\sigma}^2$ as the covariance matrix parameter of $\mathcal{N}(\mathbf{0}, \cdot)$. By contrast, Algorithm 1 (Step 2) writes $\mathbf{z}_i \sim \mathcal{N}(\mathbf{0}, \Sigma_{\mathrm{q}})$ with $\Sigma_{\mathrm{q}} = \mathrm{diag}(\boldsymbol{\sigma}^2)$.
- **Formalized counterexample and resolution**: If $\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathrm{diag}\,\boldsymbol{\sigma})$, then $\mathbb{E}_{\mathbf{z}}[\mathbf{z}\mathbf{z}^*] = \mathrm{diag}\,\boldsymbol{\sigma} \neq \mathrm{diag}(\boldsymbol{\sigma}^2)$ whenever $\sigma_i \notin \{0, 1\}$. Theorem `Papers.arxiv_2112_10550.exists_covrand1_diag_sigma_counterexample` (`Papers/arxiv_2112_10550/StochasticSketch.lean`) constructs an explicit witness on `Fin 2` with $\boldsymbol{\sigma} = (2, 2)$, $\Sigma_{\mathrm{q}} = \mathrm{diag}(4, 4)$, and $\mathrm{diag}\,\boldsymbol{\sigma} = \mathrm{diag}(2, 2)$ where $\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathrm{diag}\,\boldsymbol{\sigma})$ produces an expected stochastic Lagrangian of $-3$ instead of $\mathcal{L}(\mathbf{m}, \mathbf{y}) = -5$. Under the intended covariance law $\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \Sigma_{\mathrm{q}})$, exact unbiasedness holds in both the real and proper complex Gaussian settings (`integral_stochasticLagrangianVec_real`, `integral_stochasticLagrangianVec_complex`).

### 2. Sign of the Propagated Wave-Equation Noise in Section 3 (Following Equations (1) and (2))

- **Source statement**: Solving $\mathbf{q} = \mathrm{A}(\mathbf{m})\mathbf{u} + \mathbf{n}_{\mathrm{q}}$ (Equation (2)) for $\mathbf{u}$ gives $\mathbf{u} = \mathrm{A}(\mathbf{m})^{-1}(\mathbf{q} - \mathbf{n}_{\mathrm{q}})$, so substituting into $\mathbf{d} = \mathrm{R}\mathbf{u} + \mathbf{n}_{\mathrm{d}}$ (Equation (1)) yields $\mathbf{d} = \mathrm{F}(\mathbf{m})\mathbf{q} + \mathbf{n}_{\mathrm{d}} - \mathrm{F}(\mathbf{m})\mathbf{n}_{\mathrm{q}}$, whereas the text immediately following Equation (2) in Section 3 writes $\mathbf{d} = \mathrm{F}(\mathbf{m})\mathbf{q} + \mathbf{n}_{\mathrm{d}} + \mathrm{F}(\mathbf{m})\mathbf{n}_{\mathrm{q}}$.
- **Formalization note**: Theorem `Papers.arxiv_2112_10550.dataObs_perturbedWavefield` (`Papers/arxiv_2112_10550/ProbabilisticWRI.lean`) formalizes the exact algebraic identity $\mathbf{d} = \mathrm{F}(\mathbf{m})\mathbf{q} + \mathbf{n}_{\mathrm{d}} - \mathrm{F}(\mathbf{m})\mathbf{n}_{\mathrm{q}}$. Because $\mathbf{n}_{\mathrm{q}} \sim \mathcal{N}(\mathbf{0}, \Sigma_{\mathrm{q}})$ is centered Gaussian, $-\mathrm{F}(\mathbf{m})\mathbf{n}_{\mathrm{q}}$ and $+\mathrm{F}(\mathbf{m})\mathbf{n}_{\mathrm{q}}$ have the identical pushforward distribution $\mathcal{N}(\mathbf{0}, \mathrm{F}(\mathbf{m})\Sigma_{\mathrm{q}}\mathrm{F}(\mathbf{m})^*)$ (`map_singleNoise_multivariateGaussian`), leaving the marginal data distribution $\mathcal{N}(\mathrm{F}(\mathbf{m})\mathbf{q}, \widetilde{\Sigma}_{\mathrm{d}}(\mathbf{m}))$ (`map_dataObs_multivariateGaussian`) unchanged.

## Source & Attribution

- **Title**: *WaRIance: wavefield reconstruction inversion with stochastic variable projection*
- **Author(s)**: Gabrio Rizzuti, Tristan van Leeuwen
- **Copyright**: Copyright © 2021 Gabrio Rizzuti, Tristan van Leeuwen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10550 (`arXiv:2112.10550v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the finite-dimensional linear-algebraic, probabilistic, variational, and stochastic-sketching theory in Sections 3–6 of the source paper:

- **Weighted Norms, Forward Modeling, and Perturbed Covariance (`Basic.lean`)**: Covariance-weighted inner products and squared norms (Equation (4)) over general `RCLike` scalar fields (`ℝ` and `ℂ`), the forward modeling operator $\mathrm{F}(\mathbf{m}) = \mathrm{R}\mathrm{A}(\mathbf{m})^{-1}$, single- and multi-source data residuals $\mathbf{r}(\mathbf{m}) = \mathbf{d} - \mathrm{F}(\mathbf{m})\mathbf{q}$, and positive definiteness / invertibility of the perturbed data covariance $\widetilde{\Sigma}_{\mathrm{d}}(\mathbf{m}) = \Sigma_{\mathrm{d}} + \mathrm{F}(\mathbf{m})\Sigma_{\mathrm{q}}\mathrm{F}(\mathbf{m})^*$ (Equation (3)).
- **Probabilistic WRI and MAP Objective (`ProbabilisticWRI.lean`)**: Elimination of the wavefield $\mathbf{u}$ from the noisy observation model $\mathbf{d} = \mathrm{R}\mathbf{u} + \mathbf{n}_{\mathrm{d}}$ (Equation (1)) and stochastic wave equation $\mathbf{q} = \mathrm{A}(\mathbf{m})\mathbf{u} + \mathbf{n}_{\mathrm{q}}$ (Equation (2)), derivation of the Gaussian marginal distribution $\mathbf{d} \sim \mathcal{N}(\mathrm{F}(\mathbf{m})\mathbf{q}, \widetilde{\Sigma}_{\mathrm{d}}(\mathbf{m}))$, nonnegativity and definiteness of the WRI MAP objective $f(\mathbf{m}) = \frac{1}{2}\lVert \mathbf{r}(\mathbf{m}) \rVert^2_{\widetilde{\Sigma}_{\mathrm{d}}(\mathbf{m})}$ (Equation (3)), and its connection to the multivariate Gaussian log-likelihood.
- **Fenchel–Legendre Dualization and Variable-Projection Gradient (`DualVariableProjection.lean`)**: Exact quadratic completion of squares and supremum attainment $\frac{1}{2}\lVert \mathbf{r} \rVert^2_{\Sigma} = \sup_{\mathbf{y}} \langle \mathbf{y}, \mathbf{r} \rangle - \frac{1}{2}\lVert \mathbf{y} \rVert^2_{\Sigma^{-1}}$ at $\Sigma\mathbf{y} = \mathbf{r}$, saddle-point Lagrangian $\mathcal{L}(\mathbf{m}, \mathbf{y})$ (Equation (5)), Fréchet differentiation of $\mathbf{m} \mapsto \mathrm{F}(\mathbf{m})\tilde{\mathbf{q}}$, and the exact adjoint gradient formula $\nabla_{\mathbf{m}}\mathcal{L}(\mathbf{m}, \mathbf{y}) = -\mathrm{J}(\mathbf{m}, \mathbf{q} + \Sigma_{\mathrm{q}}\mathrm{F}(\mathbf{m})^*\mathbf{y})^*\mathbf{y}$.
- **Stochastic Low-Rank Sketch, Woodbury Solver, and Algorithm 1 (`StochasticSketch.lean`)**: Rank-one stochastic Lagrangian $\mathcal{L}(\mathbf{m}, \mathbf{y}; \mathbf{z})$ (Equation (7)), unbiasedness $\mathbb{E}_{\mathbf{z}}[\mathcal{L}(\mathbf{m}, \mathbf{y}; \mathbf{z})] = \mathcal{L}(\mathbf{m}, \mathbf{y})$ (Equation (6)) for both real (`multivariateGaussian`) and proper complex (`properComplexGaussianMeasure`) Gaussian perturbations (together with a constructive counterexample and repair for the $\mathrm{diag}\,\boldsymbol{\sigma}$ vs. $\mathrm{diag}(\boldsymbol{\sigma}^2)$ covariance notation in Equation (6)), Monte Carlo sample-covariance sketch $\mathbf{Z} = [\mathbf{z}_1, \dots, \mathbf{z}_r]/\sqrt{r}$ (Equations (8)–(9)), Sherman–Morrison–Woodbury inversion (Equation (10)), and Algorithm 1 with its augmented wavefield identity and $2n_{\mathrm{s}} + r$ PDE-solve count.
- **Source-Focusing Covariance and Helmholtz Witnesses (`SourceFocusingWitness.lean`)**: Distance-decaying source-focusing covariance $\Sigma_{\mathrm{q}} = \mathrm{diag}(\boldsymbol{\sigma}^2)$ (Equation (11)), spatial concentration monotonicity of powers $\Sigma_{\mathrm{q}}^{\alpha}$, end-to-end gradient consistency of Algorithm 1, and concrete non-degenerate Helmholtz WRI/WaRIance witnesses.

Numerical imaging experiments (Section 5 figures) and empirical convergence comparisons on continuous PDE discretizations (Sections 5–6) are outside the scope of this formalization.

## Module Structure

- `Papers/arxiv_2112_10550.lean`: Root module re-exporting all formalization submodules.
- `Papers/arxiv_2112_10550/Basic.lean`: Weighted inner products/norms, forward operator, residuals, and perturbed covariance.
- `Papers/arxiv_2112_10550/ProbabilisticWRI.lean`: Probabilistic wavefield elimination, Gaussian marginal law, and WRI MAP objective.
- `Papers/arxiv_2112_10550/DualVariableProjection.lean`: Fenchel–Legendre dualization, optimal slack multiplier, and variable-projection gradient.
- `Papers/arxiv_2112_10550/StochasticSketch.lean`: Stochastic Lagrangian unbiasedness, Monte Carlo sketch, Woodbury solver, and Algorithm 1.
- `Papers/arxiv_2112_10550/SourceFocusingWitness.lean`: Source-focusing covariance, focusing-power concentration, Algorithm 1 gradient equivalence, and non-degenerate witnesses.
