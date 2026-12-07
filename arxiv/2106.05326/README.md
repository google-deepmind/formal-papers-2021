# Solution of Wiener-Hopf and Fredholm Integral Equations by Fast Hilbert and Fourier Transforms (`arXiv:2106.05326`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guido Germano, Carolyn E. Phelan, Daniele Marazzina, and Gianluca Fusai,
*"Solution of Wiener-Hopf and Fredholm integral equations by fast Hilbert and Fourier transforms"*
(`arXiv:2106.05326v1`, submitted 2021-06-09).

## Formalization Notes

Source formalized: Guido Germano, Carolyn E. Phelan, Daniele Marazzina, and Gianluca Fusai,
*Solution of Wiener-Hopf and Fredholm integral equations by fast Hilbert and Fourier transforms*,
`arXiv:2106.05326v1` (submitted 2021-06-09; `paper_Arxiv.tex`, lines 1–1255).

**Hilbert transform convention**: In `Papers/arxiv_2106_05326/FourierHilbert.lean`, the operator `iHilbertFourier` is defined directly via the Fourier-space multiplier representation Eq. `(2.24)` ($\mathcal{F}[\mathrm{sgn}(x)\mathcal{F}^{-1}[\widehat{f}](x)]$) rather than the Cauchy principal value integral Eq. `(2.17)`, and the involution property $(i\mathcal{H})^2 = \mathrm{id}$ is passed as an explicit hypothesis in the algebraic Plemelj-Sokhotsky idempotence lemmas.

Three algebraic sign and normalization discrepancies appear in the compiled derivations of
Sections 4.5 and 4.6; each is accompanied by a compiling counterexample in
`Papers/arxiv_2106_05326/Errata.lean` and its amended statement in
`Papers/arxiv_2106_05326/MatrixVoronin.lean`.

1. **Section 4.5, Eqs. `(4.25)`–`(4.26)` (`paper_Arxiv.tex`, lines 492–503) — omitted `(1 - λ)/2` term when `λ ≠ 1`**:
   - **Compiled statement**: With $\widehat{\varphi_1} = (\widehat{k_-} + \frac{1-\lambda}{2})\widehat{f_0} = \widehat{\varphi_{1+}} + \widehat{\varphi_{1-}}$, $\widehat{\varphi_2} = (\widehat{k_+} + \frac{1-\lambda}{2})\widehat{f_0} = \widehat{\varphi_{2+}} + \widehat{\varphi_{2-}}$, and $\widehat{f_0} - \widehat{\varphi_{1+}} - \widehat{\varphi_{2-}} = \widehat{g_0}$, Eqs. `(4.25)`–`(4.26)` state
     $$\widehat{\mathbf{M}_{\mathrm{r}-}}^{-1}\widehat{\boldsymbol{\varphi}_+} + \widehat{\mathbf{M}_{\mathrm{r}+}}\widehat{\boldsymbol{\varphi}_-} = \widehat{\mathbf{g}}$$
     without a $\lambda$-dependent right-hand side term, remarking immediately below that $\lambda$ was absorbed into $\widehat{\varphi_1}, \widehat{\varphi_2}$ so that the system remains nonsingular for $\lambda = 0$.
   - **Note**: Substituting $\widehat{k_-}\widehat{f_0} = \widehat{\varphi_{1+}} + \widehat{\varphi_{1-}} - \frac{1-\lambda}{2}\widehat{f_0}$ and $\widehat{k_+}\widehat{f_0} = \widehat{\varphi_{2+}} + \widehat{\varphi_{2-}} - \frac{1-\lambda}{2}\widehat{f_0}$ into $\widehat{f_0} - \widehat{\varphi_{1+}} - \widehat{\varphi_{2-}} = \widehat{g_0}$ yields an additional shift vector $\frac{1-\lambda}{2}\widehat{f_0}\begin{pmatrix}e^{-ia\xi} \\ e^{-ib\xi}\end{pmatrix}$ on the right-hand side whenever $\lambda \neq 1$ and $\widehat{f_0}(\xi) \neq 0$.
   - **Counterexample and formalization**: `erratum_voronin_matrix_lambda_ne_one` (`Papers/arxiv_2106_05326/Errata.lean`) verifies the failure at $\lambda = 0$, $a = 0$, $b = 1$, $\xi = 0$, $\widehat{k_-} = \widehat{k_+} = 1/4$, $\widehat{f_0} = 2$, $\widehat{\varphi_{1+}} = \widehat{\varphi_{2-}} = 1$, $\widehat{\varphi_{1-}} = \widehat{\varphi_{2+}} = 1/2$, $\widehat{g_0} = 0$. `voronin_matrix_eq_general` (`Papers/arxiv_2106_05326/MatrixVoronin.lean`) establishes the exact identity for arbitrary $\lambda$, and `voronin_matrix_eq` recovers Eqs. `(4.25)`–`(4.26)` when $\lambda = 1$.

2. **Section 4.6, Eqs. `(4.30)`–`(4.31)` (`paper_Arxiv.tex`, lines 532–533) — sign before `(1 - k̂_±)⁻¹ φ̂`**:
   - **Compiled statement**: For $\lambda = 1$, Eqs. `(4.30)` and `(4.31)` print
     $$\widehat{\varphi_{1+}} - \frac{1}{1-\widehat{k_-}}\widehat{\varphi_{1-}} - \frac{\widehat{k_-}}{1-\widehat{k_-}}\widehat{\varphi_{2-}} = \frac{\widehat{k_-}}{1-\widehat{k_-}}\widehat{g_0}, \qquad \widehat{\varphi_{2-}} - \frac{1}{1-\widehat{k_+}}\widehat{\varphi_{2+}} - \frac{\widehat{k_+}}{1-\widehat{k_+}}\widehat{\varphi_{1+}} = \frac{\widehat{k_+}}{1-\widehat{k_+}}\widehat{g_0}.$$
   - **Note**: Multiplying $\widehat{f_0} - \widehat{\varphi_{1+}} - \widehat{\varphi_{2-}} = \widehat{g_0}$ by $\frac{\widehat{k_-}}{1-\widehat{k_-}}$ and substituting $\widehat{k_-}\widehat{f_0} = \widehat{\varphi_{1+}} + \widehat{\varphi_{1-}}$ yields $+\frac{1}{1-\widehat{k_-}}\widehat{\varphi_{1-}}$ (consistent with Eq. `(4.34)`, $\widehat{\varphi_{1-}} = (1-\widehat{k_-})\widehat{c_{1-}}$), and symmetrically $+\frac{1}{1-\widehat{k_+}}\widehat{\varphi_{2+}}$ in the second equation (consistent with Eq. `(4.38)`, $\widehat{\varphi_{2+}} = (1-\widehat{k_+})\widehat{c_{2+}}$).
   - **Counterexample and formalization**: `erratum_voronin_coupled_sign` (`Papers/arxiv_2106_05326/Errata.lean`) verifies the discrepancy at $\lambda = 1$, $\widehat{k_-} = \widehat{k_+} = 1/4$, $\widehat{f_0} = 4$, $\widehat{\varphi_{1+}} = \widehat{\varphi_{2-}} = 0$, $\widehat{\varphi_{1-}} = \widehat{\varphi_{2+}} = 1$, $\widehat{g_0} = 4$. `voroninStep1_eq` and `voroninStep2_eq` (`Papers/arxiv_2106_05326/MatrixVoronin.lean`) prove the repaired scalar equations.

3. **Section 4.6, Eq. `(4.36)` (`paper_Arxiv.tex`, line 550) — sign inside `ĉ₂`**:
   - **Compiled statement**: In the second half-step of Voronin's iterative algorithm, Eq. `(4.36)` defines
     $$\widehat{c_2} = \frac{\widehat{k_+}}{1-\widehat{k_+}}(\widehat{g_0} - \widehat{\varphi_{1+}}).$$
   - **Note**: Moving $-\frac{\widehat{k_+}}{1-\widehat{k_+}}\widehat{\varphi_{1+}}$ from the left-hand side of Eq. `(4.31)` to the right-hand side gives $\widehat{c_2} = \frac{\widehat{k_+}}{1-\widehat{k_+}}(\widehat{g_0} + \widehat{\varphi_{1+}})$ with a plus sign (`paper_Arxiv.tex`, lines 533 and 550).
   - **Counterexample and formalization**: `erratum_voronin_c2_sign` (`Papers/arxiv_2106_05326/Errata.lean`) verifies the discrepancy at $\lambda = 1$, $\widehat{k_-} = \widehat{k_+} = 1/4$, $\widehat{f_0} = 4$, $\widehat{\varphi_{1+}} = \widehat{\varphi_{2+}} = 1$, $\widehat{\varphi_{1-}} = \widehat{\varphi_{2-}} = 0$, $\widehat{g_0} = 3$. `voroninStep2C`, `voroninStep2_eq`, and `voroninIter_fixedPoint_solves` (`Papers/arxiv_2106_05326/MatrixVoronin.lean`) formalize the corrected iteration and prove fixed-point consistency.

## Source & Attribution

- **Title**: *Solution of Wiener-Hopf and Fredholm integral equations by fast Hilbert and Fourier transforms*
- **Author(s)**: Guido Germano, Carolyn E Phelan, Daniele Marazzina, Gianluca Fusai
- **Copyright**: Copyright © 2021 Guido Germano, Carolyn E Phelan, Daniele Marazzina, Gianluca Fusai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.05326v1 (`arXiv:2106.05326v1`, submitted 2021-06-09); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic and analytic identities, operator factorizations, iterative fixed-point theorems, and closed-form analytical integral equation solutions from **Sections 1–5** of `arXiv:2106.05326v1` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 6 (empirical numerical experiments, runtime benchmarks, and error plots) is excluded as empirical reporting.

## Module Overview

All modules live under `Papers/arxiv_2106_05326/` in namespace `Papers.arxiv_2106_05326`.

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_05326/FourierHilbert.lean` | Sections 2.1, 2.3 | Angular-frequency forward and inverse Fourier transforms (`fourierFwd`, `fourierInv`, bridged to Mathlib's `𝓕` and `𝓕⁻`), Fourier inversion, half-axis indicator projections, half-range Fourier and Laplace transforms, translation/modulation/convolution theorems, Fourier-space Hilbert multiplier (`iHilbertFourier`, defined directly via Eq. `(2.24)`), Plemelj-Sokhotsky operators (`plemeljPos`, `plemeljNeg`, `shiftedPlemeljPos`, `shiftedPlemeljNeg`), and asymptotic limits as $a \to \pm\infty$. |
| `Papers/arxiv_2106_05326/DiscretizationSinc.lean` | Sections 2.2, 2.4 | Uniform spatial and frequency grids, Nyquist relations, discrete forward and inverse Fourier transforms with exact discrete inversion (`dftInv_dftFwd`), exponential spectral filter, Planck taper, shifted sinc basis functions (bridged to `Real.sinc`), Hilbert transform of sinc basis functions, and sinc-Hilbert series. |
| `Papers/arxiv_2106_05326/WienerHopf.lean` | Sections 1, 3 | General convolution integral equation (`IsConvIntegralEq`), second-kind normalization and horizontal shift invariance, classical Wiener-Hopf equations on $[0, \infty)$ and $(-\infty, 0]$, whole-line extensions, Fourier-space Wiener-Hopf equation, multiplicative factorization, and exact Fourier- and physical-space solutions. |
| `Papers/arxiv_2106_05326/FredholmIterative.lean` | Sections 4.1, 4.2 | Finite-interval Fredholm convolution equation (`IsFredholmConvEq`), zero-extensions, compactly supported auxiliary tail functions on $[2a-b, a)$ and $(b, 2b-a]$, whole-line and Fourier-space equivalence, alternating Plemelj-Sokhotsky projection iteration, fixed-point equivalence, and Banach contraction convergence. |
| `Papers/arxiv_2106_05326/MatrixVoronin.lean` | Sections 4.4–4.6 | Noble's $2 \times 2$ matrix formulation and exact factor/inverse identities, Voronin's kernel-splitting decomposition and $2 \times 2$ right-factor matrix identities, and Voronin's two-step iterative solver with fixed-point consistency. |
| `Papers/arxiv_2106_05326/TestCases.lean` | Section 5 | Exact closed-form analytical solutions (`IsFredholmConvEq 1`) for the Gaussian kernel (via `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`), Cauchy kernel (via partial fractions and logarithmic/arctangent antiderivatives), and Laplace / bilateral exponential kernel, together with Fourier transforms of the Gaussian and Laplace kernels. |
| `Papers/arxiv_2106_05326/Errata.lean` | Sections 4.5–4.6 | Compiling counterexamples for the three algebraic sign and $\lambda$-normalization discrepancies documented in `## Formalization Notes`. |
