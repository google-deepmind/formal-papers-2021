# Formalization of `arXiv:2104.11905v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Superharmonic double-well systems with zero-energy ground states: Relevance for diffusive relaxation scenarios*
- **Author(s)**: Piotr Garbaczewski, Vladimir A. Stephanovich
- **Copyright**: Copyright © 2021 Piotr Garbaczewski, Vladimir A. Stephanovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11905 (`arXiv:2104.11905v3`); DOI: https://doi.org/10.5506/APhysPolB.53.3-A2; Acta Physica Polonica B 53, 3-A2 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a Lean 4 formalization of the analytical and spectral results of Garbaczewski and Stephanovich (`arXiv:2104.11905v3`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. All declarations live strictly inside `namespace Papers.arxiv_2104_11905` and are re-exported by `Papers/arxiv_2104_11905.lean`.

The one-dimensional Smoluchowski–Fokker–Planck operator and diffusion generator are instantiated directly from the shared `PaperLib` carriers `ProbabilityTheory.fokkerPlanckAdjoint` (`PaperLib.Probability.Diffusion.StationaryFokkerPlanck`) and `ProbabilityTheory.diffusionGenerator` (`PaperLib.Probability.Diffusion.Generator`).

### Scope & Notes

- **Analytical results (Sections I–IV)**: Every compiled mathematical definition, identity, asymptotic estimate, spectral equivalence, secular equation, ground-state minimality result, rescaling formula, orthonormal eigenbasis (Remarks 1–2), and Neumann-cut comparison in `SuperDoubleWell.tex` is formalized.
- **Local source discrepancies**: Six local mathematical discrepancies found in the compiled LaTeX source (Eq. (8) for $\kappa_m = m^2$; Section II.B leading asymptotic for $\kappa_m = m$; Eq. (14) and line 255; Section II.C interval width $2\triangle$ for $\kappa_m = m^2$; Eq. (17) right-well sign; and Eq. (20) barrier sign) are formally disproved and sharply repaired; see [Formalization Notes](#formalization-notes).
- **Numerical plots, tables, and prose conclusions**: Figures 1–12 and Tables I–V present Wolfram Mathematica 12 numerical approximations and graphical comparisons, and Section V is a prose discussion/conclusion; the underlying analytical formulas, parameter-detuning sensitivity (Section IV.B), and exact Neumann-cut spectral ordering and convergence (Section IV.C) are formalized in full.

---

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| [`Papers/arxiv_2104_11905/Defs.lean`](Papers/arxiv_2104_11905/Defs.lean) | Sections I–IV | Shared definitions and evaluation API: `smoluchowskiFokkerPlanckOp`, `smoluchowskiGenerator`, `schrodingerOp`, `boltzmannWeight`, `partitionFunction`, `boltzmannPdf`, `groundStateWavefn`, `feynmanKacPotential`, `monomialPotential`, `superharmonicPotential`, `minLocation`, `boundaryDistance`, `signedDeviation`, `rectWellPotential`, `rectWellRescaled`, `rectWellBarrierWidth`, `rectWellBarrierHeight`, `rectWellGroundState`, `rectWellEvenTrial`, `rectWellAboveBarrierTrial`, `neumannEigenvalue`, `neumannEigenfunction`, `dirichletEigenvalue`, `dirichletEigenfunction`, `neumannCutHalfWidth`, `neumannCutEigenvalue`. |
| [`Papers/arxiv_2104_11905/SmoluchowskiTransform.lean`](Papers/arxiv_2104_11905/SmoluchowskiTransform.lean) | Section I (Eqs. (1)–(4), Remark) | Stationary Boltzmann pdf ($L^*\rho_* = 0$), Feynman–Kac potential $\mathcal{V} = D(\rho_*^{1/2})''/\rho_*^{1/2}$, zero-energy ground state $\hat{H}\rho_*^{1/2} = 0$, ground-state similarity intertwining and spectral equivalences for $L^*$ and $L$, eigenmode exponential relaxation, Darboux factorization, non-negativity of $L^2$ eigenvalues, simplicity of the zero-energy ground state, integrability and $L^1$/$L^2$ normalization, superharmonic double-well geometry (critical points, local maximum at $0$, global minima at $\pm|x_{\min}|$), and unimodality of $\rho_*^{1/2}$. |
| [`Papers/arxiv_2104_11905/LargeMAsymptotics.lean`](Papers/arxiv_2104_11905/LargeMAsymptotics.lean) | Section II (Eqs. (5)–(15), Figs. 1–5) | Pointwise limits of $U_m$ on $(-1,1)$, $\{\pm 1\}$, and $|x|>1$; partition function convergence $Z_m \to 2$ via dominated convergence; pointwise limits of $\rho_*$, $\rho_*^{1/2}$, $\nabla\rho_*^{1/2}$, and $\mathcal{V}_m$; minimum location orderings and large-$m$ expansions of $|x_{\min}|$, $\triangle$, $\delta$, $\mathcal{V}(|x_{\min}|)$, $|x_{\min}|^{-2}$, and boundary-layer values at $1$ and $1 - 2\triangle$; formal disproofs and sharp repairs of Errata 1–4. |
| [`Papers/arxiv_2104_11905/RectangularDoubleWell.lean`](Papers/arxiv_2104_11905/RectangularDoubleWell.lean) | Section III (Eqs. (16)–(27), Fig. 8) | Symmetry, Dirichlet boundary conditions, and piecewise Schrödinger ODEs for tunneling ($E \le V_0$) and above-barrier ($E \ge V_0$) trial wavefunctions; $C^1$-matching equivalence and transcendental secular equations; non-vanishing barrier-endpoint derivative for tunneling states; zero-energy width–height bijection $a(V_0) \leftrightarrow V_0(a)$, monotonicity, and limits; exact nodeless $C^1$ zero-energy ground state and strict Picone Rayleigh minimality; formal disproofs and repairs of Errata 5–6. |
| [`Papers/arxiv_2104_11905/SpectralAffinities.lean`](Papers/arxiv_2104_11905/SpectralAffinities.lean) | Section IV (Eq. (28), Remarks 1–2, Eqs. (29)–(30), Tables I–V, Fig. 12) | Affine box map $[-1,1] \leftrightarrow [0,\pi]$ and exact $\pi^2/2$ spectral conversion; rescaled monomial potentials; Neumann and Dirichlet Laplacian eigenvalue problems, boundary conditions, diffusion evolution, and exact $L^2([-L, L])$ orthonormality; zero-energy curve derivative sensitivity and verification that $(a, V_0) = (2.77, 35.56)$ does not satisfy Eq. (26); Neumann-cut half-width bounds, strict spectral ordering ($E_n^{\mathcal{N}} < E_n^{\mathrm{cut}}(\kappa_m=m) < E_n^{\mathrm{cut}}(\kappa_m=m^2)$), strict anti-monotonicity in $m$ for $\kappa_m = m$ (including $m = 94, 98, 104$), barrier-Neumann correspondence, and convergence to the Neumann spectrum on $[-1, 1]$. |
| [`Papers/arxiv_2104_11905.lean`](Papers/arxiv_2104_11905/) | Umbrella | Re-exports all five modules. |

## Formalization Notes

Source: Piotr Garbaczewski and Vladimir A. Stephanovich, *Superharmonic double-well systems with zero-energy ground states: Relevance for diffusive relaxation scenarios*, `arXiv:2104.11905v3` (`SuperDoubleWell.tex`).

All six items below are local mathematical discrepancies identified in the compiled LaTeX source. For each item, the formalization in `Papers/arxiv_2104_11905/` includes both a formal disproof of the literal statement (under standard Lean axioms) and a proof of the repaired statement used in the downstream analysis.

---

### 1. Boundary gradient limit for $\kappa_m = m^2$ — Eq. (8) (`SuperDoubleWell.tex:153`, `arXiv:2104.11905v3`)

- **Source statement**: For $U_m(x) = (\kappa_m / m) x^m$ with $\kappa_m \in \{1, m, m^2\}$, Eq. (8) states that along even $m \to \infty$,
  $$\lim_{m \to \infty} (\rho_{*,m}^{1/2})'(\pm 1) = \left\{\mp \frac{1}{2\sqrt{2}},\ \mp \infty,\ \mp \infty\right\}.$$
- **Discrepancy**: For $\kappa_m = m^2$ (i.e., $U_m(x) = m x^m$), Eq. (7) gives
  $$(\rho_{*,m}^{1/2})'(\pm 1) = \mp \frac{m^2}{2 \sqrt{Z_m}} e^{-m/2}.$$
  Since $Z_m \to 2$ and $m^2 e^{-m/2} \to 0$ as $m \to \infty$, the pointwise limit at $x = \pm 1$ is **$0$**, not $\mp \infty$. (The pointwise limit of $\rho_{*,m}^{1/2}$ is still discontinuous at $\pm 1$, jumping from $1/\sqrt{2}$ on $(-1, 1)$ to $0$ at $\pm 1$, so the limiting function still does not lie in the domain of the Neumann Laplacian on $[-1, 1]$.)
- **Formalization**:
  - Disproof: `Papers.arxiv_2104_11905.eq8_literal_kappa_sq_false`
  - Sharp repair: `Papers.arxiv_2104_11905.tendsto_deriv_groundStateWavefn_kappa_sq_pm_one` (with the verified $\kappa_m = 1$ and $\kappa_m = m$ cases in `tendsto_deriv_groundStateWavefn_kappa_one_pm_one` and `tendsto_deriv_groundStateWavefn_kappa_m_pm_one`).

---

### 2. Leading asymptotic of $|x_{\min}|$, $\triangle$, and $\delta$ for $\kappa_m = m$ — Section II.B (`SuperDoubleWell.tex:203, 209, 211`, `arXiv:2104.11905v3`)

- **Source statement**: Immediately after Eq. (10), lines 203, 209, and 211 state that for $\kappa_m = m$, $|x_{\min}| \sim 1 - 1/m^2$, $\triangle = |1 - |x_{\min}|| \sim 1/m^2$, and $\delta = 1 - |x_{\min}| \sim 1/m^2$.
- **Discrepancy**: Setting $\kappa_m = m$ in Eq. (10) gives $\ln(m/\kappa_m) = 0$ and
  $$|x_{\min}| = \left(1 - \frac{2}{m}\right)^{1/m} = 1 - \frac{2}{m^2} + O(m^{-3}),$$
  so $\delta(m) = \triangle(m) \sim 2/m^2$, not $1/m^2$ (specifically, $m^2 \delta(m) \to 2 \neq 1$).
- **Formalization**:
  - Disproof: `Papers.arxiv_2104_11905.eq11_kappa_m_literal_one_over_m_sq_false`
  - Sharp repair: `Papers.arxiv_2104_11905.signedDeviation_and_boundaryDistance_kappa_m` and `Papers.arxiv_2104_11905.tendsto_minLocation_expansion_cases`.

---

### 3. Second-order expansion of $|x_{\min}|^{-2}$ — Eq. (14) and Section II.C (`SuperDoubleWell.tex:253, 255`, `arXiv:2104.11905v3`)

- **Source statement**: Eq. (14) (`SuperDoubleWell.tex:253`) writes
  $$|x_{\min}|^{-2} \sim 1 - \frac{2\ln(m/\kappa_m)}{m} + \frac{4}{m^2} + \frac{2\ln^2(m/\kappa_m)}{2 m^2},$$
  and line 255 states that for $\kappa_m = m$ the dominant expansion is $1 + 2/m^2$.
- **Discrepancy**: Expanding $\exp(s) = 1 + s + s^2/2 + O(s^3)$ with $s = -\frac{2}{m}\ln(m/\kappa_m) + \frac{4}{m^2} + O(m^{-3})$ yields
  $$\frac{s^2}{2} = \frac{4\ln^2(m/\kappa_m)}{2 m^2} + o(m^{-2}) = \frac{2\ln^2(m/\kappa_m)}{m^2} + o(m^{-2}),$$
  twice the literal final term $\frac{2\ln^2(m/\kappa_m)}{2m^2} = \frac{\ln^2(m/\kappa_m)}{m^2}$ printed in Eq. (14). Moreover, for $\kappa_m = m$ ($\ln(m/\kappa_m) = 0$), Eq. (14) gives $1 + 4/m^2 + O(m^{-3})$, not $1 + 2/m^2$.
- **Formalization**:
  - Disproofs: `Papers.arxiv_2104_11905.eq14_literal_last_term_err_cases` and `Papers.arxiv_2104_11905.eq14_kappa_m_sharp_and_literal_false`
  - Sharp repair: `Papers.arxiv_2104_11905.tendsto_minLocation_sq_inv_expansion_cases`.

---

### 4. Boundary-layer width $2\triangle$ for $\kappa_m = m^2$ — Section II.C (`SuperDoubleWell.tex:264`, `arXiv:2104.11905v3`)

- **Source statement**: Following Eq. (15) for $\kappa_m = m^2$, line 264 states that the variation of $\mathcal{V}(x)$ from $x_{\min} - \triangle$ through $x_{\min}$ to $1$ takes place in an interval of length $2\triangle \sim 2/m^2$.
- **Discrepancy**: For $\kappa_m = m^2$, $\triangle = 1 - |x_{\min}| \sim (\ln m)/m$, so the interval length satisfies $2\triangle \sim (2\ln m)/m$, not $2/m^2$. In addition, at the inner edge $x_{\min} - \triangle = 1 - 2\triangle$, $\mathcal{V}(1 - 2\triangle) \sim -m/2$ diverges to $-\infty$ in absolute terms, while remaining asymptotically negligible relative to the well depth $\mathcal{V}(x_{\min}) \sim -m^2/4$ since $\mathcal{V}(1 - 2\triangle)/\mathcal{V}(x_{\min}) \to 0$.
- **Formalization**:
  - Disproof & sharp repair: `Papers.arxiv_2104_11905.eq15_two_delta_kappa_sq_sharp_and_literal_false`
  - Inner-edge asymptotic and relative flatness: `Papers.arxiv_2104_11905.superharmonicPotential_kappa_sq_at_inner_edge_isEquivalent` and `Papers.arxiv_2104_11905.tendsto_superharmonicPotential_kappa_sq_inner_edge_div_well_depth`.

---

### 5. Even right-well eigenfunction — Eq. (17) (`SuperDoubleWell.tex:331`, `arXiv:2104.11905v3`)

- **Source statement**: For even eigenfunctions $\psi(x) = \psi(\pi - x)$ of the rectangular double well on $[0, \pi]$, Eq. (17) writes
  $$\psi_R(x) = \alpha \sin[k(x - \pi)], \quad (\pi - a)/2 \le x \le \pi.$$
- **Discrepancy**: Because $\sin[k(x - \pi)] = -\sin[k(\pi - x)]$, this expression is *odd* rather than even about $\pi/2$ (and its printed domain $[(\pi - a)/2, \pi]$ overlaps the barrier). Matching it continuously with the even barrier branch $\beta \cosh[\mathcal{K}(x - \pi/2)]$ at both barrier endpoints $(\pi \pm a)/2$ forces $\beta = 0$. The even right-well branch is $\psi_R(x) = \alpha \sin[k(\pi - x)]$ on $[(\pi + a)/2, \pi]$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2104_11905.eq17_literal_right_well_odd_not_even`
  - Sharp repair: `Papers.arxiv_2104_11905.rectWellEvenTrial` (`rectWellEvenTrial_even`, `rectWellEvenTrial_right_ode`, `rectWellEvenTrial_contDiff_one_iff`).

---

### 6. Barrier eigenvalue sign and energy regime — Eq. (20) (`SuperDoubleWell.tex:347, 349`, `arXiv:2104.11905v3`)

- **Source statement**: For the hyperbolic cosine barrier wavefunction $\psi_{\mathrm{barrier}}(x) = \beta \cosh[\mathcal{K}(x - \pi/2)]$ of Eq. (19), Eq. (20) (`SuperDoubleWell.tex:347`) writes
  $$\left[-\frac{1}{2}\Delta + V(x)\right]\psi(x) = \left[+\frac{\mathcal{K}^2}{2} + V_0\right]\psi(x) = E\psi(x),$$
  and line 349 states "for $E \ge V_0$" immediately before Eq. (21), $\mathcal{K} = \sqrt{2(V_0 - E)}$.
- **Discrepancy**: Since $\frac{d^2}{dx^2}\cosh[\mathcal{K}(x - \pi/2)] = +\mathcal{K}^2 \cosh[\mathcal{K}(x - \pi/2)]$, applying $-\frac{1}{2}\Delta + V_0$ produces $(-\mathcal{K}^2/2 + V_0)\psi(x)$, corresponding to the tunneling regime $E \le V_0$ with $\mathcal{K} = \sqrt{2(V_0 - E)}$. The positive sign $+\mathcal{K}^2/2 + V_0$ (with $E \ge V_0$) belongs to the trigonometric above-barrier branch $\beta \cos[\tilde{\mathcal{K}}(x - \pi/2)]$ discussed on line 364.
- **Formalization**:
  - Disproof: `Papers.arxiv_2104_11905.eq20_literal_plus_sign_false`
  - Sharp repair: `Papers.arxiv_2104_11905.rectWellEvenTrial_barrier_ode`, `Papers.arxiv_2104_11905.rectWellEvenTrial_barrier_ode_of_sqrt`, and `Papers.arxiv_2104_11905.rectWellAboveBarrierTrial_barrier_ode`.
