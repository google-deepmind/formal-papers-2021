# Formalization of `arXiv:2107.03902v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yating Niu, *Liouville type theorem of integral equation with anisotropic structure* (`arXiv:2107.03902v2`).

## Formalization Notes

Two minor statements in `arXiv:2107.03902v2` require sharp range or non-degeneracy qualifications as stated verbatim; both are proved as explicit counterexamples alongside their adjusted formulations and all downstream theorems under standard Lean axioms in `Papers/arxiv_2107_03902/`.

### 1. Domain of constancy of $g(t) = f(t) / t^{\tilde{\tau}}$ in Theorem 1.1

- **Location**: Theorem 1.1, `Liouville_type_theorem_of_integral_equation.tex:178` (`arXiv:2107.03902v2`).
- **Source statement**: For a non-zero solution $u$, Theorem 1.1 concludes that $u = u_{a, x_0}$ and $g(t) \equiv \bar{c}$ (without restricting the domain of $t$ from $(0, +\infty)$).
- **Note**: The integral equation (1.1) only evaluates $f$ on the image $u(\overline{\mathbb{R}^n_+}) = (0, M]$, where $M = \sup_{\overline{\mathbb{R}^n_+}} u = (c/a)^{(n+b-2)/2}$. Truncating the critical power above $M$ via
  $$f(t) = \bar{c} \cdot (\min(t, M))^{\tilde{\tau}} \qquad (t \ge 0)$$
  yields a continuous non-decreasing function on $[0, +\infty)$ whose quotient
  $$g(t) = \frac{f(t)}{t^{\tilde{\tau}}} = \begin{cases} \bar{c} & 0 < t \le M, \\ \bar{c} (M/t)^{\tilde{\tau}} & t > M \end{cases}$$
  is non-increasing on $(0, +\infty)$. The explicit bubble $u_{a, x_0}$ satisfies (1.1) with this nonlinearity $f$, yet $g(2M) = \bar{c} \cdot 2^{-\tilde{\tau}} < \bar{c} = g(M)$, so $g$ is not constant on all of $(0, +\infty)$.
- **Formal counterexample**: `Papers.arxiv_2107_03902.theorem_1_1_counterexample_global_constancy` in `Papers/arxiv_2107_03902/BubbleSolutions.lean`.
- **Formalization**: `Papers.arxiv_2107_03902.theorem_1_1_classification` in `Papers/arxiv_2107_03902/MainTheorems.lean` proves that $g(t) = \bar{c}$ for all $t \in (0, \sup_{\overline{\mathbb{R}^n_+}} u]$ (and $a > 0$ for the non-zero bubble branch).

### 2. Standalone $f \equiv 0$ exclusion in Proposition 3.1 and Lemma 3.4

- **Location**: Proposition 3.1, `Liouville_type_theorem_of_integral_equation.tex:533–544`, and Lemma 3.4, `Liouville_type_theorem_of_integral_equation.tex:575–584` (`arXiv:2107.03902v2`).
- **Source statement**: Proposition 3.1 asserts that whenever $f$ satisfies the conditions of Theorem 1.1, the 1D ODE problem (3.7),
  $$t^b u''(t) + b t^{b-1} u'(t) + t^b f(u(t)) = 0 \quad (t \ge 0), \qquad u'(0) = 0,$$
  has no positive $C^2$ solutions; Lemma 3.4 asserts that every positive $C^2$ solution of (3.7) satisfies $u(t) \le C t^{-(n+b-2)/2}$ and $|u'(t)| \le C t^{-(n+b)/2}$.
- **Note**: As standalone statements about the ODE (3.7), the hypotheses of Theorem 1.1 permit the identically zero nonlinearity $f \equiv 0$, for which the positive constant function $u \equiv 1$ solves (3.7) and fails both the decay bounds (3.9)–(3.10) of Lemma 3.4 and the nonexistence conclusion of Proposition 3.1. In the proof of Lemma 3.4 (`Liouville_type_theorem_of_integral_equation.tex:599`), the case $f \equiv 0$ is excluded by invoking the original integral equation (1.1), which is not part of the standalone ODE hypotheses.
- **Formal counterexample**: `Papers.arxiv_2107_03902.ode_counterexample_zero_nonlinearity` in `Papers/arxiv_2107_03902/ODENonexistence.lean`.
- **Formalization**: `Papers.arxiv_2107_03902.lemma_3_4_apriori_decay` and `Papers.arxiv_2107_03902.proposition_3_1_no_positive_ode_solution` in `Papers/arxiv_2107_03902/ODENonexistence.lean` add the sharp hypothesis $\exists t_0 \ge 0,\ f(t_0) \ne 0$. In the proof of Theorem 1.1 (`MainTheorems.lean` via `HorizontalSymmetry.lean`), this hypothesis is automatically discharged from the integral equation (1.1) for every positive solution.

## Source & Attribution

- **Title**: *Liouville type theorem of integral equation with anisotropic struture*
- **Author(s)**: Yating Niu
- **Copyright**: Copyright © 2021 Yating Niu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.03902 (`arXiv:2107.03902v2`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For $n \ge 3$ and $b > 1$, let $K_b(x,y)$ denote the anisotropic Neumann Green kernel on the upper half-space $\mathbb{R}^n_+ = \{x \in \mathbb{R}^n : x_n > 0\}$ associated with $-\operatorname{div}(x_n^b \nabla u) = f$ and $\partial_{x_n} u = 0$ on $\partial \mathbb{R}^n_+$. Under the admissibility conditions that $f, g : [0, +\infty) \to \mathbb{R}$ are continuous and non-decreasing with $t \mapsto f(t)/t^{\tilde{\tau}}$ and $t \mapsto g(t)/t^{\tilde{\tau}}$ non-increasing on $(0, +\infty)$ for the critical exponent $\tilde{\tau} = \frac{n+b+2}{n+b-2}$, this formalization proves every numbered theorem, proposition, lemma, and remark of `arXiv:2107.03902v2`:

- **Theorem 1.1** (`theorem_1_1_classification`): Every nonnegative continuous solution $u \in C(\overline{\mathbb{R}^n_+})$ of
  $$u(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b f(u(y))\,dy$$
  is either identically $0$ or an explicit anisotropic bubble
  $$u(x) = \left(\frac{ca}{a^2 + |x - x_0|^2}\right)^{\frac{n+b-2}{2}}$$
  with $x_0 \in \partial \mathbb{R}^n_+$, $a > 0$, $\bar{c} > 0$, $c = \sqrt{(n+b)(n+b-2)/\bar{c}}$, and $f(t)/t^{\tilde{\tau}} = \bar{c}$ for all $t \in (0, \sup_{\overline{\mathbb{R}^n_+}} u]$.
- **Theorem 1.2** (`theorem_1_2_system_classification`): Every nonnegative continuous solution pair $(u, v) \in C(\overline{\mathbb{R}^n_+})^2$ of the coupled anisotropic integral system
  $$u(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b f(v(y))\,dy, \qquad v(x) = \int_{\mathbb{R}^n_+} K_b(x,y) y_n^b g(u(y))\,dy$$
  is either identically $(0, 0)$ or a pair of explicit anisotropic bubbles sharing a boundary center $x_0 \in \partial \mathbb{R}^n_+$ and scale $a > 0$.
- **Moving-plane lemmas (Sections 2 and 4)**: Integral reflection identities (`lemma_2_1_reflection_identity`, `lemma_4_1_system_reflection_identity`), starting steps via Hardy–Littlewood–Sobolev (`lemma_2_2_moving_plane_start`, `lemma_4_2_system_moving_plane_start`), and critical-plane symmetry (`lemma_2_3_critical_symmetry`, `lemma_4_3_system_critical_symmetry`).
- **Regularity, PDE equivalence, and ODE nonexistence (Sections 3 and 4)**: $C^2(\overline{\mathbb{R}^n_+})$ regularity of decaying critical solutions (`lemma_3_1_regularity`), PDE-to-integral equivalence in $\mathbb{R}^{n+1}_+$ (`lemma_3_2_pde_to_integral`, `system_pde_to_integral`), 1D anisotropic ODE monotonicity, a priori decay, and Pohozaev-type nonexistence (`lemma_3_3_monotone_quantity`, `lemma_3_4_apriori_decay`, `proposition_3_1_no_positive_ode_solution`, `no_positive_ode_system_solution`).
- **Explicit bubble verification and formalization notes counterexamples**: Verification that explicit anisotropic bubbles solve both the anisotropic PDE and the integral equation/system (`isAnisotropicPDESolution_anisotropicBubble`, `isPositiveIntegralSolution_anisotropicBubble`, `isPositiveIntegralSystemSolution_anisotropicBubble`), together with formal counterexamples for the two minor source discrepancies documented in [Formalization Notes](#formalization-notes).

## Module Structure

All declarations reside in `namespace Papers.arxiv_2107_03902` and are re-exported by `Papers/arxiv_2107_03902.lean`:

- `Papers/arxiv_2107_03902/Defs.lean` — Upper half-space domains, reflection maps, Neumann Green kernel $K_b$, critical exponent $\tilde{\tau}$, admissibility predicates, Remarks 1.1–1.2, integral/ODE solution predicates, and explicit bubble profiles.
- `Papers/arxiv_2107_03902/MovingPlanes.lean` — Reflection symmetries, monotonicity, Kelvin inversion identity, and kernel upper bounds for $K_b$.
- `Papers/arxiv_2107_03902/Symmetry.lean` — Lemma 2.1 reflection identity and scalar HLS contraction estimate.
- `Papers/arxiv_2107_03902/MovingPlaneLemmas.lean` — Kelvin transform $L^p$ decay and Lemma 2.2 moving-plane starting step.
- `Papers/arxiv_2107_03902/CriticalSymmetry.lean` — Critical parameter $\lambda_1$ and Lemma 2.3 critical moving-plane symmetry.
- `Papers/arxiv_2107_03902/IntegralSystem.lean` — Lemma 4.1 coupled reflection identities and coupled HLS contraction estimate.
- `Papers/arxiv_2107_03902/SystemSymmetry.lean` — Lemmas 4.2 and 4.3 for the coupled integral system.
- `Papers/arxiv_2107_03902/Case1Constancy.lean` — Constancy of quotient nonlinearities on $(0, \sup u]$ and $O(|x|^{-(n+b-2)})$ decay from critical symmetry.
- `Papers/arxiv_2107_03902/DirectMovingPlanes.lean` — Direct moving-plane symmetry for decaying critical-power scalar and system solutions.
- `Papers/arxiv_2107_03902/HarmonicKernel1D.lean` — Horizontal integration of $K_b$ and 1D Poisson/harmonic kernel identities.
- `Papers/arxiv_2107_03902/DimensionLifting.lean` — Dimension lifting $(n, b) \mapsto (n+1, b-1)$ preserving the integral equation and system.
- `Papers/arxiv_2107_03902/NewtonShell.lean` — Newton shell identity reducing radial anisotropic integrals to 1D Volterra equations.
- `Papers/arxiv_2107_03902/RadialClassification.lean` — Explicit bubble classification for radial critical-power scalar and system solutions.
- `Papers/arxiv_2107_03902/Case2ODEReduction.lean` — Reduction of horizontally constant solutions to 1D anisotropic ODEs and ODE systems.
- `Papers/arxiv_2107_03902/ODENonexistence.lean` — Lemmas 3.3–3.4, Proposition 3.1, and the `f = 0` counterexample (`ode_counterexample_zero_nonlinearity`).
- `Papers/arxiv_2107_03902/ODESystemNonexistence.lean` — Section 4 Case 2 coupled 1D ODE system monotonicity, decay, Rellich/Pohozaev identities, and nonexistence.
- `Papers/arxiv_2107_03902/HorizontalSymmetry.lean` — Zero-or-positive dichotomy, horizontal symmetry/radiality, and Case 2 elimination.
- `Papers/arxiv_2107_03902/KernelPDE.lean` — Classical anisotropic PDE predicate and differential properties of $K_b$.
- `Papers/arxiv_2107_03902/CutoffGreenIdentity.lean` — Box divergence theorem, radial/excision cutoffs, and weighted cutoff Green's identity.
- `Papers/arxiv_2107_03902/PDEEquivalence.lean` — Green's representation formula, Lemma 3.2 (`lemma_3_2_pde_to_integral`), and `system_pde_to_integral`.
- `Papers/arxiv_2107_03902/BubbleSolutions.lean` — Explicit verification that anisotropic bubbles solve the PDE, scalar integral equation, and integral system, plus `theorem_1_1_counterexample_global_constancy`.
- `Papers/arxiv_2107_03902/MainTheorems.lean` — Headline proofs of Lemma 3.1 (`lemma_3_1_regularity`), Theorem 1.1 (`theorem_1_1_classification`), and Theorem 1.2 (`theorem_1_2_system_classification`).
