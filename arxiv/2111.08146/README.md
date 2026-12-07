# A Note on Averaging Prediction Accuracy, Green's Functions and Other Kernels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2111.08146v2` under standard Lean axioms.

## Formalization Notes

The notes below record minor discrepancies and regularity clarifications observed in the compiled
LaTeX source of J. Galvis, F. Hernández-Romero, and F. Gómez, *"A note on averaging prediction
accuracy, Green's functions and other kernels"*, `arXiv:2111.08146v2`.

### 1. Level-1 Strict Superlevel Set in Section 2.2, Bullet 3 (`main.tex:277`)

- **Source location**: `main.tex`, line 277, Section 2.2, Bullet 3, version `arXiv:2111.08146v2`.
- **Printed statement**: If $B^* = \phi^{-1}(R) \cap A$ satisfies $|B^*| > 0$, then
  $p(1; \phi, \phi) = R / \fint_A \phi$.
- **Formalization note**: Under Equation (4) (`main.tex:255-257`), the level-$s$ subregion is
  defined by the strict inequality $B_s(\phi) = [\phi > r(s)] \cap A$. Whenever $0 \le \phi \le R$
  on $A$, $R > 0$, and $|B^*| > 0$, every $r < R$ satisfies $\int_{[\phi > r] \cap A} \phi \ge
  R |B^*| > 0$, whereas every $r \ge R$ yields $[\phi > r] \cap A = \emptyset$. Consequently,
  $r(1) = \inf [R, +\infty) = R$ (`levelThreshold_one_eq_of_maximizerSet_pos`) and
  $B_1(\phi) = [\phi > R] \cap A = \emptyset$ (`levelSubregion_one_eq_empty_of_maximizerSet_pos`),
  so $p(1; \phi, \phi)$ is an indeterminate $0/0$ ratio (evaluating to $0$ in Lean) rather than
  $R / \fint_A \phi > 0$ (`levelPPAI_one_self_ne_of_maximizerSet_pos`).
- **Lean counterexample and amended statement**
  (`Papers/arxiv_2111_08146/PredictionAccuracy.lean`, `Papers/arxiv_2111_08146/Example1Bridges.lean`):
  - `Papers.arxiv_2111_08146.example_levelPPAI_one_self_ne`: for the continuous probability
    density $\phi(x) = \max(0, \min(1/2, (x+1)/2, (2-x)/2))$ ($\int_{\mathbb{R}} \phi = 1$,
    $R = 1/2$) on $A = (-1, 2) = [\phi > 0]$, $B^* = [0, 1]$ satisfies $|B^*| = 1 > 0$ and
    $\fint_A \phi = 1/3 > 0$, yet `levelPPAI A (fun _ ↦ 1) ϕ ϕ 1 = 0 ≠ 3 / 2 = (1 / 2) / (⨍ z in A, ϕ z)`.
  - `Papers.arxiv_2111_08146.pai_nonstrictLevelSubregion_one_eq`: replacing $B_1(\phi)$ by the
    non-strict superlevel set $[\phi \ge r(1)] \cap A$ (consistent with the slip
    $|B_s| = |[\psi \ge r(s)]|$ at `main.tex:392`) recovers $B^*$ and
    $\mathrm{PAI}_\phi([\phi \ge r(1)] \cap A) = R / \fint_A \phi$.

### 2. Existence of $\varepsilon > 0$ in Section 2.2, Bullet 4 (`main.tex:278-281`)

- **Formalization note**: In `Papers/arxiv_2111_08146/Example1Bridges.lean`,
  `forall_eps_levelPPAI_self_lt` (and its corollary `exists_eps_levelPPAI_self_lt`) proves that for
  every $\varepsilon \in (0, s)$, $B_s \subsetneq B_{s - \varepsilon}$ and
  $p(s - \varepsilon; \phi, \phi) < p(s; \phi, \phi) \le R / \fint_A \phi$ under the
  non-atomicity condition $\forall r \in [0, R],\, |[\phi = r] \cap A| = 0$, which ensures
  continuity of $r \mapsto \int_{[\phi > r] \cap A} \phi$ (without which a positive-measure flat
  plateau at $r(s)$ can create a jump discontinuity).

### 3. Exponent Range and Definite Integral Endpoint Term in Example 1 (`main.tex:365-412`, Eq. (11))

- **Source location**: `main.tex`, lines 365–412, Example 1, Equation (11), version `arXiv:2111.08146v2`.
- **Printed statement**: The example begins with $p > 0$ (`main.tex:366`), and for integer $p \ge 1$,
  $\lambda = 1$, and $y \in (0, 1]$, Equation (11) writes
  $$K_\psi(y) = \int_0^{(1-y)^p} \frac{1}{2(1 - s^{1/p})} \, ds
    = \frac{1}{2} p \left( -\log(y) + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell}
      \frac{(-1)^\ell}{\ell} x^\ell \right).$$
- **Formalization note**: Boundedness of $\psi_p$ with maximum $p/2$ and the inversion formula
  $(2r/p)^{1/(p-1)}$ require $p > 1$. Substituting $u = 1 - s^{1/p}$ ($s = (1 - u)^p$,
  $ds = -p (1 - u)^{p-1} \, du$) transforms the definite integral over $s \in [0, (1 - y)^p]$ into
  $$\frac{1}{2} p \int_y^1 \frac{(1 - u)^{p-1}}{u} \, du
    = \frac{1}{2} p \int_y^1 \left( \frac{1}{u} + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell}
      (-1)^\ell u^{\ell - 1} \right) du.$$
  Evaluating the antiderivative $\log u + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell}
  \frac{(-1)^\ell}{\ell} u^\ell$ between $u = y$ and $u = 1$ gives
  $$K_\psi(y) = \frac{1}{2} p \left( -\log(y) + \sum_{\ell=1}^{p-1} \binom{p-1}{\ell}
    \frac{(-1)^\ell}{\ell} (1 - y^\ell) \right).$$
  In the printed right-hand side of Equation (11), $(1 - y^\ell)$ is written as $x^\ell$ (with $x$
  for $y$). At $y = 1 \in (0, 1]$, $K_\psi(1) = 0$ whereas the printed right-hand side evaluates to
  $-1$ for $p = 2$ and $-9/4$ for $p = 3$.
- **Lean bridge, counterexample, and amended statement**
  (`Papers/arxiv_2111_08146/PredictionAccuracy.lean`, `Papers/arxiv_2111_08146/Example1Bridges.lean`):
  - `levelThreshold_example1Density`, `levelSubregion_example1Density`,
    `densityKernel_example1Density_eq_example1KernelIntegral`, and
    `densityKernel_example1Density_eq_example1KernelFormula` bridge the abstract `levelThreshold`,
    `levelSubregion`, and `densityKernel` applied to `example1Density` on $[-1, 1]$ with
    `example1Threshold`, `example1KernelIntegral`, and `example1KernelFormula`.
  - `example1KernelIntegral_ne_example1KernelPrintedRHS_at_one` and
    `example1KernelIntegral_ne_example1KernelPrintedRHS_three_at_one` witness the boundary
    mismatch at $y = 1$ for $p = 2$ and $p = 3$.
  - `example1KernelIntegral_eq_example1KernelFormula` proves the amended closed form for every
    integer $p \ge 1$ and $y \in (0, 1]$.

## Source & Attribution

- **Title**: *A note on averaging prediction accuracy, Green's functions and other kernels*
- **Author(s)**: J. Galvis, Freddy Hernández-Romero, Francisco Gómez
- **Copyright**: Copyright © 2021 J. Galvis, Freddy Hernández-Romero, Francisco Gómez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08146 (`arXiv:2111.08146v2`); arXiv cs.CR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, identities, examples, remarks, and theorems of `arXiv:2111.08146v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Averaging prediction accuracy (Section 2)**:
   - Superlevel sets $[\psi > r] = \psi^{-1}((r, +\infty))$ and maximizer sets $B^* = \phi^{-1}(\{R\}) \cap A$.
   - The hit rate $H_\phi(B) = (\int_B \phi) / (\int_A \phi)$ and Prediction Accuracy Index $\mathrm{PAI}_\phi(B) = H_\phi(B) / (|B| / |A|) = (\fint_B \phi) / (\fint_A \phi)$, benchmark evaluations ($B = A$, $|B|/|A| = 0.5$ with $H_\phi(B) = 0.5$, and $|B|/|A| = 0.2$ with $H_\phi(B) = 0.8$), and the three subregion maximization properties showing that maximizing $\mathrm{PAI}_\phi(B)$ over Borel subsets is ill-posed when $|B^*| = 0$.
   - Penalized PAI $\mathrm{PPAI}_\phi(B) = \lambda(B)\mathrm{PAI}_\phi(B)$, power penalization $(|B|/|A|)^{1-\alpha}\mathrm{PAI}_\phi(B)$, and the layered-cake inner-product identity (Equation (2)) for averages of PPAI over nested subregions $B_N \subseteq B_{N-1} \subseteq \cdots \subseteq B_1$.
   - The level-$s$ threshold $r(s)$, level-$s$ hot spot subregion $B_s(\psi) = [\psi > r(s)] \cap A$, level-$s$ PPAI $p(s; \psi, \phi)$, its unpenalized properties (including the strict-inequality counterexample at $s = 1$ and non-strict repair, and existence of $\varepsilon > 0$ under non-atomic level sets), discrete and continuous averages $P_N(\psi, \phi)$ and $P(\psi, \phi) = \int_0^1 p(s; \psi, \phi) \, ds$, the Fubini inner-product representation $P(\psi, \phi) = (\fint_A \phi)^{-1} \int \phi(\mathbf{y}) K_\psi(\mathbf{y}) \, d\mathbf{y}$ (Equation (8)), and Example 1 ($\psi(x) = \frac{1}{2} p (1 - |x|)^{p-1}$ on $[-1, 1]$).

2. **The integral average transform and Poisson's equation (Section 3)**:
   - The integral average transform $u(\mathbf{x}) = \int_{\mathbb{R}} \lambda(s, \mathbf{x}) \fint_{B_{s, \mathbf{x}}} f(\mathbf{y}) \, d\mathbf{y} \, ds$ (Equation (12)), its Fubini equivalence with integration against the two-variable kernel $K(\mathbf{y}, \mathbf{x}) = \int_{\mathbb{R}} \frac{\lambda(s, \mathbf{x})}{|B_{s, \mathbf{x}}|} \mathbf{1}_{B_{s, \mathbf{x}}}(\mathbf{y}) \, ds$ (Theorem 3.1), and the inverse level-set representation of any positive kernel $K(\mathbf{y}, \mathbf{x})$ as an integral average transform using $B_{s, \mathbf{x}} = \{ \mathbf{z} : s^{-1/q} < K(\mathbf{z}, \mathbf{x}) \}$ and $\lambda(s, \mathbf{x}) = \frac{1}{q s^{1/q + 1}} |B_{s, \mathbf{x}}|$.
   - The Euclidean ball family $B_s(\mathbf{x}) = \{ \mathbf{z} \in \mathbb{R}^n : \|\mathbf{z} - \mathbf{x}\| < s \}$ with volume-to-surface-area weight $\lambda(s, \mathbf{x}) = \frac{|B_s(\mathbf{x})|}{|\partial B_s(\mathbf{x})|} = \frac{s}{n}$, explicit evaluation of the truncated kernel $K_R(\mathbf{y}, \mathbf{x}) = C_n(R) + G(\mathbf{y}, \mathbf{x})$ for $n = 2$ and $n \ge 3$ (`main.tex:529-541`), and convergence to the Newtonian fundamental solution $G(\mathbf{y}, \mathbf{x})$ as $R \to \infty$ for $n \ge 3$.
   - The whole-space Poisson equation $-\Delta u = f$ on $\mathbb{R}^n$ ($n \ge 3$) for the ball integral average transform $u(\mathbf{x}) = \int_0^\infty \frac{s}{n} \fint_{B_s(\mathbf{x})} f(\mathbf{y}) \, d\mathbf{y} \, ds$ (Theorem 3.2), along with its two-dimensional truncated counterpart $-\Delta u_R(\mathbf{x}) = f(\mathbf{x})$ for $R \ge R_0 + \|\mathbf{x}\| + \epsilon$ (Remark 3).
   - The generalized mean value property (Theorem 3.3, `main.tex:636-647`) for solutions of $-\Delta u = f$ in $B_R(\mathbf{x}_0)$:
     $$u(\mathbf{x}_0) = \fint_{\partial B_R(\mathbf{x}_0)} u(\mathbf{y}) \, d\sigma(\mathbf{y}) + \int_0^R \frac{s}{n} \fint_{B_s(\mathbf{x}_0)} f(\mathbf{y}) \, d\mathbf{y} \, ds.$$
   - Half-space Dirichlet Poisson solutions $-\Delta u = f$ in $\mathbb{R}^n_+$ with $u = 0$ on $\partial \mathbb{R}^n_+$ represented both via cut-ball averages over $B_s(\mathbf{x}) \setminus B_s(\mathbf{x} - 2 x_n \mathbf{e}_n)$ (Theorem 3.4 and Remark 4 for $n = 2$) and via full-ball averages of the odd reflection extension $Ef$ (Theorem 3.5).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2: Averaging prediction accuracy (Subsections 2.1–2.3, Equations (1)–(11), Example 1) | `Papers/arxiv_2111_08146/PredictionAccuracy.lean` | `superlevelSet`, `maximizerSet`, `hitRate`, `pai`, `pai_eq_setAverage_div`, `pai_le_div_setAverage`, `pai_le_pai_of_subset_maximizerSet`, `exists_strict_subregion_pai_lt`, `ppai`, `ppaiPow`, `avgPPAI`, `layeredKernel`, `avgPPAI_eq_integral_layeredKernel`, `levelThreshold`, `levelSubregion`, `levelPPAI`, `levelThreshold_one_eq_of_maximizerSet_pos`, `levelPPAI_one_self_ne_of_maximizerSet_pos`, `pai_nonstrictLevelSubregion_one_eq`, `discreteAvgPPAI`, `avgLevelPPAI`, `densityKernel`, `avgLevelPPAI_eq_integral_densityKernel`, `example1Density`, `example1Threshold`, `example1KernelIntegral`, `example1KernelFormula`, `example1KernelIntegral_eq_example1KernelFormula` |
| Section 2.2 Bullets 3–4 & Example 1 bridges (`main.tex:277-281,384-411`) | `Papers/arxiv_2111_08146/Example1Bridges.lean` | `example_levelPPAI_one_self_ne`, `forall_eps_levelPPAI_self_lt`, `exists_eps_levelPPAI_self_lt`, `levelThreshold_example1Density`, `levelSubregion_example1Density`, `volume_real_levelSubregion_example1Density`, `densityKernel_example1Density_eq_example1KernelIntegral`, `densityKernel_example1Density_eq_example1KernelFormula` |
| Section 3: The integral average transform & fundamental solution of Laplace equation (Subsection 3.1, Theorems 3.1–3.5, Remarks 2–5, `main.tex:430-788`) | `Papers/arxiv_2111_08146/IntegralAverageTransform.lean` | `integralAverageTransform`, `iatKernel`, `integralAverageTransform_eq_integral_iatKernel`, `sublevelRegion`, `kernelLevelRegion`, `kernelLevelWeight`, `integral_kernelLevelWeight_eq_kernel`, `laplaceWeight`, `truncatedLaplaceKernel`, `laplaceTruncConst`, `laplaceFundamentalSol`, `truncatedLaplaceKernel_eq_add_laplaceFundamentalSol`, `poissonBallIAT`, `laplacian_poissonBallIAT`, `laplacian_truncatedPoissonBallIAT_two`, `mean_value_poisson_ball`, `halfSpaceCutBallIAT`, `oddHalfSpaceExt`, `halfSpaceExtIAT`, `halfSpaceCutBallIAT_eq_halfSpaceExtIAT`, `laplacian_halfSpaceCutBallIAT`, `halfSpaceCutBallIAT_eq_zero_of_mem_halfSpaceBoundary`, `laplacian_halfSpaceExtIAT`, `halfSpaceExtIAT_eq_zero_of_mem_halfSpaceBoundary` |
| Section 3.1 Remark 4 ($n = 2$ half-space Poisson equation, `main.tex:713-732`) | `Papers/arxiv_2111_08146/HalfSpacePoisson2D.lean` | `integral_oddHalfSpaceExt_eq_zero`, `support_oddHalfSpaceExt_subset_ball`, `poissonBallIAT_eq_truncatedPoissonBallIAT_of_integral_eq_zero`, `halfSpaceExtIAT_two_eq_integral_sub`, `laplacian_halfSpaceExtIAT_two`, `laplacian_halfSpaceCutBallIAT_two` |
