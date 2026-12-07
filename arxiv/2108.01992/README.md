# Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk (`arXiv:2108.01992v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Hajime Tanaka, Mohamed Sabri, and Renato Portugal, *Spatial Search on Johnson Graphs by
Continuous-Time Quantum Walk*, `arXiv:2108.01992v1` (`https://arxiv.org/abs/2108.01992`,
DOI: `10.1007/s11128-022-03417-9`, *Quantum Information Processing* 21, 74 (2022)).

None.

## Source & Attribution

- **Title**: *Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk*
- **Author(s)**: Hajime Tanaka, Mohamed Sabri, Renato Portugal
- **Copyright**: Copyright © 2021 Hajime Tanaka, Mohamed Sabri, Renato Portugal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01992 (`arXiv:2108.01992v1`); DOI: https://doi.org/10.1007/s11128-022-03417-9; *Quantum Information Processing* 21, 74 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For any finite ground set $V$ of cardinality $n$ and subset size $k \in \mathbb{N}$ ($2k \le n$),
the Johnson graph $J(V, k)$ has vertex set $\binom{V}{k}$ of cardinality $N = \binom{n}{k}$, with
two $k$-subsets adjacent whenever their intersection has cardinality $k - 1$. Continuous-time
quantum walk spatial search evolves the uniform superposition $|s\rangle$ on $\ell^2(\binom{V}{k})$
under the Schrödinger propagator $\mathrm{e}^{-\mathrm{i} H t}$ of the search Hamiltonian
$H = -\gamma A - |w\rangle\langle w|$ for a marked vertex $w \in \binom{V}{k}$ and jumping rate
$\gamma > 0$.

This formalization establishes every definition, intermediate lemma, spectral reduction, analytic
perturbation expansion, Wilcox propagator estimate, and asymptotic complexity result of
`arXiv:2108.01992v1`:

1. **Johnson spectral projectors & $(k + 1)$-dimensional invariant reduction (Section 2 & 2.1)**:
   - Regularity, eigenvalues $\theta_\ell = (k - \ell)(n - k - \ell) - \ell$, multiplicities
     $m_\ell = \binom{n}{\ell} - \binom{n}{\ell - 1}$, and vertex-transitive diagonal traces
     $(E_\ell)_{x,x} = m_\ell / \binom{n}{k}$ of the Bose–Mesner spectral idempotents $E_\ell$ on
     `SimpleGraph.johnsonGraph V k` (`PaperLib/Combinatorics/SpectralGraph/JohnsonSpectrum.lean`),
     together with $J(V, 1) \simeq_g K_V$, strong regularity of $J(V, 2)$, and diameter $k$ when
     $2k \le |V|$.
   - Distance-shell basis $\{|s_j\rangle\}_{j=0}^k$, invariant $(k + 1)$-dimensional subspace
     $\mathcal{H}_{\mathrm{inv}}$, orthonormal spectral-projection basis
     $|\lambda_\ell\rangle = p_\ell^{-1} E_\ell |w\rangle$ with $|\lambda_0\rangle = |s\rangle$ and
     $|w\rangle = \sum_{\ell=0}^k p_\ell |\lambda_\ell\rangle$, and exact unitary equivalence
     reducing $\mathrm{e}^{-\mathrm{i} H t} |s\rangle$ and $p_{\mathrm{succ}}(t) =
     |\langle w \mid \mathrm{e}^{-\mathrm{i} H t} \mid s \rangle|^2$ to the $(k + 1) \times (k + 1)$
     matrix $H_{\mathrm{red}} = -\gamma \Lambda - p p^{\mathsf{T}}$.
2. **Analytic perturbation branches at a non-isolated degeneracy (Section 2.2)**:
   - Setting $\epsilon = 1 / \sqrt{n}$ and $\gamma = \epsilon^2 / \eta$, holomorphic extensions of
     the rescaled eigenvalues $r_\ell(\epsilon)$ and weights $p_\ell(\epsilon) =
     O(\epsilon^{k - \ell})$ on $\{z \in \mathbb{C} : |z|^2 < (2k - 1)^{-1}\}$.
   - Implicit-function-theorem construction of holomorphic and real-analytic eigenpair branches
     $(\eta_a(\epsilon), \xi_a(\epsilon), \lambda_a(\epsilon))$ around $\epsilon = 0$ for every
     $a \ne 0$, uniqueness of solutions to the secular system near the base point, leading-order
     asymptotics $\lambda_a(\epsilon) = r_0(\epsilon) + \frac{\sqrt{k!}\,k}{a}\epsilon^k +
     O(\epsilon^{k+1})$ and $\eta_a(\epsilon) = \eta^\circ(\epsilon) +
     \sqrt{k!}\,k\,(a^{-1} - a)\,\epsilon^k + O(\epsilon^{k+1})$, independence of the Maclaurin
     coefficients of $\eta_a$ from $a$ through order $k - 1$, and exact closed rational formulas for
     $\gamma^\circ(\epsilon) = \epsilon^2 / \eta^\circ(\epsilon)$ at $k = 1, 3, 4, 5$.
3. **Wilcox derivative formula, truncated couplings & optimal spatial search (Sections 3 & 4)**:
   - Wilcox's integral identity $\frac{\mathrm{d}}{\mathrm{d}\tau}\mathrm{e}^{X(\tau)} =
     \int_0^1 \mathrm{e}^{(1 - s)X(\tau)} X'(\tau) \mathrm{e}^{s X(\tau)}\,\mathrm{d}s$ for
     continuously differentiable matrix curves and unitary propagator Lipschitz bounds in the
     $\ell^2$ operator norm.
   - Propagator closeness $\mathrm{e}^{-\mathrm{i} \tilde{H}(\epsilon) t} =
     \mathrm{e}^{-\mathrm{i} H^\circ(\epsilon) t} + o(1)$ at $t = \Theta(1 / \epsilon^k)$ whenever
     $\tilde{\eta}(\epsilon) = \eta^\circ(\epsilon) + O(\epsilon^{k+1})$, $\pi$-phase shift between
     $\lambda^+/\eta^+$ and $\lambda^-/\eta^-$ at $t_{\mathrm{run}}(\epsilon) =
     \frac{\pi}{2\sqrt{k!}\,\epsilon^k} = (1 + o(1))\frac{\pi}{2}\sqrt{\binom{n}{k}}$, and state
     alignment with $|w\rangle$.
   - Full-graph convergence $p_{\mathrm{succ}} \to 1$ as $|V_m| \to \infty$ for fixed $k$ under
     `gammaCircReal`, `optimalCoupling` (all $k \ge 0$), any real-analytic $\tilde{\gamma}$ matching
     $\gamma^\circ$ through degree $k + 2$, the degree-$\le (k + 2)$ polynomial truncation
     `gammaCircTruncPoly`, Grover's complete-graph coupling $1 / |V_m|$ ($k = 1$), and Wong's
     quartic coupling $\frac{1}{3n} + \frac{7}{6n^2}$ ($k = 3$), together with the general-$\rho$
     quadratic-speedup peak probability $4 / (\rho^2 + 4) \le 1$ (attaining $1$ iff $\rho = 0$).

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2108_01992` and are exported by
`Papers/arxiv_2108_01992.lean`:

- `PaperLib/Combinatorics/SpectralGraph/JohnsonSpectrum.lean`: Paper-independent spectral theory
  of Johnson graphs $J(V, k)$ (degree, $k = 2$ strong regularity, eigenvalues, multiplicities, and
  Bose–Mesner spectral idempotents $E_\ell$ with diagonal trace $m_\ell / \binom{|V|}{k}$).
- `Papers/arxiv_2108_01992/WilcoxFormula.lean`: Wilcox's integral derivative formula for matrix
  exponentials and unitary Duhamel Lipschitz bounds.
- `Papers/arxiv_2108_01992/InvariantSubspace.lean`: Quantum search Hamiltonian on
  `EuclideanSpace ℂ (JohnsonVertex V k)`, $(k + 1)$-dimensional invariant shell/eigenprojection
  subspace, and exact reduction to $\mathbb{C}^{k+1}$.
- `Papers/arxiv_2108_01992/PerturbationWeights.lean`: Rescaled eigenvalues $r_\ell(\epsilon)$ and
  holomorphic/real spectral-projection weights $p_\ell(\epsilon)$.
- `Papers/arxiv_2108_01992/PerturbationBranches.lean`: Secular perturbation map, base Jacobian
  determinant $(-a)^k k! \ne 0$, and implicit-function-theorem branches $(\eta_a, \xi_a, \lambda_a)$.
- `Papers/arxiv_2108_01992/PerturbationAsymptotics.lean`: Leading-order branch expansions,
  $\eta^\circ$ and $\gamma^\circ$, and exact closed formulas for $k = 3, 4, 5$.
- `Papers/arxiv_2108_01992/SpatialSearchCore.lean`: Parametrized reduced Hamiltonians, Wilcox
  propagator comparison bounds, $\pm 1$ branch eigenvectors $\xi^\pm$, and running-time asymptotics.
- `Papers/arxiv_2108_01992/CouplingSeries.lean`: Analyticity of $\eta^\circ$ and $\gamma^\circ$,
  Maclaurin $a$-independence, polynomial truncations (`etaCircTruncPoly`, `gammaCircTruncPoly`,
  `wongGamma`), and general-$\rho$ phase difference.
- `Papers/arxiv_2108_01992/SpatialSearchComplexity.lean`: Eigenvalue-to-coupling ratios, $\pi$-phase
  alignment, reduced state evolution, and headline optimal spatial search theorems on $J(V, k)$.
- `Papers/arxiv_2108_01992/SpatialSearch.lean`: Analytic/polynomial coupling replacement theorems,
  general-$\rho$ quadratic speedup $4 / (\rho^2 + 4)$, and concrete $J(\mathrm{Fin}\,6, 3)$
  benchmarks.
