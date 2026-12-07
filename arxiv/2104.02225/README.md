# The Golden Ratio and Hydrodynamics (`arXiv:2104.02225v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boris Khesin and Hanchun Wang, *The Golden Ratio and Hydrodynamics*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *The Golden Ratio and Hydrodynamics*
- **Author(s)**: Boris Khesin, Hanchun Wang
- **Copyright**: Copyright © 2021 Boris Khesin, Hanchun Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02225 (`arXiv:2104.02225v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical statements in the compiled paper (`goldenhydro2.tex`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper-specific definitions and theorems isolated inside `namespace Papers.arxiv_2104_02225`.

Reusable upper half-plane Routh–Kirchhoff point-vortex foundations (method-of-images velocity field, configuration space openness, mirror-trajectory equivalence, logarithmic Hamiltonian expansion, symplectic derivatives, horizontal Noether impulse conservation, and uniform wall-parallel propagation of a single vortex) are formalized in `PaperLib.Analysis.FluidVortexInstability.HalfPlaneVortex`, extending `PaperLib.Analysis.FluidVortexInstability.KirchhoffVortex`.

## Section-to-Module Mapping

| Paper Section (`goldenhydro2.tex`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| *Mysterious Golden Ratios* (lines 229–279) | `Papers/arxiv_2104_02225/GoldenRatioCrossRatio.lean` | Unique positive root of $x^2 - x - 1 = 0$, golden rectangle aspect-ratio characterization, $0.5\%$–$0.6\%$ relative error against the mile-to-kilometer factor $1.6093$, and $\phi^3 = 2 + \sqrt{5}$. |
| *Dynamics of point vortices* (lines 286–389, ``, ``) | `Papers/arxiv_2104_02225/PlanarVortices.lean`, `Papers/arxiv_2104_02225/GrobliSelfSimilar.lean` | Planar $N$-vortex Hamiltonian $\mathcal{H} = \frac{1}{2} H_\Gamma$, circulation-weighted Poisson bracket $\{F, G\}_\Gamma$, $E(2)$ symmetries and commuting Noether first integrals, Helmholtz $N = 1$ stationarity and $N = 2$ rotating-pair / translating-dipole global uniqueness, Gröbli's $N = 3$ self-similar expanding and collapsing trajectories for $\Gamma = (3, -2, 6)$, and Grönwall pairwise collision avoidance. |
| *A pair of point vortices in the half-plane*: Invariants, stops, and global flow (lines 400–550) | `Papers/arxiv_2104_02225/HalfPlaneSystem.lean` | Two-vortex Routh–Kirchhoff Hamiltonian, coordinate logarithmic-power formula, Noether impulse $P = \Gamma_1 y_1 + \Gamma_2 y_2$, dimensionless interaction parameters $W$ and $W(\lambda)$, horizontal velocity criterion $x_1 = x_2$, instantaneous stop height ratio $y_1 = (2\lambda + \sqrt{4\lambda^2 + 1}) y_2$, non-simultaneity of stops, and global collision-free flow on $\mathbb{R}$. |
| *A pair of point vortices in the half-plane*: Main bifurcation theorem & action balance (lines 425–591, ``) | `Papers/arxiv_2104_02225/GoldenRatioBifurcation.lean`, `Papers/arxiv_2104_02225/GoldenRatioCrossRatio.lean` | Cusp bifurcation at $W = 1/\phi$ for a vortex pair (`Theorem 3(i)`) and $W = \phi$ for a dipole (`Theorem 3(ii)`), vertical alignment $x_1 = x_2$ and mirror quadruple cross-ratio $\mathrm{CR}(z_1, z_2, \overline{z}_2, \overline{z}_1) = \phi$ (`Theorem 3(iii)`), regime sign-change trichotomies across $W = \phi^{\mp 1}$, and inverse-distance action balance. |
| Top-level export | `Papers/arxiv_2104_02225.lean` | Public re-export of all paper modules. |
