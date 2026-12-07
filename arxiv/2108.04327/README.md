# Formalization of *Natural Numerical Networks for Natura 2000 habitats classification by satellite images*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Natural Numerical Networks for Natura 2000 habitats classification by satellite images*
- **Author(s)**: Karol Mikula, Michal Kollar, Aneta A. Ozvat, Martin Ambroz, Lucia Cahojova, Ivan Jarolimek, Jozef Sibik, Maria Sibikova
- **Copyright**: Copyright © 2021 Karol Mikula, Michal Kollar, Aneta A. Ozvat, Martin Ambroz, Lucia Cahojova, Ivan Jarolimek, Jozef Sibik, Maria Sibikova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04327 (`arXiv:2108.04327v2`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero imported external pillar axioms.

- **Exact formalized scope**: All mathematical definitions, continuous graph diffusion PDE/ODE well-posedness and invariants, discrete finite-volume flux balance and semi-implicit linear systems, forward-backward solvability and Ostrowski–Reich SOR convergence, histogram stopping criterion, nearest-neighbor outlier/cluster assignment, cluster centroids, linear and rescaled logistic relevancy coefficients, Sentinel-2 reflection-padded multispectral feature extraction (17 BOA bands + NDVI, 4 summary statistics, $k = 72$), PCA projection onto the first two principal components with $[0, 1]^2$ normalization, relevancy maps $M_i^r$, leave-one-out parameter tuning, unclassifiable area pruning, multi-scale final relevancy map $M_i^f$, and shrunk-interior mean relevancy in Sections 2–3.1 of `NatNets.tex` (`arXiv:2108.04327`).
- **Scope boundary for empirical remote-sensing data**: While all mathematical formulas, summary invariants, and small concrete finite witnesses are proved inside Lean, the external Sentinel-2 L2A satellite raster files, NaturaSat field-polygon geometries, brute-force numerical runs over the 125/118 Slovak polygons, and visual/ecotone botanical commentary in Sections 3.2–3.3 (Tables 2–5 and field photographs) depend on unbundled external raster datasets not contained in the source archive and are not reproduced as raw pixel tables.
- **Explicit stability guard in forward-backward mode**: For purely nonnegative weights (`WeightedGraph.IsGraphWeight g`), semi-implicit solvability and $[0, 1]^k$ box invariance hold unconditionally for every step size $\tau \ge 0$. When backward diffusion ($\varepsilon(e) < 0$) is active, the paper qualitatively prescribes "a small negative coefficient"; our formalization states and proves strict row diagonal dominance, Varah $\ell_\infty$ invertibility, positive definiteness, and Ostrowski–Reich SOR convergence for all $\omega \in (0, 2)$ under the sharp explicit step-size bound $2 \tau \sum_u \max(-g(v, u), 0) < 1$, accompanied by a finite counterexample showing singularity at $2 \tau |g(0, 1)| = 1$ and loss of positive definiteness beyond it.

## Architecture & Module Map

| Source section (`NatNets.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| §2.1–§2.2 (``–``) | [`Papers.arxiv_2108_04327.DiffusionModel`](Papers/arxiv_2108_04327/DiffusionModel.lean) | Complete graph weights (isotropic, anisotropic, $\delta$-thresholded, FBD switch, newcomer rule), continuous ODE global well-posedness (`ODE.globalSolution`), conservation & energy dissipation, finite-volume flux balance (`WeightedGraph.graphLaplacian`), unconditional forward semi-implicit resolvent (`WeightedGraph.graphResolvent`), signed FBD diagonal dominance & Ostrowski–Reich SOR convergence, and sharpness witnesses. |
| §2.2 (lines 250–310, ``–``) | [`Papers.arxiv_2108_04327.StoppingAndRelevancy`](Papers/arxiv_2108_04327/StoppingAndRelevancy.lean) | Spatial grid cells, cell frequencies, Chebyshev annulus stopping criterion (separation stopping theorems and Fig. 5-style non-stopping example), nearest-neighbor outlier/cluster rule, cluster centroids, linear relevancy $R_p$, shifted/rescaled logistic relevancy $R(w)$, high-$\lambda$ limits, and 4-cluster witness. |
| §2.3–§2.5, §3.1 (``–``, Table 2) | [`Papers.arxiv_2108_04327.PipelineAndMaps`](Papers/arxiv_2108_04327/PipelineAndMaps.lean) | Reflection boundary padding, Chebyshev square $A(p, r)$, NDVI & 18-channel/72-D summary features, empirical covariance PCA 2D projection optimality, $[0, 1]^2$ coordinate scaling, relevancy maps $M_i^r$, leave-one-out tuning, unclassifiable area removal, Table 2 arithmetic & monotonicity checks, multi-scale max map $M_i^f$, shrunk interior mean relevancy, and end-to-end 2D pipeline witness. |
| Umbrella re-export | [`Papers.arxiv_2108_04327`](Papers/arxiv_2108_04327/) | Re-exports all three paper modules cleanly under `Papers.arxiv_2108_04327`. |

## Verification

Every statement and proof is checked by Lean 4 (`v4.36.0`) via `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms --module`.
