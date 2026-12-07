# Identifying Symmetries and Predicting Cluster Synchronization in Complex Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Identifying symmetries and predicting cluster synchronization in complex
networks* (`arXiv:2102.06957v2`).

## Formalization Notes

The notes below record mathematical discrepancies identified between the compiled source preprint
(`Paper_Cluster.tex`, `arXiv:2102.06957v2`; DOI: `10.1016/j.chaos.2021.111703`) and our Lean 4
formalization.

### 1. Converse of Eigenvector-Centrality Orbit Constancy (`Paper_Cluster.tex`, line 151)

- **Source location**: `Paper_Cluster.tex` (`arXiv:2102.06957v2`), line 151 (in the
  paragraph following Eq. `(1)`, ``).
- **Source statement**: After proving that every graph automorphism permutation matrix $\mathcal{P}$
  fixes the Perron–Frobenius eigenvector centrality $\mathbf{X}$ ($\mathcal{P}\mathbf{X} =
  \mathbf{X}$, so nodes in the same automorphism orbit share identical EVC components), the text
  asserts:
  > *"Moreover, the components of $\mathbf{X}$ corresponding to nodes of different clusters must be
  > different. And this is because if they were equal then, apart from the symmetry group elements
  > of the graph $\mathcal{G}$, there would be some other permutation matrices $\mathcal{P}'$ for
  > which $\mathcal{P}'\mathbf{X} = \mathbf{X}$, and the action of those matrices on $\mathcal{A}$
  > would not satisfy $\mathcal{P}'\mathcal{A} = \mathcal{A}\mathcal{P}'$, with the immediate
  > consequence that $\mathcal{P}'\mathbf{X}$ ($= \mathbf{X}$) would not be an eigen-vector of
  > $\mathcal{A}$."*
- **Note**: Both the converse assertion (that equal EVC components imply
  membership in the same automorphism orbit) and the step deducing that $\mathcal{P}'\mathbf{X}$
  would fail to be an eigenvector of $\mathcal{A}$ do not hold for general finite connected simple
  graphs:
  1. If $\mathcal{P}'\mathbf{X} = \mathbf{X}$ and $\mathcal{A}\mathbf{X} = \lambda_m \mathbf{X}$,
     then $\mathcal{A}(\mathcal{P}'\mathbf{X}) = \mathcal{A}\mathbf{X} = \lambda_m \mathbf{X} =
     \lambda_m (\mathcal{P}'\mathbf{X})$ holds automatically regardless of whether
     $\mathcal{P}'\mathcal{A} = \mathcal{A}\mathcal{P}'$. Non-commutation prevents concluding
     $\mathcal{A}(\mathcal{P}'\mathbf{X}) = \mathcal{P}'(\mathcal{A}\mathbf{X})$ by commutativity
     alone, but does not invalidate $\mathcal{A}(\mathcal{P}'\mathbf{X}) = \lambda_m
     \mathcal{P}'\mathbf{X}$ when $\mathcal{P}'\mathbf{X} = \mathbf{X}$.
  2. Connected simple graphs (including connected regular graphs) can have identical Perron
     eigenvector entries on vertices belonging to distinct automorphism orbits, and the level-set
     partition of $\mathbf{X}$ need not be equitable.
- **Formalized counterexamples and repair** (`Papers/arxiv_2102_06957/Counterexamples.lean` and
  `Papers/arxiv_2102_06957/EigenvectorCentrality.lean`):
  - **6-vertex non-regular counterexample (`counterGraph6`)**: A connected simple graph on
    `Fin 6` with `7` edges (`counterGraph6_connected`, `counterGraph6_edgeFinset_card`). Its
    exact Perron vector is proportional to `(1 + √3, 1 + √3, 1 + √3, 2, 1, 1)` for spectral
    radius `1 + √3` (`counterGraph6_adjMatrix_mulVec_counterVec6`,
    `counterGraph6_spectralRadius`), so `evc counterGraph6 0 = evc counterGraph6 1`
    (`counterGraph6_evc_0_eq_1`), even though `deg(0) = 4 ≠ 3 = deg(1)` and thus
    `¬ sameOrbit counterGraph6 0 1` (`counterGraph6_not_sameOrbit_0_1`,
    `converse_evc_to_sameOrbit_false`). Furthermore, the transposition matrix $P'$ swapping
    vertices `0` and `1` satisfies $P' \mathbf{X} = \mathbf{X}$
    (`counterGraph6_swap01_fixes_evc`) and $P' \mathcal{A} \neq \mathcal{A} P'$
    (`counterGraph6_swap01_not_comm_adjMatrix`), while $P' \mathbf{X}$ remains an eigenvector of
    $\mathcal{A}$ (`counterGraph6_swap01_still_eigenvector`), and the EVC level-set partition is
    not equitable (`counterGraph6_evc_partition_not_equitable`).
  - **8-vertex 3-regular counterexample (`counterGraph8`)**: A connected `3`-regular simple graph
    on `Fin 8` with `12` edges (`counterGraph8_connected`, `counterGraph8_regular`,
    `counterGraph8_edgeFinset_card`). Because every vertex has degree `3`, `evc counterGraph8` is
    constant across all `8` vertices (`counterGraph8_evc_const`), whereas vertex `0` lies in two
    triangles (`4` ordered neighbor edges) and vertex `2` lies in one triangle (`2` ordered
    neighbor edges), so `¬ sameOrbit counterGraph8 0 2` (`counterGraph8_not_sameOrbit_0_2`,
    `converse_evc_to_sameOrbit_regular_false`).
  - **Sharp formalization**: The forward implication `sameOrbit G u v → evc G u = evc G v`
    (`evc_eq_of_sameOrbit`) and its contrapositive `evc G u ≠ evc G v → ¬ sameOrbit G u v`
    (`not_sameOrbit_of_evc_ne`, together with `subsingleton_aut_of_injective_evc`) hold
    unconditionally for all connected finite simple graphs. Full equivalence
    `evc G u = evc G v ↔ sameOrbit G u v` is isolated cleanly in `evc_eq_iff_sameOrbit_iff` and
    proved concretely for both benchmark networks in `net11_evc_eq_iff_sameOrbit`
    (`SyntheticNetwork.lean`) and `karate34_evc_eq_iff_sameOrbit` (`ZacharyNetwork.lean`).

### 2. Terminology Note: Positive-Semidefinite Networks (`Paper_Cluster.tex`, lines 109 and 188)

- **Source location**: `Paper_Cluster.tex` (`arXiv:2102.06957v2`), lines 109 and 188
  (*"undirected, connected, and positive semidefinite graph"* / *"undirected positive
  semi-definite networks"*).
- **Clarification**: In network-science terminology, *"positive semidefinite graph"* refers to
  positive semidefiniteness of the graph Laplacian $L = D - A$ (`lapMatrix_posSemidef` in
  `EigenvectorCentrality.lean`, which holds for every finite undirected simple graph), whereas the
  real adjacency matrix $A$ of any connected simple graph with $|V| \ge 2$ has trace $0$ and at
  least one positive eigenvalue and is therefore never positive semidefinite
  (`not_posSemidef_adjMatrix_of_nontrivial`).

## Source & Attribution

- **Title**: *Identifying symmetries and predicting cluster synchronization in complex networks*
- **Author(s)**: Pitambar Khanra, Subrata Ghosh, Karin Alfaro-Bittner, Prosenjit Kundu, Stefano Boccaletti, Chittaranjan Hens, Pinaki Pal
- **Copyright**: Copyright © 2021 Pitambar Khanra, Subrata Ghosh, Karin Alfaro-Bittner, Prosenjit Kundu, Stefano Boccaletti, Chittaranjan Hens, Pinaki Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06957 (`arXiv:2102.06957v2`); DOI: https://doi.org/10.1016/j.chaos.2021.111703; arXiv nlin.AO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - **Eigenvector centrality and graph symmetries** (`EigenvectorCentrality.lean`): permutation
    matrices `autPermMatrix` of graph automorphisms (`G ≃g G`), Perron–Frobenius eigenvector
    centrality `evc` for connected finite simple graphs, invariance `P *ᵥ evc G = evc G` (Eq. `(1)`
    in `Paper_Cluster.tex`), orbit constancy (`evc_eq_of_sameOrbit`), distinct-EVC orbit separation
    (`not_sameOrbit_of_evc_ne`), injective-EVC asymmetry (`subsingleton_aut_of_injective_evc`),
    Laplacian positive semidefiniteness (`lapMatrix_posSemidef`) vs. adjacency indefiniteness
    (`not_posSemidef_adjMatrix_of_nontrivial`), and the Rayleigh–residual eigenvector enclosure
    bound (`rayleigh_residual_evc_dist_le`, `evc_ne_of_rayleigh_residual`).
  - **Cluster synchronization manifolds and Master Stability Function** (`ClusterManifold.lean`):
    diffusive coupling reformulation via `G.lapMatrix ℝ` (Eq. `(2)` in `Paper_Cluster.tex`),
    equitable partitions induced by automorphism subgroups `K ≤ Aut(G)`, quotient Laplacian
    `quotientLaplacian`, Complete Cluster Synchronization (CCS) and Global Synchronization (GS)
    manifold invariance (`ccs_manifold_invariant`, `gs_manifold_invariant`, `gs_is_ccs`), Fréchet
    linearization (`networkRHS_hasFDerivAt`), and modal decoupling of the GS variational equations
    into Master Stability Function (MSF) equations (`gsVariationalSol_iff_msf`).
  - **Benchmark network symmetry classifications and EVC separation** (`SyntheticNetwork.lean`,
    `ZacharyData.lean`, `ZacharyNetwork.lean`): full automorphism group classifications and exact
    orbit-by-orbit EVC separation for both networks in `Figure 1`:
    - The 11-node, 14-edge synthetic network (`net11`, `Figure 1(a)`): 4 generators, all `16`
      automorphisms (`net11_aut_card`, `net11_aut_closure_eq_top`), 5 exact orbits (`{0}`, `{1, 2}`,
      `{3, 6, 7, 8}`, `{4, 5}`, `{9, 10}`), strict cluster ordering
      `evc 9 < evc 1 < evc 3 < evc 4 < evc 0` (`net11_evc_strict_order`), and full equivalence
      `evc net11 u = evc net11 v ↔ sameOrbit net11 u v` (`net11_evc_eq_iff_sameOrbit`).
    - The 34-node, 78-edge Zachary karate club network (`karate34`, `Figure 1(b)`): 6 generators,
      explicit group isomorphism `Aut(karate34) ≃* S₂ × S₂ × S₅` of order `480`
      (`karate34AutEquiv`, `karate34_aut_card`, `karate34_aut_generated_by_gens`), 27 exact orbits,
      and full equivalence `evc karate34 u = evc karate34 v ↔ sameOrbit karate34 u v`
      (`karate34_evc_eq_iff_sameOrbit`) certified via an integer Cholesky and diagonal-dominance
      Rayleigh–residual enclosure.
  - **Hindmarsh–Rose, Mackey–Glass, and synchronization order parameters** (`DynamicalModels.lean`):
    `3`-dimensional Hindmarsh–Rose neuron network (`hrVectorField`, `hrJacobian`,
    `hrVectorField_hasFDerivAt`, `hr_ccs_manifold_invariant`, `hr_gs_manifold_invariant`,
    `hr_gsVariationalSol_iff_msf`), delayed Mackey–Glass coupled network (`MackeyGlassNetworkSol`,
    `mackeyGlass_ccs_invariant`, `mackeyGlass_gs_invariant`), and synchronization error order
    parameters `S_k` (`clusterSyncError`), `\bar{S}` (`avgClusterSyncError`), and `S_C`
    (`globalSyncError`), including nonnegativity, continuity-based zero characterizations, and
    vanishing along CCS/GS trajectories.
  - **Counterexamples to the converse orbit claim** (`Counterexamples.lean`): explicit `6`-vertex
    non-regular (`counterGraph6`) and `8`-vertex `3`-regular (`counterGraph8`) connected simple
    graphs refuting the converse claim in `Paper_Cluster.tex` (line 151); see `## Formalization Notes`.
- **Boundary of formalization**: Numerical ODE time-series integrations and numerically estimated
  transverse Lyapunov exponent curves (`Figures 2–3`) are not simulated numerically; all structural,
  spectral, variational, and error-parameter results stated in the paper are proved analytically.

## Module Map

All declarations are contained in `namespace Papers.arxiv_2102_06957` and re-exported by
[`Papers/arxiv_2102_06957.lean`](Papers/arxiv_2102_06957/).

| Module | Key Declarations | Source Correspondence |
|:--- |:--- |:--- |
| [`EigenvectorCentrality.lean`](Papers/arxiv_2102_06957/EigenvectorCentrality.lean) | `autPermMatrix`, `evc`, `sameOrbit`, `autPermMatrix_mulVec_evc`, `evc_eq_of_sameOrbit`, `subsingleton_aut_of_injective_evc`, `lapMatrix_posSemidef`, `not_posSemidef_adjMatrix_of_nontrivial`, `rayleigh_residual_evc_dist_le` | `Paper_Cluster.tex`, lines 109, 125–153, 188, Eq. `(1)` |
| [`ClusterManifold.lean`](Papers/arxiv_2102_06957/ClusterManifold.lean) | `diffusiveCoupling_eq_neg_lapMatrix`, `OrbitType`, `orbitPartition_lapMatrix_equitable`, `quotientLaplacian`, `ccs_manifold_invariant`, `gs_manifold_invariant`, `networkRHS_hasFDerivAt`, `gsVariationalSol_iff_msf` | `Paper_Cluster.tex`, Eq. `(2)`, lines 161, 181–183 |
| [`ZacharyData.lean`](Papers/arxiv_2102_06957/ZacharyData.lean) | `karate34`, `karate34W`, `karate34Chol`, `karate34Rem`, `karate34_diagDom_row`, `karate34_res2_lt`, `karate34_min_gap` | `Paper_Cluster.tex`, `Figure 1(b)`, line 130 |
| [`Counterexamples.lean`](Papers/arxiv_2102_06957/Counterexamples.lean) | `counterGraph6`, `converse_evc_to_sameOrbit_false`, `counterGraph6_swap01_fixes_evc`, `counterGraph6_swap01_not_comm_adjMatrix`, `counterGraph6_evc_partition_not_equitable`, `counterGraph8`, `converse_evc_to_sameOrbit_regular_false` | `Paper_Cluster.tex`, line 151 |
| [`SyntheticNetwork.lean`](Papers/arxiv_2102_06957/SyntheticNetwork.lean) | `net11`, `net11Gen1`–`net11Gen4`, `net11_aut_card`, `net11_aut_closure_eq_top`, `net11_sameOrbit_iff`, `net11_evc_strict_order`, `net11_evc_eq_iff_sameOrbit` | `Paper_Cluster.tex`, `Figure 1(a)`, lines 128–129, 175–177 |
| [`ZacharyNetwork.lean`](Papers/arxiv_2102_06957/ZacharyNetwork.lean) | `karate34_edgeFinset_card`, `karate34_connected`, `karateGen1`–`karateGen6`, `karate34AutEquiv`, `karate34_aut_card`, `karate34_aut_generated_by_gens`, `karate34_sameOrbit_iff`, `karate34_rayleigh_bound`, `karate34_evc_eq_iff_sameOrbit` | `Paper_Cluster.tex`, `Figure 1(b)`, lines 130, 179 |
| [`DynamicalModels.lean`](Papers/arxiv_2102_06957/DynamicalModels.lean) | `HRParams`, `hrPaperParams`, `hrVectorField`, `hrJacobian`, `hr_ccs_manifold_invariant`, `hr_gsVariationalSol_iff_msf`, `MackeyGlassNetworkSol`, `mackeyGlass_ccs_invariant`, `clusterSyncError`, `avgClusterSyncError`, `globalSyncError` | `Paper_Cluster.tex`, lines 163–168, 178, 185 |
