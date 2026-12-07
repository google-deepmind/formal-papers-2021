# First and Second Moments of the Size Distribution of Bond Percolation Clusters on Regular Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nicolas Lanchier and Axel La Salle, *"First and second moments of the size distribution of bond percolation clusters on regular graphs"* (`arXiv:2111.01982v1`).

## Formalization Notes

All mathematical statements and proofs in `arXiv:2111.01982v1` (`lanchier_lasalle.tex`) are faithfully formalized using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). At the critical parameter $\nu = (D - 1) p = 1$, the rational expressions in Theorem 1 and Lemmas 3–4 have removable $0 / 0$ singularities; the formalization makes the non-criticality condition $\nu \ne 1$ explicit for the rational closed forms and also proves the continuous-limit closed forms at $\nu = 1$ as well as unconditional finite-sum expressions.

## Source & Attribution

- **Title**: *First and second moments of the size distribution of bond percolation clusters on regular graphs*
- **Author(s)**: Nicolas Lanchier, Axel La Salle
- **Copyright**: Copyright © 2021 Nicolas Lanchier, Axel La Salle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.01982 (`arXiv:2111.01982v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, lemmas, and theorems in Sections 2–5 of `arXiv:2111.01982v1` (`lanchier_lasalle.tex`) are formalized:
  - Section 2: open cluster size $S = \mathrm{card}(\mathscr{C}_x)$, uniform starting vertex distribution, joint percolation measure, and vertex-averaging moment reduction.
  - Section 3: sequential discrete-time birth process $(\xi_n)$, Lemma 1 (with cluster-size decomposition in Equation (1) and extinction bound in Equation (2)), monotone coupling with the two-stage Galton–Watson branching process $(X_n)$, Lemma 2, $k$-th moment comparison (Equation (4)), exact first and second moments of $\bar X_R$ (Lemmas 3 and 4), and Theorem 1 across both the non-critical regime $\nu = (D - 1) p \ne 1$ and the critical regime $\nu = 1$.
  - Section 4: isolated-vertex events $B_y$, moment expansions (Equation (9)), inclusion–exclusion lower bounds (Equation (10)), disconnection inequalities (Equation (11)), and Theorem 2.
  - Section 5: concrete graphs for the first three Platonic solids—the tetrahedron $K_4$ ($D = 3, N = 4$), cube $Q_3$ ($D = 3, N = 8$), and octahedron $K_{2,2,2}$ ($D = 4, N = 6$)—together with explicit instantiations of Theorems 1 and 2.
- **Empirical simulations**: The Monte Carlo curves in Figure 2 of Section 5 (averaging $100{,}000$ simulated realizations) are empirical plots rather than formal mathematical claims and are outside the deductive scope.

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2111_01982.*`) |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2111_01982/Model.lean` | `clusterSize`, `uniformVertexMeasure`, `percolationModelMeasure`, `integral_clusterSize_pow_percolationModelMeasure`, `integral_clusterSize_pow_le_of_forall`, `exists_pos_degree_of_connected` |
| Section 3, Birth process (Lemma 1; Equations (1)–(2)) | `Papers/arxiv_2111_01982/BirthProcess.lean` | `birthChildren`, `birthGenFold`, `birthState`, `birthOccupied`, `birthFrontierList`, `birthGenCount`, `mem_birthOccupied_iff_exists_walk_le`, `mem_birthFrontierList_iff`, `birthGenCount_eq_zero_of_le`, `birthOccupied_sub_one_eq_clusterFinset`, `wet_particle_clusterSize_eq`, `ncard_bondCluster_eq_sum_birthGenCount` |
| Section 3, Two-stage branching moments (Lemmas 3–4) | `Papers/arxiv_2111_01982/BranchingMoments.lean` | `branchingMeasure`, `branchingGen`, `branchingTotalProgeny`, `integral_natCast_binomial`, `integral_sq_binomial`, `integral_branchingTotalProgeny_sum`, `integral_branchingTotalProgeny_sq_sum`, `integral_branchingTotalProgeny`, `integral_branchingTotalProgeny_sq`, `integral_branchingTotalProgeny_of_nu_eq_one`, `integral_branchingTotalProgeny_sq_of_nu_eq_one` |
| Section 3, Coupled exploration & pathwise domination | `Papers/arxiv_2111_01982/Coupling.lean` | `CoupledSpace`, `coupledMeasure`, `ExploreState`, `stepExploreState`, `exploreTrace`, `coupledTree`, `birthGenCount_le_branchingGen` |
| Section 3, Pushforward law, Lemma 2, Equation (4), Theorem 1 | `Papers/arxiv_2111_01982/BranchingComparison.lean` | `coupledTree_law`, `branching_particle_domination`, `integral_clusterSize_pow_le_branchingTotalProgeny`, `branching_moment_bounds_at`, `branching_moment_bounds`, `branching_moment_bounds_all`, `branching_moment_bounds_critical` |
| Section 4 (Equations (9)–(11), Theorem 2) | `Papers/arxiv_2111_01982/IsolatedVertices.lean` | `allIncidentClosed`, `bondMeasure_real_allIncidentClosed`, `bondMeasure_real_union_allIncidentClosed_ge`, `allIncidentClosed_subset_compl_bondConnEvent`, `integral_clusterSize_eq_sum_bondTwoPoint`, `integral_clusterSize_sq_eq_sum_inter`, `isolated_vertices_moment_bounds_at`, `isolated_vertices_moment_bounds`, `isolated_vertices_moment_bounds_zpow` |
| Section 5 (Platonic solids) | `Papers/arxiv_2111_01982/PlatonicExamples.lean` | `tetrahedronGraph`, `cubeGraph`, `octahedronGraph`, `tetrahedron_branching_bounds`, `tetrahedron_branching_bounds_critical`, `tetrahedron_isolated_vertices_bounds`, `cube_branching_bounds`, `cube_branching_bounds_critical`, `cube_isolated_vertices_bounds`, `octahedron_branching_bounds`, `octahedron_branching_bounds_critical`, `octahedron_isolated_vertices_bounds` |
| Top-level export umbrella | `Papers/arxiv_2111_01982.lean` | Re-exports all seven modules above |
