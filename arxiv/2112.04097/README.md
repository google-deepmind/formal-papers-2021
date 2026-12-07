# Characterization of Digraphs with Three Complementarity Eigenvalues (`arXiv:2112.04097v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex` (`arXiv:2112.04097v2`) of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan, *Characterization of digraphs with three complementarity eigenvalues*.

1. **Missing non-triviality and non-cycle hypotheses in Theorem 2.5 (Section 2)**
   - *Source statement*: Theorem 2.5 asserts that a strongly connected digraph `D` has `#Π(D) = 3` if and only if every nonempty proper strongly connected induced subdigraph of `D` is an isolated vertex or a directed cycle.
   - *Discrepancy*: The reverse implication fails as literally stated both on a single-vertex digraph (`K_1`, where `#Π(K_1) = 1` and no nontrivial proper induced subdigraphs exist) and on any directed cycle `\vec{C}_n` (`n ≥ 2`), whose proper strongly connected induced subdigraphs are all singletons, yet `#Π(\vec{C}_n) = |{0, 1}| = 2 ≠ 3`. (In the proof of Theorem 2.5, the manuscript invokes "Given that `D` is not a cycle", even though neither `Nontrivial V` nor `D ≠ \vec{C}_n` appears in the theorem statement or follows from the hypothesis on proper subdigraphs.)
   - *Counterexample*: `Papers.arxiv_2112_04097.directedCycle_three_counterexample_three_char` (`Preliminaries.lean`) verifies that `directedCycle 3` on `Fin 3` is loopless, strongly connected, on a nontrivial vertex type, and has only singleton proper strongly connected induced subdigraphs, yet `(directedCycle 3).complSpectrum.ncard ≠ 3`.
   - *Amended formulation*: `Papers.arxiv_2112_04097.thm_three_complEigenvalues_iff` assumes `Nontrivial V` and `¬ D.IsCycleDigraph`, and `thm_three_complEigenvalues_iff_full` states the unconditional equivalence with `Nontrivial V ∧ ¬ D.IsCycleDigraph` included on the right-hand side.

2. **Strict inequality `1 < y_1` in Type 4 digraphs vs Theorems 4.3 and 4.5 (Section 3.3 vs Section 4.2, Case 2, Subcase (2), and Section 4.3)**
   - *Source statement*: Section 3.3 defines Type 4 digraphs `D_4 = \vec{C}_n ∪ {e_1, ..., e_k}` (`k ≥ 2`) with `e_i = (x_i, y_i)` satisfying `1 < y_i < x_i < y_{i+1} < x_{i+1} ≤ n`.
   - *Discrepancy*: Requiring strict `1 < y_1` forces `1 < y_1 < x_1 < y_2 < x_2 ≤ n`, hence `n ≥ 5`, excluding boundary Type 4 digraphs with `y_1 = 1` such as `\vec{C}_4 ∪ {(2, 1), (4, 3)}`. The same boundary case `y_1 = 1` also occurs in Case 2, Subcase (2) of Theorem 4.3 (Section 4.2) when the first backward chord on `\vec{P}_{b+2}` hits `w_b` and the outer cycle is oriented so that `(w, v)` corresponds to `(n, 1)` (as in Figure 16). Excluding `y_1 = 1` breaks the completeness claim of Theorems 4.3 and 4.5.
   - *Counterexample*: `Papers.arxiv_2112_04097.fin_four_counterexample_strict_type4` (`MainCharacterization.lean`) exhibits `strictType4CounterexampleFin4` (`type4Digraph 4 ![1, 3] ![0, 2]` on `Fin 4`), proving it is loopless, strongly connected, satisfies `#Π = 3`, contains a `θ`-subdigraph and no `∞`-subdigraph, belongs to `IsType4Digraph`, and belongs neither to `IsInInftyFamily` nor to the strict predicate `IsInStrictThetaFamily`.
   - *Amended formulation*: Relaxing `1 < y_1` to `1 ≤ y_1` (`0 ≤ (y r).val` in 0-based `Fin n`, formalized as `IsValidType4Chords` and `IsType4Digraph` in `FamiliesDefs.lean`) admits all `y_1 = 1` boundary instances while preserving all spectral and structural properties (`type4Digraph_ncard_complSpectrum`, `type4Digraph_not_hasInftySubdigraph`) and making Theorems 4.3 (`thm_theta_family_characterization`) and 4.5 (`thm_three_complEigenvalues_classification`) hold unconditionally.

3. **Non-strongly-connected deletion of `v` in Case 2, Subcase (5) of Theorem 4.3 (Section 4.2)**
   - *Source proof step*: In Case 2 (`a = 0`), Subcase (5) of Theorem 4.3 (Section 4.2), to exclude two distinct extra arcs `(x, w_b)` and `(x', w_b)` from internal vertices of `\vec{P}_{c+2}` to `w_b`, the proof considers the induced subdigraph `D'` obtained by removing `v` and asserts that `D'` is strongly connected.
   - *Discrepancy*: Because `a = 0`, the internal vertices of `\vec{P}_{b+2}` (starting at `w_b`) have no path out of `V(\vec{P}_{b+2}) \setminus \{w, v\}` other than through `v`. Neither `(x, w_b)` nor `(x', w_b)` adds an outgoing arc from `V(\vec{P}_{b+2}) \setminus \{w, v\}`, so removing `v` leaves `w_b` unable to reach `w` or `V(\vec{P}_{c+2})` (in particular, when `b = 1`, `w_b` has out-degree `0` in `D - v`).
   - *Counterexample*: `Papers.arxiv_2112_04097.subcase5_remove_v_not_stronglyConnected` (`MainCharacterization.lean`) checks `thetaDigraph 0 1 2 ∪ {(3, 1), (4, 1)}` on `Fin 5` (`a = 0`, `b = 1`, `c = 2`), showing that `(D.induce {u : Fin 5 | u.val ≠ 2}).IsStronglyConnected` fails (removing `v = 2`), whereas `(D.induce {u : Fin 5 | 1 ≤ u.val}).IsStronglyConnected` holds (removing `w = 0`).
   - *Repaired proof*: `Papers.arxiv_2112_04097.theta_zero_subcase5` (`ThetaCaseZeroSubcases.lean`) deletes `w = 0` (and vertices beyond the second source `z₂`), inducing on `S = {u | 1 ≤ u.val ∧ u.val ≤ z₂.val}` (`z₂ = max x₁ x₂`), which is strongly connected and gives `w_b = 1` two distinct in-neighbors in `S`.

## Source & Attribution

- **Title**: *Characterization of digraphs with three complementarity eigenvalues*
- **Author(s)**: Diego Bravo, Florencia Cubría, Marcelo Fiori, Vilmar Trevisan
- **Copyright**: Copyright © 2021 Diego Bravo, Florencia Cubría, Marcelo Fiori, Vilmar Trevisan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04097 (`arXiv:2112.04097`, version `arXiv:2112.04097v2`); DOI: https://doi.org/10.1007/s10801-023-01218-6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, structural lemmas, propositions, theorems, corollaries, and remark in the compiled LaTeX source of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan, *Characterization of digraphs with three complementarity eigenvalues* (`arXiv:2112.04097v2`, `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`; DOI `10.1007/s10801-023-01218-6`).

All paper-specific declarations live inside `namespace Papers.arxiv_2112_04097` and are verified with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems. Standing mathematical hypotheses that are implicit in the paper's finite simple digraph conventions—such as `[Fintype V]`, looplessness (`D.IsLoopless`), non-triviality (`Nontrivial V`), or index bounds (`2 ≤ r`, `2 ≤ s`, `a ≤ b`, `0 < b`)—are recorded explicitly in the theorem signatures. Three discrepancies identified in the source text and proof details (including the boundary condition `1 ≤ y_1` in Type 4 digraphs and non-degeneracy hypotheses in Theorem 2.5) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Shared Library Foundations

The formalization builds on reusable, paper-independent carriers and spectral graph theory modules in `PaperLib`:

- `PaperLib.Combinatorics.Digraph.{Basic,Copy,DirectedPathCycle,Components,MetricGirth}`: finite simple digraphs (`Digraph V`), digraph isomorphisms (`D.Iso E`) and copy embeddings (`H.ContainsCopy D`), directed cycles (`directedCycle n`), induced subdigraphs (`D.induce S`), looplessness, strong connectivity (`D.IsStronglyConnected`), acyclicity, strongly connected components (`D.SCC`), degrees, and arc counts.
- `PaperLib.LinearAlgebra.Matrix.ComplementaritySpectrum`: matrix complementarity eigenpairs (`Matrix.IsComplEigenpair`), complementarity spectra (`Matrix.complSpectrum`), and Perron–Frobenius eigenvector monotonicity.
- `PaperLib.Combinatorics.Digraph.SpectralRadius`: digraph adjacency spectral radius (`Digraph.spectralRadius`) and strict monotonicity under proper spanning and induced subdigraphs.
- `PaperLib.Combinatorics.Digraph.ComplementaritySpectrum`: digraph complementarity spectrum (`Digraph.complSpectrum`), characterization via nonempty strongly connected induced subdigraphs, SCC union decomposition, and full characterizations of `#Π(D) = 1` and `#Π(D) = 2`.

## Module Map

- [`Papers/arxiv_2112_04097.lean`](Papers/arxiv_2112_04097/): Root export module importing all paper components for `arXiv:2112.04097v2`.
- [`Preliminaries.lean`](Papers/arxiv_2112_04097/Preliminaries.lean): Section 2: strict monotonicity of spectral radius (`lemma_proper_*_spectralRadius_lt`), induced strongly connected subdigraph characterization (`thm_complSpectrum_eq_induced_sc`), SCC union (`prop_complSpectrum_eq_iUnion_scc`), `#Π = 1` and `#Π = 2` `TFAE` equivalences (`thm_tfae_one_complEigenvalue`, `thm_tfae_two_complEigenvalues`), `#Π = 3` cyclic characterization (`thm_three_complEigenvalues_necessary`, `thm_three_complEigenvalues_iff`, `thm_three_complEigenvalues_iff_full`), `directedCycle 3` sharpness witness, and degree-two refutation lemmas.
- [`InftyDigraph.lean`](Papers/arxiv_2112_04097/InftyDigraph.lean): Section 3.1: `inftyDigraph r s`, symmetries, induced strongly connected subdigraphs, `Π(∞) = {0, 1, ρ(∞)}`, and `IsInftyDigraph` / `HasInftySubdigraph`.
- [`ThetaDigraph.lean`](Papers/arxiv_2112_04097/ThetaDigraph.lean): Section 3.1: `thetaDigraph a b c`, degree profiles, arc count, symmetry `thetaDigraph_iso_comm`, and induced cycle isomorphisms (`thetaDigraph_cycleAC_iso`, `thetaDigraph_cycleBC_iso`).
- [`ThetaSpectrum.lean`](Papers/arxiv_2112_04097/ThetaSpectrum.lean): Sections 3.1 and 3.3: induced strongly connected subdigraphs of `θ(a, b, c)`, `Π(θ) = {0, 1, ρ(θ)}`, `IsThetaDigraph` / `HasThetaSubdigraph`, and `thetaDigraph_not_hasInftySubdigraph`.
- [`SubdigraphDichotomy.lean`](Papers/arxiv_2112_04097/SubdigraphDichotomy.lean): Section 3.1, Proposition 3.1: `prop_exists_infty_or_theta` showing every finite loopless non-cycle strongly connected digraph on at least two vertices contains an `∞`- or `θ`-subdigraph.
- [`FamiliesDefs.lean`](Papers/arxiv_2112_04097/FamiliesDefs.lean): Sections 3.2–3.3 and 4: canonical definitions and isomorphism-invariant predicates for `type1Digraph`–`type5Digraph`, `IsValidType4Chords`, `IsStrictType4Digraph`, `IsInInftyFamily`, `IsInThetaFamily`, `IsInStrictThetaFamily`, and `IsInSevenFamilies`.
- [`InftyModifiedFamilies.lean`](Papers/arxiv_2112_04097/InftyModifiedFamilies.lean): Section 3.2: structural properties and spectra of Type 1 and Type 2 digraphs (including the outer cycle `type2Digraph_cycleOuter_iso`), Remark 3.2 (`remark_infty_spectralRadius_lt_type1_lt_type2`), and pairwise non-isomorphism within `{∞, D_1, D_2}`.
- [`InftyCharacterization.lean`](Papers/arxiv_2112_04097/InftyCharacterization.lean): Section 4.1: vertex count (`cor_infty_subdigraph_card`) and Theorem 4.1 (`thm_infty_family_characterization`).
- [`ThetaModifiedFamilies.lean`](Papers/arxiv_2112_04097/ThetaModifiedFamilies.lean): Section 3.3: structural properties, absence of `∞`-subdigraphs, presence of `θ`-subdigraphs, and complementarity spectra of Type 3 and Type 4 digraphs.
- [`ThetaFamilyDisjoint.lean`](Papers/arxiv_2112_04097/ThetaFamilyDisjoint.lean): Section 3.3: properties and spectrum of Type 5 digraphs, `IsInThetaFamily` transfer theorems, and all 6 pairwise non-isomorphisms among `{θ, D_3, D_4, D_5}`.
- [`ThetaCasePos.lean`](Papers/arxiv_2112_04097/ThetaCasePos.lean): Section 4.2: Corollary 4.4 (`cor_theta_subdigraph_card`), Subcase 1 AC-cycle chord exclusion (`theta_no_extra_arc_in_AC`), and Case 1 (`1 ≤ a ≤ b`) of Theorem 4.3 (`thm_theta_family_case_pos`).
- [`ThetaCaseZeroSubcases.lean`](Papers/arxiv_2112_04097/ThetaCaseZeroSubcases.lean): Section 4.2: Case 2 (`a = 0 < b`) Subcases 2–5 (`theta_zero_subcase2_bounds`, `theta_zero_subcase2_disjoint`, `theta_zero_subcase4`, `theta_zero_subcase5`).
- [`ThetaCaseZero.lean`](Papers/arxiv_2112_04097/ThetaCaseZero.lean): Section 4.2: Case 2 cross-subcase incompatibilities (`thm_theta_family_case_zero`) and full Theorem 4.3 (`thm_theta_family_characterization`).
- [`MainCharacterization.lean`](Papers/arxiv_2112_04097/MainCharacterization.lean): Section 4.3: Theorem 4.5 (`thm_three_complEigenvalues_classification`, `thm_three_complEigenvalues_iff_sevenFamilies`), Corollary 4.6 (`cor_general_three_complEigenvalues_scc`, `cor_general_three_complEigenvalues_scc_iff`), complete 21-pair disjointness of the seven families (`sevenFamilies_pairwise_disjoint`), explicit Lean counterexamples to the source discrepancies documented in `## Formalization Notes`, and `type2_three_three_counterexample_sc_cycles` witnessing the outer cycle of `D_2(3, 3)`.

## Main Theorems

| Paper Statement | Formalized Theorem |
|:--- |:--- |
| Lemma 2.1 | `lemma_proper_subdigraph_spectralRadius_lt`, `lemma_proper_general_subdigraph_spectralRadius_lt` |
| Theorem 2.2 | `thm_complSpectrum_eq_induced_sc` |
| Proposition 2.3 | `prop_complSpectrum_eq_iUnion_scc` |
| Theorem 2.4 | `thm_tfae_one_complEigenvalue`, `thm_tfae_two_complEigenvalues` |
| Theorem 2.5 | `thm_three_complEigenvalues_necessary`, `thm_three_complEigenvalues_iff_full` |
| Proposition 3.1 | `prop_exists_infty_or_theta` |
| Remark 3.2 | `remark_infty_spectralRadius_lt_type1_lt_type2` |
| Theorem 4.1 | `thm_infty_family_characterization` |
| Corollary 4.2 | `cor_infty_subdigraph_card` |
| Theorem 4.3 | `thm_theta_family_characterization` |
| Corollary 4.4 | `cor_theta_subdigraph_card` |
| Theorem 4.5 | `thm_three_complEigenvalues_classification`, `thm_three_complEigenvalues_iff_sevenFamilies` |
| Corollary 4.6 | `cor_general_three_complEigenvalues_scc`, `cor_general_three_complEigenvalues_scc_iff` |
| Seven-family non-isomorphism | `sevenFamilies_pairwise_disjoint` |
