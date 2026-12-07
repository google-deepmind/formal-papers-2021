# Epidemics on Hypergraphs: Spectral Thresholds for Extinction (`arXiv:2103.07319v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Desmond John Higham and Henry-Louis de Kergorlay,
*"Epidemics on Hypergraphs: Spectral Thresholds for Extinction"*
([arXiv:2103.07319v1](https://arxiv.org/abs/2103.07319),
DOI: [10.1098/rspa.2021.0232](https://doi.org/10.1098/rspa.2021.0232)),
covering all compiled definitions, lemmas, propositions, theorems, and corollaries in
`main.tex` under standard Lean axioms.

## Source & Attribution

- **Title:** Epidemics on Hypergraphs: Spectral Thresholds for Extinction
- **Authors:** Desmond John Higham, Henry-Louis de Kergorlay
- **Source identifier:** `arXiv:2103.07319v1` (https://arxiv.org/abs/2103.07319; DOI: https://doi.org/10.1098/rspa.2021.0232)
- **Copyright & License:** Copyright © 2021 the author(s), licensed under **CC BY 4.0** (https://creativecommons.org/licenses/by/4.0/, legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer (§5):** Provided as-is without warranties of any kind.
- **Adaptation notice:** This directory contains an AI-authored Lean 4 formalization and translation of the mathematical definitions, statements, and proofs in the source article. No endorsement by the original authors is implied.

## Modules

All Lean declarations reside in `namespace Papers.arxiv_2103_07319` across the seven leaf modules in
[`Papers/arxiv_2103_07319/`](Papers/arxiv_2103_07319/):

| Module | Contents |
| :--- | :--- |
| [`HypergraphModel.lean`](Papers/arxiv_2103_07319/HypergraphModel.lean) | Hypergraph incidence `ℐ`, co-occurrence `W = ℐ ℐᵀ`, partitioned `ℐ^{(k)}` and `W^{(k)}`, `largestEigenvalue`, weighted Laplacian `Δ = D - W`, `algebraicConnectivity`, nonlinear Cheeger functional `η(ℋ, m, f)`, discrete Cheeger inequality, and Lemma 8.6. |
| [`MeanFieldStability.lean`](Papers/arxiv_2103_07319/MeanFieldStability.lean) | Symmetric part `A^{(S)}`, Lemma 6.3, mean field ODEs (`meanFieldVectorField`, `partitionedMeanFieldVectorField`), local stability (Theorems 6.1–6.2), hypercube `[0, 1]^V` forward invariance, and global stability (Theorems 6.4–6.5). |
| [`MeanFieldExistence.lean`](Papers/arxiv_2103_07319/MeanFieldExistence.lean) | Global forward existence and uniqueness on `[0, 1]^V` for concave infection functions and local forward existence, uniqueness, and exponential convergence near `0` for `C¹` infection functions near `0`. |
| [`ExactStochasticModel.lean`](Papers/arxiv_2103_07319/ExactStochasticModel.lean) | Continuous-time SIS Markov generator on `V → Bool`, uniformized process `sisProcess` and measure `sisMeasure`, `extinctionTime`, linear-majorant domination, Theorems 8.1 & 8.3, and Corollaries 8.2 & 8.4. |
| [`Persistence.lean`](Papers/arxiv_2103_07319/Persistence.lean) | Birth–death Markov chain on `Fin (m + 1)`, semigroup monotonicity and Duhamel generator comparison, harmonic sub-solution, and exponential-time persistence lower bounds (Theorem 8.5). |
| [`CollectiveContagion.lean`](Papers/arxiv_2103_07319/CollectiveContagion.lean) | Step (`c₂ · 𝟙(x ≥ c₁)`) and hinge (`max 0 (x - c)`) collective contagion extinction probability bounds, asymptotic decay, and expected extinction time bounds (Theorems 9.1–9.2). |
| [`WitnessesAndNotes.lean`](Papers/arxiv_2103_07319/WitnessesAndNotes.lean) | Non-degenerate joint-hypothesis witnesses on a 3-vertex hypergraph with a size-3 hyperedge and `f(x) = x / (1 + x)`, plus standard-Lean-axioms counterexamples for the notes below. |

## Formalization Notes

1. **Lemma 6.3 (`main.tex:935`, `arXiv:2103.07319v1`):** The source states both `λ(A) ≤ λ(B)` and `λ(A^{(S)}) ≤ λ(B^{(S)})` for `A = B - Λ` with `Λ ≥ 0` diagonal. The non-symmetric inequality `λ(A) ≤ λ(B)` fails in general (proved in `Papers.arxiv_2103_07319.counterexample_lemma_6_3_nonsymmetric` with `B = !![0, 2; -4, 6]` and `Λ = diag(3, 0)`), whereas the symmetric-part inequality `λ(A^{(S)}) ≤ λ(B^{(S)})` (and `λ(A) ≤ λ(B)` for symmetric `A, B`) holds unconditionally (`spectrum_inequality_symmetricPart`, `spectrum_inequality_isHermitian`) and is the only bound used in Theorem 6.4.
2. **Omitted time factor `t` in Theorems 8.3, 9.1, and 9.2 (`main.tex:1278,1435,1453`, `arXiv:2103.07319v1`):** The displayed exponential bounds omit the time variable `t` inside `exp(...)` (proved false at `t = 0` in `counterexample_omitted_time_factor`). The formalized theorems (`generalized_exponential_decay_concave`, `collective_contagion_step_decay`, `collective_contagion_hinge_decay`) prove the intended bounds with `* t` inside the exponent.
3. **Laplacian threshold eigenvalue on disconnected hypergraphs (`main.tex:1309–1317,1356`, `arXiv:2103.07319v1`):** Section 8.2 allows the co-occurrence graph of `W` to be disconnected and defines `λ_c(Δ)` as its smallest *non-zero* eigenvalue while invoking `2 η(ℋ, ⌊n/2⌋) ≥ λ_c(Δ)`. On a disconnected hypergraph, `η(ℋ, ⌊n/2⌋) = 0` while the smallest non-zero eigenvalue is strictly positive (`counterexample_disconnected_smallest_nonzero_laplacian`). Using the second-smallest Laplacian eigenvalue (`algebraicConnectivity`, `λ_2(Δ)`) restores `cheeger_inequality` and Theorem 8.5 unconditionally (`λ_2(Δ) > 0` implies connectivity).
4. **Theorem 8.5 time scaling and initial state (`main.tex:1346–1354`, `arXiv:2103.07319v1`):** The time threshold `⌊r^{-m+1}⌋ / (2m)` omits `δ` in the denominator (failing for large `δ`) and requires non-zero initial infection (for `X(0) = 0`, `τ = 0` a.s.), both demonstrated in `counterexample_theorem_8_5_omitted_delta_and_x0`. The formalized theorems include `δ` in the denominator `⌊r^{-(m-1)}⌋ / (2 m δ)` and explicitly quantify the initial-infection factor `1 - ν₀(zeroState)` (`persistence_extinctionTime_lower_bound_of_initialDist`, `_nonzero`, `_dirac`, `_bernoulli`).
5. **Theorem 9.2 parameter regime (`main.tex:1445–1462`, `arXiv:2103.07319v1`):** The linear majorant `max 0 (x - c) ≤ ((e_max - 1 - c) / (e_max - 1)) x` requires `c < e_max - 1`; for `c > e_max - 1`, the negative slope yields a false upper bound (`counterexample_theorem_9_2_hinge_ge_maxEdgeSize_sub_one`). We formalize the `0 < c < e_max - 1` regime (`collective_contagion_hinge_*`) together with the complementary `c ≥ e_max - 1` regime (`collective_contagion_hinge_decay_of_ge_maxEdgeSize_sub_one`, pure recovery decay at rate `δ`).

*Note on empirical sections:* Sections 5 and 7 (`main.tex:603–767,1016–1145`) report numerical discretization comparisons and simulation plots; all analytical definitions, lemmas, theorems, and corollaries of the paper are formalized above.

## Statement Correspondence

| Source Label | `main.tex` | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 1 | `l. 390–393` | `Hypergraph` (`Mathlib.Combinatorics.Hypergraph.Basic`) |
| Definition 2 | `l. 400–413` | `incidenceMatrix`, `cooccurrenceMatrix` |
| Section 3.2–3.3 | `l. 414–478` | `infectionRate`, `sisGenerator`, `categoryIncidenceMatrix`, `categoryCooccurrenceMatrix`, `partitionedInfectionRate`, `partitionedSisGenerator` |
| Equations (6)–(7), (9) | `l. 532–539, 870` | `meanFieldVectorField`, `partitionedMeanFieldVectorField`, `IsMeanFieldSolution` |
| Theorem 6.1 | `l. 831–862` | `local_asymptotic_stability`, `exists_local_meanFieldSolution` |
| Theorem 6.2 | `l. 876–911` | `generalized_local_asymptotic_stability`, `exists_local_partitionedMeanFieldSolution` |
| Definition 3 | `l. 924–929` | `symmetricPart` |
| Lemma 6.3 | `l. 930–947` | `spectrum_inequality_symmetricPart`, `spectrum_inequality_isHermitian`, `counterexample_lemma_6_3_nonsymmetric` |
| Theorem 6.4 | `l. 949–995` | `global_asymptotic_stability`, `meanField_hypercube_invariant`, `existsUnique_meanFieldSolution_hypercube` |
| Theorem 6.5 | `l. 1002–1014` | `generalized_global_asymptotic_stability`, `partitionedMeanField_hypercube_invariant`, `existsUnique_partitionedMeanFieldSolution_hypercube` |
| Theorem 8.1 | `l. 1187–1251` | `exponential_decay_concave`, `exponential_decay_concave_tendsto` |
| Corollary 8.2 | `l. 1253–1270` | `expected_extinctionTime_le_concave` |
| Theorem 8.3 | `l. 1272–1285` | `generalized_exponential_decay_concave`, `generalized_exponential_decay_concave_tendsto`, `counterexample_omitted_time_factor` |
| Corollary 8.4 | `l. 1289–1297` | `generalized_expected_extinctionTime_le_concave` |
| Definition 4 | `l. 1320–1333` | `boundaryInfectionRate`, `cheegerFunctional`, `cheegerConstant` |
| Cheeger bound | `l. 1309–1317, 1356` | `cheeger_inequality`, `counterexample_disconnected_smallest_nonzero_laplacian` |
| Theorem 8.5 | `l. 1346–1354` | `persistence_extinctionTime_lower_bound_of_initialDist`, `_nonzero`, `_dirac`, `_bernoulli`, `counterexample_theorem_8_5_omitted_delta_and_x0` |
| Lemma 8.6 | `l. 1362–1371` | `concave_cheegerFunctional_ge` |
| Theorem 9.1 | `l. 1431–1442` | `collective_contagion_step_decay`, `collective_contagion_step_tendsto`, `collective_contagion_step_expected_extinctionTime` |
| Theorem 9.2 | `l. 1450–1462` | `collective_contagion_hinge_decay`, `collective_contagion_hinge_tendsto`, `collective_contagion_hinge_expected_extinctionTime`, `collective_contagion_hinge_decay_of_ge_maxEdgeSize_sub_one`, `counterexample_theorem_9_2_hinge_ge_maxEdgeSize_sub_one` |
