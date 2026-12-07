# An Improved Lower Bound for the Seidel Energy of Tree Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Einollahzadeh and M. A. Nematollahi, *"An improved lower bound for the Seidel energy of tree graphs"* (`arXiv:2109.04826v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *An improved lower bound for the Seidel energy of tree graphs*
- **Author(s)**: M. Einollahzadeh, M. A. Nematollahi
- **Copyright**: Copyright © 2021 M. Einollahzadeh, M. A. Nematollahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04826 (`arXiv:2109.04826v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, examples, lemmas, equations, and the main theorem of `arXiv:2109.04826v1` are formalized on canonical `SimpleGraph` and real Hermitian matrix spectrum carriers, verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no extra axioms or megatheorems.

The closing empirical table of numerical averages of $D(T)$ for uniformly random spanning trees (Table 1, computed via SageMath) and the open asymptotic question $\lim_{n \to \infty} D(T)/n$ are not mathematical theorems of the paper and are outside the formalization scope.

To prove Theorem 7 unconditionally under standard Lean axioms without taking the cited external Seidel energy inequality of Akbari–Einollahzadeh–Karkhaneei–Nematollahi (2020) as an axiom:
- For stars $S_n$ (including all trees of order $n \le 3$) and the exceptional paths $P_4, P_5, P_6$, the bound $\mathcal{E}(\mathcal{S}(T)) \ge 2n - 2 > 2n - 6 + \sqrt{2(n - D(T))}$ is proved directly via Seidel switching ($S_n$), exact quartic matrix annihilation ($P_4$), and Weyl rank-1 interlacing with path cosine spectra ($P_5, P_6$).
- For non-exceptional trees of order $n \ge 4$ with small-eigenvalue Seidel deficit $D_-(T) := \sum_{|\theta_i| < 1} (1 - |\theta_i|) \le 2$, the proof follows the paper's exact argument verbatim: Lemma 2 $\to$ Lemma 4 $\to$ Lemma 5 $\to$ Equation `(p6)` combined with the exact quartic Seidel trace identity $\sum_i (\theta_i^2 - 1)^2 = n^2(n - 2)^2 - 8 s(T)$ and the resulting Remark 6 lower bound.
- For trees with $D_-(T) > 2$ (and in fact for every tree of order $n \ge 2$), a self-contained Weyl–Rayleigh spectral bound via a rooted depth-mod-3 induced-star decomposition, symmetric double-star Rayleigh quotients, and an induced $3 K_2$ witness establishes $n - D(T) \le 2(1 + B(T))^2$ and hence $\mathcal{E}(\mathcal{S}(T)) \ge 2n - 6 + \sqrt{2(n - D(T))}$.

## Section-to-Module Map

### Reusable Library Foundations (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Combinatorics.SpectralGraph.SeidelEnergy` | Real Seidel eigenvalues `seidelEigenvalues`, Seidel energy `seidelEnergy`, SC-equivalence `IsSCEquiv`, switching vertex isolation, exact energies for `⊥`, `⊤`, and `starGraph`, spectral moments up to degree 4, and Weyl rank-1 interlacing with `adjEigenvalues` (building on canonical `seidelMatrix` and `seidelSwitch` from `SeidelSwitching` and `TwoGraph`). |
| `PaperLib.Combinatorics.SpectralGraph.InducedInterlacing` | Forest and tree spectral symmetry `IsAcyclic.adjEigenvalues_rev` / `IsTree.adjEigenvalues_rev`, Cauchy interlacing for induced subgraphs `adjEigenvalues_induce_le`, and Courant–Fischer orthogonal Rayleigh subspace lower bounds `le_adjEigenvalues_of_orthogonal_rayleigh` (building on `BipartiteSpectrum`). |

### Paper Modules (`Papers.arxiv_2109_04826`)

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: odd pairs, `s(G)`, odd sets, `Λ(G)`, `λ(v)`, switching invariance | `Defs.lean` | `crossEdges`, `IsOddPair`, `oddPairCount`, `IsOddSet`, `oddSetGraph`, `oddSetDegree`, `isOddPair_seidelSwitch`, `oddPairCount_seidelSwitch`, `oddSetGraph_seidelSwitch` |
| Section 1, Example 1: `Λ(C₄)`, `Λ(P₄)`, `Λ(C₅)`, `Λ(Kₙ)` | `ExamplesAndOddPairs.lean` | `oddSetGraph_cycleGraph_four`, `oddSetGraphPathGraphFourIso`, `oddSetGraph_cycleGraph_five`, `oddSetGraph_completeGraph` |
| Section 2, Lemma 2 (``): exclusive non-adjacent pair classification in `Λ(T)` | `OddSetTree.lean` | `IsCase1Pair`, `IsCase2Pair`, `IsCase3Pair`, `nonadj_oddSetGraph_tree_cases`, `nonadj_oddSetGraph_tree_cases_exclusive` |
| Section 2, Definition 3: `D(T)` bounds, path/star attainment, Type 1 & Type 2 trees | `Defs.lean`, `OddSetTree.lean` | `maxAdjLeaves`, `IsType1Tree`, `IsType2Tree`, `maxAdjLeaves_bounds_of_isTree`, `maxAdjLeaves_pathGraph`, `maxAdjLeaves_starGraph` |
| Section 2, Lemma 4 (``): `\|E(Λ(T))\| ≥ n(n - D(T))/2` | `OddSetTree.lean` | `card_edgeFinset_oddSetGraph_ge`, `card_edgeFinset_oddSetGraph_ge_real` |
| Section 2, Lemma 5 (``): at least `n - 3` odd pairs per edge of `Λ(G)` | `ExamplesAndOddPairs.lean` | `card_oddPairs_fst_ge_sub_three`, `oddPairCount_ge_card_edgeFinset_mul_sub_three` |
| Section 2, Remark 6 (``): quartic trace identity & `D_- ≤ 2` Seidel energy bound | `ExamplesAndOddPairs.lean` | `sum_seidelEigenvalues_sq_sub_one_sq`, `seidelEnergy_ge_of_smallDeficit_le_two` |
| Section 2, spectral branch & base cases `P₄, P₅, P₆` | `ExamplesAndOddPairs.lean`, `TreeSpectralBound.lean` | `seidelEnergy_pathGraph_four_ge`, `seidelEnergy_pathGraph_five_ge`, `seidelEnergy_pathGraph_six_ge`, `seidelEnergy_ge_of_isBipartite`, `tree_bipartiteExcess_bound`, `seidelEnergy_ge_tree_spectral` |
| Section 2, Equation `\eqref{p6}` & Theorem 7 (``): `E(S(T)) ≥ 2n - 6 + √(2(n - D(T)))` | `MainTheorem.lean` | `oddPairCount_tree_ge`, `seidelEnergy_tree_lower_bound`, `card_edgeFinset_oddSetGraph_pathGraph_seven_ge`, `seidelEnergy_pathGraph_ten_gt_haemers` |
