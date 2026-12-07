# Formalization of arXiv:2104.08257 — *A New Matroid Lift Construction and an Application to Group-Labeled Graphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. (See `## Formalization Notes`.)

## Source & Attribution

- **Title**: *A New Matroid Lift Construction and an Application to Group-Labeled Graphs*
- **Author(s)**: Zach Walsh
- **Copyright**: Copyright © 2022 Zach Walsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08257 (`arXiv:2104.08257v2`); DOI: https://doi.org/10.37236/10372; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** All five open conjectures in the paper are formalized as named `Prop` definitions (`Papers.arxiv_2104_08257.GroupLiftCharacterizationConjecture`, `Papers.arxiv_2104_08257.GeneralGroupLiftConverseConjecture`, `Papers.arxiv_2104_08257.LiftConstructionConverseConjecture`, `Papers.arxiv_2104_08257.CandidateLiftMatroidConjecture`, and `Papers.arxiv_2104_08257.CandidateProjectionMatroidConjecture`) without being assumed as axioms.

## Overview & Scope

- **Source TeX**: `Lifts_Construction_for_Group-labeled_Graphs_2.tex` (`arXiv:2104.08257`)
- **Export module**: `Papers/arxiv_2104_08257.lean` (`Papers.arxiv_2104_08257`)
- **Supporting `PaperLib` modules**:
  - `PaperLib.Combinatorics.Matroid.Quotient` (matroid quotients, lifts, elementary projections/lifts, linear classes/subclasses, Brylawski's elementary lift theorem, and Crapo's elementary projection theorem)
  - `PaperLib.Combinatorics.Matroid.Derived` (Longyear / Oxley–Wang derived matroid of a linear representation, dual-rank identity `r(N) = r(M^*)`, restriction compatibility, and isomorphism of the derived matroid of $U_{1,n}$ with $M(K_n)$)

## Mathematical Summary

1. **Biased Graphs & Zaslavsky's Lift Matroid (`BiasedGraph.lean`)**:
   - Formalizes theta subgraphs `IsThetaGraph` (with three distinct circuits and `|T| = r_{M(G)}(T) + 2`), the theta property `HasThetaProperty` and its equivalence with `G.cycleMatroid.IsLinearClass` (`hasThetaProperty_iff_isLinearClass`), biased graphs `BiasedGraph`, and Zaslavsky's lift matroid `BiasedGraph.liftMatroid` as an elementary lift of `G.cycleMatroid` (`BiasedGraph.liftMatroid_isElementaryLift`, `BiasedGraph.liftMatroid_eq_elementaryLift`, `BiasedGraph.liftMatroid_eq_cycleMatroid_of_all_balanced`).
2. **Group-Labeled Graphs & $K_n^\Gamma$ (`LabeledGraph.lean`)**:
   - Formalizes group-labeled multigraphs `(G, dir, φ)`, walk gains `walkGain`, simple closed walk gains `cycleGains`, balanced cycles `balancedCycles` (proving `balancedCycles_hasThetaProperty`), the fully $\Gamma$-labeled complete graph $K_n^\Gamma$ (`completeLabeledGraph`), $\mathrm{LG}(n, \Gamma)$ (`liftGraphMatroid`), and labeled edge subsets $E_\alpha, E_A$ (`labeledEdgeSet`, `labeledEdgeSetOfSet`).
3. **General Matroid Lift Construction (`LiftConstruction.lean`)**:
   - Formalizes perfect circuit collections `IsPerfectCircuitSet`, circuit-closure condition `(*)` (`SatisfiesCircuitClosure`), quotient invariance (`project_satisfiesCircuitClosure`, Proposition `project N`), fundamental circuit characterization (`findPerfect_iff`, Lemma `find perfect`), the rank-`r(N)` lift matroid $M^N$ (`liftMatroid`, Theorems `construction` and `main`), and Brylawski's elementary lift theorem (`brylawski_theorem`) together with its rank-`1` equivalence (`liftMatroid_eq_elementaryLift_of_rank_eq_one`, `liftMatroid_isCircuit_iff_isLoop_of_isCircuit`).
4. **Higher-Rank Lifts of $\mathbb{Z}_p^j$-Labeled Complete Graphs (`CycleProjMatroid.lean`, `GroupLifts.lean`)**:
   - Proves inversion closure and uniqueness up to inversion of simple closed walk gains in abelian group-labeled graphs (`cycleGains_inv_mem`, `cycleGains_subsingleton_up_to_inv`), constructs the projective cycle map $g_i$ (`cycleProjMap`) and matroid $N(n, j, p, K)$ (`cycleProjMatroid`, Definition `cycle map`), verifies condition `(*)` for $N(n, j, p, \mathrm{PG}((j/i) - 1, p^i))$ (`cycleProjMatroid_satisfiesCircuitClosure`, Proposition `perfect`), constructs rank-$i$ lifts of $M(K_n^{\mathbb{Z}_p^j})$ for all $1 \le i \le j$ (`groups_construction`, Theorem `groups construction`), and states the Section 4 characterization conjecture (`GroupLiftCharacterizationConjecture`).
5. **Converse Theorem for Abelian Group-Labeled Complete Graphs (`AbelianConverse.lean`)**:
   - Formalizes the class $\mathcal{M}_{n,\Gamma}$ (`RespectfulLiftClass`) of lifts of $M(K_n^\Gamma)$ respecting balanced cycles, proves `lemma_alpha`, `lemma_generate`, and `lemma_equivalence`, and proves that for a nontrivial finite abelian group $\Gamma$ and $n \ge 3$, any higher-rank lift $M \in \mathcal{M}_{n,\Gamma}$ forces $\Gamma \cong (\mathbb{Z}/p\mathbb{Z})^j$ for some prime $p$ and $j \ge 2$ (`abelian_p_group_converse`, `groups_converse`, Theorems `p-group` and `groups converse`), along with the general finite-group conjecture (`GeneralGroupLiftConverseConjecture`, Conjecture `true?`).
6. **Examples, Low-Rank Converses & Dual Projection Construction (`ExamplesAndDual.lean`)**:
   - Proves condition `(*)` for the rank-`2` uniform matroid on circuits (`unifTwoCircuitMatroid_satisfiesCircuitClosure`), the rank-`3` circuit matroid when $r^*(M) \ge 3$ (`rankThreeCircuitMatroid_satisfiesCircuitClosure`, Proposition `rank-3`), and the derived matroid of any representation over a field (`derivedMatroid_satisfiesCircuitClosure`, Proposition `binary`), yielding rank-`k` circuit-closure matroids for all $1 \le k \le r^*(M)$ (`representable_lift_existence`, Theorem `representable`).
   - States `LiftConstructionConverseConjecture` (Conjectures `converse` and `converse2`) and `CandidateLiftMatroidConjecture` (Conjecture `matroid`), and proves the converse unconditionally when `M.rank = 0` (`liftConstructionConverse_of_rank_eq_zero`) and when `M.E.ncard - M.rank ≤ 2` (`liftConstructionConverse_of_corank_le_two`).
   - Formalizes Crapo's 1965 theorem (`crapo_theorem`), perfect hyperplane collections (`IsPerfectHyperplaneSet`), dual hyperplane closure (`SatisfiesHyperplaneClosure`, witnessed unconditionally by `unifTwoHyperplaneMatroid_satisfiesHyperplaneClosure`), the rank-`r(N)` projection matroid $K_N$ (`dualProjectionMatroid`, Theorems `dual construction` and `dual main`), its rank-`1` equivalence with Crapo's elementary projection (`isLinearSubclass_loops_of_rank_eq_one`, `dualProjectionMatroid_eq_elementaryProjection_of_rank_eq_one`), and `CandidateProjectionMatroidConjecture` (Conjecture `dual matroid`).

## Source-to-Lean Correspondence

| Paper Item (`Lifts_Construction_for_Group-labeled_Graphs_2.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Thm. `brylawski` (lines 57–66, 94–99) | `LiftConstruction.lean` | `brylawski_theorem`, `liftMatroid_eq_elementaryLift_of_rank_eq_one`, `liftMatroid_isCircuit_iff_isLoop_of_isCircuit` |
| Sec. 1, Thm. `main` (lines 83–91) | `LiftConstruction.lean` | `liftMatroid`, `liftMatroid_rk_eq`, `liftMatroid_rank_eq`, `liftMatroid_isLift` |
| Sec. 1 & 6, $U_{1,n}^{M(K_n)}$ example (lines 101–116, 794) | `ExamplesAndDual.lean` | `unifOneCycleMatroidCompleteGraph`, `unifOne_cycleMatroidCompleteGraph_satisfiesCircuitClosure`, `liftMatroid_unifOne_cycleMatroidCompleteGraph_eq_freeOn` |
| Sec. 1 & 4, Thm. `groups construction` (lines 129–132, 515–527) | `GroupLifts.lean` | `groups_construction` |
| Sec. 1 & 5, Thm. `groups converse` (lines 140–144, 994–1004) | `AbelianConverse.lean` | `groups_converse` |
| Sec. 1 & 6, Thm. `representable` (lines 157–160, 796–798) | `ExamplesAndDual.lean` | `representable_lift_existence` |
| Sec. 1 & 7, Conj. `converse` / `converse2` (lines 169–171, 816–818) | `ExamplesAndDual.lean` | `LiftConstructionConverseConjecture`, `liftConstructionConverse_of_rank_eq_zero`, `liftConstructionConverse_of_corank_le_two` |
| Sec. 1 & 8, Thm. `crapo` (lines 186–195) | `ExamplesAndDual.lean` | `crapo_theorem` |
| Sec. 1 & 8, Thm. `dual main` / `dual construction` (lines 202–215, 870–878) | `ExamplesAndDual.lean` | `IsPerfectHyperplaneSet`, `SatisfiesHyperplaneClosure`, `dualProjectionMatroid`, `dual_construction`, `dual_main`, `unifTwoHyperplaneMatroid_satisfiesHyperplaneClosure`, `dualProjectionMatroid_eq_elementaryProjection_of_rank_eq_one` |
| Sec. 2, Theta & biased graphs (lines 228–237) | `BiasedGraph.lean` | `IsThetaGraph`, `HasThetaProperty`, `hasThetaProperty_iff_isLinearClass`, `BiasedGraph`, `BiasedGraph.liftMatroid`, `BiasedGraph.liftMatroid_isElementaryLift`, `BiasedGraph.liftMatroid_eq_elementaryLift`, `BiasedGraph.liftMatroid_eq_cycleMatroid_of_all_balanced` |
| Sec. 2, Group-labeled graphs & $K_n^\Gamma$ (lines 240–261) | `LabeledGraph.lean` | `walkGain`, `cycleGains`, `balancedCycles`, `balancedCycles_hasThetaProperty`, `groupLiftMatroid`, `completeLabeledGraph`, `completeBalancedCycles`, `liftGraphMatroid` |
| Sec. 3, Lem. `find perfect` (lines 276–292) | `LiftConstruction.lean` | `findPerfect_of_isBase`, `exists_isBase_of_isPerfectCircuitSet`, `findPerfect_iff` |
| Sec. 3, Thm. `construction`, Claims `perfects` & `axiom2` (lines 298–391) | `LiftConstruction.lean` | `IsPerfectCircuitSet`, `SatisfiesCircuitClosure`, `liftIndepSet`, `liftMatroid`, `liftMatroid_rk_eq`, `liftMatroid_isLift` |
| Sec. 4, Def. `cycle map` (lines 423–428) | `CycleProjMatroid.lean` | `cycleGains_inv_mem`, `cycleGains_subsingleton_up_to_inv`, `elemAbelianToFieldVec`, `cycleProjMap`, `cycleProjMatroid` |
| Sec. 4, Prop. `project N` (lines 436–445) | `LiftConstruction.lean` | `project_satisfiesCircuitClosure` |
| Sec. 4, Prop. `perfect`, Claims `get theta` & `use theta` (lines 453–504) | `GroupLifts.lean` | `cycleProjMatroid_satisfiesCircuitClosure`, `cycleProjMatroid_satisfiesCircuitClosure_of_isQuotient` |
| Sec. 4, Conjecture (lines 533–537) | `GroupLifts.lean` | `GroupLiftCharacterizationConjecture`, `groupLiftCharacterizationConjecture_def` |
| Sec. 5, Lems. `alpha`, `generate`, `equivalence` (lines 572–639) | `AbelianConverse.lean` | `RespectfulLiftClass`, `lemma_alpha`, `lemma_generate`, `lemma_equivalence` |
| Sec. 5, Thm. `p-group`, Claims `rel prime` & `prime` (lines 647–697) | `AbelianConverse.lean` | `abelian_p_group_converse` |
| Sec. 5, Conj. `true?` (lines 704–707) | `AbelianConverse.lean` | `GeneralGroupLiftConverseConjecture`, `generalGroupLiftConverseConjecture_def` |
| Sec. 6, Prop. `rank-3` (lines 733–764) | `ExamplesAndDual.lean` | `unifTwoCircuitMatroid_satisfiesCircuitClosure`, `rankThreeCircuitMatroid`, `rankThreeCircuitMatroid_satisfiesCircuitClosure` |
| Sec. 6, Prop. `binary` (lines 780–792) | `ExamplesAndDual.lean` | `derivedMatroid_satisfiesCircuitClosure`, `liftMatroid_derivedMatroid_eq_freeOn` |
| Sec. 7, Conj. `matroid` (lines 834–845) | `ExamplesAndDual.lean` | `CandidateLiftMatroidConjecture` |
| Sec. 8, Conj. `dual matroid` (lines 911–922) | `ExamplesAndDual.lean` | `CandidateProjectionMatroidConjecture` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2104_08257/BiasedGraph.lean` | 1,335 |
| `Papers/arxiv_2104_08257/LabeledGraph.lean` | 818 |
| `Papers/arxiv_2104_08257/LiftConstruction.lean` | 945 |
| `Papers/arxiv_2104_08257/CycleProjMatroid.lean` | 723 |
| `Papers/arxiv_2104_08257/GroupLifts.lean` | 1,028 |
| `Papers/arxiv_2104_08257/AbelianConverse.lean` | 1,029 |
| `Papers/arxiv_2104_08257/ExamplesAndDual.lean` | 1,408 |
| `Papers/arxiv_2104_08257.lean` | 124 |
| **Total (`Papers/arxiv-2104.08257*`)** | **7,410** |
