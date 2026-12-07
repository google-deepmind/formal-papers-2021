# Orderenergetic, hypoenergetic and equienergetic graphs resulting from some graph operations (`arXiv:2104.12082`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Orderenergetic, hypoenergetic and equienergetic graphs resulting from some graph operations* by Jahfar T K and Chithra A V (`order_and_hypo_modified.tex`, `arXiv:2104.12082`), built on `Mathlib` and `PaperLib` graph spectrum, energetic-class, and matrix foundations under `namespace Papers.arxiv_2104_12082`.

## Formalization Notes

Mathematical discrepancies identified during the Lean 4 formalization of *Orderenergetic, hypoenergetic and equienergetic graphs resulting from some graph operations* by Jahfar T K and Chithra A V (`order_and_hypo_modified.tex`, `arXiv:2104.12082`). All counterexamples, repairs, disproofs, and non-vacuity witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 4, Remark 4.2 (`order_and_hypo_modified.tex:546–548`, `arXiv:2104.12082`)

### Source Claim

For $G = K_p$ and $1 \le m < 14$, Remark 4.2 asserts that inequality (4.0.1) ($\varepsilon(G_1^m) < p(1+m)$) holds for every $p \le k$, where
$$k = \left\lfloor \frac{4\sqrt{m}}{4\sqrt{m} - (m + 1)} \right\rfloor,$$
and concludes that $G_1^m = K_{1,m} \times K_p$ is hypoenergetic whenever $p \le k$.

### Note

For $1 \le m < 14$ (where $4\sqrt{m} > m + 1$) and $1 \le p$, we have $\varepsilon((K_p)_1^m) = 4\sqrt{m}(p - 1)$ and $|V((K_p)_1^m)| = p(m + 1)$, so the strict inequality $4\sqrt{m}(p - 1) < p(m + 1)$ rearranges to the strict bound
$$p < \frac{4\sqrt{m}}{4\sqrt{m} - (m + 1)}.$$
When $\frac{4\sqrt{m}}{4\sqrt{m} - (m + 1)}$ is itself an integer, setting $p = k$ gives equality $\varepsilon((K_p)_1^m) = |V((K_p)_1^m)|$, making $(K_p)_1^m$ orderenergetic rather than hypoenergetic. This boundary equality occurs in two integer cases for $1 \le m < 14$:
- $(m, p) = (1, 2)$: $\frac{4\sqrt{1}}{4\sqrt{1} - 2} = 2$, and $(K_2)_1^1 = K_{1,1} \times K_2$ has $4$ vertices and energy $4$.
- $(m, p) = (9, 6)$: $\frac{4\sqrt{9}}{4\sqrt{9} - 10} = 6$, and $(K_6)_1^9 = K_{1,9} \times K_6$ has $60$ vertices and energy $60$.

### Formalized Witnesses and Repairs

In `Papers/arxiv_2104_12082/Hypoenergetic.lean`:
- Boundary counterexamples: `Papers.arxiv_2104_12082.not_isHypoenergetic_completeBipartite_one_tensorProd_top_one_two` and `Papers.arxiv_2104_12082.not_isHypoenergetic_completeBipartite_one_tensorProd_top_nine_six` prove $p \le \lfloor 4\sqrt{m} / (4\sqrt{m} - (m + 1)) \rfloor$, `IsOrderenergetic`, and `¬ SimpleGraph.IsHypoenergetic` at $(1, 2)$ and $(9, 6)$.
- Sharp strict repair: `Papers.arxiv_2104_12082.isHypoenergetic_completeBipartite_one_tensorProd_top_of_lt` establishes `SimpleGraph.IsHypoenergetic` under the sharp strict hypothesis $p < \frac{4\sqrt{m}}{4\sqrt{m} - (m + 1)}$.
- Non-strict repair: `Papers.arxiv_2104_12082.energy_le_card_completeBipartite_one_tensorProd_top_of_le_floor` establishes $\varepsilon((K_p)_1^m) \le |V((K_p)_1^m)|$ for all $p \le \lfloor 4\sqrt{m} / (4\sqrt{m} - (m + 1)) \rfloor$.
- Downstream impact: None; Corollary 4.2 (`isHypoenergetic_completeBipartite_one_tensorProd_of_not_isHyperenergetic`) uses only the $m \ge 14$ regime of Theorem 4.1.

---

### 2. Section 3, Corollary 3.6, Observation 1 (`order_and_hypo_modified.tex:402`, `arXiv:2104.12082`)

### Source Claim

> **Observation 1.** The graph $SP(m, 1, m - 1, 2, \dots, 2, m - 1, 1, m)$ is a graph with least maximum degree in the collection of all orderenergetic graphs having $m^2 + m$ vertices.

### Counterexample

Take $m = 2$, so $m^2 + m = 6$ and $SP(2, 1, 1, 2)$ has maximum degree $\Delta = 2(2) - 1 = 3$ (`order_and_hypo_modified.tex:389`). The disconnected $6$-vertex graph $C_4 \sqcup K_2$ (`SimpleGraph.cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))`) is orderenergetic because $\varepsilon(C_4 \sqcup K_2) = \varepsilon(C_4) + \varepsilon(K_2) = 4 + 2 = 6 = |V(C_4 \sqcup K_2)|$, and its maximum degree is $2 < 3 = \Delta(SP(2, 1, 1, 2))$.

### Formalized Disproof and Non-Vacuity

In `Papers/arxiv_2104_12082/Counterexamples.lean`:
- Counterexample properties: `Papers.arxiv_2104_12082.isOrderenergetic_cycleGraph_four_sum_top_two` and `Papers.arxiv_2104_12082.maxDegree_cycleGraph_four_sum_top_two`.
- Public disproof: `Papers.arxiv_2104_12082.not_symmSuperpathGraph_min_maxDegree_of_orderenergetic`.
- Non-vacuity witness: `Papers.arxiv_2104_12082.observation1_hypotheses_nonvacuous` exhibits both `symmSuperpathGraph 2` and `C_4 ⊕g K_2` satisfying $1 \le 2$, `IsOrderenergetic`, and $|V| = 2^2 + 2$.
- Downstream claims omitted: None.

---

### 3. Section 3, Corollary 3.6, Observation 2 (`order_and_hypo_modified.tex:403`, `arXiv:2104.12082`)

### Source Claim

> **Observation 2.** Let $G$ be an orderenergetic graph. Then $G$ is an integral graph.

### Counterexample

Consider the $20$-vertex graph $(P_4 \times P_4) \sqcup \overline{K_4}$ (`((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)) ⊕g (⊥ : SimpleGraph (Fin 4))`). The path graph $P_4$ has characteristic polynomial $X^4 - 3X^2 + 1$, eigenvalues $\pm \frac{1 + \sqrt{5}}{2}$ and $\pm \frac{1 - \sqrt{5}}{2}$, and energy $\varepsilon(P_4) = 2\sqrt{5}$. Consequently,
$$\varepsilon((P_4 \times P_4) \sqcup \overline{K_4}) = \varepsilon(P_4)^2 + \varepsilon(\overline{K_4}) = (2\sqrt{5})^2 + 0 = 20 = |V((P_4 \times P_4) \sqcup \overline{K_4})|,$$
so $(P_4 \times P_4) \sqcup \overline{K_4}$ is orderenergetic. However, $\left(\frac{1 + \sqrt{5}}{2}\right)^2 = \frac{3 + \sqrt{5}}{2} \in (2, 3)$ is an adjacency eigenvalue of $P_4 \times P_4$ (and hence of $(P_4 \times P_4) \sqcup \overline{K_4}$) that is not an integer.

### Formalized Disproof and Non-Vacuity

In `Papers/arxiv_2104_12082/Counterexamples.lean`:
- Path energy and counterexample properties: `Papers.arxiv_2104_12082.energy_pathGraph_four`, `Papers.arxiv_2104_12082.isOrderenergetic_pathFour_tensorProd_sum_bot_four`, and `Papers.arxiv_2104_12082.not_isIntegral_pathFour_tensorProd_sum_bot_four`.
- Public disproof: `Papers.arxiv_2104_12082.not_forall_orderenergetic_isIntegral`.
- Non-vacuity witness: `Papers.arxiv_2104_12082.observation2_hypotheses_nonvacuous` exhibits both an integral orderenergetic graph (`symmSuperpathGraph 2`) and a non-integral orderenergetic graph (`(P_4 × P_4) ⊕g \overline{K_4}`).
- Downstream claims omitted: None.

## Source & Attribution

- **Title**: *Orderenergetic, hypoenergetic and equienergetic graphs resulting from some graph operations*
- **Author(s)**: Jahfar T K, Chithra A V
- **Copyright**: Copyright © 2021 Jahfar T K, Chithra A V (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12082 (`arXiv:2104.12082v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, propositions, lemmas, corollaries, examples, repairs, and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All sound compiled definitions, theorems, propositions, lemmas, corollaries, and examples in `order_and_hypo_modified.tex` are formalized. In addition:

- Two statements in Section 3 (**Observation 1** and **Observation 2**, `order_and_hypo_modified.tex:402–403`, immediately following **Corollary 3.6**) are shown not to hold as stated via counterexamples in `Counterexamples.lean` (see `## Formalization Notes`).
- A boundary inequality discrepancy (`<` vs `≤`) in Section 4 **Remark 4.2** (`order_and_hypo_modified.tex:546–548`) is witnessed at $(m, p) = (1, 2)$ and $(9, 6)$ and repaired via sharp strict and non-strict formulations in `Hypoenergetic.lean` (see `## Formalization Notes`).

Spectral classifications (`SimpleGraph.IsHypoenergetic`, `SimpleGraph.IsHyperenergetic`, `SimpleGraph.IsIntegral`), graph operations (`SimpleGraph.multiSplittingGraph`, `SimpleGraph.shadowGraph`), and matrix/energy lemmas (`SimpleGraph.adjMatrix_tensorProd`, `SimpleGraph.adjMatrix_shadowGraph`, `Matrix.charpolyEnergy`, `SimpleGraph.energy_eq_charpolyEnergy`, `Matrix.charpoly_kronecker_of_splits`) are imported directly from `PaperLib`. Because `PaperLib.Combinatorics.SpectralGraph.VertexEnergy` (imported for `multiSplittingGraph` and `shadowGraph`) imports `ProductMatrix` whereas `GeneralizedCospectral` imports `BridgeSpectrum` — and both upstream modules declare `SimpleGraph.adjMatrix_sum` — non-cospectrality in Section 5 is stated directly as inequality of real adjacency characteristic polynomials `(G.adjMatrix ℝ).charpoly ≠ (H.adjMatrix ℝ).charpoly`.

Non-degeneracy hypotheses that are tacit in the source prose (such as nonempty vertex sets, $1 \le m$, $1 \le n$, $1 \le r, s$, and $G \neq \perp$ for non-cospectrality of graph operations) are stated explicitly in the Lean theorem signatures. The Conclusion paragraph (`order_and_hypo_modified.tex:989–990`) summarizes Sections 3–5 and introduces no new mathematical statements. The five compiled figures (`order1jpg.png`, `order2jpg.jpg`, `order3jpg.jpg`, `orderhypo1.jpg`, `orderhypo2.jpg`) were inspected and match the formalized superpath, join, shadow, and splitting graph definitions and examples.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2104_12082.lean`](Papers/arxiv_2104_12082/) | Root export barrel importing all eight submodules |
| [`Defs.lean`](Papers/arxiv_2104_12082/Defs.lean) | Paper-specific predicates (`IsOrderenergetic`, `AreEquienergetic`, `AreEquiorderenergetic`, `AreEquihypoenergetic`), `splittingFactorMatrix`, `reindex_adjMatrix_multiSplittingGraph` (on `SimpleGraph.multiSplittingGraph`), `connected_shadowGraph` (on `SimpleGraph.shadowGraph`), `iterDuplicateGraph`, `superpathGraph`, `symmSuperpathGraph`, orders, degrees, and connectedness |
| [`KroneckerAndJoin.lean`](Papers/arxiv_2104_12082/KroneckerAndJoin.lean) | Real Hermitian Kronecker spectra, `energy_tensorProd` (Lemma 2.1), `energy_sum`, `charpoly_adjMatrix_join_of_regular` (Proposition 2.2), `eval_charpoly_adjMatrix_join_of_regular`, `energy_multiSplittingGraph` (Proposition 2.3), `energy_shadowGraph` (Lemma 2.2), `charpoly_bipartiteDoubleCover`, `energy_bipartiteDoubleCover` (Def 2.6 Note 1) |
| [`Hypoenergetic.lean`](Papers/arxiv_2104_12082/Hypoenergetic.lean) | Section 1 (`K_{p,p}`, Gutman 2007 regular remark), Section 4 Propositions 4.1–4.4, Examples 4.1–4.2, Remark 4.1, Theorem 4.1, Remark 4.2 repairs & `(1, 2)`/`(9, 6)` boundary counterexamples, Corollary 4.2 |
| [`Equienergetic.lean`](Papers/arxiv_2104_12082/Equienergetic.lean) | Section 5 Propositions 5.1–5.6 and non-cospectrality via spectral-radius separation |
| [`Orderenergetic.lean`](Papers/arxiv_2104_12082/Orderenergetic.lean) | Section 3 disjoint unions, Theorem 3.1, Remark 3.1, Theorem 3.2, Examples 3.1–3.2, Theorem 3.3 |
| [`SuperpathQuotient.lean`](Papers/arxiv_2104_12082/SuperpathQuotient.lean) | Equitable-partition orthonormal quotient matrix `superpathQuotMatrix` and characteristic polynomial factorization for `symmSuperpathGraph` |
| [`Superpaths.lean`](Papers/arxiv_2104_12082/Superpaths.lean) | Pascal similarity reduction, Theorem 3.4 (`charpoly_symmSuperpathGraph`, `isIntegral_symmSuperpathGraph`), Corollaries 3.5–3.6, Section 5 `SP(2, 1, 1, 2)` witness |
| [`Counterexamples.lean`](Papers/arxiv_2104_12082/Counterexamples.lean) | Disproofs and non-vacuity witnesses for Section 3 Observation 1 and Observation 2 |

## Source Correspondence

| Source Reference (`order_and_hypo_modified.tex`) | Lean 4 Declaration(s) |
|:--- |:--- |
| Sec 1: Orderenergetic, hypoenergetic, hyperenergetic, integral, equienergetic | `IsOrderenergetic`, `SimpleGraph.IsHypoenergetic`, `SimpleGraph.IsHyperenergetic`, `SimpleGraph.IsIntegral`, `AreEquienergetic` |
| Sec 1: $spec(K_{p,p})$ and $\varepsilon(K_{p,p}) = 2p$ | `charpoly_adjMatrix_completeBipartiteGraph_self`, `isOrderenergetic_completeBipartiteGraph_self` |
| Sec 1: Gutman (2007) regular non-hypoenergetic remark | `not_isHypoenergetic_of_isRegularOfDegree` |
| Sec 2, Def 2.1–2.2 & Prop 2.1 | `SimpleGraph.tensorProd`, `Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul` (imported) |
| Sec 2, Lemma 2.1 | `energy_tensorProd` |
| Sec 2, Def 2.3 & Prop 2.2 | `SimpleGraph.join`, `charpoly_adjMatrix_join_of_regular`, `eval_charpoly_adjMatrix_join_of_regular` |
| Sec 2, Def 2.4 & Prop 2.3 ($spl_m(G)$) | `SimpleGraph.multiSplittingGraph` (imported), `splittingFactorMatrix`, `reindex_adjMatrix_multiSplittingGraph`, `energy_multiSplittingGraph` |
| Sec 2, Def 2.5 & Lemma 2.2 ($D_m(G)$) | `SimpleGraph.shadowGraph` & `SimpleGraph.adjMatrix_shadowGraph` (imported), `connected_shadowGraph`, `energy_shadowGraph` |
| Sec 2, Def 2.6 & Note 1 ($D(G)$, $D^m(G)$) | `SimpleGraph.bipartiteDoubleCover`, `iterDuplicateGraph`, `charpoly_bipartiteDoubleCover`, `energy_bipartiteDoubleCover` |
| Sec 3: $G \cup H$ & $K_{p,p} \cup mK_2$ | `IsOrderenergetic.sum`, `iteratedMatchingGraph`, `isOrderenergetic_completeBipartite_sum_iteratedMatching`, `not_connected_completeBipartite_sum_iteratedMatching` |
| Sec 3, Theorem 3.1 | `connected_and_isOrderenergetic_shadowGraph` |
| Sec 3, Remark 3.1 | `isOrderenergetic_shadowGraph_bipartiteDoubleCover` |
| Sec 3, Theorem 3.2 | `charpoly_adjMatrix_join_bot_of_regular`, `isOrderenergetic_join_bot_iff` |
| Sec 3, Example 3.1 ($C_4 \vee \overline{K_{12}}$) | `charpoly_adjMatrix_cycleGraph_four_join_bot_twelve`, `isOrderenergetic_cycleGraph_four_join_bot_twelve` |
| Sec 3, Example 3.2 ($K_2 \vee \overline{K_6}$, `order3jpg.jpg`) | `charpoly_adjMatrix_top_two_join_bot_six`, `isOrderenergetic_top_two_join_bot_six` |
| Sec 3, Theorem 3.3 | `IsOrderenergetic.multiSplittingGraph_two` |
| Sec 3: Superpaths (`order1jpg.png`), $\Delta = 2m - 1$ | `superpathGraph`, `symmSuperpathGraph`, `card_symmSuperpath_vertex`, `maxDegree_symmSuperpathGraph`, `connected_symmSuperpathGraph` |
| Sec 3, Theorem 3.4 | `charpoly_symmSuperpathGraph`, `isIntegral_symmSuperpathGraph` |
| Sec 3, Corollary 3.5 & Corollary 3.6 | `energy_symmSuperpathGraph`, `isOrderenergetic_symmSuperpathGraph` |
| Sec 3, Observation 1 (refuted) | `not_symmSuperpathGraph_min_maxDegree_of_orderenergetic`, `observation1_hypotheses_nonvacuous` |
| Sec 3, Observation 2 (refuted) | `not_forall_orderenergetic_isIntegral`, `observation2_hypotheses_nonvacuous` |
| Sec 4, Proposition 4.1 & Proposition 4.2 | `isHypoenergetic_tensorProd`, `IsOrderenergetic.tensorProd_hypoenergetic` |
| Sec 4, Example 4.1 ($K_{p,p} \times K_{1,3}$) | `energy_completeBipartiteGraph_tensorProd_star_three`, `isHypoenergetic_completeBipartite_tensorProd_star_three` |
| Sec 4, Proposition 4.3 & Example 4.2 & Remark 4.1 | `isHypoenergetic_shadowGraph`, `isHypoenergetic_shadowGraph_completeBipartite`, `isHypoenergetic_shadowGraph_bipartiteDoubleCover` |
| Sec 4, Proposition 4.4 | `isHypoenergetic_multiSplittingGraph` |
| Sec 4, Theorem 4.1 | `isHypoenergetic_completeBipartite_one_tensorProd_top` |
| Sec 4, Remark 4.2 (repairs & boundary counterexamples) | `not_isHypoenergetic_top_fin`, `isHypoenergetic_completeBipartite_one_tensorProd_top_of_lt`, `energy_le_card_completeBipartite_one_tensorProd_top_of_le_floor`, `not_isHypoenergetic_completeBipartite_one_tensorProd_top_one_two`, `not_isHypoenergetic_completeBipartite_one_tensorProd_top_nine_six` |
| Sec 4, Corollary 4.2 | `isHypoenergetic_completeBipartite_one_tensorProd_of_not_isHyperenergetic` |
| Sec 5, Proposition 5.1 | `charpoly_shadowGraph_bipartiteDoubleCover_ne_shadowGraph_two_mul`, `areEquienergetic_shadowGraph_bipartiteDoubleCover_shadowGraph_two_mul` |
| Sec 5, Proposition 5.2 | `energy_iterDuplicateGraph` |
| Sec 5, Proposition 5.3 & Proposition 5.4 | `charpoly_iterDuplicateGraph_ne_shadowGraph_two_pow`, `areEquienergetic_iterDuplicateGraph_shadowGraph_two_pow`, `isIntegral_iterDuplicateGraph_iff` |
| Sec 5, Proposition 5.5 & $SP(2,1,1,2)$ witness (`order2jpg.jpg`, `orderhypo1.jpg`, `orderhypo2.jpg`) | `charpoly_multiSplittingGraph_two_ne_shadowGraph_three`, `areEquiorderenergetic_multiSplittingGraph_two_shadowGraph_three`, `areEquiorderenergetic_symmSuperpathTwo` |
| Sec 5, Proposition 5.6 | `areEquihypoenergetic_multiSplittingGraph_two_shadowGraph_three` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2104_12082
lake exe axioms --module Papers.arxiv_2104_12082
```
