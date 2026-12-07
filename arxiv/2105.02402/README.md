# Formalization of *Characterization of Collective Behaviors for Directed Signed Networks* (`arXiv:2105.02402v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and figure/matrix mismatches observed while formalizing Wen Du, Deyuan Meng, and Mingjun Du, *"Characterization of Collective Behaviors for Directed Signed Networks"* (`arXiv:2105.02402v1`, `duwen-v11.tex`, `Network_new.PNG`, `state_evolution_1115.png`). Every counterexample below satisfies all standing assumptions of the paper and is mechanically checked in Lean 4 under standard Lean axioms.

### 1. Converse of Lemma 2 on Disconnected Digraphs (`duwen-v11.tex`, lines 231–237)

- **Source statement**: Lemma 2 asserts for an arbitrary signed digraph $\mathcal{G}$ that (1) $\mathcal{G}$ is structurally balanced if and only if all nodes are structurally balanced nodes, and (2) $\mathcal{G}$ is structurally unbalanced if and only if at least one node is a structurally unbalanced node.
- **Note**: The forward direction of (1) (and backward direction of (2)) holds unconditionally (`SignedDigraph.IsStructurallyBalanced.isStructurallyBalancedNode` in `Preliminaries.lean`), but the converse fails when $\mathcal{G}$ is not quasi-strongly connected.
- **Formal witness**: `lemma2Counterexample` (`Preliminaries.lean`) is the 4-node loopless signed digraph with edges $0 \to 2$ ($+1$), $1 \to 2$ ($+1$), $0 \to 3$ ($+1$), and $1 \to 3$ ($-1$). Its closed ancestor subgraphs $\hat{\mathcal{G}}_0^o = \{0\}$, $\hat{\mathcal{G}}_1^o = \{1\}$, $\hat{\mathcal{G}}_2^o = \{0,1,2\}$, and $\hat{\mathcal{G}}_3^o = \{0,1,3\}$ are all structurally balanced (acyclic), yet the undirected cycle $0 - 2 - 1 - 3 - 0$ has product $-1$, so the full digraph is structurally unbalanced (`lemma2Counterexample_all_nodes_balanced_yet_unbalanced`).
- **Formalization**: When $\mathcal{G}$ is quasi-strongly connected, the full equivalence of Lemma 2 holds (`IsQuasiStronglyConnected.isStructurallyBalanced_iff_forall_isStructurallyBalancedNode` and `IsQuasiStronglyConnected.isStructurallyUnbalanced_iff_exists_isStructurallyUnbalancedNode` in `RightEigenvector.lean`).

### 2. Omitted Sign Factors in the Left Zero-Eigenvector Expression (`duwen-v11.tex`, line 303)

- **Source statement**: Line 303 writes the rooted block of the left zero-eigenvector of $L$ as $\eta_{\mathrm{r}} = [\det(L_{11}), \det(L_{22}), \dots, \det(L_{mm})]^\top$ without sign factors $\sigma_i \in \{-1, 1\}$ (whereas eq. (12) on line 441 includes $\sigma_i \det(L_{ii})$).
- **Note**: For balanced signed digraphs with negative edge weights, the signs $\sigma_i$ from the balancing gauge transformation $D_m \in \mathcal{D}_m$ are required for $\eta^\top L = 0$.
- **Formal witness**: On `balancedCycle2` (`0 → 1 (-1)`, `1 → 0 (-1)` in `SimulationExample.lean`), the unsigned principal-minor vector `![1, 1]` satisfies `![1, 1] ᵥ* L = ![2, 2] ≠ 0`, whereas the signed vector `IsStronglyConnected.leftZeroVec balancedCycle2 ![1, -1] = ![1, -1]` satisfies `η ᵥ* L = 0` (`balancedCycle2_unsigned_leftVec_ne_zero`).

### 3. Rooted-Node Count Typo in Theorem 2 (`duwen-v11.tex`, line 434)

- **Source statement**: Theorem 2 opens with *"a quasi-strongly connected signed digraph $\mathcal{G}$ with $n$ rooted nodes"*.
- **Note**: Eq. (1) and the explicit convergence formula eq. (12) (lines 441–449) partition $\mathcal{G}$ into $m$ rooted nodes ($1 \le m \le n$) and $n - m$ non-rooted nodes.
- **Formal treatment**: Formalized with $m \le n$ rooted nodes under `G.IsStandardRootedSplit m hm` (`theorem2_eq12` and `theorem2` in `CollectiveBehaviors.lean`).

### 4. Necessity Directions in Theorem 4(1) and Theorem 5(1) (`duwen-v11.tex`, lines 485–486, 535)

- **Source statement**:
  - Theorem 4(1) asserts that for a quasi-strongly connected signed digraph, system (6) reaches interval bipartite consensus iff $\det(L) = 0$, and reaches bipartite consensus iff $\det(L) = 0$ and $|\xi_1| = \dots = |\xi_n| = 1$.
  - Theorem 5(1) asserts that for an arbitrary signed digraph, system (6) reaches bipartite containment tracking iff at least one node is a structurally balanced node.
  - Note also that Section V labels the sole corollary on line 508 `Corollary 2` with no preceding `Corollary 1`.
- **Note**: Under Section III's definitions (lines 273–288), a state-stable system ($\theta_i = 0$ for all $i$ and all initial states $x(0)$) satisfies $|\theta_i| = |\theta_j| = 0$, $\theta_i \in \{-\overline{\theta}, \overline{\theta}\} = \{0\}$ ($\overline{\theta} = 0$), and $\theta_i = 0 \in \bigcup_{v_j \in \mathcal{L}} [-|\theta_j|, |\theta_j|]$ (`ReachesStateStability.reachesBipartiteConsensus`, `ReachesStateStability.reachesIntervalBipartiteConsensus`, and `ReachesStateStability.reachesBipartiteContainmentTracking` in `CollectiveBehaviors.lean`). Thus state stability implies all three collective behaviors, giving a counterexample to the literal "only if" directions whenever the system is state stable.
- **Formal witness**: `negCycle2` (`0 → 1 (+1)`, `1 → 0 (-1)` in `SimulationExample.lean`) is strongly (hence quasi-strongly) connected, has $\det(L) = 2 \neq 0$, and has all nodes structurally unbalanced, yet reaches state stability and therefore also satisfies bipartite consensus, interval bipartite consensus, and bipartite containment tracking (`negCycle2_counterexample_theorem4_and_theorem5`).
- **Formalization**: The sufficiency directions of Theorem 4(1) and Theorem 5(1), together with the verbatim state-stability equivalences (`theorem4_part2` and `theorem5_part2`), are proved as stated; sharp necessity criteria are formalized by adding `¬ G.ReachesStateStability` (`theorem4_part1_sharp` and `theorem5_part1_sharp`).

### 5. Non-QSC Block-Diagonal Reduction in Theorem 5 Proof (`duwen-v11.tex`, lines 517–528, eq. (13))

- **Source statement**: Immediately preceding Theorem 5, the proof claims that an arbitrary non-QSC signed digraph can be decomposed into $k \ge 2$ QSC subgraphs with no cross-coupling, yielding a block-diagonal Laplacian (eq. (13)).
- **Note**: Connected signed digraphs having multiple mutually unreachable leader components cannot be decomposed into disconnected QSC blocks.
- **Formal witness**: `containmentWitnessDigraph` (`0 → 2 (+1)`, `1 → 2 (+1)` in `SemisimpleProjection.lean`) is neither quasi-strongly connected nor partitionable into two nonempty subsets $S$ and $S^c$ with zero cross-coupling (`containmentWitnessDigraph_no_disconnected_split` in `SimulationExample.lean`). Likewise, `exampleDigraph` has three separate leader components feeding a shared follower subnetwork.
- **Formalization**: Theorem 5 (`theorem5_reachesBipartiteContainmentTracking`, `theorem5_part2`, `theorem5_part1_sharp`) is proved unconditionally for arbitrary finite signed digraphs by quotienting `G.leaderSet` into source strongly connected components (`LeaderComp`) and lifting the block-diagonal leader projector across the follower subsystem via `IsZeroSpectralProjector.fromBlocks_lower` (`exists_isZeroSpectralProjector` in `CollectiveBehaviors.lean`).

### 6. Example 1 Connectivity Claim and Figure 1 Discrepancies (`duwen-v11.tex`, lines 584–613; `Network_new.PNG`)

- **Source statement**: Line 586 states that $\mathcal{G}_a$ in Fig. 1 (`Network_new.PNG`) contains a spanning tree, and line 608 invokes Theorem 1 to obtain $\xi^a$.
- **Discrepancies**:
  1. Neither Fig. 1 (`Network_new.PNG`) nor the Laplacian matrix $L_a$ (lines 590–605) has a spanning tree: the leader set of `exampleDigraph` is `{0, 3, 4, 5, 9}` ($v_1, v_4, v_5, v_6, v_{10}$), partitioned into three mutually unreachable leader components `{0, 4, 5}`, `{3}`, and `{9}` (`exampleDigraph_isLeader_iff`), so `exampleDigraph` is not quasi-strongly connected (`exampleDigraph_not_isQuasiStronglyConnected`). Consequently, $\xi^a$ spans only one direction of the 3-dimensional zero kernel of $L_a$, and the exact asymptotic convergence to `exampleLimit` (matching `state_evolution_1115.png`) follows from Theorem 5 rather than Theorem 1/Theorem 2 (`exampleDigraph_tendsto_limit`).
  2. Fig. 1 (`Network_new.PNG`) omits the directed edge $(v_3, v_7)$ ($l_{7,3} = -1$, $a_{7,3} = 1$, line 597) and omits the weight label `2` on $(v_1, v_6)$ ($l_{6,1} = -2$, $a_{6,1} = 2$, line 596). The formalization uses the matrix $L_a$, whose trajectory converges to `exampleLimit` in exact agreement with the plotted steady states in Fig. 2 (`state_evolution_1115.png`).

## Source & Attribution

- **Title**: *Characterization of Collective Behaviors for Directed Signed Networks*
- **Author(s)**: Wen Du, Deyuan Meng, Mingjun Du
- **Copyright**: Copyright © 2021 Wen Du, Deyuan Meng, Mingjun Du (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02402 (`arXiv:2105.02402v1`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, remarks, and the Section VI numerical example from `arXiv:2105.02402v1` (`duwen-v11.tex`, `Network_new.PNG`, `state_evolution_1115.png`) are formalized inside `namespace Papers.arxiv_2105_02402` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Several statements in the source manuscript require side conditions or exclusion of trivial state stability (as documented with compiling counterexamples in `## Formalization Notes`):
- **Lemma 2** fails in the reverse direction on disconnected digraphs (`lemma2Counterexample`) and is proved cleanly under quasi-strong connectivity.
- **Left eigenvector expression (line 303)** requires the gauge-transformation sign factors $\sigma_i$ (`IsStronglyConnected.leftZeroVec`), demonstrated by `balancedCycle2_unsigned_leftVec_ne_zero`.
- **Theorems 4(1) and 5(1)** hold in the sufficiency direction verbatim, while necessity requires excluding `ReachesStateStability` (`theorem4_part1_sharp`, `theorem5_part1_sharp`; counterexample `negCycle2`).
- **Theorem 5** is proved without the non-general disconnected split of eq. (13) (`containmentWitnessDigraph_no_disconnected_split`), using leader strongly connected component quotients and lower-triangular follower lifting (`exists_isZeroSpectralProjector`).
- **Example 1** (`exampleDigraph`) is not quasi-strongly connected (`exampleDigraph_not_isQuasiStronglyConnected`); its exact limit `exampleLimit` (matching `state_evolution_1115.png`) follows from Theorem 5 (`exampleDigraph_tendsto_limit`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Section II-A/B, eq. (1), Def. 1, Lemma 2 (forward + counterexample) | `SignedDigraph`, `IsSignVector`, `gaugeTransforms`, `IsStructurallyBalanced`, `IsQuasiStronglyConnected`, `SatisfiesC1`/`C2`/`C3`, `IsStructurallyBalancedNode`, `lemma2Counterexample`, `IsLeader`, `IsStandardRootedSplit` |
| `SpectrumAndRightEigenvector.lean` | Section II-B & IV (directed Harary, rooted balance) | `IsStronglyConnected.isStructurallyBalanced_iff_forall_isPositiveCycle`, `IsStronglyConnected.signVector_eq_or_eq_neg`, `satisfiesC1_or_satisfiesC2_iff_induce_rootedSet`, `satisfiesC3_iff_isStructurallyUnbalanced_induce_rootedSet` |
| `SpectralDichotomy.lean` | Section II-B (Lemma 1), III (line 303), IV (`L_{nr} + B`) | `isHurwitzStable_neg_laplacianNr_add_inDegreeFromRoots`, `IsStronglyConnected.leftZeroVec`, `SatisfiesR1`, `SatisfiesR2`, `lemma1_dichotomy`, `lemma1_satisfiesR1_iff`, `lemma1_satisfiesR2_iff` |
| `SemisimpleProjection.lean` | Section III eqs. (4)–(7), Section V eqs. (13)–(16) | `controlInput`, `trajectory`, `IsSystemTrajectory`, `IsZeroSpectralProjector`, `rankOneSpectralProjector`, `isZeroSpectralProjector_rankOne`, `IsZeroSpectralProjector.fromBlocks_diag`, `IsZeroSpectralProjector.fromBlocks_lower` |
| `RightEigenvector.lean` | Section IV (Theorem 1, eqs. (8)–(9)), Section V (Theorem 3), amended Lemma 2 | `cramerPhi`, `splitRightEigenvector`, `theorem1_splitRightEigenvector`, `splitLeftEigenvector`, `isZeroSpectralProjector_split`, `theorem3_of_rightEigenvector`, `theorem3_splitRightEigenvector`, `IsQuasiStronglyConnected.exists_spectral_pair`, `IsQuasiStronglyConnected.isStructurallyBalanced_iff_forall_isStructurallyBalancedNode` |
| `CollectiveBehaviors.lean` | Section III (behaviors, eq. (7)), Section V (Theorems 2, 4, 5, Remark, Corollary 2) | `ReachesBipartiteConsensus`, `ReachesIntervalBipartiteConsensus`, `ReachesBipartiteContainmentTracking`, `ReachesStateStability`, `tendsto_trajectory_eq7`, `theorem2_eq12`, `theorem2`, `isNonnegUnsigned_reachesConsensus`, `theorem4_part1_sharp`, `theorem4_part2`, `corollary2`, `exists_isZeroSpectralProjector`, `theorem5_reachesBipartiteContainmentTracking`, `theorem5_part2`, `theorem5_part1_sharp` |
| `SimulationExample.lean` | Section VI (Example 1, `Network_new.PNG`, `state_evolution_1115.png`) & formalization notes witnesses | `exampleDigraph`, `exampleInit`, `exampleRightVec`, `exampleLimit`, `exampleDigraph_isLeader_iff`, `exampleDigraph_not_isQuasiStronglyConnected`, `exampleDigraph_isStructurallyBalancedNode_iff`, `exampleDigraph_tendsto_limit`, `negCycle2_counterexample_theorem4_and_theorem5`, `balancedCycle2_unsigned_leftVec_ne_zero`, `containmentWitnessDigraph_no_disconnected_split` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2105_02402'
```
