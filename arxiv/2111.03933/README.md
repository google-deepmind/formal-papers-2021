# On Asymptotic Packing of Geometric Graphs (`arXiv:2111.03933v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, *On Asymptotic Packing of Geometric Graphs* (`arXiv:2111.03933v1`).

## Source & Attribution

- **Title**: *On Asymptotic Packing of Geometric Graphs*
- **Author(s)**: Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, Alexandra Wesolek
- **Copyright**: Copyright © 2021 Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, Alexandra Wesolek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03933 (`arXiv:2111.03933v1`); Discrete Applied Math. Volume 322, 15 December 2022, Pages 142-152
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Open questions posed as conjectures in the paper (**Conjecture 2** in Section 1.1 / Section 5 and **Conjecture 10** in Section 4.4) are formalized as named `Prop` definitions (`Papers.arxiv_2111_03933.Conjecture1` and `Papers.arxiv_2111_03933.Conjecture2`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| §1–§1.1 Geometric drawings $\mathcal{P}(G)$, convex drawings $\mathcal{P}^*(G)$, geometric packability | `GeometricGraph.lean`, `GeometricPacking.lean` | `GeometricGraph`, `GeometricGraph.IsPlane`, `GeometricGraph.Congruent`, `planeDrawings`, `planeConvexDrawings`, `IsGeometricPackable` |
| §1.1 Convex geometric graphs (CGGs), convex isomorphism, convex packability | `ConvexGraph.lean`, `ConvexPacking.lean` | `cyclicLen`, `CyclicCrosses`, `IsPlaneCGG`, `AreConvexIso`, `CGGCopy`, `IsConvexPackable` |
| §1.1 Theorem 1 (`thm:GeometricGraphs`) & Conjecture 2 (`Conjecture1`) | `MainGeometricTheorems.lean` | `geometric_graphs_packable_classification`, `geometric_graphs_packable_positive`, `Conjecture1` |
| §1.1 & §3 Theorem 3 (`thm:ConvexGeometricGraphs`) | `ThreeArmDrawing.lean`, `ConvexDrawingsTheorem.lean` | `threeArmPos`, `inGeneralPosition_threeArmPos`, `not_inStrictlyConvexPosition_of_three_arms`, `convex_geometric_graphs_packable_iff` |
| §1.1 & §4.3 Theorem 4 (`thm:CyclesWithChords`) | `CyclesWithChords.lean` | `cycles_with_chords_convex_packable_iff` |
| §2.1 Lemma 5 (`lem:notpackability`) | `Nonpackability.lean` | `exists_weight_of_isConvexPackable` |
| §2.2 Proposition 6 (`prop:MaximalConvexSet`) & Proposition 7 (`prop:Theta5`) | `Nonpackability.lean`, `PlanarCGGClassification.lean` | `IsConvexEdgeSet`, `not_isConvexPackable_of_card_sq_gt`, `theta5`, `not_isConvexPackable_theta5`, `plane_hamiltonian_cgg_classification` |
| §3 (`sec:geometric`) Geometric packability of $\mathcal{P}(C_3)$, $\mathcal{P}(C_4)$, $\mathcal{P}(\Theta_1)$ | `PlanarCyclePackings.lean`, `PlanarTheta1Packing.lean` | `isGeometricPackable_planeDrawings_C3`, `isGeometricPackable_planeDrawings_C4`, `isGeometricPackable_planeDrawings_theta1` |
| §4 Definition 1 (`def:length_sequence`) & §4.1 Lemma 8 (`lem:StronglyPackable`), Lemma 9 (`lem:reflection`) | `StrongPackingCore.lean`, `StrongPacking.lean` | `IsStronglyPackable`, `IsStronglyPackable.isConvexPackable`, `reflectAlongEdge`, `IsStronglyPackable.reflectAlongEdge`, `unguardedReflectionCounterexample` |
| §4.2–§4.3 Strong packability of $C_4, \Theta_1, \Theta_2, \Theta_3, \Theta_4$ and convex packability of $C_3$ | `StrongPackingCore.lean`, `CyclesWithChords.lean` | `isStronglyPackable_convexCycle_four`, `isStronglyPackable_theta1`, `isStronglyPackable_theta2`, `isStronglyPackable_theta3`, `isStronglyPackable_theta4`, `isConvexPackable_convexCycle_three` |
| §4.4 (`sec:Paths`) Plane paths, $f(k) \le 2\sqrt{k}$, $f(k) \ge (1 - o(1))\sqrt{2k}$, Conjecture 10 (`Conjecture2`), Theorem 11 (`thm:CaterpillarWithLegsAtEndpoints`), Theorem 12 (`thm:Caterpillar`) | `Caterpillars.lean`, `CaterpillarGeneralPacking.lean`, `CaterpillarEndpointPacking.lean` | `IsPlanePath`, `extremalEdges`, `maxPackableExtremalEdges`, `maxPackableExtremalEdges_le_two_sqrt`, `maxPackableExtremalEdges_ge_sqrt_two_mul`, `exists_planePath_of_endpointFan`, `Conjecture2`, `caterpillarGraph`, `isStronglyPackable_caterpillar_endpoints`, `isStronglyPackable_caterpillar` |

## Formalization Notes

### 1. Missing Non-Crossing Condition in Lemma 9 (`lem:reflection`)

- **Source Location**: `On_Asymptotic_Packing_of_Geometric_Graphs.tex`, Section 4.1 (*Strong Packability and Reflection*), Lemma 9 (``, lines 827–852 of `arXiv:2111.03933v1`).
- **Discrepancy**: In `arXiv:2111.03933v1`, the reflection $\tilde{G}$ of a convex geometric graph (CGG) $G$ on $\{v_0, \dots, v_{m-1}\}$ along $\{v_0, v_t\}$ is defined for any $G$ and $t$, and Lemma 9 states unconditionally:
  > *If a CGG $G$ is strongly packable, then so is each of its reflections.*

  In the proof, given a copy $H$ of $G$ in $\mathcal{K}_{n'}$ with length set $L_H = A$, the authors form $\tilde{H}$ by reflecting $H$ along the image of $\{v_0, v_t\}$ and assert $L_{\tilde{H}} = L_H$. This equality holds **only when $\{v_0, v_t\}$ is not crossed by any edge of $G$** (which is satisfied in the paper's intended applications to plane CGGs such as plane paths in Section 4.4). If $G$ contains an edge $\{v_a, v_b\}$ crossing $\{v_0, v_t\}$ (with $0 < a < t < b$), reflecting $\{v_0, \dots, v_t\}$ reverses $v_a \mapsto v_{t-a}$ while leaving $v_b$ fixed, changing the cyclic length of $\{v_a, v_b\}$ in $\mathcal{K}_{n'}$.
- **Counterexample (`Papers/arxiv_2111_03933/StrongPacking.lean`)**:
  - `unguardedReflectionCounterexample : SimpleGraph (Fin 6)` is the 6-vertex, 8-edge CGG on `{0, 1, 2, 3, 4, 5}` with edges `{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 2}, {1, 3}, {1, 4}` (where `{1, 3}` and `{1, 4}` cross `{0, 2}`).
  - `isStronglyPackable_unguardedReflectionCounterexample` proves that `unguardedReflectionCounterexample` is strongly packable (via `n / 16 - 1` copies per `n` whose edge-length sets partition `{1, ..., 8(n/16) - 2}`).
  - Reflecting along `{0, 2}` (`reflectAlongEdge unguardedReflectionCounterexample 2`) drops the two crossing chords `{1, 3}` and `{1, 4}`, producing the 6-vertex, 6-edge CGG with edges `{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 2}`, whose 5 extremal edges `{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}` form a convex edge set with $5^2 = 25 > 24 = 4 \cdot 6$; hence it is not convex-packable by Proposition 6 and therefore not strongly packable (`not_isStronglyPackable_reflectAlongEdge_counterexample`).
- **Repaired Statement (`Papers/arxiv_2111_03933/StrongPackingCore.lean`)**:
  - `IsStronglyPackable.reflectAlongEdge` takes `t : Fin m` together with the non-crossing hypothesis `(hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v)` (no edge of $G$ crosses $\{v_0, v_t\}$), under which reflecting any CGG copy $H$ preserves every edge length ($L_{\tilde{H}} = L_H$) and strong packability is preserved.
