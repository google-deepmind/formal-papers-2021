# Parameterizing the Permanent: Hardness for $K_8$-Minor-Free Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Radu Curticapean** and **Mingji Xia**, *"Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs"* (`arXiv:2108.12879`).

## Source & Attribution

- **Title**: *Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs*
- **Author(s)**: Radu Curticapean, Mingji Xia
- **Copyright**: Copyright © 2021 Radu Curticapean, Mingji Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12879 (`arXiv:2108.12879v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results (1:1 Correspondence with `per-hadw.tex`)

All declarations live in `namespace Papers.arxiv_2108_12879` and are publicly exported through `Papers/arxiv_2108_12879.lean`.

| Paper Item (`per-hadw.tex`) | Lean 4 Declaration | Module |
|---|---|---|
| **Theorem 1** (`thm: main-thm`): `#PerfMatch` is `#P`-hard in $K_8$-minor-free graphs | `thm_main` | `Main.lean` |
| **Theorem 2** (`thm:Counting-perfect-matchings`): `#PerfMatch` is `#P`-hard in 3-regular graphs | `thm_countingPerfectMatchings_threeRegular_metric`, `thm_countingPerfectMatchings_threeRegular` | `ThreeRegular.lean` |
| **Lemma 3** (`lem: sign-crossing`): Sign-crossing gadget removes a crossing while preserving `#PerfMatch` | `lemma_signCrossing` | `SignCrossing.lean` |
| **Corollary 4** (`cor: multiple-crossings`): Simultaneous removal of crossings by sign-crossing gadgets | `corollary_multipleCrossings` | `SignCrossing.lean` |
| **Definition 5** (`def:minor-model`): Minor model, minor relation, and Hadwiger number $\eta(G)$ | `IsMinorModel`, `IsMinor`, `hadwiger` | `Defs.lean` |
| **Definition 6** (`def: planar-blowup`): Outer-face plane graph, blowup, and ring blowup | `IsOuterPlaneGraph`, `BlowupVert`, `blowupGraph`, `IsRingBlowup` | `Defs.lean` |
| **Definition 7 & Fact 8** (`fact: clique-sum`): Clique-sum and $\eta(G \oplus_S G') = \max(\eta(G), \eta(G'))$ | `IsCliqueSum`, `fact_cliqueSum_hadwigerNum` | `Defs.lean` |
| **Lemma 9** (`lem: ringblow`): Poly-time reduction to `±1`-weighted ring blowups (no `-1` edge at blowup vertices) | `lemma_ringBlowup_general`, `lemma_ringBlowup` | `RingBlowupReduction.lean` |
| **Lemma 10** (`lem: remove weights`): Poly-time counting Turing reduction removing `-1` weights via diamond chains and polynomial interpolation | `lemma_removeWeights_int`, `lemma_removeWeights` | `WeightRemoval.lean` |
| **Theorem 11** (`thm: hard-blowups`): `#PerfMatch` is `#P`-hard in unweighted ring blowups | `thm_hardBlowups` | `Main.lean` |
| **Definition 12**: Simple ring and simple ring blowup | `IsSimpleRing`, `IsSimpleRingBlowup` | `Defs.lean` |
| **Lemma 13** (`lem: make-simple`): Every ring blowup $G$ has a simple ring blowup $Q$ with $\eta(G) \le \eta(Q)$ | `lemma_makeSimple` | `SimpleRing.lean` |
| **Definition 14** (Complications): Type A / Type B complications and triangulated simple rings | `HasTypeAComplication`, `HasTypeBComplication`, `IsComplicationFree`, `IsTriangulatedSimpleRing` | `SimpleRing.lean` |
| **Lemma 15** (`lem: reduce-complication`): Reduction to triangulated complication-free simple rings | `lemma_reduceComplication` | `HadwigerBound.lean` |
| **Lemma 16** (`lem: complication-free`): Blowup of any triangulated complication-free simple ring has $\eta(Z) \le 7$ | `lemma_complicationFree` | `SimpleRing.lean` |
| **Hadwiger bound corollary**: Every ring blowup has $\eta(G) \le 7$ and excludes $K_8$ as a minor | `simpleRingBlowup_hadwigerNum_le_seven`, `ringBlowup_hadwigerNum_le_seven`, `ringBlowup_not_isMinor_K8` | `HadwigerBound.lean` |

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `Complex`, `Polynomial` / Lagrange interpolation, `Equiv.Perm`, finite combinatorics.
- **CslibFrontier**: `#P` and metric reductions (`CslibFrontier.Computability.Complexity.Classes.SharpP.Metric`), Valiant's `#P`-completeness of bipartite perfect matchings (`CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant`), counting Turing reductions and batch bit-oracle combinators (`CslibFrontier.Computability.Complexity.Reduction.CountingTuring`), and polynomial-time multi-tape Turing machine combinators (`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*`).
- **PaperLib**: Minor models and Hadwiger number (`PaperLib.Combinatorics.SimpleGraph.Minor`), planar drawings, Kuratowski/Wagner planarity, and combinatorial maps (`PaperLib.Topology.JordanCurve.PlanarGraph.*`).

## Module Structure

- `Defs.lean`: Core definitions (`perfMatchCount`, `perfMatchWeighted`, `IsOuterPlaneGraph`, `blowupGraph`, `IsRingBlowup`, `IsSimpleRing`, `IsCliqueSum`, `fact_cliqueSum_hadwigerNum`, and dense table encodings).
- `HalfPlane.lean`: Half-plane straight-line drawings yield `IsOuterPlaneGraph` (`isOuterPlaneGraph_of_halfPlane_drawing`).
- `Caterpillar.lean`, `FanGadget.lean`, `ThreeRegular.lean`: Degree-reduction gadgets and Dagum–Luby's `#P`-hardness of `#PerfMatch` on 3-regular graphs (Theorem 2).
- `SignCrossing.lean`: Exact weighted perfect-matching signature of the 6-vertex sign-crossing gadget (Lemma 3 and Corollary 4).
- `GridLayout.lean`: Simultaneous crossing replacement (`replaceCrossingsGraph`, `signCrossingPos`) and geometric separation lemmas.
- `RingBlowupLayout.lean`, `RingBlowupTable.lean`, `RingBlowupGeom.lean`, `RingBlowupCount.lean`: Polynomial-time chimney grid construction `ringBlowupTable` and exact `#PerfMatch` preservation.
- `RingBlowupPoints.lean`, `RingBlowupPlanar.lean`, `RingBlowupVert.lean`, `RingBlowupClassify.lean`, `RingBlowupDrawing.lean`, `RingBlowupReduction.lean`: Straight-line half-plane planarity of the chimney reduct `rbReductGraph A`, blowup embedding, and Lemma 9.
- `DiamondChains.lean`, `WeightRemoval.lean`: Diamond-chain weight replacement (`k`-edge parallel chains), Lagrange interpolation recovery, and Lemma 10.
- `WheelPlanarity.lean`, `SimpleRing.lean`, `MaximalSimpleRing.lean`, `HadwigerBound.lean`: Wheel-extension planarity, clique-sum reduction to simple rings (Lemma 13), edge-maximal triangulations, complication elimination and base-case bound (Lemmas 15–16), and the $K_8$-minor-freeness bound.
- `Main.lean`: Assembly of Theorem 11 (`thm_hardBlowups`) and Theorem 1 (`thm_main`).
