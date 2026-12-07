# Formalization of arXiv:2112.03605

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of **Raymond Devillers** and **Ronny Tredup**,
*Some Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues*
(`arXiv:2112.03605`).

All definitions, lemmas, theorems, examples, and remarks in `main.tex`
(Sections 2–7) are formalized and proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero megatheorems, and zero
conjecture axioms.

## Source & Attribution

- **Title**: *Some Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues*
- **Author(s)**: Raymond Devillers, Ronny Tredup
- **Copyright**: Copyright © 2021 Raymond Devillers, Ronny Tredup (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.03605 (`arXiv:2112.03605v4`); arXiv:2112.03605
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2112_03605` and are re-exported by
[`Papers/arxiv_2112_03605.lean`](Papers/arxiv_2112_03605/).

| Module | Role |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2112_03605/Defs.lean) | Section 2: `DetLTS` (bridged to `Cslib.LTS`), simulations, edge/event/state removals, `PetriNet`, `Region`, `synthesizedNet`, SSP/ESSP, Lemma 1, Lemma 2(1–3), Remark 1, Examples 1–4. |
| [`EllipsoidGeom.lean`](Papers/arxiv_2112_03605/EllipsoidGeom.lean) | Positive-definite ellipsoid geometry, volume decay, and Cramer/Hadamard rational vertex bounds for Khachiyan's ellipsoid method. |
| [`EllipsoidAlg.lean`](Papers/arxiv_2112_03605/EllipsoidAlg.lean) | Bounded-precision rational ellipsoid iteration, bit-length control, and polynomial-time computability. |
| [`EllipsoidLP.lean`](Papers/arxiv_2112_03605/EllipsoidLP.lean) | Self-contained polynomial-time rational LP feasibility decider and exact rational witness extractor. |
| [`FinLTS.lean`](Papers/arxiv_2112_03605/FinLTS.lean) | Encodable finite deterministic LTSs (`FinLTS`, `encFinLTS`), well-formedness, reachability, and polynomial-time validity deciders. |
| [`SynthesisPoly.lean`](Papers/arxiv_2112_03605/SynthesisPoly.lean) | Lemma 2(4): polynomial-time deciders (`SSPProblem_mem_P`, `ESSPProblem_mem_P`, `RealizationProblem_mem_P`) and exact `ℕ`-valued region witness synthesizers. |
| [`RemovalCheck.lean`](Papers/arxiv_2112_03605/RemovalCheck.lean) | Unified `RemovalProblem mod impl`, Petri-net semantic bridge, exact polynomial-time subset verifiers, and `RemovalProblem_mem_NP` for all 9 problems. |
| [`HittingSet.lean`](Papers/arxiv_2112_03605/HittingSet.lean) | `HittingSet`, Example 5 (`ex_hs`), Theorem 1 (`HittingSet_npComplete`), `HittingSet_mem_W2`, `minHittingSet`, `minHittingSetNPO`, and constant-factor inapproximability from `Cslib.Complexity.minSetCover`. |
| [`HittingSetW2.lean`](Papers/arxiv_2112_03605/HittingSetW2.lean) | Theorem 8 (`the:hs_para`): `W[2]`-hardness and `W[2]`-completeness of parameterized `HittingSet` via weft-lowering CNF expansion and gap-bracket encoding. |
| [`EdgeRemovalRealizationCore.lean`](Papers/arxiv_2112_03605/EdgeRemovalRealizationCore.lean) | Shared `cleanHSSets`/`paddedHSSets`, `transportSubLTS`, typed Section 3.1/5.1 gadget LTS `erDetLTS`, and Lemma 3 (`edge_removal_essp_implies_hs`). |
| [`EdgeRemovalRealizationRegions.lean`](Papers/arxiv_2112_03605/EdgeRemovalRealizationRegions.lean) | Explicit region families proving Lemma 4 (`edge_removal_hs_implies_essp_and_ssp`) and shared Section 3.1/5.1 forward separation. |
| [`EdgeRemovalRealization.lean`](Papers/arxiv_2112_03605/EdgeRemovalRealization.lean) | Flat serialization `edgeRealFinLTS`, isomorphism, polynomial-time reduction `edgeRealReduce`, and Theorem 2 (`edgeRemoval_realization_npComplete`). |
| [`EdgeRemovalEmbeddingCore.lean`](Papers/arxiv_2112_03605/EdgeRemovalEmbeddingCore.lean) | Typed Section 3.2/5.2 gadget LTS `eeDetLTS`, Lemma 5 (`edge_removal_ssp_implies_hs`), and Lemma 6 (`edge_removal_hs_implies_ssp`). |
| [`EdgeRemovalEmbedding.lean`](Papers/arxiv_2112_03605/EdgeRemovalEmbedding.lean) | Flat serialization `edgeEmbFinLTS`, isomorphism, polynomial-time reduction `edgeEmbReduce`, and Theorem 3 (`edgeRemoval_embedding_npComplete`). |
| [`EventRemovalCore.lean`](Papers/arxiv_2112_03605/EventRemovalCore.lean) | Typed Section 4 gadget LTS `evDetLTS`, Lemma 7 (`event_removal_essp_or_ssp_implies_hs`), and Lemma 8 (`event_removal_hs_implies_essp_and_ssp`). |
| [`EventRemoval.lean`](Papers/arxiv_2112_03605/EventRemoval.lean) | Flat serialization `eventRemFinLTS`, isomorphism, polynomial-time reduction `eventRemReduce`, and Theorem 4 (`eventRemoval_npComplete`). |
| [`StateRemoval.lean`](Papers/arxiv_2112_03605/StateRemoval.lean) | Section 5: Lemmas 9–12 (`state_removal_essp_implies_hs`, `state_removal_hs_implies_essp_and_ssp`, `state_removal_ssp_implies_hs`, `state_removal_hs_implies_ssp`) and Theorems 5–6 (`stateRemoval_realization_npComplete`, `stateRemoval_embedding_npComplete`). |
| [`Parameterized.lean`](Papers/arxiv_2112_03605/Parameterized.lean) | Section 6: Lemma 13 (`para_reduction_fpt`), uniform circuit compilation for `W[P]` membership (`RemovalProblem_mem_WP`), `RemovalProblem_w2Hard`, and Theorem 9 (`removalProblem_wp_and_w2Hard`). |
| [`Inapproximability.lean`](Papers/arxiv_2112_03605/Inapproximability.lean) | Section 7: `minRemovalNPO`, `minRemovalOpt`, Lemma 14 (`l_reduction_hittingSet_removal`), `approxPreservingReducible_hittingSet_removal`, and Theorem 10 (`removal_inapproximability`). |

## Source-to-Lean Inventory

Every compiled item in `main.tex` maps 1:1 to declarations under
`Papers.arxiv_2112_03605` (or directly reuses upstream `Cslib` / `CslibFrontier` definitions):

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition `def:transition_system` (L300) | `DetLTS`, `DetLTS.toCslibLTS`, `DetLTS.Path`, `DetLTS.IsReachable`, `DetLTS.Language` |
| Definition Simulation (L315) | `DetLTS.IsSimulation`, `DetLTS.IsEmbedding`, `DetLTS.IsLanguageSimulation`, `DetLTS.IsIso` |
| Definition `def:edge_removal` (L327) | `SubLTS`, `SubLTS.IsEdgeRemoval`, `SubLTS.removedEdges` |
| Definition `def:event_removal` (L333) | `SubLTS.IsEventRemoval`, `SubLTS.removedEvents` |
| Definition State Removal (L340) | `SubLTS.IsStateRemoval`, `SubLTS.removedStates` |
| Example `ex:modifications` (L358) | `figA`, `figB`, `figC`, `ex_modifications_figB`, `ex_modifications_figC` |
| Definition `def:petri_nets` (L486) | `PetriNet`, `PetriNet.Fires`, `PetriNet.reachabilityGraph` |
| Definition `def:implementation` (L496) | `ImplKind`, `Implements` |
| Definition `def:region` (L510) | `Region` |
| Remark `rem:implicit` (L514) | `Region.ext_of_isReachable` |
| Definition `def:effect` (L522) | `Region.effect` |
| Lemma `lem:effect_on_a_path` (L527) | `Region.effect_on_path` |
| Definition `def:synthesized_net` (L541) | `synthesizedNet` |
| Definition `def:ssp` (L548) | `DetLTS.IsSSA`, `DetLTS.SolvesSSA`, `DetLTS.HasSSP` |
| Definition `def:essp` (L558) | `DetLTS.IsESSA`, `DetLTS.SolvesESSA`, `DetLTS.HasESSP` |
| Lemma `lem:badouel` (L568) | `DetLTS.exists_embedding_petriNet_iff`, `DetLTS.exists_langSim_petriNet_iff`, `DetLTS.exists_realization_petriNet_iff`, `FinLTS.SSPProblem_mem_P`, `FinLTS.ESSPProblem_mem_P`, `FinLTS.RealizationProblem_mem_P`, `FinLTS.computeSSPWitness_spec`, `FinLTS.computeESSPWitness_spec`, `FinLTS.computeRealizationWitness_spec` |
| Example `ex:embedding` (L583) | `ex_embedding_figA` |
| Example `ex:not_essp` (L593) | `ex_not_essp_figA` |
| Example `ex:removals` (L606) | `ex_removals_solve_x_s1` |
| Theorem `the:edge_removal_realization` (L744) | `edgeRemoval_realization_npComplete` |
| Example `ex:hs` (L764) | `exHSInstance`, `ex_hs` |
| Theorem `the:hitting_set_np` (L782) | `HittingSet_npComplete` |
| Lemma `lem:edge_removal_essp_implies_hs` (L979) | `edge_removal_essp_implies_hs` |
| Lemma `lem:edge_removal_hs_implies_essp_and_ssp` (L1025) | `edge_removal_hs_implies_essp_and_ssp` |
| Theorem `the:edge_removal_embedding` (L1117) | `edgeRemoval_embedding_npComplete` |
| Lemma `lem:edge_removal_ssp_implies_hs` (L1211) | `edge_removal_ssp_implies_hs` |
| Lemma `lem:edge_removal_hs_implies_ssp` (L1254) | `edge_removal_hs_implies_ssp` |
| Theorem `the:event_removal` (L1326) | `eventRemoval_npComplete` |
| Lemma `lem:event_removal_essp_or_ssp_implies_hs` (L1402) | `event_removal_essp_or_ssp_implies_hs` |
| Lemma `lem:event_removal_hs_implies_essp_and_ssp` (L1426) | `event_removal_hs_implies_essp_and_ssp` |
| Theorem `the:state_removal_realization` (L1516) | `stateRemoval_realization_npComplete` |
| Lemma `lem:state_removal_essp_implies_hs` (L1527) | `state_removal_essp_implies_hs` |
| Lemma `lem:state_removal_hs_implies_essp_and_ssp` (L1577) | `state_removal_hs_implies_essp_and_ssp` |
| Theorem `the:state_removal_embedding` (L1595) | `stateRemoval_embedding_npComplete` |
| Lemma `lem:state_removal_language_simulation_essp_implies_vc` (L1602) | `state_removal_ssp_implies_hs` |
| Lemma `lem:state_removal_language_simulation_essp_implies_vc2` (L1628) | `state_removal_hs_implies_ssp` |
| Definitions `def:para_problem`, `def:fpt`, `def:para_reduction` (L1659–1709) | Reused directly from `Cslib.Complexity.{FPT,FPTReducible,W,WHard,WP}` |
| Lemma `lem:para_reduction` (L1716) | `para_reduction_fpt` |
| Theorem `the:hs_para` (L1722) | `HittingSet_w2Complete` |
| Theorem `the:para` (L1729) | `removalProblem_wp_and_w2Hard` (`RemovalProblem_mem_WP`, `RemovalProblem_w2Hard`) |
| Definitions `def:npo_problem`, `def:ratio`, `c`-Approximation, `def:l_reduction` (L1750–1808) | Reused directly from `Cslib.Complexity.{NPOptimizationProblem,MinOptProblem,MinOptProblem.IsApprox,LReduction,ApproxPreservingReducible}` (`minHittingSetNPO`, `minRemovalNPO`, `minHittingSet`, `minRemovalOpt`) |
| Lemma `lem:l_reduction` (L1857) | `l_reduction_hittingSet_removal` |
| Theorem `the:inapproximability` (L1903) | `removal_inapproximability` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.LTS`, `Cslib.LTS.MTr` (labeled transition systems and multi-step paths),
  `Cslib.Circuits.{Signature,Line,Program,Circuit}`.
- **`CslibFrontier`**: multi-tape Turing machine polynomial-time library
  (`Turing.MultiTapeTM.ComputableInPolyTime`, `encNat`, `encUnary`, `encPair`, `encList`, `encBits`,
  `enc_structure`), complexity classes (`P`, `NP`, `NPComplete`, `PolyTimeReducible`, `FPT`,
  `FPTReducible`, `W`, `WHard`, `WP`, `WeightedCircuitSAT`, `WCS`), `DominatingSet_npComplete`,
  `WCS.ToClique` gap-bracket lemmas, `CircuitValue.exists_uniformCircuitFamily`,
  `Boolean.Unbounded.deMorganToUnbounded`, `NPOptimizationProblem`, `LReduction`, `MinOptProblem`,
  `ApproxPreservingReducible`, `minSetCover`, and `P_eq_NP_of_setCover_approx_const`.

## Implementation Notes

- **Polynomial-time Petri net synthesis (`lem:badouel`, part 4)**: Proved unconditionally from
  first principles via a self-contained rational Khachiyan ellipsoid decider and rational witness
  extractor (`EllipsoidGeom`, `EllipsoidAlg`, `EllipsoidLP`, `SynthesisPoly`).
- **Singleton sets in Section 3.1/5.1**: When a target set `M_i` has cardinality `1`, `paddedHSSets`
  pads `M_i` with a fresh dummy element `y` coupled to `n + 1` auxiliary synchronizers `Fy_c`, so
  the path length is at least `2` and the ESSA contradiction applies uniformly across all hittable
  instances without omitting singleton sets.
- **Explicit region weights**: In the forward proofs of Sections 3.1, 3.2, 4, and 5, all explicit
  region support/consume/produce values are verified directly by linear arithmetic, including exact
  non-negativity margins (`pro(u_i^j) = m_i + 1` in `R_2`, `con(X_{i_ℓ}) = m_i - 1` in `R_5`, and
  `pro(X_{ℓ_j}) = (∑ m_i) + 1` in Section 3.2).
- **Direct hitting-set extraction**: In Sections 4 and 7, the backward extraction constructs a
  hitting set directly from removed variable events and gadget-damaged sets (picking the first
  element of each damaged gadget), without any reinsertion step, ensuring polynomial-time recovery
  for Lemma `lem:l_reduction`.
- **Self-loop-safe state-removal feasibility**: In `exists_feasibleRemoval .state`, removing all
  states other than `init` retains any self-loop `(init, e, init)` present in `A`, satisfying
  `SubLTS.IsStateRemoval` together with both SSP and ESSP on every valid `FinLTS`.
