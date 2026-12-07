# A Minimal Intervention Definition of Reverse Engineering a Neural Circuit (`arXiv:2110.00889v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete-time directed-graph computational circuit model, the
$(\mathcal{H}, L, M, Q)$ minimal-intervention reverse-engineering framework on `Nat.Partrec.Code`
summarization machines, computational power characterizations (deterministic finite automata,
Siegelmann–Sontag rational $\sigma$-processor networks, partial-recursive Turing machines, and
super-Turing nodes), Rice-theoretic undecidability results over encoded circuits, reverse-engineered
network architectures ($N \times N$ line communication grid, 1-bit-link Ahlswede et al.
network-coding butterfly, and $2^d$-point radix-2 FFT butterfly), and the Nucleus Accumbens to
Prefrontal/Orbitofrontal Cortex brain reward circuit analysis.

## Formalization Notes

1. **Appendix B, Definition 8 (`ITCS_Submission.tex`, lines 694–699)**:
   Definition 8 specifies $k \in \mathbb{N}$ in $\frac{1}{k} |f(x)| \le |\mathcal{C}(x)| \le k |f(x)|$, leaving $\frac{1}{k}$ undefined at $k = 0$ (and under Mathlib's totalized $1/0 = 0$, the condition at $k = 0$ would collapse to $|\mathcal{C}(x)| = 0$). `IsKApproximation` and `not_exists_computable_approxRE_agent` (`Papers/arxiv_2110_00889/AlternativeRE.lean`) include the intended condition `1 ≤ k` (see `not_isKApproximation_zero`).

2. **Appendix B, Theorem 5 proof (`ITCS_Submission.tex`, lines 705–709)**:
   The reduction proof constructs $\mathcal{C}_M$ to output $k f(x) + 1$ when $M$ accepts $x$ and $f(x)$ otherwise, claiming that $\mathcal{C}_M$ computes a $k$-approximation of $f$ if and only if $M$ rejects all inputs. When $f(x) < 0$, cancellation can keep $|k f(x) + 1| \le k |f(x)|$ even though $M$ accepts:
   - For the constant computable function $f(x) = -1/2$, $k = 1$, and the always-halting code `Nat.Partrec.Code.zero` (`codeAcceptedLanguage Nat.Partrec.Code.zero = Set.univ ≠ ∅`), the literal construction `paperApproxREProofCircuit f 1 Nat.Partrec.Code.zero` still satisfies `ComputesKApproximation () 1 f` because $|1 \cdot (-1/2) + 1| = 1/2 = |f(x)|$; similarly, for $f = \mathrm{id}$, $k = 2$, and $x = -1$, $|2 \cdot (-1) + 1| = 1 \in [\frac{1}{2}|{-1}|, 2|{-1}|]$.
   - This counterexample is formalized in `paperApproxREProofCircuit_sign_counterexample` (`Papers/arxiv_2110_00889/AlternativeRE.lean`). Replacing $k f(x) + 1$ with $(k : \mathbb{Q}) \cdot |f(x)| + 1$ in `approxRECompCircuit` restores the reduction for all computable $f : \mathbb{Q} \to \mathbb{Q}$ and $1 \le k$ (`computesKApproximation_approxRECompCircuit_iff`).

3. **Section 5, Example 1 (`ITCS_Submission.tex`, line 495)**:
   The text describes returning "a set of $|i - j|$ nodes that connect $(i, j)$ to the diagonal (namely, if $i > j$, then $\{(i, j), (i - 1, j), \dots, (j, j)\}$)", which explicitly includes the diagonal endpoint $(j, j)$ and therefore lists $|i - j| + 1$ nodes rather than $|i - j|$ nodes. Since diagonal node $(j, j)$ already receives the message along the unmodified diagonal, `lineGridPathSites` (`Papers/arxiv_2110_00889/LineGrid.lean`) omits $(j, j)$ and uses the exact $|i - j|$ off-diagonal sites $\{(i, j), \dots, (j + 1, j)\}$ (symmetrically when $j > i$), matching both the stated cardinality $|i - j|$ and the lower bound `gridDiagDist u ≤ Z.card`.

4. **Section 3.2, Definitions 4–5 & Section 4, Theorem 3 (`ITCS_Submission.tex`, lines 378–390, 462–464)**:
   Since a summarization Turing machine $TM_{\mathcal{C}, M, \mathcal{H}, Q}$ can only emit and query finitely encodable intervention descriptions (`EncodedPlan`), `IsMinimalReverseEngineered` and `IsMinimalEncodedInterventionFor` (`Papers/arxiv_2110_00889/Summarization.lean`) quantify existence and minimality over `EncodedPlan`-realizable plans (`IsEncodedInterventionPlan`), matching the output space of `SummarizationMachine.evalWithOracle` across all intervention budgets $L \ge 0$ (confirmed by the classical non-vacuity witness `exists_noncomputable_reverseEngineering_agent` for arbitrary $L$ in `Papers/arxiv_2110_00889/Undecidability.lean`). For the constructive network architectures in Section 5 (`LineGrid.lean`, `NetworkCodingButterfly.lean`, `FFTButterfly.lean`), the synthesized `EncodedPlan` solutions also satisfy global minimality (`IsMinimalInterventionFor`) over all mathematical `InterventionPlan`s.

## Source & Attribution

- **Title**: *A Minimal Intervention Definition of Reverse Engineering a Neural Circuit*
- **Author(s)**: Keerthana Gurushankar, Pulkit Grover (Carnegie Mellon University)
- **Copyright**: Copyright © 2021 Keerthana Gurushankar, Pulkit Grover (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00889 (`arXiv:2110.00889v1`,
  `ITCS_Submission.tex`, submitted 2021-10-02); arXiv cs.IT (2021).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2110_00889/*.lean`)
  and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, theorems, examples, and appendix constructions in the compiled LaTeX
source (`ITCS_Submission.tex`, Sections 3–6 and Appendices A–B) are formalized inside
`namespace Papers.arxiv_2110_00889` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero conditional conjecture
hypotheses. Sections 1, 2, and 7 consist of conceptual overview, neuroscience literature review,
and qualitative discussion without formal definitions or theorem statements.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §3.1 Computational circuits & interventions (Definitions 1–3) | `Papers/arxiv_2110_00889/Defs.lean` | Directed-graph computational circuits (`CompCircuit` on `Digraph V`), per-node/broadcast trajectories and first-nonzero output evaluation (`CompCircuit.firstNonzeroOutputAt`), I/O relationships (`CompCircuit.ioRelation`, `CompCircuit.broadcastIORelation`, `CompCircuit.firstNonzeroIORelation`), graph-local interventions (`InterventionPlan`, `CompCircuit.stateAtIntervened`, `CompCircuit.runIntervened`), intervention membership oracles (`trueInterventionOracle`), and minimal-cardinality intervention optimality (`IsMinimalInterventionFor`). |
| §3.2 Summarization machines & $(\mathcal{H}, L, M, Q)$-reverse engineering (Definitions 4–5) | `Papers/arxiv_2110_00889/Summarization.lean` | Syntactic `Nat.Partrec.Code` graph-local interventions (`EncodedSingleIntervention`, `EncodedPlan`), encoded summarization Turing machines (`SummarizationMachine`, injective `SummarizationMachine.toBitString`, `SummarizationMachine.bitLength`, bounded-rationality finiteness `SummarizationMachine.finite_setOf_bitLength_le`), operational `Q`-step oracle execution (`SummarizationMachine.evalWithOracle`), encoded-realizable optimality (`IsEncodedInterventionPlan`, `IsMinimalEncodedInterventionFor`), and $(\mathcal{H}, L, M, Q)$-reverse engineering (`IsMinimalReverseEngineered`, `IsReverseEngineered`, `not_isReverseEngineered_zero_bits`). |
| §4 Theorem 1 & Appendix A | `Papers/arxiv_2110_00889/Equivalence.lean` | Finite-alphabet equivalence with deterministic finite automata (`CompCircuit.toDFA`, `CompCircuit.toBroadcastDFA`, `dfaToCompCircuit`, `dfaToCompCircuit_accepts_iff`), Siegelmann–Sontag rational $\sigma$-processor network embedding (`SigmaProcessorNet.toCompCircuit_runPerNode_eq_run`, net-independent broadcast `SigmaProcessorNet.toBinaryBroadcastCompCircuit_runBroadcast_eq_run`, `SigmaProcessorNet.saturatedSigmoidUnitNet_runPerNode_nonvacuous`), direct constructive finite-string partial-recursive Turing equivalence over $\mathbb{N}$ and $\mathbb{Q}$ via `Nat.Partrec.Code` (`CompCircuit.computable_runBroadcast_fin`, `CompCircuit.partrec_firstNonzeroOutputAt_zeroPadded_fin`, latched 3-node `codeToCompCircuit`, `codeToRatCompCircuit`, `map_pred_codeToCompCircuit_firstNonzeroOutputAt_singleton`), and super-Turing capability (`haltingOracleNodeCircuit`, `not_computable_haltingOracleNodeCircuit_io`). |
| §4 Definition 6, Theorems 2–3 | `Papers/arxiv_2110_00889/Undecidability.lean` | Turing-recognizable languages and nontrivial language/I/O classes (`IsTuringRecognizableLanguage`, `IsNontrivialLanguageSet`), Rice's theorem (`rice_undecidable_of_isNontrivialLanguageSet`), and undecidability of $(\mathcal{H}, L, M, 0)$-reverse engineering over single-output encoded circuits (`EncodedNatCircuit`, `compileCodeToEncodedCircuit`, `not_exists_computable_reverseEngineering_agent`, `not_exists_computable_reverseEngineering_agent_trueOracle`, `not_exists_computable_isReverseEngineered_unbounded_agent`, with classical non-vacuity witnesses `exists_noncomputable_reverseEngineering_agent_zero_budget` and `exists_noncomputable_reverseEngineering_agent`). |
| Appendix B (Definitions 7–8 & Theorems 4–5) | `Papers/arxiv_2110_00889/AlternativeRE.lean` | Undecidability of Single-Node reverse engineering over arbitrary multi-node total encoded circuits and arbitrary nodes (`IsNodeEverActivated`, `not_exists_computable_singleNodeRE_encodedCircuit_agent`, `exists_noncomputable_singleNodeRE_encodedCircuit_agent`, and 1-node `not_exists_computable_singleNodeRE_agent`), and undecidability of $(k, f)$-Approximate reverse engineering for computable $f : \mathbb{Q} \to \mathbb{Q}$ and $1 \le k$ over both multi-node `EncodedRatCircuit` systems (`not_exists_computable_approxRE_encodedCircuit_agent`, `exists_noncomputable_approxRE_encodedCircuit_agent`) and 1-node codes (`IsKApproximation`, `compileApproxCode`, `not_exists_computable_approxRE_agent`, `exists_noncomputable_approxRE_agent`, with sign-cancellation counterexample `paperApproxREProofCircuit_sign_counterexample`; see `## Formalization Notes`). |
| §5 Example 1 (Fig. 1a) | `Papers/arxiv_2110_00889/LineGrid.lean` | $N \times N$ line communication grid (`lineGridCircuit`), genuine graph-locality lower bound $\lvert i - j \rvert \le \lvert \mathcal{Z} \rvert$ (`gridDiagDist_le_card_of_mem_lineGridTargetFamily`), and $O(\log N)$-bit $0$-query reverse engineering independent of $L$ (`lineGridSummarization`, `lineGridBitBound`, `isReverseEngineered_lineGrid`). |
| §5 Example 2 (Fig. 1b) | `Papers/arxiv_2110_00889/NetworkCodingButterfly.lean` | 1-bit-link Ahlswede et al. network-coding butterfly (`butterflyCompCircuit`, `butterfly_midRight_step3`, `butterfly_topOut_readout`, `butterfly_botOut_readout`), single-site minimal interventions (`isMinimalInterventionFor_butterflyPlanFor`), and $(\mathcal{H}, 1, M, 0)$-reverse engineering for $M \ge \mathrm{butterflyMinBits}$ (`isReverseEngineered_butterfly`). |
| §5 Example 3 (Fig. 1c) | `Papers/arxiv_2110_00889/FFTButterfly.lean` | 4-point and general $2^d$-point radix-2 FFT butterfly circuits (`fft4CompCircuit_runPerNode_eq_dft`, `fftCompCircuit`, `fftIO_empty_eq_dft`, `fftIO_three_zmod17_eq_dft`), $2^k$-subcube perturbation dichotomy (`fftIO_single_intervention_dichotomy`), operational $1$-query $O(2^d)$-bit reverse engineering (`fftSummarization`, `fftBitBound_le_linear_two_pow`, `isReverseEngineered_fft`), and `ZMod 5` subcube vs. non-subcube benchmarks. |
| §6 Brain reward network (Fig. 2) | `Papers/arxiv_2110_00889/RewardCircuit.lean` | Nucleus Accumbens hotspot/coldspot difference vs. ratio models (`rewardDiffCompCircuit`, `rewardRatioCompCircuit`), minimal single-ancestor intervention under the difference model (`isMinimalInterventionFor_rewardDiffAncestorIntervention`), strict two-site minimality under the ratio model for $\gamma \ne 1$ over positive stimuli (`not_mem_rewardTargetSet_of_card_le_one`, `isMinimalInterventionFor_rewardRatioTwoColdspotIntervention`), and shared qualitative monotonicity (`rewardDiff_and_ratio_same_qualitative_monotonicity`). |
