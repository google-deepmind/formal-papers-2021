# Adapting to the Behavior of Environments with Bounded Memory (`arXiv:2109.08316`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of **Dhananjay Raju, Rüdiger Ehlers, and Ufuk Topcu**, *Adapting to the Behavior of Environments with Bounded Memory* (`arXiv:2109.08316`, Proceedings of GandALF 2021, EPTCS 346, DOI `10.4204/EPTCS.346.4`).

Every compiled definition, problem statement, remark, claim, and theorem in `main.tex` is formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with explicit non-degenerate ground witnesses and a verified counterexample and repair for literal Figure 2 (`main.tex:450-451`).

## Source & Attribution

- **Title**: *Adapting to the Behavior of Environments with Bounded Memory*
- **Author(s)**: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu
- **Copyright**: Copyright © 2021 Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.08316 (`arXiv:2109.08316v1`); DOI: https://doi.org/10.4204/EPTCS.346.4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

Root export module: `Papers/arxiv_2109_08316.lean` (`Papers.arxiv_2109_08316`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Definitions 1–5, Problem Statement 1, parity/Büchi/reachability games, Moore transducers (`FiniteTransducer` extending `Cslib.Automata.DA`), agreement, `k`-transducer languages, `k`-transducer liveness, and absolute liveness implication. |
| `ProductGame.lean` | Product parity game `G̃`, Claims 1 & 2, characterizations of `k`-transducer liveness via `ProductWinning`, even-maximum lassos, and `ProductCanReachTwo`. |
| `Encoding.lean` | Concrete finite game instances `FinGameInstance`, transducer codes `TransducerCode`, polynomial-time bit-string encodings `encFinGameInstance` / `encTransducerCode`, and all six decision problem sets. |
| `PSPACEGame.lean` | Alternating QBF representation, Figure 2 game construction (`qbfGame` repaired and `qbfGameLiteral`), `O(k(r+1))` game-size bound (`qbfGame_size`), and `fig_winf_counterexample`. |
| `PSPACEHardness.lean` | Bidirectional correctness of the QBF-to-reachability/Büchi/parity game reduction (`theorem1_qbf_valid_iff_p2Wins`, `theorem1_qbf_valid_iff_p2Wins_buchi_parity`). |
| `PSPACEPolyTime.lean` | Polynomial-time computability of `qbfReduce` and PSPACE-hardness of Problem Statement 1 (`boundedEnvSynthesis{Reach,Buchi,Parity}_pspaceHard`) via `Cslib.Complexity.TQBFCNF_pspaceHard`. |
| `CoNPContainment.lean` | Polynomial-time bit-vector reachability, parity lasso checking, co-NP verifier `checkNotLive{Parity,Buchi,Reach}`, and Theorem 2 (`kTransducerLive{Parity,Buchi,Reach}_mem_coNP`). |
| `CoNPHardness.lean` | Figure 3 UNSAT-to-game reduction `cnfReduce`, polynomial-time computability, co-NP-hardness and co-NP-completeness (`kTransducerLive{Buchi,Parity,Reach}_coNP{Hard,Complete}`), and ground witnesses. |
| `TransducerEnum.lean` | Mixed-radix transducer enumeration (`radicesOf`, `incMixedRadix`, `codeOfDigits`), shortest-path/lasso/reach extractors (`findWinningLasso`, `findReachPath`), and polynomial-time proofs. |
| `PSPACEController.lean` | Streaming polynomial-space adaptive controller (`ControllerState`, `initController`, `stepController`, `runController`, `adaptiveParityStrategy`, `adaptiveReachStrategy`), round-independent polynomial space bound (`runController_space_le`), and `ComputableInPolySpace` proofs. |
| `PSPACEParityWin.lean` | Winning proofs of `adaptiveParityStrategy` on every `k`-transducer live parity and Büchi game (`theorem3_liveParity_{winning,p2Wins}`, `theorem3_liveBuchi_{winning,p2Wins}`). |
| `PSPACEStrategy.lean` | Reachability winning proof with explicit `Poly(n) · EXP(k)` step bound (`theorem3_liveReach_winning_expSteps`, `theorem3_liveReach_p2Wins`) and non-degenerate ground witness `witness_theorem3_live_game`. |

## Paper-to-Lean Declaration Map

All declarations live in `namespace Papers.arxiv_2109_08316`.

| Paper Item | Source Anchor (`main.tex`) | Lean Declaration | Module | Status |
| :--- | :--- | :--- | :--- | :--- |
| Definition 1 (Parity / Büchi / Reachability Game) | `def:bgame`, L209–256 | `ParityGame`, `ParityGame.IsBuchiGame`, `ParityGame.ParityWins`, `ParityGame.BuchiWins`, `ParityGame.ReachWins` | `Defs.lean` | Faithful |
| Definition 2 (Transducer) | `def:trans`, L262–281 | `FiniteTransducer`, `KTransducer`, `FiniteTransducer.extLabel`, `FiniteTransducer.toStrategy` | `Defs.lean` | Faithful |
| Definition 3 (Agreement with a `k`-transducer) | `def:agree`, L283–288 | `FiniteTransducer.AgreesFin`, `FiniteTransducer.AgreesInf` | `Defs.lean` | Faithful |
| Definition 4 (`k`-transducer language `ℒ_k(G)`) | `def:klang`, L290–298 | `ParityGame.kTransducerLangParity`, `ParityGame.kTransducerLangBuchi`, `ParityGame.kTransducerLangReach` | `Defs.lean` | Faithful |
| Problem Statement 1 (Bounded-Environment Synthesis) | L313–315 | `ParityGame.P2WinsAgainstKReach`, `ParityGame.P2WinsAgainstKBuchi`, `ParityGame.P2WinsAgainstKParity`, `BoundedEnvSynthesisReach`, `BoundedEnvSynthesisBuchi`, `BoundedEnvSynthesisParity` | `Defs.lean`, `Encoding.lean` | Faithful |
| Introduction Remark (Absolute liveness + winning ⇒ `k`-transducer live) | L184–188 | `ParityGame.IsAbsolutelyLiveParity`, `ParityGame.isKTransducerLiveParity_of_absLive_and_winning` | `Defs.lean` | Faithful |
| Theorem 1 (QBF Reduction & PSPACE-Hardness) | `lemma:winf_pspace`, L321–526 | `qbfGame`, `qbfGame_size`, `theorem1_qbf_valid_iff_p2Wins`, `theorem1_qbf_valid_iff_p2Wins_buchi_parity`, `computableInPolyTime_qbfReduce`, `boundedEnvSynthesisReach_pspaceHard`, `boundedEnvSynthesisBuchi_pspaceHard`, `boundedEnvSynthesisParity_pspaceHard` | `PSPACEGame.lean`, `PSPACEHardness.lean`, `PSPACEPolyTime.lean` | Repaired (see Formalization Notes) |
| Definition 5 (`k`-transducer liveness) | `def:klive`, L543–546 | `ParityGame.IsKTransducerLiveParity`, `ParityGame.IsKTransducerLiveBuchi`, `ParityGame.IsKTransducerLiveReach`, `KTransducerLiveParity`, `KTransducerLiveBuchi`, `KTransducerLiveReach` | `Defs.lean`, `Encoding.lean` | Faithful |
| Product Game `G̃`, Claim 1 & Claim 2 | `claim1`–`claim2`, L560–605 | `productGame`, `productWinning_iff_p2Wins_productGame`, `claim1_not_live_of_reachable_losing`, `claim2_reachable_losing_of_not_live`, `isKTransducerLiveParity_iff_forall_productWinning`, `isKTransducerLiveReach_iff_forall_canReachTwo` | `ProductGame.lean` | Faithful |
| Theorem 2 (co-NP Containment of `k`-transducer liveness) | `thm:coNPContainment`, L554–614 | `checkNotLiveParity`, `checkNotLiveBuchi`, `checkNotLiveReach`, `kTransducerLiveParity_mem_coNP`, `kTransducerLiveBuchi_mem_coNP`, `kTransducerLiveReach_mem_coNP` | `CoNPContainment.lean` | Faithful |
| Theorem 3 (PSPACE Adaptive Strategy & `Poly(n)·EXP(k)` Reachability Bound) | `thm:rep_pspace`, L619–641 | `adaptiveParityStrategy`, `adaptiveReachStrategy`, `runController_space_le`, `computableInPolySpace_initController`, `computableInPolySpace_stepController`, `theorem3_liveParity_winning`, `theorem3_liveParity_p2Wins`, `theorem3_liveBuchi_winning`, `theorem3_liveBuchi_p2Wins`, `theorem3_liveReach_winning_expSteps`, `theorem3_liveReach_p2Wins` | `TransducerEnum.lean`, `PSPACEController.lean`, `PSPACEParityWin.lean`, `PSPACEStrategy.lean` | Faithful |
| Theorem 4 (co-NP-Hardness & co-NP-Completeness of `k`-transducer liveness) | `thm:klive_hardness`, L645–786 | `cnfReduce`, `cnfReduce_mem_iff`, `computableInPolyTime_cnfReduce`, `kTransducerLiveBuchi_coNPHard`, `kTransducerLiveParity_coNPHard`, `kTransducerLiveReach_coNPHard`, `kTransducerLiveBuchi_coNPComplete`, `kTransducerLiveParity_coNPComplete`, `kTransducerLiveReach_coNPComplete` | `CoNPHardness.lean` | Faithful |
| Ground Non-Degenerate Witnesses | — | `fig_winf_counterexample`, `witness_cnfReduce_unsat_live`, `witness_cnfReduce_sat_not_live`, `witness_theorem3_live_game` | `PSPACEGame.lean`, `CoNPHardness.lean`, `PSPACEStrategy.lean` | Verified |

## Formalization Notes

### Literal Figure 2 Exit Edge (`main.tex:450-451`, `arXiv:2109.08316`)

In the QBF-to-reachability-game reduction for Theorem 1 (`lemma:winf_pspace`), Section 3 (`main.tex:450-451`, Figure 2 `fig:winf`) describes the clause-checking phase as transitioning directly from the last literal of the last clause to `P₂`'s winning absorbing vertex ("paradise"). When `P₂` chooses the final literal of the last clause, this direct transition lets `P₂` deviate from its Phase 2 assignment on that very last step and immediately reach the winning vertex before `P₁` gets a chance to observe the deviated action and play the enforcement action `e`.

- **Verified counterexample (under standard Lean axioms):** `Papers.arxiv_2109_08316.fig_winf_counterexample` (`PSPACEGame.lean`) proves that for the invalid 1-round QBF `figWinfCounterexampleQBF` ($\forall x_0 \exists y_0,\, (y_0) \land (\neg y_0)$), the literal Figure 2 reachability game `qbfGameLiteral figWinfCounterexampleQBF` is nevertheless winning for `P₂` against every `2`-transducer.
- **Sharp repair:** `Papers.arxiv_2109_08316.qbfGame` inserts a single post-clause `P₁` verification vertex `vEnd` before `P₂`'s paradise: if `P₁` plays the enforcement action `e`, the play enters `P₁`'s absorbing sink; otherwise, the play enters `P₂`'s paradise. This adds only a constant number of vertices—`qbfGame_size` proves the total vertex count is `2 * k * (2 * r + 1) + 7 = O(k(r + 1))`—and restores full bidirectional equivalence in `theorem1_qbf_valid_iff_p2Wins`, `theorem1_qbf_valid_iff_p2Wins_buchi_parity`, and the polynomial-time PSPACE-hardness theorems `boundedEnvSynthesis{Reach,Buchi,Parity}_pspaceHard`.

## Upstream Reuse (`Cslib` & `CslibFrontier`)

This formalization builds directly on upstream automata, infinite-word, and computational complexity foundations from `Cslib` and `CslibFrontier`:

- **Automata & ω-Languages (`Cslib`):** `Cslib.Automata.DA`, `Cslib.FLTS.mtr`, `Cslib.FLTS.mtr_concat_eq`, `Cslib.ωSequence`, `Cslib.ωSequence.infOcc`, `Cslib.ωLanguage`.
- **PSPACE-Hardness (`Cslib` & `CslibFrontier`):** `Cslib.Complexity.PSPACEHard`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.PrenexCNF`, `Cslib.Complexity.encPrenexCNF`, `Cslib.Complexity.TQBFCNF`, `Cslib.Complexity.TQBFCNF_pspaceHard`, `Cslib.Complexity.GeneralizedGeography.lastIdx`, `Cslib.Complexity.GeneralizedGeography.updates_eq_getD_lastIdx`, `Cslib.Complexity.GeneralizedGeography.computableInPolyTime_lastIdx`.
- **co-NP-Completeness (`Cslib` & `CslibFrontier`):** `Cslib.Complexity.NP`, `Cslib.Complexity.coNP`, `Cslib.Complexity.mem_coNP`, `Cslib.Complexity.mem_NP_of_check`, `Cslib.Complexity.coNPHard`, `Cslib.Complexity.coNPComplete`, `Cslib.Complexity.SAT`, `Cslib.Complexity.UNSAT`, `Cslib.Complexity.encCNF`, `Cslib.Complexity.CNF.distinctVars`, `Cslib.Complexity.SAT.computableInPolyTime_distinctVars`, `Cslib.Complexity.CookLevin.UNSAT_coNPComplete`.
- **Multi-Tape Turing Machine Complexity (`CslibFrontier`):** `Turing.MultiTapeTM.ComputableInPolyTime` (iteration, folding, list/bit indexing, unary/binary arithmetic, encoding length bounds) and `Turing.MultiTapeTM.ComputableInPolySpace` (`ComputableInPolySpace.of_polyTime`).
