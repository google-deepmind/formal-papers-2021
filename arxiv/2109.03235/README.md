# E-Cyclist: Implementation of an Efficient Validation of FOL$_{\text{ID}}$ Cyclic Induction Reasoning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Sorin Stratulat, *E-Cyclist: Implementation of an Efficient Validation of FOLID Cyclic Induction Reasoning* (`arXiv:2109.03235`, DOI `10.4204/EPTCS.342.11`).

## Source & Attribution

- **Title**: *E-Cyclist: Implementation of an Efficient Validation of FOLID Cyclic Induction Reasoning*
- **Author(s)**: Sorin Stratulat
- **Copyright**: Copyright © 2021 Sorin Stratulat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03235 (`arXiv:2109.03235v1`); DOI: https://doi.org/10.4204/EPTCS.342.11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Every declaration lives in `namespace Papers.arxiv_2109_03235` and is exported through `Papers/arxiv_2109_03235.lean`.

| Module | Main Mathematical Content | Source Location |
|---|---|---|
| `TraceMultiset.lean` | Standard multiset ordering (`StandardMultisetLT`, proven equivalent to `Mathlib.Data.Multiset.DershowitzManna.IsDershowitzMannaLT`), trace-based multiset ordering (`TraceMultisetLT`), monotonicity and multiset duplication lemmas, and the infinite-descent theorem (`exists_infinitelyProgressing_of_traceMultisetLT_chain`). | `main.tex:200-208`, `main.tex:485-495` |
| `CyclicPreProof.lean` | Cyclic pre-proof digraphs (`CyclicPreProof`), traces, progress points, Brotherston–Simpson global trace condition (`SatisfiesGlobalTraceCondition`), `rb`-paths (`RBPath`), non-singleton SCC classification (`inNonSingletonSCC_iff_sccs` via `Cslib.Algorithms.Lean.DFS.sccs`), infinite-path decomposition (`infinitePath_rbPath_decomp`), and E-Cyclist local-validation soundness (`globalTraceCondition_of_valid_scc_rbPaths`, `globalTraceCondition_of_validStrict_scc_rbPaths`). | `main.tex:93-139`, `main.tex:474-495`, `main.tex:530-533` |
| `Normalize.lean` | Normalization of an arbitrary finite cyclic pre-proof into a tree-set digraph (`normalize`, `normalize_isNormalized`), equivalence of global trace conditions (`normalize_globalTraceCondition_iff`), and general soundness (`globalTraceCondition_of_normalize_valid`). | `main.tex:127-139` |
| `GenOrd.lean` | Well-founded finite enumeration of `rb`-paths (`allRBPaths`, `mem_allRBPaths`), computable SCC and trace reachability predicates, Algorithm 1 (`genOrd`), termination and soundness (`genOrd_sound`), incremental IAA refinement monotonicity (`addIAA_preserves_outgoing_valid`), and a concrete 2-root witness showing that multiset duplication can validate pre-proofs where duplicate-free `GenOrd` measures fail (`genOrd_incomplete_multiset_repair_exists`). | `main.tex:169-208` |
| `FOLID.lean` | $\mathrm{FOL}_{\mathrm{ID}}$ syntax and least-fixed-point derivation-height semantics over `FirstOrder.Language` (`HoldsAt`, `Holds`, `HoldsAtom`, `minHeight`, `SequentValid`), syntactic sequent rule soundness (`Id`, `R.Unf`, `Weaken`, `Subst`, `L.Unf`), Brotherston–Simpson cyclic proof soundness (`folid_cyclic_proof_sound`), and end-to-end E-Cyclist soundness (`folid_ecyclist_sound`, `folid_ecyclist_normalize_sound`). | `main.tex:93-118`, `main.tex:421-438` |
| `Hydra2.lean` | First-order language `HydraLang`, inductive predicates `N` and `p` with the eight exact production clauses (`hydraSystem`), 2-Hydra battle semantics (`Hydra2`, `HydraWinPos`, `HydraCutStep`), and equivalence with least-fixed-point satisfaction in `ℕ` (`hydra2_iff_hercules_wins`, `holds_N_nat`, `holds_p_iff_hydra2`). | `main.tex:339-414` |
| `Hydra2Validation.lean` | Exact 17-node Berardi–Tatsuta Figure 1 cyclic pre-proof (`hydraPreProof`), normalization (`hydraPreProof_isNormalized`), universal local soundness (`hydraPreProof_locallySound`), classification of its 3 `rb`-paths (`hydraPreProof_rbPaths_classification`), verification of all 6 progressing traces (`hydraPreProof_all_six_traces_prog`), Algorithm 1 root measure `{N₁(x), N₂(y)}` (`hydraPreProof_genOrd_root`), E-Cyclist validation (`hydraPreProof_valid_genOrd`, `hydraPreProof_globalTraceCondition`, `hydraPreProof_sequentValid`), unconditional joint non-vacuity (`ecyclist_soundness_nonvacuity`), and termination of the 2-Hydra battle (`hydra2_always_wins`, `hercules_always_wins_2hydra`). | `main.tex:255`, `main.tex:276-317`, `main.tex:421-534` |

## Upstream Reuse

This formalization builds directly on canonical upstream libraries rather than re-implementing foundational theory:

- `Mathlib.Data.Multiset.DershowitzManna` (`Multiset.IsDershowitzMannaLT`, `wellFounded_isDershowitzMannaLT`)
- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
- `Mathlib.ModelTheory.Semantics` (`FirstOrder.Language`, `Term`, `Structure`, `Term.realize`, `Term.subst`)
- `CslibFrontier.Algorithms.Lean.DFS.SCC` (`Cslib.Algorithms.Lean.DFS.sccs`, `StronglyConnected`, `isSCCCondensation_sccs`, `indexComponents`, `indexComponents_le_of_edge`)

## Formalization Notes

- **Compiled source scope**: Sections of `main.tex` that are commented out with `%` (including lines 536–597 and 617–631) do not appear in the compiled article and are accordingly omitted from the formalization.
- **Empirical benchmarks**: Table 1 (`main.tex:246-267`) reports runtime comparisons between Cyclist and E-Cyclist on benchmark conjectures; its featured 2-Hydra conjecture $N(x), N(y) \vdash p(x, y)$ and full Berardi–Tatsuta proof (Figure 1) are formalized end-to-end.
- **Root IAA indexing convention**: At `main.tex:503`, the root measure is written $\{N_2(x), N_1(y)\}$, while Table 1 (`main.tex:255`) and the six trace listings (`main.tex:519-528`) consistently index the root IAAs as $N_1(x)$ and $N_2(y)$. The formalization follows the consistent $\{N_1(x), N_2(y)\}$ indexing used throughout the trace listings.
