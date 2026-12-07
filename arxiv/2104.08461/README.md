# PPoL: A Periodic Channel Hopping Sequence with Nearly Full Rendezvous Diversity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *PPoL: A Periodic Channel Hopping Sequence with Nearly Full Rendezvous Diversity* (`arXiv:2104.08461v1`) by Yi-Jheng Lin and Cheng-Shang Chang.

## Source & Attribution

- **Title**: *PPoL: A Periodic Channel Hopping Sequence with Nearly Full Rendezvous Diversity*
- **Author(s)**: Yi-Jheng Lin, Cheng-Shang Chang
- **Copyright**: Copyright © 2021 Yi-Jheng Lin, Cheng-Shang Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08461 (`arXiv:2104.08461v1`); arXiv cs.DC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, properties, algorithms, lemmas, theorems, corollaries, and concrete benchmarks in `arXiv:2104.08461v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Introduction & Period Lower Bound (`Section I`)**: formalizes rendezvous channels, degree-of-rendezvous `DoR(d)`, full rendezvous diversity, and proves the period lower bound `N ^ 2 + N ≤ p` (hence `p > N ^ 2`) for any periodic channel-hopping sequence with full rendezvous diversity on `N ≥ 2` channels.
- **Difference Sets & Finite Projective Planes (`Section II-A`, `Definitions 1–2`, `(P1)`–`(P5)`)**: formalizes `(m ^ 2 + m + 1, m + 1, 1)`-perfect difference sets in `ZMod (m ^ 2 + m + 1)`, unique difference representation `(P1)`, translation invariance `(P2)`, unit intersection and canonical normalization `0 = a_0 < 1 = a_1 < ... < a_m` `(P3)`, the cyclic projective plane of order `m` `(P4)`, and the partition of `ZMod (m ^ 2 + m + 1)` by the punctured pencil of lines through `0` `(P5)`.
- **PPoL Channel Hopping Sequence (`Section II-B`, `Algorithm 1`, `Lemma 1`, `Theorem 1`, `Table I`)**: constructs the PPoL sequence for any prime power `m` from a normalized Singer difference set and proves `DoR(d) ≥ m - 1` for every nonzero clock drift `d`, along with exact verification of the `D = {0, 1, 4, 6} ⊆ ZMod 13` (`m = 3`) benchmark.
- **Remapped PPoL & MTTR Bounds (`Section III`, `Algorithm 2`, `Lemma 2`, `Theorem 2`, `Corollary 1`)**: constructs the smallest prime power `m ≥ N + 1` and valid remapped PPoL sequences, proves the two-line rendezvous lemma, proves guaranteed rendezvous within `m ^ 2 + m + 1` time slots (specializing to `N ^ 2 + 3N + 3` when `N + 1` is a prime power) whenever `|c₁ ∩ c₂| ≥ 2`, and proves rendezvous on every commonly available channel when `max(|c₁|, |c₂|) ≤ (N + 2) / 2`.

## Module Map

| Module | Source correspondence (`arXiv:2104.08461v1`) | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2104_08461/DifferenceSetPlane.lean`](Papers/arxiv_2104_08461/DifferenceSetPlane.lean) | Section II-A (`Definitions 1–2`, `(P1)`–`(P5)`) | `IsPerfectDifferenceSet`, `unique_difference_representation`, `isPerfectDifferenceSet_shiftSet`, `exists_normalized_perfectDifferenceSet`, `projectivePlaneOfPerfectDifferenceSet`, `biUnion_puncturedPencilLine_eq_univ` |
| [`Papers/arxiv_2104_08461/PPoLSequence.lean`](Papers/arxiv_2104_08461/PPoLSequence.lean) | Section I, Section II-B (`Algorithm 1`, `Lemma 1`, `Theorem 1`, `Table I`) | `rendezvousChannels`, `degreeOfRendezvous`, `fullRendezvousDiversity_period_ge`, `ppolSeq`, `mem_rendezvousChannels_ppolSeqOfEnum`, `degreeOfRendezvous_ppolSeq_ge`, `degreeOfRendezvous_examplePPoLSeqThirteen` |
| [`Papers/arxiv_2104_08461/RemappedPPoL.lean`](Papers/arxiv_2104_08461/RemappedPPoL.lean) | Section III (`Algorithm 2`, `Lemma 2`, `Theorem 2`, `Corollary 1`) | `smallestPrimePowGe`, `IsValidPPoLRemapping`, `canonicalPPoLRemapping`, `remappedPPoLSeq`, `mem_rendezvousChannels_two_lines`, `rendezvous_remappedPPoL`, `rendezvous_within_MTTR_primePow`, `rendezvous_all_common_remappedPPoL` |
| [`Papers/arxiv_2104_08461.lean`](Papers/arxiv_2104_08461/) | Root export module | Re-exports all modules in `Papers.arxiv_2104_08461` |
