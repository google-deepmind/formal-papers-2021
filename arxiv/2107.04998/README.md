# Counterexamples to a conjecture on matching Kneser graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Moharram N. Iradmusa's note *"Counterexamples to a conjecture on matching Kneser graphs"* (`arXiv:2107.04998`) in Lean 4, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Counterexamples to a conjecture on matching Kneser graphs*
- **Author(s)**: Moharram N. Iradmusa
- **Copyright**: Copyright © 2021 Moharram N. Iradmusa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04998 (`arXiv:2107.04998v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, background propositions, and main results of `main.tex` are formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2107_04998`:

1. **Matching Kneser graphs & greedy upper bound (`MatchingKneser.lean`)**:
   - `matchingKneserGraph G r` on the set of $r$-matchings of $G$, together with graph-isomorphism invariance (`matchingKneserGraphIso`) and the classical specialization `matchingKneserGraph_cliqueUnion_two_iso : KG(n K_2, r K_2) ≃g KG(n, r)`.
   - `matchingExtremalNumber G r` ($\mathrm{ex}(G, rK_2)$), proved equivalent to avoiding the matching graph $r K_2$ (`matchingExtremalNumber_eq_sSup_not_isContained`).
   - Greedy coloring bound `chromaticNumber_matchingKneserGraph_le`: $\chi(\mathrm{KG}(G, rK_2)) \le |E(G)| - \mathrm{ex}(G, rK_2)$ for all finite simple graphs $G$ and $r \ge 1$.
   - `AlishahiHajiabolhassanConjecture.{u}`: $\chi(\mathrm{KG}(G, rK_2)) = |E(G)| - \mathrm{ex}(G, rK_2)$ for every finite connected graph $G$ and $r \ge 2$.
2. **Snark counterexample theorem (`SnarkCounterexample.lean`)**:
   - Gardner's snark predicate `IsSnark G` (`Connected`, bridgeless, cubic, chromatic index $4$).
   - Existence of a perfect matching via Petersen's $1891$ theorem (`IsSnark.exists_isPerfectMatching`, proved from Tutte's $1$-factor theorem in `PaperLib.Combinatorics.GraphFactor.CubicMatching`).
   - Exact extremal evaluation `IsSnark.matchingExtremalNumber_eq`: $\mathrm{ex}(G, rK_2) = |E(G)| - 3$ for any finite snark $G$ of order $2r$, using Schönberger's $1934$ $2$-edge-avoidance theorem for the upper bound and deleting the three edges incident to an arbitrary vertex for the lower bound.
   - Chromatic evaluation `IsSnark.matchingKneserGraph_eq_bot`, `IsSnark.chromaticNumber_matchingKneserGraph_eq_one`, and `IsSnark.ncard_edgeSet_sub_matchingExtremalNumber_eq_three`: since $\chi'(G) = 4$, no two perfect matchings are edge-disjoint, so $\chi(\mathrm{KG}(G, rK_2)) = 1 \ne 3 = |E(G)| - \mathrm{ex}(G, rK_2)$ (`IsSnark.counterexample_alishahiHajiabolhassan`).
3. **Concrete Petersen snark & unconditional refutation (`PetersenSnark.lean`)**:
   - Proofs that `SimpleGraph.petersenGraph` is connected (`petersenGraph_connected`), bridgeless (`petersenGraph_bridgeless`), not $3$-edge-colorable (`petersenGraph_not_colorable_lineGraph_three`), and has chromatic index $4$ (`petersenGraph_chromaticNumber_lineGraph`, giving `isSnark_petersenGraph`), together with `petersenGraphIsoKneser : petersenGraph ≃g kneserGraph (Fin 5) 2`.
   - Unconditional disproof `not_alishahiHajiabolhassanConjecture : ¬ AlishahiHajiabolhassanConjecture.{u}` for every universe level `u`.

## Section-to-Module Mapping

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Abstract & Section 1 (definitions, $\mathrm{KG}(n K_2, r K_2) \cong \mathrm{KG}(n, r)$, greedy bound, Conjecture 1) | `Papers/arxiv_2107_04998/MatchingKneser.lean` | `matchingKneserGraph`, `matchingKneserGraph_cliqueUnion_two_iso`, `matchingExtremalNumber`, `chromaticNumber_matchingKneserGraph_le`, `AlishahiHajiabolhassanConjecture` |
| Section 2 (snark definition, Petersen/Schönberger bounds, main counterexample theorem) | `Papers/arxiv_2107_04998/SnarkCounterexample.lean` | `IsSnark`, `IsSnark.exists_isPerfectMatching`, `IsSnark.matchingExtremalNumber_eq`, `IsSnark.chromaticNumber_matchingKneserGraph_eq_one`, `IsSnark.ncard_edgeSet_sub_matchingExtremalNumber_eq_three`, `IsSnark.counterexample_alishahiHajiabolhassan` |
| Section 2 (Petersen graph witness and disproof of Conjecture 1) | `Papers/arxiv_2107_04998/PetersenSnark.lean` | `petersenGraph_connected`, `petersenGraph_bridgeless`, `petersenGraph_chromaticNumber_lineGraph`, `isSnark_petersenGraph`, `petersenGraphIsoKneser`, `not_alishahiHajiabolhassanConjecture` |
| Top-level package export | `Papers/arxiv_2107_04998.lean` | Imports all three submodules above |
