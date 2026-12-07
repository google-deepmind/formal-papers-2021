# Formalization of *On Basing Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions*

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2021.29`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikito Nanashima's paper *"On Basing Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions"* (`lipics-itcs-2021-29`, LIPIcs ITCS 2021). All definitions and Theorems 4, 8, 11, and 12 are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `native_decide`, or megatheorem axioms.

## Source & Attribution

- **Title**: *On Basing Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions*
- **Author(s)**: Mikito Nanashima
- **Copyright**: Copyright © Mikito Nanashima (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2021-29`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29; LIPIcs ITCS 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Definitions & Results

All public declarations live in namespace `Papers.lipics_itcs_2021_29` and are re-exported by [the root module](Papers/lipics_itcs_2021_29/).

### Definitions (`Defs.lean`)

- **Definition 1 (Auxiliary-input function)**: [`AuxInputFunction`](Papers/lipics_itcs_2021_29/Defs.lean#L55) (with concrete non-vacuity witness [`stretchZeroAIF`](Papers/lipics_itcs_2021_29/Defs.lean#L98))
- **Definition 2 (Auxiliary-input pseudorandom generator)**: [`DistinguishesAIF`](Papers/lipics_itcs_2021_29/Defs.lean#L500), [`IsAIPRG`](Papers/lipics_itcs_2021_29/Defs.lean#L511)
- **Definition 3 (Nonadaptive black-box reduction to distinguishing AIF)**: [`NonadaptiveOraclePPT`](Papers/lipics_itcs_2021_29/Defs.lean#L147), [`HasNonadaptiveBBReductionToDistinguish`](Papers/lipics_itcs_2021_29/Defs.lean#L521)
- **Definition 5 (One-way function)**: [`IsIOOneWayFunction`](Papers/lipics_itcs_2021_29/Defs.lean#L548)
- **Definition 6 (Auxiliary-input one-way function)**: [`InvertsAIF`](Papers/lipics_itcs_2021_29/Defs.lean#L565), [`IsAIOWF`](Papers/lipics_itcs_2021_29/Defs.lean#L573)
- **Definition 7 (Nonadaptive black-box reduction to inverting AIF)**: [`IsNonadaptiveBBReductionToInvert`](Papers/lipics_itcs_2021_29/Defs.lean#L581)
- **Definition 9 (Auxiliary-input hitting set generator)**: [`AvoidsAIF`](Papers/lipics_itcs_2021_29/Defs.lean#L606), [`IsAIHSG`](Papers/lipics_itcs_2021_29/Defs.lean#L617)
- **Definition 10 (Nonadaptive black-box reduction to avoiding AIF)**: [`IsNonadaptiveBBReductionToAvoid`](Papers/lipics_itcs_2021_29/Defs.lean#L625)
- **Definition 13 (Hitting set generator)**: [`AvoidsHSG`](Papers/lipics_itcs_2021_29/Defs.lean#L635), [`IsHSG`](Papers/lipics_itcs_2021_29/Defs.lean#L644)
- **Relativized primitives (Section 5.4 / Theorem 12)**: [`RelAuxInputFunction`](Papers/lipics_itcs_2021_29/Defs.lean#L669), [`IsRelAIOWF`](Papers/lipics_itcs_2021_29/Defs.lean#L696), [`IsRelIOOneWayFunction`](Papers/lipics_itcs_2021_29/Defs.lean#L706)

### Main Theorems

1. **Theorem 4 (`Papers.lipics_itcs_2021_29.theorem_4`, [`InteractiveCollapse.lean`](Papers/lipics_itcs_2021_29/InteractiveCollapse.lean))**:
   For any auxiliary-input function `G` with `G.inputLen k < G.outputLen k` for all `k`, if an `NP`-hard language `L` has a nonadaptive black-box reduction to distinguishing `G`, then `PH = Σ₂` (`PH encBits = SigmaP 2 encBits`). The proof constructs a uniform nonadaptive HSG reduction ([`StretchHSG.lean`](Papers/lipics_itcs_2021_29/StretchHSG.lean)), collapses via heavy/light hash bins and `AM` simulation ([`CollapseCore.lean`](Papers/lipics_itcs_2021_29/CollapseCore.lean), [`HeavyLight.lean`](Papers/lipics_itcs_2021_29/HeavyLight.lean), [`ProtocolDef.lean`](Papers/lipics_itcs_2021_29/ProtocolDef.lean), [`ProtocolCompleteness.lean`](Papers/lipics_itcs_2021_29/ProtocolCompleteness.lean)), and deduces `coNP ⊆ AM`.

2. **Theorem 8 (`Papers.lipics_itcs_2021_29.theorem_8`, [`AIOWFToOWF.lean`](Papers/lipics_itcs_2021_29/AIOWFToOWF.lean))**:
   For any auxiliary-input function `f` and positive polynomial `p`, if an `NP`-hard language `L` has a nonadaptive black-box reduction to `(1 - 1/p)`-inverting `f`, then `NP ⊈ BPP` implies the existence of an infinitely-often one-way function (`IsIOOneWayFunction`). Assuming no i.o.-OWF exists, the formalization builds an auxiliary-input PRG `aiPRG f p` from `f` ([`AuxInputAmp.lean`](Papers/lipics_itcs_2021_29/AuxInputAmp.lean), [`AuxInputPRGDef.lean`](Papers/lipics_itcs_2021_29/AuxInputPRGDef.lean), [`AuxInputPRGPeel.lean`](Papers/lipics_itcs_2021_29/AuxInputPRGPeel.lean), [`AuxInputPRG.lean`](Papers/lipics_itcs_2021_29/AuxInputPRG.lean)), constructs a uniform PPT avoider for its stretched hitting set generator via parallel majority amplification ([`MajorityAmp.lean`](Papers/lipics_itcs_2021_29/MajorityAmp.lean)) and Stage 2 inversion ([`AIOWFToOWFDef.lean`](Papers/lipics_itcs_2021_29/AIOWFToOWFDef.lean)), and obtains `NP ⊆ BPP` directly via `StretchHSG` (`ImageLang`, `hybridDistinguisherPPT`), `aiPRG_distinguisher_to_inverter`, and `R.mem_BPP_of_isPPTOn`.

3. **Theorem 11 (`Papers.lipics_itcs_2021_29.theorem_11`, [`UniversalExtrapolation.lean`](Papers/lipics_itcs_2021_29/UniversalExtrapolation.lean))**:
   For any auxiliary-input function `G` with linear stretch `ℓ(n) > (1 + ε) · n` (`ε > 0`) and positive polynomial `p`, if an `NP`-hard language `L` has a nonadaptive black-box reduction to `(1 - 1/p)`-avoiding `G`, then `NP ⊈ BPP` implies the existence of an infinitely-often one-way function. The proof constructs a nonadaptive universal extrapolation reduction ([`UniversalExtrapolationDef.lean`](Papers/lipics_itcs_2021_29/UniversalExtrapolationDef.lean), [`UniversalExtrapolationTrial.lean`](Papers/lipics_itcs_2021_29/UniversalExtrapolationTrial.lean), [`UniversalExtrapolationGrid.lean`](Papers/lipics_itcs_2021_29/UniversalExtrapolationGrid.lean)) to inverting an induced AIOWF and applies Theorem 8.

4. **Theorem 12 (`Papers.lipics_itcs_2021_29.theorem_12`, [`OracleSeparation.lean`](Papers/lipics_itcs_2021_29/OracleSeparation.lean))**:
   There exists an oracle `O : Set (List Bool)` relative to which an auxiliary-input one-way function exists (`∃ f, IsRelAIOWF O f`) while no infinitely-often one-way function exists (`¬ ∃ s l g, IsRelIOOneWayFunction O s l g`). Using an explicit diagonalization combining `TQBF` on `false`-prefixed queries with secret sparse random permutations on `true`-prefixed queries ([`OracleSeparationDef.lean`](Papers/lipics_itcs_2021_29/OracleSeparationDef.lean)), Half 1 (`relAIOWF_isRelAIOWF`) establishes `1 - 1/4` hardness against every oracle-PPT inverter via a swap-based query lower bound ([`OracleSeparationPerm.lean`](Papers/lipics_itcs_2021_29/OracleSeparationPerm.lean)), while Half 2 (`not_exists_isRelIOOneWayFunction`) yields a universal PPT inverter via `TQBF` binary-search extraction of heavy queries and table lookup of cached permutation values ([`OracleSeparationInv.lean`](Papers/lipics_itcs_2021_29/OracleSeparationInv.lean), [`OracleSeparationInvBound.lean`](Papers/lipics_itcs_2021_29/OracleSeparationInvBound.lean)).

## Formalization Notes

- Length bounds `inputLen` and `outputLen` in [`AuxInputFunction`](Papers/lipics_itcs_2021_29/Defs.lean#L55) and [`RelAuxInputFunction`](Papers/lipics_itcs_2021_29/Defs.lean#L669) explicitly carry the paper's Section 2 standing monotonicity and polynomial-relatedness conditions (`k ≤ c * (inputLen k + 1) ^ d` and `k ≤ c * (outputLen k + 1) ^ d`, plus unary poly-time computability). A concrete inhabitant is exhibited by [`stretchZeroAIF`](Papers/lipics_itcs_2021_29/Defs.lean#L98).
- Nonadaptive black-box reductions (`NonadaptiveOraclePPT`) are modeled with a polynomial-time query-list generator, a polynomial coin bound (`coinPoly`), and a polynomial-time post-processing evaluator, using `Cslib` and `CslibFrontier` multi-tape Turing machine and probabilistic oracle computation primitives; polynomial bounds on the query count and query lengths are derived by `NonadaptiveOraclePPT.query_bounds` rather than stored as structure fields.
- For Theorem 12, oracle queries in `WordOracleComp Unit (List Bool)` operate over `List Bool` queries, where `false :: w` addresses `TQBF` (`PSPACE`-complete) and `true :: w` addresses the sparse diagonalized family of secret permutations `π_r` on lengths `3 * m_r`.
