# A Recursion-Theoretic Characterization of the Probabilistic Class PP

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2021.35`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **A Recursion-Theoretic Characterization of the Probabilistic Class PP** by Ugo Dal Lago, Reinhard Kahle, and Isabel Oitavem (LIPIcs MFCS 2021, Article 35, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.35).

All definitions, remarks, lemmas, propositions, and theorems of the paper—including the foundational characterizations `ST_P = FPTIME` (Bellantoni–Cook) and `ST_FPSPACE = FPSPACE` (Oitavem), the explicit `c * |z| + t_G + 1` probabilistic machine clock bound of Lemma 9, and the main theorem `PP = ℬ(ST_PP)`—are formalized unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A Recursion-Theoretic Characterization of the Probabilistic Class PP*
- **Author(s)**: Ugo Dal Lago, Reinhard Kahle, and Isabel Oitavem
- **Copyright**: Copyright © Ugo Dal Lago, Reinhard Kahle, and Isabel Oitavem (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2021-35`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.35; LIPIcs MFCS 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All declarations live in `namespace Papers.lipics_mfcs_2021_35` and are re-exported by `Papers/lipics_mfcs_2021_35.lean`.

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2.1 (word algebra `𝕎`, `P`, `C`, recursion schemes) | `Word`, `eps`, `s0`, `s1`, `predW`, `condW`, `recNotation`, `treeRec` | `Defs.lean` |
| Definition 1 (`SC`, `SR`, `STR`) | `sortedComp`, `sortedRec`, `sortedTreeRec` | `Defs.lean` |
| Definition 2 (`ℐ`, `ST_P`, `ST_FPSPACE`) | `IsInitial`, `MemSTP`, `STP`, `MemSTFPSPACE`, `STFPSPACE` | `Defs.lean` |
| Proposition 3(1) (`ST_P` characterizes `FPTIME`) | `STP_eq_FPTIME`, `MemSTP.computableInPolyTime_normal` | `BellantoniCook.lean`, `STPSoundness.lean` |
| Proposition 3(1) (`ST_FPSPACE` characterizes `FPSPACE`) | `STFPSPACE_eq_FPSPACE`, `MemSTFPSPACE.computableInPolySpace_normal`, `FPSPACE_subset_STFPSPACE` | `OitavemFPSPACE.lean` |
| Proposition 3(2) (`ST_P ⊆ ST_FPSPACE`) | `STP_subset_STFPSPACE` | `Defs.lean` |
| Remark 4(1) (`FPTIME ⊆ ST_P`) | `remark4_1` | `BellantoniCook.lean` |
| Remark 4(2) (polynomial length terms in `ST_P`) | `remark4_2_mvPoly`, `remark4_2_poly` | `STPCombinators.lean` |
| Remark 4(3) (clocked safe simulation of `FPTIME` in `ST_P`) | `remark4_3` | `BellantoniCook.lean` |
| Section 3.1 (`read`, `+`, `⊕`, `#`, `⊞`, `⊞ ∈ ST_P`) | `readW`, `addW`, `xorPlusW`, `twoPowW`, `shortlexGt`, `threshW`, `boxplus`, `boxplus_eps_singleton`, `boxplus_ne_eps_singleton`, `boxplus_eps_append`, `boxplus_ne_eps_append`, `computableInPolyTime_boxplus`, `memSTP_boxplus` | `Defs.lean`, `STPSoundness.lean`, `BellantoniCook.lean` |
| Definition 5 (`ST_PP`, `SC_P`, `TR[⊞]`, `ℬ(ST_PP)`) | `treeRecBoxplus`, `MemSTPP`, `STPP`, `IsBooleanValued`, `booleanPart`, `booleanPartNormal`, `booleanPartUnary` | `Defs.lean` |
| Remark 6 (`ST_P ⊆ ST_PP ⊆ ST_FPSPACE`) | `STP_subset_STPP`, `STPP_subset_STFPSPACE`, `remark6` | `Defs.lean`, `BellantoniCook.lean` |
| Lemma 7 (PTM simulation in `ST_PP`) | `lemma7` | `LowerBound.lean` |
| Proposition 8 (`PP ⊆ ℬ(ST_PP)`) | `proposition8`, `proposition8_unary` | `LowerBound.lean` |
| Lemma 9 (`TR[⊞]` of boolean `P` base in `PP` & clock `c·|z| + t_G + 1`) | `lemma9`, `lemma9_clock` | `UpperBound.lean`, `Lemma9Clock.lean` |
| Proposition 10 (`ℬ(ST_PP) ⊆ PP`) | `proposition10_lastBit`, `proposition10`, `proposition10_unary` | `UpperBound.lean` |
| Theorem 11 (`ℬ(ST_PP) = PP`) | `theorem11`, `theorem11_unary` | `UpperBound.lean` |

## Upstream Libraries Used

This formalization builds directly on canonical `Cslib` and `CslibFrontier` complexity-theory interfaces:

- `Turing.MultiTapeTM`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Turing.MultiTapeTM.ComputableInPolySpace`, `Turing.MultiTapeTM.ComputesFunInTimeAndSpace`, `encBits`, `encBool`, `encPair`, `encPi`, `encList`, `frame`
- `Turing.MultiTapePTM`, `Turing.MultiTapePTM.DecidesByMajorityInTime`, `Turing.MultiTapePTM.runClosedCoins`, `Turing.MultiTapePTM.decidesByMajorityInTime_iff`, `Turing.MultiTapePTM.computableInPolyTime_decide_runClosedCoins`
- `Cslib.Complexity.P`, `Cslib.Complexity.PP`, `Cslib.Complexity.PPTIME`, `Cslib.Complexity.PSPACE`, `Cslib.Complexity.acceptCount`, `Cslib.Complexity.PolyTimeReducible.mem_PP`, `Cslib.Complexity.P_subset_PP`, `Cslib.Complexity.mem_PP_iff_exists_mem_PPTIME`, `Cslib.Complexity.exists_isGameVerifier_of_mem_PSPACE`

## Module Structure

- `Papers/lipics_mfcs_2021_35.lean`: root re-export module.
- `Papers/lipics_mfcs_2021_35/Defs.lean`: word algebra `𝕎`, `⊞` equations, sorted closure operators, `ST_P`, `ST_FPSPACE`, `ST_PP`, `TR[⊞]` tree-evaluation identities, Proposition 3(2), and the first half of Remark 6.
- `Papers/lipics_mfcs_2021_35/STPCombinators.lean`: `ST_P` combinators, Remark 4(2), fixed-width tag dispatch, and clocked tuple packing/extraction.
- `Papers/lipics_mfcs_2021_35/STPSoundness.lean`: polymax bounding lemma, `ST_P ⊆ FPTIME`, and polynomial-time computability of `⊞`.
- `Papers/lipics_mfcs_2021_35/BellantoniCook.lean`: `MultiTapeTM` simulation in `ST_P(1; m)`, Remark 4(1)/(3), `ST_P = FPTIME`, `⊞ ∈ ST_P`, and Remark 6 (`ST_PP ⊆ ST_FPSPACE`).
- `Papers/lipics_mfcs_2021_35/OitavemFPSPACE.lean`: `ST_FPSPACE` polymax bound, post-order DFS simulation (`ST_FPSPACE ⊆ FPSPACE`), alternating game simulation (`FPSPACE ⊆ ST_FPSPACE`), and `ST_FPSPACE = FPSPACE`.
- `Papers/lipics_mfcs_2021_35/LowerBound.lean`: Lemma 7 and Proposition 8 (`PP ⊆ ℬ(ST_PP)`).
- `Papers/lipics_mfcs_2021_35/Lemma9Clock.lean`: explicit `6 * |z| + t_G(|z| + ∑ |x_i|) + 1` fair-coin `MultiTapePTM` simulation for Lemma 9.
- `Papers/lipics_mfcs_2021_35/UpperBound.lean`: Lemma 9 (`PP` membership), Proposition 10 (`ℬ(ST_PP) ⊆ PP`), Theorem 11 (`ℬ(ST_PP) = PP`), and non-vacuity witnesses.
