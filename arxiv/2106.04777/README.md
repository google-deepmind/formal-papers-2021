# A Reversible System Based on Hybrid Toggle Radius-4 Cellular Automata and Its Application as a Block Cipher

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, reversibility theorem, and graph-theoretic formal analysis of the Hybrid Cellular Automata (HCA) block cipher (`arXiv:2106.04777`).

All mathematical results in Sections 3–6 are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `axiom`, and zero megatheorem axioms. The empirical avalanche and NIST PRNG benchmark tables in Section 7 (`main.tex:630-736`), empirical sampling percentages in Table 1 (`main.tex:215-222`), and informal hardware cycle estimates (`main.tex:399, 749`) are experimental or informal evaluations outside formal proof scope.

## Source & Attribution

- **Title**: *A reversible system based on hybrid toggle radius-4 cellular automata and its application as a block cipher*
- **Author(s)**: Everton R. Lira, Heverton B. de Macêdo, Danielli A. Lima, Leonardo Alt, Gina M. B. Oliveira
- **Copyright**: Copyright © 2021 Everton R. Lira, Heverton B. de Macêdo, Danielli A. Lima, Leonardo Alt, Gina M. B. Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04777 (`arXiv:2106.04777v1`); DOI: https://doi.org/10.1007/s11047-023-09941-6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2106_04777.Defs` | Radius-`r` CA rules, toggle/border predicates, rule derivation (`createK_m`, `createK_b`), keyspace sizes (Table 1), circular shifts, forward evolution `Φ`, and backward pre-image calculus `λ`. |
| `Papers.arxiv_2106_04777.Reversibility` | Theorem 1 proving existence and uniqueness of pre-images in general toroidal form and for 128-bit radius-4 HCA, plus non-vacuity and sharpness witnesses. |
| `Papers.arxiv_2106_04777.MooreMachine` | Section 5 Moore machine extending `Cslib.Automata.DA`, Rule 30 / Rule 15 trace verification, de Bruijn digraph isomorphism `G_φ ≃ B(2, 2r + 1)`, even vertex degree `4`, Hamiltonian cycle existence for all radii `r`, exact count `2` for `r = 1`, and Rule 30's two circuits. |
| `Papers.arxiv_2106_04777.Cipher` | Algorithms 1 & 2 (`hcaCipher`, `hcaDecipher`) invertibility, `Cslib.Crypto.Cipher.Correct` instantiation, multi-block CBC/OFB/CFB/CTR mode compatibility, normalized spatial entropy (Eq. 1), valid key existence (`h > 0.75`), plaintext avalanche non-degeneracy, and collision-freeness. |
| `Papers.arxiv_2106_04777` | Package root re-exporting all four submodules. |

## Source-to-Lean Correspondence (`arXiv:2106.04777`)

| Source item (`main.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2106_04777` |
| :--- | :--- |
| Sec. 3.1, Block size & mode compatibility (`main.tex:184-190`) | `hcaBlockSize`, `hcaCryptoCipher`, `hcaCryptoCipher_correct`, `hca_cbc_roundtrip`, `hca_ofb_roundtrip`, `hca_cfb_roundtrip`, `hca_ctr_roundtrip` |
| Sec. 3.2, Eq. (1) `\label{eq_1}`, normalized spatial entropy & valid keys (`main.tex:191-223`) | `normalizedSpatialEntropy`, `normalizedSpatialEntropy_eq_sum`, `normalizedSpatialEntropy_nonneg`, `normalizedSpatialEntropy_le_one`, `normalizedSpatialEntropy_uniform`, `keySubstringPMF`, `IsValidHCAKey`, `not_isValidHCAKey_const`, `exists_validHCAKey` |
| Sec. 3.2, Table 1 `\label{subsec:ValidKeys_relation}`, keyspace cardinalities (`main.tex:197, 208-220`) | `card_leftToggleRules`, `card_rightToggleRules`, `card_hcaKey`, `card_hcaKey_table1` |
| Sec. 3.3.1, Toggle & border rules, Eqs. (2)–(3) `\label{generateRP}`, `\label{generateRB}` (`main.tex:230-275`) | `ToggleDirection`, `CARule`, `IsLeftToggle`, `IsRightToggle`, `IsToggle`, `IsBorderRule`, `isLeftToggle_rule135`, `isRightToggle_rule169`, `isLeftToggle_rule30`, `isBorderRule_left_rule15`, `createRuleMain`, `createRuleBorder`, `createRuleMain_isToggle`, `createRuleBorder_isBorderRule`, `createRuleBorderTable_zero_eq_not_main`, `isBorderRule_iff_four_rules` |
| Sec. 3.3.2–3.4, Eqs. (4)–(10) `\label{bitPreImageBorderLeft}`–`\label{eq:rotacao8}` (`main.tex:277-390`) | `shiftLeft`, `shiftRight`, `shiftDir`, `forwardStepAt`, `forwardStep`, `forwardStepAt_eq_shift`, `backwardStep`, `backwardStepAt`, `backwardStep_left_border_eq`, `backwardStep_right_border_eq`, `backwardStep_left_main_eq`, `backwardStep_right_main_eq` |
| Sec. 3.5, Algorithms 1 & 2 `\label{alg:cipher}`, `\label{alg:decipher}` (`main.tex:401-455`) | `hcaCipherGen`, `hcaDecipherGen`, `hcaCipher`, `hcaDecipher`, `keySchedule_alignment`, `hcaDecipherGen_hcaCipherGen`, `hcaCipherGen_hcaDecipherGen`, `hcaDecipher_hcaCipher`, `hcaCipher_hcaDecipher`, `hcaCipherPerm`, `hcaCipher_bijective` |
| Sec. 4, **Theorem 1** `\label{theorem:reversibility}` (`main.tex:458-520`) | `forwardStep_backwardStep`, `backwardStep_forwardStep`, `theorem_reversibility_at`, `theorem_reversibility`, `theorem_reversibility_hca`, `hcaForwardStep_hcaBackwardStep`, `hcaBackwardStep_hcaForwardStep`, `forwardStepPerm`, `hcaForwardStepPerm`, `hcaForwardStep_bijective`, `nonvacuity_theorem_reversibility`, `sharpness_not_reversible_of_non_toggle_main`, `sharpness_not_reversible_of_mismatched_direction` |
| Sec. 5, Self-inverse toggle rule & Moore machine (`main.tex:523-541`) | `IsLeftToggle.involutive`, `IsRightToggle.involutive`, `MooreMachine`, `hcaBackwardMoore`, `hcaBackwardMoore_computes_backwardLeftOrder`, `rule30_rule15_example_trace`, `rule30_rule15_example_preimage` |
| Sec. 5, Cyclic graph, even degree & Hamiltonian circuits (`main.tex:541-546`) | `deBruijnDigraph`, `backwardMainDigraph`, `backwardMainDigraph_iso_deBruijn`, `backwardMainDigraph_outDegree`, `backwardMainDigraph_inDegree`, `backwardMainDigraph_even_totalDegree`, `IsDirectedHamiltonianCycle`, `deBruijnDigraph_exists_hamiltonianCycle`, `backwardMainDigraph_exists_hamiltonianCycle`, `hca_backwardMainDigraph_exists_hamiltonianCycle`, `backwardMainDigraph_r1_card_hamiltonianCycles`, `rule30_hamiltonianCycles` |
| Sec. 6.1–6.3, Entropy, avalanche difference & collision-freeness (`main.tex:548-596`) | `flipBit`, `avalancheDiff`, `plaintextAvalanche_ne_zero`, `hcaCipher_collisionFree` |

## Upstream Libraries Reused

- `Cslib.Foundations.Data.BitString` (`Cslib.BitString`, `Cslib.BooleanFunction`) and `CslibFrontier.Foundations.Data.BitString.Basic` (`BitString.equivFin`, `BitString.card`, XOR group lemmas)
- `Cslib.Computability.Automata.DA.Basic` (`Cslib.Automata.DA`, `Cslib.FLTS`)
- `CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST` (`Cslib.Multidigraph.natCard_isEulerianCircuit`, `IsEulerianCircuit`, `IsInArborescence`, `reflTransGen_of_iterate_eq`)
- `CslibFrontier.Crypto.Computational.Encryption.Cipher` (`Cslib.Crypto.Cipher`, `Cipher.Correct`)
- `CslibFrontier.Crypto.Primitives.BlockCipher.Modes` (`cbcEncryptBlocks`/`cbcDecryptBlocks`, `ofbEncryptBlocks`/`ofbDecryptBlocks`, `cfbEncryptBlocks`/`cfbDecryptBlocks`, `ctrEncryptBlocks`/`ctrDecryptBlocks`)
- `CslibFrontier.Probability.Entropy` (`Cslib.Probability.PMF.entropy`)
- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
