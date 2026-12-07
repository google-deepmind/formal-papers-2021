# Random Access Based on Maximum Average Distance Code for Massive MTC in Cellular IoT Networks (`arXiv:2105.12871v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the coding-theoretic, hypergraph-decoding, and probabilistic analytical results from Carlos A. Astudillo, Ekram Hossain, and Nelson L. S. da Fonseca, *"Random Access Based on Maximum Average Distance Code for Massive MTC in Cellular IoT Networks"* (`arXiv:2105.12871v1`).

## Source & Attribution

- **Title**: *Random Access Based on Maximum Average Distance Code for Massive MTC in Cellular IoT Networks*
- **Author(s)**: Carlos A. Astudillo, Ekram Hossain, Nelson L. S. da Fonseca
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.12871 (`arXiv:2105.12871v1`); arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, constructions, lemmas, and theorems in Sections II–V of `arXiv:2105.12871v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no open-conjecture assumptions, and no additional axioms. Section V of the paper also reports empirical Monte Carlo simulation plots (`10^5` iterations) validating the closed-form analytical formulas; the analytical formulas themselves and their regime comparisons are proved in full, while numerical Monte Carlo runs are outside the scope of deductive proof.

## Formalization Architecture

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General average Hamming distance & Fu–Klove–Shen theory | [`PaperLib.InformationTheory.Coding.AverageDistance`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/AverageDistance.lean) | `PaperLib.InformationTheory.avgHammingDist`, `PaperLib.InformationTheory.coordSymbolFreq`, `PaperLib.InformationTheory.avgHammingDist_eq_sum_one_sub_sum_sq`, `PaperLib.InformationTheory.avgHammingDist_le`, `PaperLib.InformationTheory.IsMaxAvgDistCode`, `PaperLib.InformationTheory.prefixSumModWord`, `PaperLib.InformationTheory.prefixSumModCode`, `PaperLib.InformationTheory.isMaxAvgDistCode_iff_forall_coordSymbolFreq_eq` |
| Section II-A–II-C: Preliminaries, Eqs. (1)–(5), $\mathcal{P}1/\mathcal{P}2$, Theorem 1, $(n,q,k)$-OptCeRA & Table I | [`Papers.arxiv_2105_12871.MadCode`](Papers/arxiv_2105_12871/MadCode.lean) | `codewordProb`, `coordProb`, `expectedHammingDist_eq_sum_one_sub_sum_sq`, `IsMADCode`, `probP2Objective_le`, `probP2Objective_eq_iff`, `theorem_one_madCode_iff`, `exists_isMADCode_card_eq`, `optCeRAWord`, `optCeRACode`, `isMADCode_optCeRACode`, `table_one_optCeRA_two_eight`, `ceraCode`, `not_isMADCode_ceraCode` |
| Section II-D–II-F: Hypergraph model, Definitions 1–2, Lemma 1, Figure 1 example | [`Papers.arxiv_2105_12871.HypergraphDecoding`](Papers/arxiv_2105_12871/HypergraphDecoding.lean) | `codewordEdge`, `codeUniformHypergraph`, `codeHypergraph`, `codeHypergraph_isPartite`, `codeHypergraph_isUniform`, `detectedVertexFinset`, `inferredCodewords`, `inferredCodewordsEquivInducedEdges`, `card_inferredCodewords_eq_size_induce`, `card_superframeInferredCodewords_ceraCode_two_four_eight`, `example_section_two_optCeRA_two_eight_two` |
| Section III: Binomial contention space & RA metrics ($N_C, N_S, P_N, P_{\mathrm{alloc}}, P_S, \mathbb{E}[\eta]$) | [`Papers.arxiv_2105_12871.AnalyticalModel`](Papers/arxiv_2105_12871/AnalyticalModel.lean) | `superframePMF`, `superframeProb`, `superframeExpectation`, `contendingDevices`, `superframeProb_contendingDevices_eq`, `hasLaw_contendingDevices_binomial`, `expectedSelectedCodewords_eq`, `expectedNonCollidedCodewords_eq`, `nonCollisionProb_eq_div`, `resourceAllocProb`, `raSuccessProb`, `expectedGrantUtil` |
| Section III: Theorem 2 ($\mathbb{E}[V]$) & Eq. (6) | [`Papers.arxiv_2105_12871.ExpectedValidCodewords`](Papers/arxiv_2105_12871/ExpectedValidCodewords.lean) | `expectedValidCodewords`, `one_le_expectedValidCodewords`, `expectedSelectedCodewords_le_expectedValidCodewords`, `expectedGrantUtil_le_one`, `superframe_grantUtil_eq`, `expectedValidCodewords_eq_sum_incExc`, `theorem_two_expectedValidCodewords`, `theorem_two_expectedValidCodewords_subAlphabet`, `expectedValidCodewords_optCeRA`, `expectedValidCodewords_cera` |
| Sections IV–V: Performance comparison & LTE-M / NOMA witness | [`Papers.arxiv_2105_12871.PerformanceComparison`](Papers/arxiv_2105_12871/PerformanceComparison.lean) | `optCeRA_lt_cera_expectedValidCodewords`, `optCeRA_le_cera_expectedValidCodewords`, `optCeRA_le_cera_resourceAllocProb`, `optCeRA_lt_cera_resourceAllocProb`, `optCeRA_le_cera_raSuccessProb`, `optCeRA_eq_cera_raSuccessProb_of_le`, `optCeRA_lt_cera_raSuccessProb`, `optCeRA_gt_cera_expectedGrantUtil`, `section_five_lte_m_noma_witness` |

## Formalization Notes

- **Nonempty codebooks in Theorem 1**: In `theorem_one_madCode_iff` and `theorem_one_madCode_iff_of_pos`, we make the paper's implicit assumption `C.Nonempty` explicit (as Section II-A–B divides by $M = |C|$ and $M^2$; the empty codebook $C = \emptyset$ has `coordProb = 0`).
- **Coordinate indexing**: Codeword coordinates are 0-indexed over `Fin n`, so coordinate $i \in \{0, \dots, n-1\}$ corresponds to the $(i+1)$-th coordinate in the paper's 1-based notation $c_n c_{n-1} \cdots c_1$.
- **Expected grant utilization**: In Section III, the paper approximates $\mathbb{E}[\eta] = \mathbb{E}[(C \cdot P_{\mathrm{alloc}}) / (V \cdot P_{\mathrm{alloc}})] \approx \mathbb{E}[C] / \mathbb{E}[V]$. The formalization proves the exact pointwise cancellation `(C(ω) * P_alloc) / (V(ω) * P_alloc) = C(ω) / V(ω)` (`superframe_grantUtil_eq`) and defines `expectedGrantUtil` directly as the analytical ratio `𝔼[C] / 𝔼[V]`.
