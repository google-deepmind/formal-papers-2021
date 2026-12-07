# Joint aggregation of cardinal and ordinal evaluations with an application to a student paper competition (`arXiv:2101.04765v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dorit S. Hochbaum and Erick Moreno-Centeno, *"Joint aggregation of cardinal and ordinal evaluations with an application to a student paper competition"* (`arXiv:2101.04765v1`).

All definitions, mathematical programming formulations, convexity embeddings, complexity reductions, numerical verifications, and partial-order theorems in this formalization are verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references are to the compiled LaTeX source `2013-07-02.SPC.tex` (`arXiv:2101.04765v1`) and Figure 1 (`2013-07-02.SPC_conflicts.pdf`).

### 1. Rank-Comparison Direction in `\eqref{eqn:partial}` (`2013-07-02.SPC.tex:1087–1095`)

### Note

Throughout the paper, ordinal rankings follow the `1 = best` convention (Section 3, L556; Section 4.1, L721; Section 5 Remark, L1029–1030; Table 4, L1126–1155), so a better ordinal evaluation corresponds to a *smaller* numerical value $\bm{x}^{(o)}(a) < \bm{x}^{(o)}(b)$, whereas cardinal ratings $\bm{x}^{(c)}$ satisfy `high = best` ($\bm{x}^{(c)}(a) > \bm{x}^{(c)}(b)$).

In Section 5 (`\eqref{eqn:partial}`, `2013-07-02.SPC.tex:1087–1095`), the printed condition for $a\ P\ b$ reverses the inequality on $\bm{x}^{(o)}$, writing:
- $\bm{x}^{(c)}(a) > \bm{x}^{(c)}(b)$ and $\bm{x}^{(o)}(a) \ge \bm{x}^{(o)}(b)$, or
- $\bm{x}^{(c)}(a) \ge \bm{x}^{(c)}(b)$ and $\bm{x}^{(o)}(a) > \bm{x}^{(o)}(b)$.

On the published Table 4 consensus data (`tab:results`, L1126–1155), this literal inequality disagrees with Section 6(a), Section 6(b), and Figure 1 (`fig:conflicts`):
1. Paper 14 ($\bm{x}^{(c)} = 7.5, \bm{x}^{(o)} = 9$) and Paper 54 ($\bm{x}^{(c)} = 7, \bm{x}^{(o)} = 3$) satisfy $\bm{x}^{(c)}(14) > \bm{x}^{(c)}(54)$ and $\bm{x}^{(o)}(14) \ge \bm{x}^{(o)}(54)$, making $14\ P\ 54$ under the literal formula rather than $14\ I\ 54$ as stated in Section 6(a) (`L1274–1276`) and depicted by the `54 → 14` conflict edge in `fig:conflicts`.
2. Paper 57 ($\bm{x}^{(c)} = 7, \bm{x}^{(o)} = 1$) and Paper 20 ($\bm{x}^{(c)} = 2.5, \bm{x}^{(o)} = 53$) satisfy $\bm{x}^{(c)}(57) > \bm{x}^{(c)}(20)$ while $\bm{x}^{(o)}(57) < \bm{x}^{(o)}(20)$, making them incomparable ($57\ I\ 20$) under the literal formula rather than placing Paper 20 strictly lowest as stated in Section 6(b) (`L1277–1278`).

### Counterexamples and Repair in Lean

- **Literal definition**: `Papers.arxiv_2101_04765.prometheeLiteralPref` (`Papers/arxiv_2101_04765/Defs.lean`).
- **Disproofs under standard Lean axioms (`Papers/arxiv_2101_04765/ResultsAndErrata.lean`)**:
  - `Papers.arxiv_2101_04765.prometheeLiteralPref_paper14_paper54` proves `prometheeLiteralPref spcConsensusRating spcConsensusRank 13 53` ($14\ P\ 54$ in 0-based `Fin 58` indexing).
  - `Papers.arxiv_2101_04765.prometheeLiteralPref_paper57_paper20_incomp` and `Papers.arxiv_2101_04765.not_prometheeLiteralPref_all_gt_paper20` refute comparability and the lowest-paper property for Paper 20 (`19`) under `prometheeLiteralPref`.
- **Amended definition and positive verification**: `Papers.arxiv_2101_04765.prometheePref` flips the ordinal comparisons to $\bm{x}^{(o)}(a) \le \bm{x}^{(o)}(b)$ and $\bm{x}^{(o)}(a) < \bm{x}^{(o)}(b)$, yielding a strict partial order (`isStrictOrder_prometheePref`), an exhaustive `(P, T, I)` partition (`promethee_trichotomy`), and the conflict-edge characterization (`prometheeIncomp_iff_conflict`). Under `prometheePref`, all claims in Section 6(a)–(c) and `fig:conflicts` hold (`spc_paper14_incomp_paper54`, `spc_paper57_incomp_paper14`, `spc_paper20_lowest`, `spc_block_c_above_20`, `spc_block_c_below_mid`, `spc_block_c_below_rest`, `spc_midBlock_mutually_tied`, `spc_conflicts_iff`). Note also that in Section 6(c) (`L1281–1283`), every paper in `{5, 21, 23, 52}` strictly dominates every paper in `{1, 38, 18, 16, 22, 28, 50, 55}` under `P`, satisfying the weaker phrase *"lower than or equal to"* in particular.

### 2. Minor Editorial and Notation Notes

1. **Paper reference typo in Section 6 item 3 (`2013-07-02.SPC.tex:1184`)**: The sentence *"while judge 30, who evaluated paper 14, was remarkably strict"* refers to Paper 54 rather than Paper 14, matching Table 5 (`L1218`) and Table 7 (`L1257`) (Tables 5–7) and lines `1187–1188` (*"paper 54-judge 30"*).
2. **Notation slips (`2013-07-02.SPC.tex:1085, 1407`)**: Line `1085` writes *"the consensus rating $\bm{x}^{(o)}$"* for *"the consensus ranking $\bm{x}^{(o)}$"*, and line `1407` writes *"the consensus ranking $\textsf{rank}(\bm{x}^{(cat)})$"* for *"the consensus ranking $\bm{x}^{(o)}$"*.
3. **Evaluation domain macro in Section 4.2 (`2013-07-02.SPC.tex:771, 773`)**: The references to $\mathcal{B}^{(k)}$ in the description of $g^{(k)}_i$ and $f^{(k)}_{ij}$ denote the cardinal evaluated subset $\mathcal{A}^{(k)}$ (matching the notation introduced at `L673` and used in Section 5, `L1072`, `L1079`).

## Source & Attribution

- **Title**: *Joint aggregation of cardinal and ordinal evaluations with an application to a student paper competition*
- **Author(s)**: Dorit S. Hochbaum, Erick Moreno-Centeno
- **Copyright**: Copyright © 2021 Dorit S. Hochbaum, Erick Moreno-Centeno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04765 (`arXiv:2101.04765v1`); arXiv cs.AI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

- **Compiled source covered**: `2013-07-02.SPC.tex` (lines 1–1461 up to `\end{document}`) together with Figure 1 (`2013-07-02.SPC_conflicts.pdf`). Uncompiled appendix lines 1468–1593 appearing after `\end{document}` are excluded.
- **Axioms used**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); no external axiom declarations or conjectured hypotheses are used.
- **Private competition dataset**: Section 4.5 and Section 6 report aggregate distances computed from the full unpublished 63-judge × 58-paper 2007 MSOM Student Paper Competition evaluation dataset (`0.1606`, `7.3611`, `13.8500`, `8.16667`, `13.9333`) as well as identifying top outlier papers from that dataset. Because only Table 4 and the selected judge/paper sub-tables (Tables 2–3 and 5–11 of Tables 1–11) are included in the source paper, all mathematical models, convexity theorems, separation-penalty identities, complexity proofs, published Table 4 and Tables 5–7 arithmetic verifications, and Section 6(a)–(c) / Figure 1 partial-order properties are formalized in full without needing the raw 63-judge matrix.
- **Equation `\eqref{eqn:partial}` discrepancy (repaired)**: In Section 5 (`2013-07-02.SPC.tex:1087–1095`), the printed PROMETHEE strict-preference inequalities compare consensus rankings $\bm{x}^{(o)}$ in the same direction as cardinal ratings $\bm{x}^{(c)}$, conflicting with the paper's `1 = best` ordinal ranking convention. Under the literal printed inequalities (`prometheeLiteralPref`), Paper 14 dominates Paper 54 (`prometheeLiteralPref_paper14_paper54`) and Papers 57 and 20 are incomparable (`prometheeLiteralPref_paper57_paper20_incomp`, `not_prometheeLiteralPref_all_gt_paper20`). Under the repaired `1 = best` definition (`prometheePref`), all partial-order properties in Section 6(a)–(c) and `fig:conflicts` hold (`spc_paper14_incomp_paper54`, `spc_paper57_incomp_paper14`, `spc_paper20_lowest`, `spc_block_c_above_20`, `spc_block_c_below_mid`, `spc_block_c_below_rest`, `spc_midBlock_mutually_tied`, `spc_conflicts_iff`). See `## Formalization Notes` for details.

## Module Structure

### Paper Formalization (`Papers.arxiv_2101_04765`)

- **`Papers/arxiv_2101_04765.lean`** — Root export module for `Papers.arxiv_2101_04765`.
- **`Papers/arxiv_2101_04765/Defs.lean`** — Score-induced ranking `scoreRank` (and the Section 4.1 example `scoreRank_example`), standalone cardinal/ordinal consensus objectives (`npckConsensusObj`, `npksConsensusObj`, `npksRelaxedObj`) and convexity/relaxation bounds, the `(CAT)` model (`catObjective`, `catNonlinearObjective`, `catObjective_eq_catNonlinearObjective` accounting for the Section 5 Remark polarity reversal, `catConvexPenalty`, `catConvexObjective`, `catConvexObjective_eq_sdObjective`, `convexOn_catConvexObjective`, `catObjective_int_le_catConvexObjective`), judge and object separation-penalty decompositions (`judgeSeparationPenalty`, `objectSeparationPenalty`, `sum_objectSeparationPenalty_eq_sum_judgeSeparationPenalty`), and the PROMETHEE `(P, T, I)` relation (`prometheeLiteralPref`, `prometheePref`, `prometheeTie`, `prometheeIncomp`, strict-order/equivalence/trichotomy/conflict theorems).
- **`Papers/arxiv_2101_04765/NPHardness.lean`** — Decision formulation for `(CAT)` (`CATInstance`, `catDecisionObj`, `catLanguage`) matching `\eqref{eqn:simultnonlinear}`, shift invariance (`catDecisionObj_add_const`), bounded-integer vs. real feasibility (`catLanguage_mem_iff_exists_real`), prefix-free unary list encoding (`encodeCAT`, `encodeCAT_injective`), concrete yes/no non-vacuity witnesses (`yesWitnessCAT`, `noWitnessCAT`), and unconditional strong $\mathrm{NP}$-hardness of `(CAT)` (`kemenyConsensusToCAT`, `kemenyConsensusToCAT_mem_iff`, `computableInPolyTime_kemenyConsensusToCAT`, `polyTimeManyOneReducible_kemenyConsensus_cat`, `polyTimeManyOneReducible_threeSAT_cat`, `catLanguage_isStronglyNPHard`, `catLanguage_isNPHard`).
- **`Papers/arxiv_2101_04765/ResultsAndErrata.lean`** — Complete Table 4 data over `Fin 58` (`spcConsensusRating`, `spcConsensusRank`, `spcCATRating`, `spcCATRank`) with consistency verification (`scoreRank_spcCATRating_eq`, `spcConsensusRank_self_consistent`, `spcCAT_reverses_14_54`), Tables 5–7 Field Contribution and adjusted-FC checks (`paper14Table7AdjustedFC`, `paper54Table7AdjustedFC`) for Papers 14 and 54, disproofs of literal `\eqref{eqn:partial}`, and verification of Section 6(a)–(c) and `fig:conflicts` under `prometheePref`.

### Shared Foundations (`PaperLib`)

- **`PaperLib/Optimization/SocialChoice/SeparationDeviation.lean`** — Paper-independent framework (`SocialChoice` namespace): gap consistency and potential theorem (`IsConsistentGap`, `isConsistentGap_iff_exists_potential`), evaluated/common domains (`evalDomain`, `commonDomain`), general Separation–Deviation objective and convexity (`sdObjective`, `convexOn_sdObjective`), Normalized Projected Cook–Kress distance (`npckConst`, `npckDist`, nonnegativity, symmetry, upper bound `npckDist_le_one`, zero-distance characterization, sharpness witness, SD embedding), Normalized Projected Kemeny–Snell distance (`ordinalSign`, `ordinalGap`, `npksConst`, `npksDist`, bounds, pairwise exact formula, sharpness), and piecewise-linear convex ranking penalty (`npksConvexPenalty`, convexity, integer upper-bound property).
- **`PaperLib/Computability/Complexity/KemenyConsensus.lean`** — Canonical Kemeny Consensus decision problem over partial rankings (`Computability` namespace): `KemenyConsensusInstance`, `kemenyConsensusObj`, `kemenyConsensusLanguage`, order-compression equivalence (`exists_fin_rank_le_of_linearOrder`, `exists_fin_rank_le_iff_linearOrder`), unary bit-string encoding (`encodeKemenyConsensus`, polynomial-time field/token extractors), benchmark witnesses, and unconditional strong $\mathrm{NP}$-hardness via Karp reduction from Vertex Cover (`vertexCoverToKemenyConsensus`, `kemenyConsensusLanguage_isStronglyNPHard`, `kemenyConsensusLanguage_isNPHard`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2101_04765'
```
