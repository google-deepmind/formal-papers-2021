# The Complexity of Checking Partial Total Positivity (`arXiv:2103.08742v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Carter and Charles Johnson, *The Complexity of Checking Partial
Total Positivity* (`arXiv:2103.08742v2`, 2021), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Maximal Bicliques Under Single-Vertex Deletion (`arXiv:2103.08742v2`, Section 4, `main.tex` line 142)

- **Source location**: `arXiv:2103.08742v2`, Section 4 (*Algorithms for Checking Partial TP*), concluding remark (`main.tex`, line 142):
  > *"This is a generalization of the algorithm presented earlier in this section because that algorithm may be obtained from the observation that, if vertices $a_i$ and $b_j$ in bipartite graph $G$ do not have an edge between them, the set of maximal bicliques of $G$ is the union of the sets of maximal bicliques in $G - a_i$ and $G - b_j$."*
- **Mathematical note**:
  When vertices $a_i$ and $b_j$ have no edge between them ($G(a_i, b_j) = \mathrm{false}$), no biclique of $G$ can contain both $a_i$ and $b_j$. Consequently, every maximal biclique of $G$ avoids either $a_i$ or $b_j$ and is therefore a maximal biclique of $G - a_i$ or of $G - b_j$:
  $$\mathrm{MaxBicliques}(G) \subseteq \mathrm{MaxBicliques}(G - a_i) \cup \mathrm{MaxBicliques}(G - b_j).$$
  Conversely, every maximal biclique of $G - a_i$ or $G - b_j$ is a biclique of $G$ and is contained in some maximal biclique of $G$, so $\mathrm{MaxBicliques}(G)$ coincides with the set of inclusion-maximal elements of $\mathrm{MaxBicliques}(G - a_i) \cup \mathrm{MaxBicliques}(G - b_j)$. Because total positivity is inherited by all submatrices, checking total positivity on all maximal bicliques of $G$ is indeed equivalent to checking total positivity on all maximal bicliques of $G - a_i$ and of $G - b_j$, so the paper's deduction of the recursive algorithm of Theorem 2 from Theorem 3 holds without change.
  However, a maximal biclique $(I, J)$ of $G - a_i$ whose right part $J$ avoids $b_j$ and is completely adjacent to $a_i$ in $G$ extends to the strictly larger biclique $(I \cup \{a_i\}, J)$ in $G$, so the literal set equality $\mathrm{MaxBicliques}(G) = \mathrm{MaxBicliques}(G - a_i) \cup \mathrm{MaxBicliques}(G - b_j)$ need not hold.
- **Formalized counterexample**:
  `Papers.arxiv_2103_08742.maxBicliqueUnionCounterexample` and
  `Papers.arxiv_2103_08742.isMaximalBiclique_deleteLeft_counterexample_not_maximal_in_full`
  (`Papers/arxiv_2103_08742/Algorithms.lean`) exhibit a $3 \times 2$ bipartite graph $G$ in which every vertex has degree at least $1$ and $G(0, 0) = \mathrm{false}$, such that $(\{0\}, \{1\})$ in $G - a_0$ (lifting to $(\{1\}, \{1\})$ in $G$) is a maximal biclique of $G - a_0$ but is not a maximal biclique of $G$ because it is strictly contained in the biclique $(\{0, 1\}, \{1\})$ of $G$; `Papers.arxiv_2103_08742.not_forall_isMaximalBiclique_deleteLeft_lifts_to_isMaximalBiclique` directly refutes the literal lifting claim.
- **Amended formal statements**:
  - `Papers.arxiv_2103_08742.isMaximalBiclique_deleteLeft_or_deleteRight_of_isMaximalBiclique` (inclusion $\mathrm{MaxBicliques}(G) \subseteq \mathrm{MaxBicliques}(G - a_i) \cup \mathrm{MaxBicliques}(G - b_j)$),
  - `Papers.arxiv_2103_08742.exists_isMaximalBiclique_superset_of_deleteLeft` and `Papers.arxiv_2103_08742.exists_isMaximalBiclique_superset_of_deleteRight` (every maximal biclique of $G - a_i$ or $G - b_j$ is contained in a maximal biclique of $G$),
  - `Papers.arxiv_2103_08742.InDeletedMaximalBicliqueUnion` and `Papers.arxiv_2103_08742.isMaximalBiclique_iff_maximal_in_deletedUnion` (exact characterization of $\mathrm{MaxBicliques}(G)$ as the inclusion-maximal elements of $\mathrm{MaxBicliques}(G - a_i) \cup \mathrm{MaxBicliques}(G - b_j)$),
  - `Papers.arxiv_2103_08742.forall_isMaximalBiclique_isTotallyPositive_iff_deleteRow_and_deleteCol` (equivalence of the maximal-biclique total-positivity criterion on $G$ with its conjunction on $G - a_i$ and $G - b_j$).

### 2. Computability of the Sign Signature $(e_i)$ (`arXiv:2103.08742v2`, Section 3, `main.tex` lines 69 and 84–85)

- **Source location**: `arXiv:2103.08742v2`, Section 3 (*Partial TP is Co-NP-complete*), signature definition (`main.tex`, line 69) and Theorem 1 (`main.tex`, lines 84–85):
  > *"Both partial $(e_i)$-SSR and partial $(e_i)$-WSR are co-NP-complete for any signature $(e_i)$."*
- **Mathematical note**:
  Line 69 defines a sign signature $(e_i)$ as any sequence $e_i \in \{-1, 1\}$ ($i \ge 1$). Because there are uncountably many sequences $e : \mathbb{N} \to \mathbb{Z}$ with values in $\{-1, 1\}$ while $\mathrm{coNP}$ contains only countably many languages, the literal universal statement quantified over arbitrary uncomputable sequences cannot hold in full generality: encoding `Nat.Partrec.diagonalHaltingSet` into `Papers.arxiv_2103_08742.diagHaltingSignature` yields partial-SSR and partial-WSR decision problems that are not in $\mathrm{coNP}$. Under the standard complexity-theoretic hypothesis that $k \mapsto \mathrm{decide}(e_k = 1)$ is computable in unary polynomial time (`ComputableInPolyTime unaryUnit encodeBool`), both `partialSSRLanguage e` and `partialWSRLanguage e` are $\mathrm{coNP}$-complete (without any unproved complexity separation hypotheses), and concrete fixed signatures such as `allOnesSignature` (partial TP and partial TN) and `alternatingSignature` ($e_k = (-1)^k$) require no computability hypothesis.
- **Formalized counterexample**:
  `Papers.arxiv_2103_08742.diagHaltingSignature`,
  `Papers.arxiv_2103_08742.not_inCoNP_partialSSRLanguage_diagHalting`,
  `Papers.arxiv_2103_08742.not_inCoNP_partialWSRLanguage_diagHalting`,
  `Papers.arxiv_2103_08742.exists_isSignSignature_not_inCoNP_partialSSR_and_partialWSR`,
  `Papers.arxiv_2103_08742.not_forall_isSignSignature_isCoNPComplete_partialSSR`, and
  `Papers.arxiv_2103_08742.not_forall_isSignSignature_isCoNPComplete_partialWSR`
  (`Papers/arxiv_2103_08742/CoNPHardness.lean` and `CoNPCompleteness.lean`).
- **Amended formal statements**:
  - `Papers.arxiv_2103_08742.partialSSRLanguage_isCoNPComplete` and
    `Papers.arxiv_2103_08742.partialWSRLanguage_isCoNPComplete` ($\mathrm{coNP}$-completeness for any unary polynomial-time computable sign signature $e$),
  - `Papers.arxiv_2103_08742.partialTPLanguage_isCoNPComplete`,
    `Papers.arxiv_2103_08742.partialTNLanguage_isCoNPComplete`,
    `Papers.arxiv_2103_08742.partialSSRLanguage_alternating_isCoNPComplete`, and
    `Papers.arxiv_2103_08742.partialWSRLanguage_alternating_isCoNPComplete` (unconditional $\mathrm{coNP}$-completeness for partial TP, partial TN, and alternating sign regularity).

## Source & Attribution

- **Title**: *The Complexity of Checking Partial Total Positivity*
- **Author(s)**: Daniel Carter, Charles Johnson
- **Copyright**: Copyright © 2021 Daniel Carter, Charles Johnson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08742 (`arXiv:2103.08742v2`); arXiv cs.CC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live in `namespace Papers.arxiv_2103_08742` and are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 1, 2, and 4 formalize the algebraic,
combinatorial, Dodgson-condensation, operation-count, and recursive-splitting theorems over ordered
rings and fields (`Defs.lean`, `Dodgson.lean`, `Algorithms.lean`), together with multi-stack
Turing-machine polynomial-time (`Computability.InP`) decision procedures for conventional total
positivity (`ConventionalTP.lean`) and for partial total positivity and hereditary partial matrix
properties with $x \le c \lfloor \log_2 \max(m, n) \rfloor$ unspecified entries (`LogPartialTP.lean`).
Section 3 formalizes both the underlying algebraic and graph-theoretic reductions (`SignRegular.lean`)
and the full multi-stack Turing-machine complexity theory (`Computability.InNP`,
`Computability.IsNPComplete`, `Computability.InCoNP`, `Computability.IsCoNPHard`,
`Computability.IsCoNPComplete`, `Computability.PolyTimeManyOneReducible` from
`PaperLib.Computability.Complexity`): polynomial-time Bareiss integer determinants and rational
determinant sign decision (`PolyTimeDet.lean`), explicit polynomial-bit-size rational SSR matrix
construction (`PolyTimeSSR.lean`), $\mathrm{NP}$-completeness of **BALANCED BICLIQUE** via
Johnson's `[Joh87]` reduction from `Computability.cliqueLanguage` (`BalancedBiclique.lean`), and
$\mathrm{coNP}$-completeness of **PARTIAL $(e_i)$-SSR**, **PARTIAL $(e_i)$-WSR**, **PARTIAL TP**,
and **PARTIAL TN** (`PartialRatMatrix.lean`, `MinorVerifier.lean`, `CoNPHardness.lean`,
`CoNPCompleteness.lean`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1: Background (`main.tex`, lines 31–40) | `Papers/arxiv_2103_08742/Defs.lean` | `minor`, `IsTotallyPositive`, `IsTotallyNonnegative`, `contiguousMinor`, `IsContiguouslyPositive`, `IsContiguouslyNonnegative`, `IsInitiallyPositive`, `InitialMinorIndex`, `initialMinorIndexEquivProd`, `card_initialMinorIndex`, `sum_initialMinors_by_order` ($mn$ initial minors), `PartialMatrix`, `IsCompletion`, `HasTPCompletion`, `IsPartialTP`, `IsPartialTN`, `HasTPCompletion.isPartialTP` (necessity), `uncompletablePartialTPMatrix`, `exists_isPartialTP_and_not_hasTPCompletion` (non-sufficiency) |
| Section 2: TP in Cubic Time (`main.tex`, lines 41–65) | `Papers/arxiv_2103_08742/Dodgson.lean` | `det_eq_sub_div_det_interiorCore` (Desnanot–Jacobi–Sylvester identity), `fekete_three_term_identity`, `isTotallyPositive_iff_isContiguouslyPositive` (Fekete's Theorem), `isTotallyPositive_iff_isInitiallyPositive` (Initial-Minor Criterion), `contiguousMinorMatrix`, `dodgsonCondenseStep`, `dodgsonIter`, `dodgsonIter_eq_contiguousMinorMatrix`, `dodgsonIter_self_eq_det`, `dodgsonAllPositive_iff_isTotallyPositive`, `six_mul_sum_dodgsonMinorCount`, `sum_dodgsonOperationCost` ($\sum_{k=1}^{m-1}(m-k)(n-k)c = (3m^2n - m^3 - 3mn + m)c/6$), `nonTNContiguousMatrix`, `exists_isContiguouslyNonnegative_and_not_isTotallyNonnegative` |
| Sections 1–2: Conventional TP in `InP` (`main.tex`, lines 28, 33) | `Papers/arxiv_2103_08742/ConventionalTP.lean` | `conventionalTPLanguage`, `ratSquareMatrixTPLanguage`, `allContigPosDecider`, `computableInPolyTime_allContigPosDecider`, `allContigPosDecider_iff_isTotallyPositive`, `conventionalTPLanguage_inP`, `ratSquareMatrixTP_inP`, `yesWitnessConventionalTP_mem`, `noWitnessPartialTP_not_mem_conventional` |
| Section 3: Algebraic & Combinatorial Sign Regularity (`main.tex`, lines 66–105) | `Papers/arxiv_2103_08742/SignRegular.lean` | `IsSignSignature`, `IsWeaklySignRegular`, `IsStrictlySignRegular`, `IsPartialWSR`, `IsPartialSSR`, **Fact 1** (`exists_isStrictlySignRegular`, `exists_isWeaklySignRegular` over any linearly ordered field), `cliqueToBipartite`, `exists_isNClique_iff_hasBalancedBiclique_cliqueToBipartite`, `flipSignatureFrom`, `bipartiteReductionMatrix`, `hasBalancedBiclique_iff_exists_isSpecifiedSubmatrix`, `hasBalancedBiclique_iff_not_isPartialSSR`, `hasBalancedBiclique_iff_not_isPartialWSR`, `exists_reduction_partialSSR_and_partialWSR`, `MinorWitness`, `not_isPartialSSR_iff_exists_minorWitness`, `not_isPartialWSR_iff_exists_minorWitness`, `exists_reduction_partialTP_and_partialTN` |
| Section 3: Poly-Time Determinant Sign (`main.tex`, lines 91–93) | `Papers/arxiv_2103_08742/PolyTimeDet.lean` | `IntSquareMatrix`, `RatSquareMatrix`, `encodeIntSquareMatrix`, `encodeRatSquareMatrix`, `clearRowDenominators`, `computableInPolyTime_det_intSquareMatrix` (Bareiss fraction-free Gaussian elimination), `computableInPolyTime_clearRowDenominators`, `computableInPolyTime_det_pos_ratSquareMatrix`, `computableInPolyTime_det_nonneg_ratSquareMatrix`, `computableInPolyTime_det_lt_zero_ratSquareMatrix`, `computableInPolyTime_det_le_zero_ratSquareMatrix` |
| Section 3: Poly-Time Explicit SSR Matrix (`main.tex`, lines 77–80, 87) | `Papers/arxiv_2103_08742/PolyTimeSSR.lean` | `ssrShiftExponent`, `polySSRMatrixInt`, `polySSRMatrixRat`, `isStrictlySignRegular_polySSRMatrixInt`, `isStrictlySignRegular_polySSRMatrixRat` (Vandermonde + Cauchy–Binet), `natAbs_polySSRMatrixInt_lt` (polynomial bit-size bound), `computableInPolyTime_polySSREntryInt`, `computableInPolyTime_polySSREntryRat` |
| Section 3: Balanced Biclique NP-Completeness (`main.tex`, line 71, `[Joh87]`) | `Papers/arxiv_2103_08742/BalancedBiclique.lean` | `BalancedBicliqueInstance`, `encodeBalancedBiclique`, `balancedBicliqueLanguage`, `yesWitnessBalancedBiclique`, `noWitnessBalancedBiclique`, `balancedBicliqueLanguage_inNP`, `cliqueToBalancedBiclique`, `cliqueToBalancedBiclique_mem_iff`, `computableInPolyTime_cliqueToBalancedBiclique`, `polyTimeManyOneReducible_clique_balancedBiclique`, `polyTimeManyOneReducible_threeSAT_balancedBiclique`, `balancedBicliqueLanguage_isNPHard`, `balancedBicliqueLanguage_isNPComplete` |
| Section 3: Partial Rat Matrix Carrier & Verifier (`main.tex`, lines 84–104) | `Papers/arxiv_2103_08742/PartialRatMatrix.lean`, `MinorVerifier.lean` | `PartialRatMatrixInstance`, `encodePartialRatMatrix`, `partialSSRLanguage`, `partialWSRLanguage`, `partialTPLanguage`, `partialTNLanguage`, `yesWitnessPartialTP`, `noWitnessPartialTP`, `yesWitnessPartialTN`, `noWitnessPartialTN`, `partialSSRLanguage_inCoNP`, `partialWSRLanguage_inCoNP`, `partialTPLanguage_inCoNP`, `partialTNLanguage_inCoNP` |
| Section 3: Theorem 1 & Corollary 1 Co-NP-Completeness (`main.tex`, lines 84–104) | `Papers/arxiv_2103_08742/CoNPHardness.lean`, `CoNPCompleteness.lean` | `balancedBicliqueToPartialRatMatrix`, `computableInPolyTime_balancedBicliqueToPartialRatMatrix`, `polyTimeManyOneReducible_threeSAT_compl_partialSSRLanguage`, `polyTimeManyOneReducible_threeSAT_compl_partialWSRLanguage`, **Theorem 1** (`partialSSRLanguage_isCoNPHard`, `partialSSRLanguage_isCoNPComplete`, `partialWSRLanguage_isCoNPHard`, `partialWSRLanguage_isCoNPComplete`), **Corollary 1** (`partialTPLanguage_isCoNPComplete`, `partialTNLanguage_isCoNPComplete`), `alternatingSignature`, `diagHaltingSignature`, `exists_isSignSignature_not_inCoNP_partialSSR_and_partialWSR`, `not_forall_isSignSignature_isCoNPComplete_partialSSR`, `not_forall_isSignSignature_isCoNPComplete_partialWSR` |
| Section 4: Algorithms for Checking Partial TP (`main.tex`, lines 106–143) | `Papers/arxiv_2103_08742/Algorithms.lean` | `deleteRow`, `deleteCol`, **Theorem 2** (`isPartialTP_iff_deleteRow_and_deleteCol`), single-unspecified-entry criterion (`isPartialTP_iff_single_unspecified`), hereditary matrix properties (`IsHereditaryMatrixProperty`, `IsPartialHereditaryProperty`, `isPartialProperty_iff_deleteRow_and_deleteCol`, `isPartialHereditaryProperty_iff_deleteRow_and_deleteCol`, `IsHereditaryMatrixProperty.isPartialProperty_of_isCompletion`, `isPartialSSR_iff_deleteRow_and_deleteCol`, `isPartialWSR_iff_deleteRow_and_deleteCol`, `isPartialTN_iff_deleteRow_and_deleteCol`), $O(2^x n^3)$ and logarithmic unspecified-entry bounds (`numUnspecified`, `maxLeafSubproblems`, `maxLeafSubproblems_deleteRow_add_deleteCol_le`, `two_pow_le_pow_of_le_mul_log`, `two_pow_mul_cube_le_pow_add_three`), Chu–Vandermonde specified-minor bound (`sum_choose_mul_choose_Icc_min`, `sum_card_specifiedMinorSubsetsOfOrder_le`, `choose_add_sub_one_le_two_pow`), **Theorem 3** (`IsMaximalBiclique`, `exists_isMaximalBiclique_superset`, `bicliqueSubmatrix`, `isPartialTP_iff_forall_isMaximalBiclique`), vertex-deletion maximal-biclique relation (`isMaximalBiclique_deleteLeft_or_deleteRight_of_isMaximalBiclique`, `isMaximalBiclique_iff_maximal_in_deletedUnion`, `forall_isMaximalBiclique_isTotallyPositive_iff_deleteRow_and_deleteCol`, `maxBicliqueUnionCounterexample`, `not_forall_isMaximalBiclique_deleteLeft_lifts_to_isMaximalBiclique`) |
| Section 4: $O(\log n)$-Unspecified Partial TP in `InP` (`main.tex`, lines 28, 37, 120–128) | `Papers/arxiv_2103_08742/LogPartialTP.lean` | `logPartialHereditaryLanguage`, `logPartialPropertyLanguage`, `logPartialTPLanguage`, `logPartialHereditary_inP`, `logPartialProperty_inP`, `logPartialTPLanguage_inP`, `exists_polyTime_decider_isPartialTP_of_le_mul_log`, `exists_logPartialTPLanguage_witness` |
