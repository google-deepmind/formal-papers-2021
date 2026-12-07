# The Metric Dimension of the Zero-Divisor Graph of a Matrix Semiring

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Dolžan, *"The metric dimension of the zero-divisor graph of a matrix semiring"*, `arXiv:2111.07717v1` (submitted 2021-11-15).

## Formalization Notes

The notes below record three minor statement discrepancies identified while formalizing David Dolžan, *"The metric dimension of the zero-divisor graph of a matrix semiring"*, `arXiv:2111.07717v1` (2021-11-15), together with the corresponding Lean 4 counterexamples and amended statements.

---

### 1. Summation Index Condition $ij \neq 0$ vs. $i + j \neq 0$ in Lemma 3.6, Remark 3.7, and Theorem 3.11

- **Source location (`arXiv:2111.07717v1`)**: `main.tex`, Lemma 3.6 (``, line 268), Remark 3.7 (``, line 280), and Theorem 3.11 (``, line 348; also referenced in its proof on lines 355, 361, and 364).
- **Note**: The displayed double sums write $\sum_{i, j = 0\ \&\ ij \neq 0}^{n - 2} \binom{n}{i}\binom{n}{j}(t_{i, j} - 1)$. Under the literal multiplicative condition $ij \neq 0$, every pair $(i, 0)$ with $1 \le i \le n - 2$ (corresponding to strata $T_{I, \emptyset}$ with $1 \le |I| \le n - 2$) and every pair $(0, j)$ with $1 \le j \le n - 2$ (corresponding to strata $T_{\emptyset, J}$ with $1 \le |J| \le n - 2$) is omitted from the sum. By contrast, the definition of $W_R$ (line 261), the proof of Lemma 3.6 (line 272), and Remark 3.7 (line 361) range over all pairs $(I, J)$ with $\emptyset \subseteq I, J \subsetneq N_n$, $I \cup J \neq \emptyset$, and $|I|, |J| \le n - 2$, which corresponds to $(i, j) \neq (0, 0)$, i.e., $i + j \neq 0$. At $n = 3$, $|V(\Gamma(M_3(\mathbb{B})))| = 246$ and $|W_R| = \mathrm{dim}_M(\Gamma(M_3(\mathbb{B}))) = 4 + 72 + 72 + 54 = 202$, whereas the literal condition $ij \neq 0$ retains only $(i, j) = (1, 1)$ and evaluates to $4 + 54 = 58 \neq 202$.
- **Lean counterexample**: `Papers.arxiv_2111_07717.literal_mul_ne_zero_formula_three_ne_metricDim` and `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_boolMatrix_three` in `Papers/arxiv_2111_07717/BooleanMatrices.lean`.
- **Amended statements**: `Papers.arxiv_2111_07717.card_boolResolvingFinset_int` (Lemma 3.6), `Papers.arxiv_2111_07717.twin_sum_le_card_of_isMetricGenerator` (Remark 3.7), and `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_boolMatrix` (Theorem 3.11) in `Papers/arxiv_2111_07717/BooleanMatrices.lean`, indexing the double sum by `p.1 + p.2 ≠ 0`.

---

### 2. Proper-Subset Condition $I, J \subsetneq N_n$ in Lemma 3.2

- **Source location (`arXiv:2111.07717v1`)**: `main.tex`, definition of $T_{I, J}$ (lines 192–193) and Lemma 3.2 (``, lines 199–202).
- **Note**: Lines 192–193 define $T_{I, J}$ for arbitrary subsets $I, J \subseteq N_n$, and Lemma 3.2 states that if $|I| = n - 1$ or $|J| = n - 1$, then $t_{I, J} = 1$, without restricting to proper subsets $I, J \subsetneq N_n$ (which is explicitly assumed in Lemma 3.3 on line 212). When $|I| = n - 1$ and $J = N_n$ ($n \ge 2$), the condition $J = N_n$ forces every entry of $A \in T_{I, J}$ to be zero, contradicting the requirement that the unique row $s \notin I$ be nonzero; hence $T_{I, N_n} = \emptyset$ and $t_{I, N_n} = 0 \neq 1$.
- **Lean counterexample**: `Papers.arxiv_2111_07717.boolStratumCard_three_univ_counterexample` in `Papers/arxiv_2111_07717/BooleanStrata.lean` ($n = 3$, $I = \{0, 1\}$, $J = \mathrm{Finset.univ}$, giving $|I| = 2 = 3 - 1$ and $t_{I, J} = 0$).
- **Formalized statement**: `Papers.arxiv_2111_07717.boolStratumCard_eq_one_of_card_eq_sub_one` in `Papers/arxiv_2111_07717/BooleanStrata.lean`, assuming `I ⊂ Finset.univ` and `J ⊂ Finset.univ`.

---

### 3. Nonempty Zero-Row/Column Union in Lemma 3.5 and Distinctness of Twin Vertices in Lemmas 4.2 and 4.3

- **Source location (`arXiv:2111.07717v1`)**: `main.tex`, Definition 2.1 (line 150), Lemma 3.5 (``, lines 238–241), Lemma 4.2 (``, lines 389–392), and Lemma 4.3 (``, lines 399–402).
- **Note**:
  1. Lemma 3.5 quantifies over all $I, J \subsetneq N_n$ without excluding $I = J = \emptyset$. For $I = J = \emptyset$ ($n \ge 1$), no element of $T_{\emptyset, \emptyset}$ has a zero row or zero column, so $T_{\emptyset, \emptyset} \cap Z(M_n(\mathbb{B})) = \emptyset$ (in particular $I_n \in T_{\emptyset, \emptyset}$ is not a vertex of $\Gamma(M_n(\mathbb{B}))$; cf. line 325, where $Z(M_n(\mathbb{B})) \setminus \{0\}$ is written with $I \cup J \neq \emptyset$).
  2. Definition 2.1 defines twins as *distinct* vertices $u \neq v$ satisfying $N(u) = N(v)$ or $N[u] = N[v]$. In Lemma 4.2, any nonzero zero-divisor $A \in Z(M_n(S))$ whose entries all lie in $\{0, 1\}$ (for instance $A = E_{00}$ for $n \ge 2$) satisfies $\mathrm{patt}(A) = A$, so $A$ and $\mathrm{patt}(A)$ are the same vertex rather than distinct twins; similarly, in Lemma 4.3, the two sums coincide when $\alpha_{ij} = \beta_{ij}$ for all $(i, j) \in \Lambda$.
- **Lean counterexamples**:
  - `Papers.arxiv_2111_07717.one_mem_boolStratum_empty_and_not_mem_zeroDivisors` in `Papers/arxiv_2111_07717/BooleanStrata.lean` ($1 \in T_{\emptyset, \emptyset}$ and $1 \notin Z(M_n(\mathbb{B}))$ for $n \ge 1$).
  - `Papers.arxiv_2111_07717.not_isTwin_pattVertex_stdMatrix_truncNat3` in `Papers/arxiv_2111_07717/GeneralAntiring.lean` ($A = E_{00} \in Z(M_2(\mathrm{TruncNat3})) \setminus \{0\}$ over the 3-element commutative finite entire antiring `TruncNat3`, where $\mathrm{patt}(A) = A$ and `¬ IsTwin a (pattVertex a)`).
- **Amended statements**:
  - `Papers.arxiv_2111_07717.pairwise_isTwin_boolStratumVertices` and `Papers.arxiv_2111_07717.twinSetoid_of_mem_boolStratumVertices` in `Papers/arxiv_2111_07717/BooleanStrata.lean` (for distinct vertices in $V(\Gamma(M_n(\mathbb{B})))$ and unconditionally for `SimpleGraph.twinSetoid`).
  - `Papers.arxiv_2111_07717.twinSetoid_pattVertex`, `Papers.arxiv_2111_07717.isTwin_pattVertex_of_ne`, `Papers.arxiv_2111_07717.twinSetoid_supportSumMatrix`, and `Papers.arxiv_2111_07717.isTwin_supportSumMatrix_of_ne` in `Papers/arxiv_2111_07717/GeneralAntiring.lean`.

## Source & Attribution

- **Title**: *The Metric Dimension of the Zero-Divisor Graph of a Matrix Semiring*
- **Author(s)**: David Dolžan
- **Copyright**: Copyright © 2021 David Dolžan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.07717 (`arXiv:2111.07717v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, remarks, and theorems of `arXiv:2111.07717v1` (Sections 1–4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars and no conditional open-conjecture hypotheses.

Whereas the preprint states its main result over commutative entire zero-sum-free semirings (antirings) and informally identifies $\{0, 1\} \subseteq S$ with the binary Boolean semifield $\mathbb{B}$, the Section 4 formalization establishes the results for arbitrary (not necessarily commutative and not necessarily additively idempotent on $1$) entire zero-sum-free semirings via the canonical Boolean character $S \to \mathbb{B}$ sending $0 \mapsto 0$ and nonzero elements to $1$. Alternating inclusion-exclusion formulas are stated over `ℤ` to preserve signed binomial terms without natural-number truncation, and three minor boundary/indexing discrepancies in `arXiv:2111.07717v1` are documented with counterexamples and sharp statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Principal Results |
|:--- |:--- |:--- |
| Sections 1 & 2: Introduction & Preliminaries | `Papers.arxiv_2111_07717.Preliminaries` (`Preliminaries.lean`) | Two-sided zero-divisor set $Z(S)$ (`zeroDivisors`), undirected zero-divisor graph $\Gamma(S)$ (`zeroDivisorGraph`), connectedness and Dolžan–Oblak diameter bound $\mathrm{diam}(\Gamma(S)) \le 3$ (`connected_zeroDivisorGraph`, `diam_zeroDivisorGraph_le_three`), metric representations $r(v \mid W)$ (`metricRep`), Definition 2.1 (`isTwin_iff_neighborSet_or_closedNeighborSet`), Lemma 2.2 (`mem_or_mem_of_isTwin_of_isMetricGenerator`), matrix units $E_{ij}$ (`stdMatrix`), zero-row/column supports (`zeroRows`, `zeroCols`), antiring matrix zero-divisor characterization (`matrix_mul_eq_zero_iff`, `mem_zeroDivisors_matrix_iff`), rectangular inclusion-exclusion (`card_noZeroRowColFinset_int`) |
| Section 3: Zero-divisor graph of Boolean matrices (part 1) | `Papers.arxiv_2111_07717.BooleanStrata` (`BooleanStrata.lean`) | Example 3.1 (`metricDim_zeroDivisorGraph_boolMatrix_two`: $|V(\Gamma(M_2(\mathbb{B})))| = 8$ and $\mathrm{dim}_M(\Gamma(M_2(\mathbb{B}))) = 2$), zero-row/column strata $T_{I, J}$ and cardinalities $t_{I, J}$ (`boolStratum`, `boolStratumCard`), Lemma 3.2 (`boolStratumCard_eq_one_of_card_eq_sub_one`), Lemma 3.3 (`boolStratumCard_int_eq`), Remark 3.4(2) (`boolStratumCardBySize`, `boolStratumCard_eq_of_card_eq`), Lemma 3.5 (`pairwise_isTwin_boolStratumVertices`), Lemma 3.8 (`dist_le_two_of_mem_boolStratum_card_one`), Lemma 3.9 (`dist_eq_three_of_disjoint_boolStratum`) |
| Section 3: Zero-divisor graph of Boolean matrices (part 2) | `Papers.arxiv_2111_07717.BooleanMatrices` (`BooleanMatrices.lean`) | Omitted representative set $R$ (`omittedRepSet`) and resolving set $W_R$ (`boolResolvingFinset`), Lemma 3.6 (`card_boolResolvingFinset_int`), Remark 3.7 (`twin_sum_le_card_of_isMetricGenerator`), Theorem 3.10 (`isMetricGenerator_boolResolvingFinset`), Theorem 3.11 (`metricDim_zeroDivisorGraph_boolMatrix`), evaluation $\mathrm{dim}_M(\Gamma(M_3(\mathbb{B}))) = 202$ (`metricDim_zeroDivisorGraph_boolMatrix_three`) |
| Section 4: The general case | `Papers.arxiv_2111_07717.GeneralAntiring` (`GeneralAntiring.lean`) | Definition 4.1 (`pattMatrix`, `pattVertex`, `boolPatternHom`), Lemma 4.2 (`twinSetoid_pattVertex`, `isTwin_pattVertex_of_ne`), Lemma 4.3 (`twinSetoid_supportSumMatrix`, `isTwin_supportSumMatrix_of_ne`), infinite-antiring remark (`not_isMetricGenerator_finset_of_infinite`) and two-element characterization (`ringEquivBoolSemifieldOfCardTwo`), $|Z(M_n(S))|$ inclusion-exclusion (`card_zeroDivisorsFinset_matrix_int`), Theorem 4.4 (`metricDim_zeroDivisorGraph_antiring_matrix`, `metricDim_zeroDivisorGraph_antiring_closed_form`), concrete evaluation on the 3-element commutative entire antiring `TruncNat3` (`metricDim_zeroDivisorGraph_truncNat3_two`: $\mathrm{dim}_M(\Gamma(M_2(\mathrm{TruncNat3}))) = 16$) |
| Umbrella | `Papers.arxiv_2111_07717` (`Papers/arxiv_2111_07717.lean`) | Re-exports all modules in `namespace Papers.arxiv_2111_07717` |
