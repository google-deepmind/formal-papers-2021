# Constructing Bounded Degree Graphs with Prescribed Degree and Neighbor Degree Sequences (`arXiv:2109.12993v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Constructing bounded degree graphs with prescribed degree and neighbor degree sequences*
- **Author(s)**: Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, Varun Srikanth
- **Copyright**: Copyright © 2021 Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, Varun Srikanth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.12993 (`arXiv:2109.12993v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete Lean 4 formalization of every compiled mathematical definition, lemma, theorem, counterexample, and repaired integer programming characterization in `main.tex` (`arXiv:2109.12993v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All graph-theoretic objects are formalized on canonical `SimpleGraph` and `Graph` carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `PaperLib.Combinatorics.SimpleGraph.ErdosGallai`, `PaperLib.Combinatorics.SimpleGraph.DegreeRealizations`, `PaperLib.Combinatorics.GaleRyser.Basic`, and `PaperLib.Combinatorics.Caterpillar.Basic`).

**Scope notes**:
- While the abstract and introduction mention *connected simple graph* realizations among the six decision problem variants, the compiled source (`main.tex`) contains no theorem or integer program for connected simple graphs (an uncompiled `\begin{comment}` block leaves it as an open `TODO`). Definitions `IsConnectedSimpleDFRealizable` and `IsConnectedSimpleEnsembleRealizable` (plus their `(D, F)`–ensemble bridge and concrete witness `isConnectedSimpleDFRealizable_caterpillarC1`) are included in `Defs.lean`, `MaxSumDP.lean`, and `DiscussionExamples.lean` to match Definitions 3–4.
- Section 5 (`main.tex:706-812`) reports empirical SCIP/ZIMPL solver timing and solution-count simulations; these experimental benchmarks carry no formal theorem obligation.
- In Theorem 18 (`main.tex:550`), the auxiliary count $r = \sum_{i=1}^\Delta (4i - 2) = 2\Delta^2$ counts the combined total of `z`- and `b`-variables ($2i - 1$ `z`-variables and $2i - 1$ `b`-variables per degree $i$, verified exactly in `card_looplessIPVar_aux`).
- Eight minor repairable compiled-source discrepancies in `main.tex` (sign/index typos, missing base cases/hypotheses, and the reversed caterpillar inequality) are documented below under `## Formalization Notes`, with compiling counterexamples on genuine carriers in `Papers/arxiv_2109_12993/Errata.lean` and sharp repairs proved throughout Section 3 and Section 4 modules.

---

## Module Map

Root module: `Papers.arxiv_2109_12993` (re-exports all modules below).

| Module | Source Reference (`main.tex`) | Contents |
|---|---|---|
| `PaperLib.Combinatorics.SimpleGraph.DegreeRealizations` | Background (Section 3) | Reusable bounded-degree Erdős–Gallai truncation, forced-bipartite Gale–Ryser characterization & truncation, forest & bipartite-forest degree sequence characterizations, and Hakimi's multigraph / loopless-multigraph characterizations. |
| `Papers.arxiv_2109_12993.Defs` | Section 2 (`L168–261`) & Section 3 (`L405–407`) | Multigraphs, loopless multigraphs, simple graphs, caterpillars, `(D, F)` realizations, labeled stub-stars, partitions (`h(λ)`, `|λ|`, `N(λ, j)`), chromatic and multichromatic degrees, IP feasibility problems, and Lemma 8. |
| `Papers.arxiv_2109_12993.DegreeRealizations` | Section 3 (`L267–358`) | Erdős–Gallai (`erdosGallai_paper`) and Gale–Ryser (`galeRyser_paper`) bridges, truncation Lemma 11 (`erdosGallai_truncation`, `galeRyser_truncation`), and Theorem 12 parts (a)–(c). |
| `Papers.arxiv_2109_12993.ForestCaterpillar` | Section 3 (`L411–453`) | Theorem 14 via color-expanding swap chains for forest and tree realizations, and Theorem 15 for caterpillar ensemble realizations. |
| `Papers.arxiv_2109_12993.MaxSumDP` | Section 4 (`L473–625`) | Lemma 16 `(D, F)`–ensemble equivalence, loopless max-degree gate circuits, and Lemma 19 for exact (`maxAtMostSum`) and truncated (`truncMaxAtMostSum`, `truncDPRec`) max-sum DP recurrences. |
| `Papers.arxiv_2109_12993.IntegerProgram` | Section 4 (`L492–524`) | Shared IP linear-constraint/gate helpers and Theorem 17: `multigraphIP` and `isMultigraphDFRealizable_iff_multigraphIP` (+ `_of_fintype`, `_sup`). |
| `Papers.arxiv_2109_12993.LooplessIntegerProgram` | Section 4 (`L549–574`) | Theorem 18: `looplessMultigraphIP` (with exact `2 * Δ ^ 2` auxiliary gate count) and `isLooplessDFRealizable_iff_looplessMultigraphIP` (+ `_of_fintype`, `_sup`). |
| `Papers.arxiv_2109_12993.SimpleIntegerProgramProofs` & `SimpleIntegerProgram` | Section 4 (`L627–655`) | Theorem 20: `simpleGraphIP` with `O(Δ ^ 5)` auxiliary variables (`exists_poly_bound_simpleGraphAuxVar`) and `isSimpleDFRealizable_iff_simpleGraphIP` (+ `_of_fintype`, `_sup`). |
| `Papers.arxiv_2109_12993.TreeIntegerProgram` | Section 4 (`L659–700`) | Theorem 21: gate-free `forestIP`, `treeIP`, and `caterpillarIP` with `Δ`-only variable/constraint counts and equivalence theorems `isForestDFRealizable_iff_forestIP`, `isTreeDFRealizable_iff_treeIP`, `isCaterpillarDFRealizable_iff_caterpillarIP` (+ `_of_fintype`, `_sup`). |
| `Papers.arxiv_2109_12993.DiscussionExamples` | Section 3 (`L364–409`) & Section 5 (`L818–890`) | Section 3 monochromatic-forest counterexample `(3,2),(3,2),(3),(2,2,1)` (unique paw-graph realization) and Section 5 special color-degree matrix `M` and caterpillar counterexamples $C_1, C_2$. |
| `Papers.arxiv_2109_12993.Errata` | Compiled-source discrepancies | Compiling counterexamples on genuine carriers for all 8 compiled-source discrepancies documented under `## Formalization Notes` below. |

---

## Formalization Notes

All items below document minor repairable discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2109.12993v1`). Each entry is accompanied by a compiling counterexample on genuine graph or integer-programming carriers under standard Lean axioms in `Papers/arxiv_2109_12993/Errata.lean`, together with the sharp repaired theorem in `Papers/arxiv_2109_12993/`.

### 1. Gale–Ryser Statement Ordering and Summation Index (`main.tex:276, 282`)

- **Location**: Section 3, Theorem 10 (Gale–Ryser), `main.tex:276` and `main.tex:282` (Eq. (14), `arXiv:2109.12993v1`).
- **Discrepancy**: Line 276 writes the first degree sequence in ascending order $d_{1,1} \le d_{1,2} \le \dots \le d_{1,n}$ where descending order $d_{1,1} \ge d_{1,2} \ge \dots \ge d_{1,n}$ is required (matching Lemma 11 at `main.tex:290`), and line 282 prints $\sum_{i=g}^k d_{1,g}$ instead of $\sum_{g=1}^k d_{1,g}$ (compare $\sum_{i=1}^k d_{1,i}$ at `main.tex:299`).
- **Counterexample**: `Papers.arxiv_2109_12993.erratum_galeRyser_ascending_counterexample`. The bipartite degree sequence $d_1 = (1, 3)$, $d_2 = (2, 2)$ is monotone ascending, has equal sums ($4 = 4$), and satisfies $\sum_{g=1}^k d_{1,g} \le \sum_{h=1}^2 \min\{k, d_{2,h}\}$ for all $k \in \mathbb{N}$, yet is not bipartite graphical because $d_{1,2} = 3 > 2$.
- **Repair**: Formalized with descending order (`Antitone d₁`) and prefix sum $\sum_{g < k} d_{1,g}$ in `Papers.arxiv_2109_12993.galeRyser_paper` (and `SimpleGraph.isBipartiteGraphical_iff_galeRyser_antitone` in `PaperLib.Combinatorics.SimpleGraph.DegreeRealizations`).

### 2. Gale–Ryser Truncation Missing Total-Sum Hypothesis (`main.tex:290, 299`)

- **Location**: Section 3, Lemma 11, `main.tex:290` and proof at `main.tex:299` (`arXiv:2109.12993v1`).
- **Discrepancy**: Line 290 omits the hypothesis $\sum_{i=1}^n d_{1,i} \le \sum_{j=1}^m d_{2,j}$ (or equality of sums) that is invoked in the proof at `main.tex:299` to bound $\sum_{i=1}^k d_{1,i} \le \sum_{j=1}^m d_{2,j}$ (line 299 also prints upper index $n$ instead of $m$ on $\sum_{j=1}^n d_{2,j}$).
- **Counterexample**: `Papers.arxiv_2109_12993.erratum_galeRyser_truncation_counterexample`. For $d_1 = (3, 3)$ and $d_2 = (1, 1)$, $d_1$ is descending and every $k \ge 1$ satisfies $k \ge \max_j d_{2,j} = 1$, yet $\sum_{i=1}^k d_{1,i} > \sum_{j=1}^2 \min\{k, d_{2,j}\} = 2$ for every $k \ge 1$.
- **Repair**: Formalized with the explicit hypothesis `∑ i, d₁ i ≤ ∑ j, d₂ j` in `Papers.arxiv_2109_12993.galeRyser_truncation` (and `SimpleGraph.galeRyser_le_of_forall_le`).

### 3. Loopless Multigraph Condition Summation Index (`main.tex:325`)

- **Location**: Section 3, Theorem 12(b), `main.tex:325` (Eq. (17), `arXiv:2109.12993v1`).
- **Discrepancy**: The right-hand side of Eq. (17) prints $\sum_{\lambda' \mid h(\lambda') = i} x_{\lambda'} N(\lambda, i)$, referencing the outer variable $\lambda$ instead of the summation index $\lambda'$, whereas the proof at `main.tex:343-347` uses the degree sum $\sum_{\lambda' \mid h(\lambda') = i} x_{\lambda'} N(\lambda', i)$.
- **Counterexample**: `Papers.arxiv_2109_12993.erratum_loopless_index_typo_counterexample` on `Papers.arxiv_2109_12993.looplessTypoEnsemble`, the 4-vertex ensemble with stub-star partitions $(2, 2), (1, 1), (2), (2)$. It is multigraph realizable and satisfies the literal inequality $2 \min\{1, x_\lambda\} N(\lambda, i) \le \sum_{\lambda' \mid h(\lambda')=i} x_{\lambda'} N(\lambda, i)$ for every $i \in \{1, 2\}$ and every $\lambda$ with $h(\lambda) = i$, yet has no loopless multigraph realization (the $(2,2)$-monochromatic degree sequence is $(2, 0, 0, 0)$).
- **Repair**: Formalized with `∑ p' with p'.degree = i, ensembleCount S p' * p'.count i` in `Papers.arxiv_2109_12993.EnsembleLooplessCond` and `Papers.arxiv_2109_12993.isLooplessEnsembleRealizable_iff_cond`.

### 4. Max-Sum Dynamic Programming `l = 1` Base Case Omission (`main.tex:591-592, 620-621`)

- **Location**: Section 4, Lemma 19 (`main.tex:591-592`, Eq. (27)) and the truncated recurrence (`main.tex:620-621`, Eq. (29), `arXiv:2109.12993v1`).
- **Discrepancy**: Both recurrences specify $t_{l,0} = 0$ (respectively $\tilde{t}_{l,0} = 0$) together with the transition only for $l > 1$, omitting the $l = 1$ evaluation / $l = 0$ base case $t_{0,k} = 0$ (respectively $\tilde{t}_{0,k} = 0$). Without the $l = 1$ step, entries equal to $1$ are not counted.
- **Counterexample**: `Papers.arxiv_2109_12993.erratum_dp_omit_one_counterexample` (using `dpOmitOne` and `truncDPOmitOne`). On $u = (1, 1)$, the true maximum sums are $t_{1,2} = t_{2,2} = 2$ and $\tilde{t}_{1,2} = 2$, whereas setting the uninitialized $l = 1$ row to $0$ yields $0 \ne 2$.
- **Repair**: Formalized with base case $t_{0,k} = \tilde{t}_{0,k} = 0$ and recurrence valid for all $l \ge 1$ in `Papers.arxiv_2109_12993.maxAtMostSum_rec`, `Papers.arxiv_2109_12993.truncMaxAtMostSum_rec`, and `Papers.arxiv_2109_12993.simpleGraphIP`.

### 5. Un-Decoupled Two-Index Truncated Recurrence $\tilde{t}_{l, k}$ (`main.tex:621`)

- **Location**: Section 4, truncated dynamic programming recurrence, `main.tex:621` (Eq. (29), `arXiv:2109.12993v1`).
- **Discrepancy**: The recurrence $\tilde{t}_{l, k} = \max_{0 \le k' \le k} \{ \tilde{t}_{l-1, k - k'} + \min\{l, k\} \cdot \min\{k', s_l\} \}$ uses the same index $k$ both as the cardinality budget (which decreases to $k - k'$ in recursive calls) and as the truncation threshold $\min\{l, k\}$ (which must remain fixed at the outer Erdős–Gallai index $k_0$).
- **Counterexample**: `Papers.arxiv_2109_12993.erratum_tilde_dp_two_index_counterexample` (using `tildeRecBad`). On $u = (3, 2)$ with threshold $k_0 = 2$, the true truncated sum is $\tilde{t}^{2}_{3, 2} = \min(3,2) + \min(2,2) = 4$, whereas the two-index recurrence evaluates to $\mathrm{tildeRecBad}(s, 3, 2) = 3 \ne 4$.
- **Repair**: Formalized with decoupled threshold $k_0$ and cardinality budget $m$ ($\tilde{t}^{i, k_0}_{l, m}$) in `Papers.arxiv_2109_12993.truncMaxAtMostSum`, `Papers.arxiv_2109_12993.truncDPRec`, and `Papers.arxiv_2109_12993.simpleGraphIP`.

### 6. Erdős–Gallai `k(k + 1)` Sign Typo in Simple-Graph IP (`main.tex:649`)

- **Location**: Section 4, Theorem 20, `main.tex:649` (`arXiv:2109.12993v1`).
- **Discrepancy**: The displayed Erdős–Gallai inequality in Theorem 20 prints $k(k + 1)$ in place of $k(k - 1)$ (compare `main.tex:270`, Eq. (13)).
- **Counterexample**: `Papers.arxiv_2109_12993.erratum_erdosGallai_k_plus_one_counterexample`. On $n = 2$ with $D = (2, 2)$ and $F = (4, 4)$, no simple graph realization exists (maximum simple degree on $2$ vertices is $1$), yet the ensemble $S_1 = S_2 = (2, 2)$ satisfies `EnsembleMultigraphCond 2`, all off-diagonal Gale–Ryser inequalities, and the literal $k(k + 1)$ inequality for every $(i, k) \in \{1, 2\}^2$, while the true $k(k - 1)$ Erdős–Gallai inequality fails at $i = 2, k = 1$ ($2 > 0 + 1$).
- **Repair**: Formalized with `k * (k - 1)` in `Papers.arxiv_2109_12993.simpleGraphIP` and `Papers.arxiv_2109_12993.isSimpleDFRealizable_iff_simpleGraphIP`.

### 7. Tree IP Omissions, Inactive `-2` Bound, and Ordered Color Pairs (`main.tex:660-691`)

- **Location**: Section 4, Theorem 21, `main.tex:660-691` (`arXiv:2109.12993v1`).
- **Discrepancies**:
  1. **Missing tree degree-sum equation (`main.tex:660-691`)**: The inequality system enforces only forest realizability and omits the equation $\sum_\lambda h(\lambda) x_\lambda = 2n - 2$ required for connected trees.
     - **Counterexample**: `Papers.arxiv_2109_12993.erratum_treeIP_missing_degree_sum_counterexample`. On $n = 4$ with $D = F = (1, 1, 1, 1)$ (realized by the forest $2 K_2$), every multichromatic forest inequality (including the literal inequality for every nonempty $\mathcal{I} \subseteq \{(1, 1)\}$) is satisfied, yet $(D, F)$ has no tree realization.
  2. **Unguarded `-2` on empty or inactive color subsets (`main.tex:675-689`)**: When $\mathrm{supp}(D_{\mathcal{I}}) = \emptyset$—either because $\mathcal{I} = \emptyset$ or because no stub-star in the ensemble has a color in $\mathcal{I}$—the right-hand side $2 \sum_\lambda x_\lambda \min\{1, \sum_j N(\lambda, j)\} - 2$ evaluates to $-2$, producing the unsatisfiable inequality $0 \le -2$ even on valid trees.
     - **Counterexamples**: `Papers.arxiv_2109_12993.erratum_treeIP_unguarded_empty_colorSet` (on $K_2$ with $\mathcal{I} = \emptyset$) and `Papers.arxiv_2109_12993.erratum_treeIP_unguarded_inactive_colorSet` (on the path $P_3$ with $\mathcal{I} = \{(1, 1)\}$).
  3. **Ordered pair $(h(\lambda), j) \in \mathcal{I}$ vs. unordered $\{h(\lambda), j\} \in \mathcal{I}$ (`main.tex:675, 681`)**: Because $\mathcal{I} \subseteq \{(i, j) \mid 1 \le i \le j \le \Delta\}$ consists of ordered pairs with $i \le j$, testing $(h(\lambda), j) \in \mathcal{I}$ on the right-hand side omits vertices with $h(\lambda) > j$, undercounting $\mathrm{supp}(D_{\mathcal{I}})$.
     - **Counterexample**: `Papers.arxiv_2109_12993.erratum_treeIP_ordered_pair_counterexample`. On $P_3$ ($D = (1, 2, 1)$, $F = (2, 2, 2)$) with $\mathcal{I} = \{(1, 2)\}$, the left-hand side equals $4$ while the literal ordered-pair right-hand side equals $2 \cdot 2 - 2 = 2 < 4$.
- **Repair**: Formalized with unordered `s(p.1.degree, j) ∈ I` and a binary inactivity indicator $b_{\mathcal{I}} \in \{0, 1\}$ (with $\mathrm{supp}(D_{\mathcal{I}}) \le n(1 - b_{\mathcal{I}})$ and RHS $+ 2 b_{\mathcal{I}}$) in `Papers.arxiv_2109_12993.forestIP`, adjoining $\sum_\lambda h(\lambda) x_\lambda = 2n - 2$ in `Papers.arxiv_2109_12993.treeIP`, and proved equivalent to forest and tree `(D, F)` realizability in `Papers.arxiv_2109_12993.isForestDFRealizable_iff_forestIP` and `Papers.arxiv_2109_12993.isTreeDFRealizable_iff_treeIP`.

### 8. Reversed Caterpillar Forbidden-Partition Inequality (`main.tex:692-696`)

- **Location**: Section 4, Theorem 21 (caterpillar clause), `main.tex:692-696` (`arXiv:2109.12993v1`).
- **Discrepancy**: Line 696 imposes $x_\lambda = 0$ for all $\lambda$ with $h(\lambda) > 1$ and $\sum_{j > 1} N(\lambda, j) \le 2$, reversing the inequality from Theorem 15 (`main.tex:447`), which forbids stub-stars with $\sum_{j > 1} N(\lambda, j) > 2$.
- **Counterexamples**:
  - `Papers.arxiv_2109_12993.erratum_caterpillar_reversed_ineq_p3`: $P_3$ ($D = (1, 2, 1)$, $F = (2, 2, 2)$) is a caterpillar and feasible in `caterpillarIP`, yet every `treeIP` solution has $x_{(1, 1)} = 1 \ne 0$ even though $h((1, 1)) = 2 > 1$ and $\sum_{j > 1} N((1, 1), j) = 0 \le 2$.
  - `Papers.arxiv_2109_12993.erratum_caterpillar_reversed_ineq_subdivided_claw`: the subdivided claw $S(K_{1, 3})$ ($n = 7$, $D = (3, 2, 2, 2, 1, 1, 1)$, $F = (6, 4, 4, 4, 2, 2, 2)$) is a tree but not a caterpillar, yet admits a `treeIP` solution satisfying the literal reversed condition (`x_λ = 0` whenever `h(λ) > 1` and `∑_{j > 1} N(λ, j) ≤ 2` fails to exclude `λ = (2, 2, 2)`).
- **Repair**: Formalized with `1 < p.1.degree` and `2 < ∑ j ∈ Finset.Icc 2 Δ, p.1.count j` in `Papers.arxiv_2109_12993.caterpillarIP` and proved equivalent in `Papers.arxiv_2109_12993.isCaterpillarDFRealizable_iff_caterpillarIP`.
