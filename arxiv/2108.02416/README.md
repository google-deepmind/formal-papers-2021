# Aspis: Robust Detection for Distributed Learning

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified during the formalization of Konstantinos Konstantinidis and Aditya Ramamoorthy, *"Aspis: Robust Detection for Distributed Learning"*, `arXiv:2108.02416v3` (`mlsys_2022.tex`), together with constructive Lean 4 counterexamples and amended statements.

---

### 1. Unrestricted Upper Bound in Theorem 1

#### Source Location (`arXiv:2108.02416v3`)
- **Main statement**: Section 4.2, Theorem 1 (lines 685–692):
  > *"Consider a training cluster of $K$ workers with $q$ adversaries using Algorithm 2 to assign the $f = \binom{K}{r}$ files to workers and Algorithm 3 for adversary detection. Under an optimal adversary model the maximum number of files that can be corrupted is $c_{\mathrm{max}}^{(q)} = \frac{1}{2}\binom{2q}{r}$. Furthermore, if all adversaries fix a set $D \subset H$ of honest workers with which they will consistently disagree on the gradient (by distorting it), this upper bound can be achieved."*
- **Supporting proof**: Appendix A.2 (lines 1196–1236).

#### Note
The achievability half of Theorem 1 is valid: for odd $r$ ($3 \le r \le K$) and $\frac{r + 1}{2} \le q < \frac{K}{2}$, fixing a $q$-subset $D \subset H$ of honest workers with which all $q$ adversaries consistently disagree (`fixedDisagreementAttack`) produces two maximum cliques $H = \mathcal{U} \setminus A$ and $\mathcal{U} \setminus D$ of size $K - q$ (triggering Case 2 majority voting) and corrupts exactly $\frac{1}{2}\binom{2q}{r}$ files (`fixedDisagreementAttack_card_corrupted`).

However, the unrestricted upper bound $c_{\mathrm{max}}^{(q)} \le \frac{1}{2}\binom{2q}{r}$ does not hold as stated across all adversarial strategies under Algorithms 1–3 for two independent reasons (in addition to assuming $r$ is odd so majority voting has no ties and the binomial half-sum identity holds):

1. **Case 1 unique-clique inclusion (`uniqueCliqueAttack`, even under $\deg_{\mathbf{G}}(u) \ge K - q - 1$)**:
   Appendix A.2 assumes that the protocol falls back to Case 2 (per-file majority voting) and that every adversary $A_i$ has disagreement set $|D_i| \le q$ (equivalently $\deg_{\mathbf{G}}(A_i) \ge K - q - 1$). However, if all $q$ adversaries agree with $K - q - d_1$ honest workers and disagree with a common subset $D \subset H$ of size $d_1 < q$ (with $r \le q + d_1$), then adversaries in $A$ have degree $K - d_1 - 1 > K - q - 1$, honest workers in $H \setminus D$ have degree $K - 1$, and honest workers in $D$ have degree $K - q - 1$, so the minimum degree across all workers is $K - q - 1$ (every worker satisfies $\deg_{\mathbf{G}}(u) \ge K - q - 1$). Yet $\mathbf{G}$ has a **unique** maximum clique $M_{\mathbf{G}} = A \cup (H \setminus D)$ of size $K - d_1 > K - q$. Algorithm 3 therefore reports successful detection (Case 1) and retains the adversaries $A$ inside $M_{\mathbf{G}}$ while dropping the honest workers in $D$: all $\binom{q + d_1}{r} - \binom{d_1}{r}$ active files $S \subseteq A \cup D$ meeting $A$ are corrupted and all $\binom{d_1}{r}$ files $S \subseteq D$ are omitted ($S \cap M_{\mathbf{G}} = \emptyset$), yielding $\binom{q + d_1}{r}$ corrupted or omitted files—which exceeds $\frac{1}{2}\binom{2q}{r}$ whenever $\binom{q + d_1}{r} > \frac{1}{2}\binom{2q}{r}$ (and even the active-files count alone exceeds $\frac{1}{2}\binom{2q}{r}$ at Table 1's parameters).
   - **Explicit Counterexample 1**: Take the Table 1 parameters $(K, f, l, r) = (15, 455, 91, 3)$ and $q = 4 < \frac{15}{2}$, with $A = \{0, 1, 2, 3\}$ and $D = \{4, 5, 6\} \subset H$ ($d_1 = 3 < 4$). Adversaries in $A$ have degree $K - d_1 - 1 = 11$, honest workers in $H \setminus D$ have degree $14$, and honest workers in $D$ have degree $K - q - 1 = 10$, so the minimum degree across all workers is $K - q - 1 = 10$. Algorithm 3 returns the unique maximum clique $\mathcal{U} \setminus D$ of size $12$, corrupting $34$ active files and omitting $1$ file $\{4, 5, 6\}$ for a total of
     $$c^{(4)} = \binom{7}{3} = 35 > 28 = \frac{1}{2}\binom{8}{3}.$$
   - **Lean verification**: `Papers.arxiv_2108_02416.theorem1_counterexample_case1_K15_q4_r3` in [`OptimalityAnalysis.lean`](Papers/arxiv_2108_02416/OptimalityAnalysis.lean).

2. **Case 2 majority voting with low-degree adversaries (`splitDegreeCase2Attack`)**:
   If the degree condition $\deg_{\mathbf{G}}(u) \ge K - q - 1$ (i.e., $|D_i| \le q$) is not imposed as an explicit hypothesis, an adversary $u \in A$ with $\deg_{\mathbf{G}}(u) < K - q - 1$ belongs to no maximum clique, yet Algorithm 3 only checks whether the maximum clique of $\mathbf{G}$ is unique—it does not pre-filter low-degree vertices before falling back to Case 2 majority voting. Specifically, $q - 1$ adversaries $B_{\mathrm{high}}$ can disagree with all $K - q$ honest workers, while the remaining adversary $u_0$ agrees with $K - q - 1$ honest workers and disagrees with a single honest worker $h_0$ on one file $\{b_0, u_0, h_0\}$ (for a designated $b_0 \in B_{\mathrm{high}}$, so in the detection graph $\mathbf{G}$ only $b_0$ disagrees with $u_0$, while the other adversaries in $B_{\mathrm{high}} \setminus \{b_0\}$ agree with $u_0$). Because no vertex in $B_{\mathrm{high}}$ is adjacent to any honest worker, $\mathbf{G}$ has two maximum cliques $H$ and $(H \setminus \{h_0\}) \cup \{u_0\}$ of size $K - q$, triggering Case 2 majority voting in which all $q - 1$ low-degree adversaries participate.
   - **Explicit Counterexample 2**: Take $(K, q, r) = (25, 7, 3)$ ($q = 7 < \frac{25}{2}$), $A = \{0, \dots, 6\}$, $B_{\mathrm{high}} = \{0, \dots, 5\}$, $u_0 = 6$, and $h_0 = 7$. All $6$ adversaries in $B_{\mathrm{high}}$ disagree with all $18$ honest workers; within $A$, only adversary $0$ disagrees with $u_0 = 6$ (on $\{0, 6, 7\}$), whereas adversaries $\{1, 2, 3, 4, 5\} \subset B_{\mathrm{high}}$ agree with $u_0 = 6$ in the detection graph $\mathbf{G}$. Both $H$ and $\{6\} \cup (H \setminus \{7\})$ are maximum cliques of size $18$, triggering Case 2 majority voting, and all $3$-subsets of $B_{\mathrm{high}} \cup H$ containing at least $2$ elements of $B_{\mathrm{high}}$ are majority-corrupted:
     $$c^{(7)} = \binom{6}{2}\binom{18}{1} + \binom{6}{3}\binom{18}{0} = 270 + 20 = 290 > 182 = \frac{1}{2}\binom{14}{3}.$$
   - **Lean verification**: `Papers.arxiv_2108_02416.theorem1_counterexample_case2_K25_q7_r3` in [`OptimalityAnalysis.lean`](Papers/arxiv_2108_02416/OptimalityAnalysis.lean).

3. **Typographic note in Appendix A.2 (line 1202)**:
   In Appendix A.2 (`arXiv:2108.02416v3`, line 1202), the majority threshold is printed as $r' = r(r+1)/2$ rather than $r' = (r+1)/2$ as defined in Section 2 (line 412) and Table 6 (line 1441).

#### Amended Statements (`OptimalityAnalysis.lean`)
The formalization establishes the exact hypotheses under which each bound holds, counting both distorted gradients and Case 1 omitted files ($S \cap M_{\mathbf{G}} = \emptyset$, consistent with $c^{(q)} = \binom{q}{r}$ in Section 4.1 via `weakAttack_aspisCorruptedCount_eq`):

- **Case 2 under the degree constraint** (`repaired_theorem1_case2_degree_bound`, `repaired_theorem1_case2_degree_attained`): When $r$ is odd ($3 \le r \le K$), $\frac{r+1}{2} \le q < \frac{K}{2}$, and every adversary $u \in A$ satisfies $\deg_{\mathbf{G}}(u) \ge K - q - 1$, at most $\frac{1}{2}\binom{2q}{r}$ files have corrupted majority votes, and this bound is attained with `detectHonestWorkers G = none` by `fixedDisagreementAttack`.
- **Case 1 unique maximum clique** (`repaired_theorem1_case1_bound`, `repaired_theorem1_case1_attained`): When `detectHonestWorkers G = some M` ($2 \le r \le K$, $|A| \le q$), if $M = H$ then $0$ active files are corrupted and only the $\binom{|A|}{r} \le \binom{q}{r}$ all-adversary files are omitted; if $M \ne H$ then $1 \le q$, $|H \setminus M| \le q - 1$, and at most $\binom{2q - 1}{r}$ files are corrupted or omitted (with equality attained by `uniqueCliqueAttack` at $d_1 = q - 1$ whenever $r \le 2q - 1$ and $2q < K$).
- **Small-adversary regime** (`repaired_theorem1_small_q`): When $q < \frac{r+1}{2}$ (with odd $r$, $3 \le r \le K$, $2q < K$), $0 = \frac{1}{2}\binom{2q}{r}$ files are corrupted or omitted unconditionally across both Case 1 and Case 2.
- **Universal unrestricted bound** (`repaired_theorem1_universal_bound`): Across all adversarial strategies (Case 1 and Case 2 combined, without degree restrictions), for odd $r$ ($3 \le r \le K$) and $2q < K$, the number of corrupted or omitted files is at most
  $$\max\!\left(\binom{2q - 1}{r},\; \frac{1}{2}\binom{2q}{r} + \sum_{j = (r + 1)/2}^{r} \binom{q - 1}{j} \binom{K - q + 1}{r - j}\right).$$

## Source & Attribution

- **Title**: *Aspis: Robust Detection for Distributed Learning*
- **Author(s)**: Konstantinos Konstantinidis, Aditya Ramamoorthy
- **Copyright**: Copyright © 2021 Konstantinos Konstantinidis, Aditya Ramamoorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.02416 (`arXiv:2108.02416v3`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the theoretical framework, algorithms, and theorems of Konstantinos Konstantinidis and Aditya Ramamoorthy's preprint *"Aspis: Robust Detection for Distributed Learning"* (`arXiv:2108.02416v3`). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

### Formalized Scope vs. Empirical Evaluation
- **Formalized in full**:
  - Distributed mini-batch SGD loss and per-file gradient decomposition over `EuclideanSpace ℝ (Fin d)` (Section 2, Eq. (1)).
  - Subset-based task assignment policy (Section 3, Algorithm 2, Example 1, Remark 1): partition into $f = \binom{K}{r}$ files, per-worker load $l = \binom{K - 1}{r - 1}$, identity $K \cdot l = r \cdot f$, and pairwise shared-file overlap $\binom{K - 2}{r - 2}$.
  - Byzantine worker model, pairwise agreement graph $\mathbf{G}$, clique-based adversary detection (Section 4, Algorithm 3), and two-case gradient aggregation (Section 2, Algorithm 1): unique-maximum-clique selection (Case 1) and per-file majority voting plus coordinate-wise median fallback (Case 2).
  - Weak adversarial strategy analysis (Section 4.1) and the $(K, q, r) = (7, 3, 3)$ unique-clique illustration (Figure 2(a)).
  - Optimal colluding attack analysis (Section 4.2, Eqs. (6)–(7), Appendix A.2), fixed-disagreement attack construction, two-clique evasion, exact corruption count $\frac{1}{2}\binom{2q}{r}$, and the $(K, q, r) = (7, 3, 3)$ two-clique illustration (Figure 2(b)).
  - DETOX baseline distortion formulas (Section 5).
  - Counterexamples and repaired optimality theorems for Theorem 1 (`## Formalization Notes`).
- **Outside theoretical formalization scope**:
  - Empirical CIFAR-10 / ResNet-18 training curves, hyperparameter tables, and NetworkX clique-enumeration timing benchmarks in Section 6 and Appendices A.1 and A.3.

## Module Architecture

| Module | Source Correspondence (`arXiv:2108.02416v3`) | Key Definitions & Theorems |
|:--- |:--- |:--- |
| [`TaskAssignment`](Papers/arxiv_2108_02416/TaskAssignment.lean) | Sections 2–3, Algorithm 2, Example 1, Remark 1 | `fileSubsets`, `workerFiles`, `commonFiles`, `card_workerFiles`, `mul_card_workerFiles_eq`, `card_commonFiles_of_ne`, `empiricalLoss`, `trueFileGradient`, `vanillaSgdStep`, `sum_trueFileGradient_eq`, `example_K7_r3`. |
| [`DetectionGraph`](Papers/arxiv_2108_02416/DetectionGraph.lean) | Sections 2, 4, 5, Algorithms 1 & 3, Remark 1 | `IsHonestConsistent`, `pairAgreementIndicator`, `pairAgreementCount`, `detectionGraph`, `detectionGraph_adj_iff`, `disagreementSet`, `honest_isNClique`, `le_degree_of_honest`, `mem_adversaries_of_degree_lt`, `detectHonestWorkers`, `case1_exact_of_subset_honest`, `majorityVote`, `coordMedian`, `aspisSgdStep`, `detoxOptimalDistortion`, `detoxWeakDistortion`. |
| [`WeakAttack`](Papers/arxiv_2108_02416/WeakAttack.lean) | Section 4.1, Figure 2(a) | `IsWeakAttack`, `weakAttack_not_adj_honest`, `weakAttack_degree_adv_lt`, `weakAttack_unique_maxClique`, `weakAttack_detection_succeeds`, `weakAttack_card_corruptedFiles`, `weakAttack_distortion_fraction`, `weakAttack_witness_K7_q3_r3`. |
| [`OptimalAttack`](Papers/arxiv_2108_02416/OptimalAttack.lean) | Section 4.2, Eqs. (6)–(7), Appendix A.2, Theorem 1 (achievability), Figure 2(b) | `activeAdvFiles`, `corruptedFilesOfDisagreement`, `card_corruptedFilesOfDisagreement_le`, `optimal_disagreement_max`, `fixedDisagreementAttack`, `fixedDisagreementAttack_two_maxCliques`, `case2CorruptedFiles`, `fixedDisagreementAttack_card_corrupted`, `optimalAttack_witness_K7_q3_r3`. |
| [`OptimalityAnalysis`](Papers/arxiv_2108_02416/OptimalityAnalysis.lean) | Sections 4.1–4.2, Theorem 1 (counterexamples & repaired optimality) | `aspisMinCorruptedCount`, `aspisMaxCorruptedCount`, `weakAttack_aspisCorruptedCount_eq`, `theorem1_counterexample_case1_K15_q4_r3`, `theorem1_counterexample_case2_K25_q7_r3`, `repaired_theorem1_case2_degree_bound`, `repaired_theorem1_case2_degree_attained`, `repaired_theorem1_case1_bound`, `repaired_theorem1_case1_attained`, `repaired_theorem1_small_q`, `repaired_theorem1_universal_bound`. |

## Key Formal Findings on Theorem 1

In Section 4.2, Theorem 1 states that under an optimal adversary model with $q$ adversaries, the maximum number of corrupted files is $c_{\mathrm{max}}^{(q)} = \frac{1}{2}\binom{2q}{r}$, achieved by fixing a $q$-subset $D \subset H$ of honest workers with which all adversaries consistently disagree. While the achievability bound $\frac{1}{2}\binom{2q}{r}$ holds (`fixedDisagreementAttack_card_corrupted`), the upper bound requires additional hypotheses:

1. **Case 1 unique-clique inclusion**: Even when every node satisfies $\deg_{\mathbf{G}}(u) \ge K - q - 1$, if all $q$ adversaries disagree with the same subset $D \subset H$ of size $d_1 < q$, then $\mathbf{G}$ admits a unique maximum clique $A \cup (H \setminus D)$ of size $K - d_1 > K - q$, triggering Case 1 and corrupting or omitting $\binom{q + d_1}{r}$ files (verified at Table 1's $(K, q, r) = (15, 4, 3)$ with $35 > 28$ corrupted/omitted files in `theorem1_counterexample_case1_K15_q4_r3`).
2. **Case 2 unrestricted-degree adversaries**: Without $\deg_{\mathbf{G}}(u) \ge K - q - 1$ for every $u \in A$, up to $q - 1$ adversaries can disagree with all honest workers while one adversary creates a second maximum clique of size $K - q$, triggering Case 2 majority voting without excluding the $q - 1$ low-degree adversaries (verified at $(K, q, r) = (25, 7, 3)$ with $290 > 182$ corrupted files in `theorem1_counterexample_case2_K25_q7_r3`).
3. **Sharp amended bounds**: Under Case 2 with $\deg_{\mathbf{G}}(u) \ge K - q - 1$ for all $u \in A$ and odd $r$, $\frac{1}{2}\binom{2q}{r}$ is tight (`repaired_theorem1_case2_degree_bound`, `repaired_theorem1_case2_degree_attained`); under Case 1 with $M_{\mathbf{G}} \ne H$, at most $\binom{2q - 1}{r}$ files are corrupted or omitted (`repaired_theorem1_case1_bound`, `repaired_theorem1_case1_attained`); for $q < (r + 1)/2$, $0$ files are corrupted or omitted unconditionally (`repaired_theorem1_small_q`); and across all unrestricted strategies combined, at most
   $$\max\!\left(\binom{2q - 1}{r},\; \frac{1}{2}\binom{2q}{r} + \sum_{j = r'}^{r} \binom{q - 1}{j} \binom{K - q + 1}{r - j}\right)$$
   files can be corrupted or omitted (`repaired_theorem1_universal_bound`). See `## Formalization Notes` for full details.

## Verification

To build and verify the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
