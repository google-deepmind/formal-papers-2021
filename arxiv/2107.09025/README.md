# Formalization of `arXiv:2107.09025`: *The spum and sum-diameter of graphs: Labelings of sum graphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes recorded against the staged LaTeX source (`main.tex`,
`arXiv:2107.09025`, DOI `10.1016/j.disc.2022.112806`).

1. **Section 4, Theorem 4.2 (`main.tex:336-338`)**:
   - **Note**: Theorem 4.2 states that $\mathrm{spum}(C_n) = 2n - 1$ for all $n \ge 4$,
     which gives $\mathrm{spum}(C_5) = 9$ at $n = 5$. In fact, every $2$-isolated positive sum
     labeling of $C_5$ has range at least $10$: $\mathrm{spum}(C_5) = 10$ (attained by
     $\{1, 2, 4, 5, 6, 8, 11\}$). When $n = 5$ the sum-number is $\sigma(C_5) = 2$, whereas the
     $3$-isolated range-$9$ family $\{3, 4, 5, 6, 8, 10, 11, 12\}$ uses $3$ isolated vertices and
     therefore witnesses $\mathrm{sd}(C_5) \le 9$ rather than $\mathrm{spum}(C_5)$.
   - **Lean counterexample**:
     [`spum_cycleGraph_five_ne_nine`](Papers/arxiv_2107_09025/Cycles.lean#L1014-L1015)
     and
     [`spum_cycleGraph_five`](Papers/arxiv_2107_09025/Cycles.lean#L1005-L1009)
     (proving $\mathrm{spum}(C_5) = 10 \ne 9$).
   - **Sharp amended statement**:
     [`spum_cycleGraph`](Papers/arxiv_2107_09025/Cycles.lean#L1449-L1458)
     establishes $\mathrm{spum}(C_n) = 6$ for $n = 3$, $\mathrm{spum}(C_5) = 10$, and
     $\mathrm{spum}(C_n) = 2n - 1$ for $n = 4$ and all $n \ge 6$;
     [`sumDiameter_cycleGraph_bounds`](Papers/arxiv_2107_09025/Cycles.lean#L1464-L1480)
     (Proposition 9.1) uses $\{3, 4, 5, 6, 8, 10, 11, 12\}$ at $n = 5$ to preserve
     $\mathrm{sd}(C_n) \le 2n - 1$ for all $n \ge 4$.

2. **Section 5, Table 2 (`n = 4`, `main.tex:501`)**:
   - **Note**: The `n = 4` entry of Table 2 prints the integer label set
     $\{-10, -9, -8, -6, 5, -4, -3\}$ for $C_4$ ($\zeta(C_4) = 3$). Because both $-9 + 5 = -4$ and
     $-8 + 5 = -3$ belong to this set, only $-10$ has degree $0$ in the induced sum graph, leaving
     only $1$ isolated vertex rather than $3$. Replacing $5$ by $-5$ gives
     $\{-10, -9, -8, -6, -5, -4, -3\}$, which induces $C_4 + 3K_1$ with range $7$.
   - **Lean counterexample**:
     [`table2_n4_not_cycle4`](Papers/arxiv_2107_09025/CyclesIntegral.lean#L323-L343)
     (proving `¬ IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 4) 3 {-10, -9, -8, -6, 5, -4, -3}`).
   - **Sharp amended statement**:
     [`cycle4_int_labeling`](Papers/arxiv_2107_09025/CyclesIntegral.lean#L226-L229)
     and
     [`ispum_cycleGraph_four`](Papers/arxiv_2107_09025/CyclesIntegral.lean#L284-L318)
     prove $\mathrm{ispum}(C_4) = 7$.

3. **Section 10.2, proof of Theorem 10.8 (Case 1, `main.tex:1240-1244`)**:
   - **Note**: In Case 1 ($k \le 4\mathrm{sd}(G)$), the proof appends the interval
     $[4\mathrm{sd}(G) - 2, 4\mathrm{sd}(G) + k - 4]$ directly to an unshifted optimal labeling $L$
     achieving $\mathrm{sd}(G)$. Because Lemma 10.1 only guarantees $\max L \le 2\mathrm{sd}(G) - 1$,
     when $1 \in L$ and $k \ge 3$ both $4\mathrm{sd}(G) - 2$ and $4\mathrm{sd}(G) - 1$ belong to
     $L'$, creating an edge between $1$ and $4\mathrm{sd}(G) - 2$. For $G = K_2$, $L = \{1, 2, 3\}$
     ($\mathrm{sd}(K_2) = 2$), and $k = 3$, this produces $L' = \{1, 2, 3, 6, 7\}$, where $1 + 6 = 7$
     gives label $6$ positive degree and leaves only $2 < 3$ isolated vertices. Instead, using the
     Lemma 10.4 translation construction (`sumDiameter_addIsolated_le_tight`)—shifting vertex labels
     by $x = \mathrm{sd}(G) + k - 1 - a_1$ to base $\mathrm{sd}(G) + k - 1$ and edge-sum labels by
     $2x$, then adding $k - 1$ isolated labels in
     $[2\mathrm{sd}(G) + k - 1, 2\mathrm{sd}(G) + 2k - 3]$—avoids any edges incident to the added
     isolated labels and proves the stated theorem (yielding the tighter bound
     $\mathrm{sd}(G + N_k) \le 2\mathrm{sd}(G) + k - 2$ for $k \ge 1$).
   - **Lean counterexample**:
     [`theorem10_8_paper_construction_not_isolated`](Papers/arxiv_2107_09025/BinaryOperations.lean#L571-L601).
   - **Amended proof of Theorem 10.8**:
     [`sumDiameter_addIsolated_le`](Papers/arxiv_2107_09025/BinaryOperations.lean#L672-L683)
     and
     [`sumDiameter_addIsolated_le_tight`](Papers/arxiv_2107_09025/BinaryOperations.lean#L626-L670).

## Source & Attribution

- **Title**: *The spum and sum-diameter of graphs: Labelings of sum graphs*
- **Author(s)**: Rupert Li
- **Copyright**: Copyright © 2022 Rupert Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09025 (`arXiv:2107.09025v2`); DOI: https://doi.org/10.1016/j.disc.2022.112806; *Discrete Mathematics* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**:
  - Formalizes Sections 2–12 of the paper (`main.tex`), including
    the invariants $\sigma$, $\zeta$, $\mathrm{spum}$, $\mathrm{ispum}$, $\mathrm{sd}$, and
    $\mathrm{isd}$, all main theorems, propositions, lemmas, examples, and remarks across graphs and
    $k$-uniform hypergraphs.
  - Open problems are represented explicitly as Lean `Prop` definitions:
    `ConjectureSpumPathGraph` (Conjecture 3.4), `ConjectureSumDiameterPathGraph` (Conjecture 9.5),
    and `QuestionMonotonicityInducedSubgraph` (Question 11.3).
  - Three formalization notes (Theorem 4.2 at $n = 5$, Table 2 at $n = 4$, and Case 1 of the proof of
    Theorem 10.8) are documented with compiling Lean counterexamples and repaired proofs in
    `## Formalization Notes`.
  - For Table 1 ($3 \le n \le 15$), exact values are proved for $\mathrm{spum}(P_n)$ ($3 \le n \le 7$
    and $n = 9$), and Remark 3.3 strictness is proved for $3 \le n \le 7$; for the remaining rows
    ($n = 8$ and $10 \le n \le 15$), the formalization verifies the explicit Table 1 witness
    labelings yielding public upper bounds ($\mathrm{spum}(P_8) \le 15$, $\mathrm{spum}(P_{10}) \le 19$,
    $\mathrm{spum}(P_{11}) \le 23$, $\mathrm{spum}(P_{12}) \le 23$, $\mathrm{spum}(P_{13}) \le 27$,
    $\mathrm{spum}(P_{14}) \le 27$, $\mathrm{spum}(P_{15}) \le 31$, alongside the general lower bound
    $2n - 2 \le \mathrm{spum}(P_n)$ of Theorem 3.5) without exhaustively re-checking range
    minimality/uniqueness for those computer-search rows.
  - For Table 2 ($4 \le n \le 14$) and $C_3$, exact values are proved for $\mathrm{ispum}(C_3) = 2$,
    $\mathrm{ispum}(C_4) = 7$, $\mathrm{ispum}(C_5) = 5$, and $\mathrm{ispum}(C_{12}) = 25$; for the
    remaining rows ($n \in \{6, 7, 8, 9, 10, 11, 13, 14\}$), the formalization verifies the explicit
    Table 2 witness labelings yielding public upper bounds ($\mathrm{ispum}(C_6) \le 8$,
    $\mathrm{ispum}(C_7) \le 11$, $\mathrm{ispum}(C_8) \le 14$, $\mathrm{ispum}(C_9) \le 17$,
    $\mathrm{ispum}(C_{10}) \le 17$, $\mathrm{ispum}(C_{11}) \le 21$, $\mathrm{ispum}(C_{13}) \le 26$,
    $\mathrm{ispum}(C_{14}) \le 31$) without exhaustively re-checking range minimality/uniqueness for
    those computer-search rows.
  - For $\mathrm{sd}(P_n)$ (Section 9), exact values $\mathrm{sd}(P_n) = 2n - 3$ are proved for
    $3 \le n \le 6$; for $7 \le n \le 13$, the formalization proves the unconditional general bounds
    $2n - 3 \le \mathrm{sd}(P_n) \le 2n - 2$ (Proposition 9.4) without reproducing the bounded
    computer check $\mathrm{sd}(P_n) = 2n - 2$ (which remains subsumed by Conjecture 9.5,
    `ConjectureSumDiameterPathGraph`).

## Section-to-Module Map

| Paper Sections | Formalization Modules | Main Contents |
|---|---|---|
| §2, §7 (Defs & Degree Bounds) | `Defs.lean`, `DegreeBounds.lean` | Sum/integral sum labelings, $\sigma, \zeta, \mathrm{spum}, \mathrm{ispum}, \mathrm{sd}, \mathrm{isd}$, Harary bound $\sigma \le \|E\|$, Lemma 2.5, Theorems 7.7 & 7.9 |
| §3, §9 ($P_n$) | `PathsBounds.lean`, `PathsSearch.lean`, `Paths.lean`, `Path9SearchEngine.lean`, `Path9SearchSound.lean`, `Path9Search.lean` | Theorems 3.1, 3.2, 3.5, Table 1 witnesses ($3 \le n \le 15$; exact for $3 \le n \le 7, 9$), Remark 3.3, $\mathrm{spum}(P_9) = 19$, Conjectures 3.4 & 9.5, Propositions 9.3, 9.4, 9.6 |
| §4, §5, §9 ($C_n$) | `CyclesCommon.lean`, `CyclesIntegralEngine.lean`, `CyclesIntegralSound.lean`, `CyclesIntegralCheck{1..13}.lean`, `CyclesIntegral.lean`, `Cycles.lean` | Theorem 4.2 (repaired at $n = 5$), Remark 4.1, Theorem 5.1, $\mathrm{ispum}(C_3) = 2$, Table 2 (repaired at $n = 4$; exact at $n \in \{4, 5, 12\}$; upper bounds at $n \in \{6..11, 13, 14\}$), Propositions 9.1 & 9.2 |
| §6 ($nK_2$) | `Matchings.lean` | Theorems 6.1 & 6.2 on `matchingGraph n` |
| §7 (General Bounds & Asymptotics) | `GeneralBounds.lean` | Proposition 7.2, Examples 7.3–7.5, Remarks 7.6, 7.8, 7.12, 7.14, Sidon/Bertrand bound Theorem 7.11, counting lower bound Theorem 7.13 |
| §8 ($K_n$) | `CompleteGraphs.lean` | Proposition 8.1, Lemmas 8.2–8.3, Theorem 8.4, Remark 8.5 |
| §10 (Binary Operations) | `BinaryOperations.lean` | Lemma 10.1, Theorems 10.2, 10.6, 10.8, 10.10, 10.12, Remarks 10.3, 10.7, 10.9, 10.11, 10.13 |
| §11 (Vertex & Edge Operations) | `Operations.lean` | Propositions 11.1, 11.2, 11.4, 11.5, Question 11.3 |
| §12 ($k$-Uniform Hypergraphs) | `Hypergraphs.lean` | Definitions 12.1–12.3 & 12.6–12.7 ($\sigma_k(k!)$ formalized via `Filter.liminf`), Proposition 12.4, Theorems 12.5 & 12.8 (via $B_k$ sets, Bose–Chowla, and PNT) |
| Entrypoint | `Papers/arxiv_2107_09025.lean` | Re-exports all paper modules under `Papers.arxiv_2107_09025` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2107_09025
lake exe axioms --module Papers.arxiv_2107_09025
```
