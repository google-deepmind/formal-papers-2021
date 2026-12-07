# Formalization of *Rainbow Independent Sets in Cycles* (`arXiv:2103.05202`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Theorem 2 (`main.tex:123-125`, `arXiv:2103.05202`)

**Compiled statement.** In `main.tex:123-125`, Theorem 2 is printed as:

> Let $\mathcal{F} = (V_1, V_2, \ldots, V_s)$, where $V_i$ consists of $s$ successive vertices on the cycle $C_{2s+1}$ for $1 \le i \le s$. Then there is a set of the form $\{x_{i_1}, x_{i_2}, \ldots, x_{i_s}\}$ such that $x_{i_j} \in V_j$ ($1 \le j \le s$) and $x_{i_j} x_{i_{j+1}} \in E(C_{2s+1})$ for all $1 \le j \le s - 1$.

**Discrepancy.** As literally printed, the membership condition $x_{i_j} \in V_j$ forces the $j$-th vertex along the $s$-vertex path to belong to the $j$-th arc $V_j$ in the original input ordering $(V_1, \dots, V_s)$ rather than allowing a permutation $(i_1, \dots, i_s)$ of $(1, \dots, s)$ with $x_{i_j} \in V_{i_j}$. Under the literal fixed-order condition $x_{i_j} \in V_j$, the claim does not hold for $s = 3$ on $C_7$: taking $V_1 = \{0, 1, 2\}$, $V_2 = \{4, 5, 6\}$, and $V_3 = \{2, 3, 4\}$ (each consisting of $3$ successive vertices on $C_7$), the only edge between $V_1$ and $V_2$ is $(0, 6)$, and neither neighbor of $6$ in $C_7$ ($5$ and $0$) belongs to $V_3$, so no sequence $(x_1, x_2, x_3)$ with $x_j \in V_j$ and $x_1 x_2, x_2 x_3 \in E(C_7)$ exists (even without requiring the vertices to be distinct).

**Formal counterexample.** Proved under standard Lean axioms in `Papers.arxiv_2103_05202.theorem2_literal_counterexample` (`Papers/arxiv_2103_05202/MainTheorems.lean`).

**Repair and downstream verification.** Both the equivalence with Theorem 1 (`main.tex:118-119`) and the Section 2 proof (`main.tex:132, 158, 170`, which first sorts $V_1, \dots, V_s$ by starting vertex and then concatenates $\{r+1, \dots, s\}$ followed by $\{1, \dots, r\}$) establish the intended statement with a permutation $\pi \in S_s$ such that $x_j \in V_{\pi(j)}$ for all $1 \le j \le s$ (equivalently, $x_{i_j} \in V_{i_j}$ for a permutation $(i_1, \dots, i_s)$ of $(1, \dots, s)$). This amended statement is formalized and proved in `Papers.arxiv_2103_05202.theorem2`, its equivalence with Theorem 1 is proved in `Papers.arxiv_2103_05202.theorem1_iff_theorem2`, and Theorem 1 ($f_{C_{2s+1}}(s, s) = s$) follows unchanged in `Papers.arxiv_2103_05202.theorem1` and `Papers.arxiv_2103_05202.rainbowIndepNum_cycleGraph_odd`.

## Source & Attribution

- **Title**: *Rainbow Independent Sets in Cycles*
- **Author(s)**: Zequn Lv, Mei Lu
- **Copyright**: Copyright © 2021 Zequn Lv, Mei Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05202 (`arXiv:2103.05202v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of every compiled definition, claim, and theorem in Zequn Lv and Mei Lu, *"Rainbow Independent Sets in Cycles"* (`arXiv:2103.05202`), built directly on Mathlib's `SimpleGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.IsIndepSet`, and `SimpleGraph.IsNIndepSet`. All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One minor subscript typo in the printed statement of Theorem 2 (`main.tex:125`, writing $x_{i_j} \in V_j$ instead of $x_{i_j} \in V_{i_j}$ for a permutation $(i_1, \dots, i_s)$) is documented in `## Formalization Notes` together with a formal counterexample (`Papers.arxiv_2103_05202.theorem2_literal_counterexample`) and the sharp amended Theorem 2 (`Papers.arxiv_2103_05202.theorem2`), which matches Section 2's proof and yields Theorem 1 without modification.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2103_05202.lean` | Umbrella export module. |
| `Papers/arxiv_2103_05202/Defs.lean` | Definition 1 (`IsRainbowSet`, `isRainbowSet_iff_orderEmbedding`), rainbow independent sets (`IsRainbowIndepSet`, `IsNRainbowIndepSet`), parameters $f_G(n, m)$ (`rainbowIndepNum`) and $f_{\mathcal{C}}(n, m)$ (`rainbowIndepClassNum`), Conjecture 1 (`AharoniCycleRainbowConjecture`), lower bound $f_{C_t}(s, s) \ge s$ for $2s \le t$ (`le_rainbowIndepNum_cycleGraph`), and consecutive $s$-arcs (`consecutiveArc`, `IsConsecutiveArc`). |
| `Papers/arxiv_2103_05202/CycleBijection.lean` | The bijection $f(j) = 2j - 1 \pmod{2s+1}$ (`cycleBijection`), characterization of independent $s$-sets in $C_{2s+1}$ (`isNIndepSet_cycleGraph_iff_isConsecutiveArc`), equivalence of consecutive $s$-arcs and $s$-vertex paths (`isConsecutiveArc_iff_exists_path`), and the equivalence of Theorem 1 and Theorem 2 (`theorem1_iff_theorem2`). |
| `Papers/arxiv_2103_05202/MainTheorems.lean` | Pigeonhole shift existence (`exists_avoiding_shift`), Claim 1 (`claim1_part1`–`claim1_part4`, `claim1`), amended Theorem 2 (`theorem2`), counterexample to the literal Theorem 2 subscript typo (`theorem2_literal_counterexample`), Theorem 1 (`theorem1`, `rainbowIndepNum_cycleGraph_odd`, `rainbowIndepClassNum_cycleGraph_odd`), and non-vacuity witnesses (`nonvacuity_theorem1_c5`, `nonvacuity_claim1_s2`). |

## Main Declarations

- `Papers.arxiv_2103_05202.isRainbowSet_iff_orderEmbedding` — equivalence of `IsRainbowSet` with the strictly-increasing index formulation of Definition 1 (`main.tex:84-87`).
- `Papers.arxiv_2103_05202.le_rainbowIndepNum_cycleGraph` — $f_{C_t}(s, s) \ge s$ whenever $2s \le t$ (`main.tex:113`).
- `Papers.arxiv_2103_05202.theorem1` — every $s$ independent $s$-sets in $C_{2s+1}$ admit a rainbow independent $s$-set (Theorem 1, `main.tex:115`).
- `Papers.arxiv_2103_05202.rainbowIndepNum_cycleGraph_odd` — $f_{C_{2s+1}}(s, s) = s$ (Theorem 1, `main.tex:115`).
- `Papers.arxiv_2103_05202.rainbowIndepClassNum_cycleGraph_odd` — $f_{\{C_{2s+1}\}}(s, s) = s$ (Abstract & Theorem 1, `main.tex:66, 115`).
- `Papers.arxiv_2103_05202.theorem1_iff_theorem2` — equivalence of Theorem 1 and Theorem 2 via $f(j) = 2j - 1 \pmod{2s+1}$ (`main.tex:118-119`).
- `Papers.arxiv_2103_05202.theorem2` — every $s$ consecutive $s$-arcs on $C_{2s+1}$ admit a rainbow $s$-vertex path (Theorem 2, `main.tex:123-125`, repaired as in `## Formalization Notes`).
- `Papers.arxiv_2103_05202.theorem2_literal_counterexample` — formal counterexample on $C_7$ to the literal fixed-order subscript typo in Theorem 2 (`## Formalization Notes`).
- `Papers.arxiv_2103_05202.claim1` — all four monotonicity implications of Claim 1 (`main.tex:134-140`).
