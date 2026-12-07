# Simplified Quantum Algorithm for the Oracle Identification Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leila Taghavi, *Simplified Quantum Algorithm for the Oracle Identification
Problem* (`arXiv:2109.03902v1`, Physical Review A **106**, 062414, 2022), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `Cslib`, and
`CslibFrontier`.

## Source & Attribution

- **Title**: *Simplified Quantum Algorithm for the Oracle Identification Problem*
- **Author(s)**: Leila Taghavi
- **Copyright**: Copyright © 2021 Leila Taghavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03902 (`arXiv:2109.03902v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

In the **Oracle Identification Problem** $\mathrm{OIP}(C)$, an algorithm is given query access to
an unknown bitstring $x \in \{0, 1\}^n$ promised to belong to a known candidate set
$C \subseteq \{0, 1\}^n$ of size $|C| = M$, and must output $x$ with bounded error ($\ge 2/3$)
using as few queries as possible. In the regime $n < M \le 2^n$, Kothari characterized the
bounded-error quantum query complexity as

$$Q\big(\mathrm{OIP}(M, n)\big) = O\!\left(\sqrt{\frac{n \log M}{\log(n / \log M) + 1}}\right).$$

Taghavi gives a direct proof that avoids the filtered $\gamma_2$-norm by combining classical
decision trees equipped with guessing colorings (**G-colorings**) and **Non-Binary Span Programs**
(NBSPs):

1. **Non-Binary Span Program for G-colored decision trees** (`SpanProgram.lean`): every internal
   node $v$ of a decision tree $\mathcal{T}$ has one outgoing `.black` edge (predicted answer) of
   weight $W_{\mathrm{black}, b} = \sqrt{b + 1} + \sqrt{b}$ and one outgoing `.red` edge (mistake)
   of reciprocal weight $W_{\mathrm{red}, b} = \sqrt{b + 1} - \sqrt{b}$, where $b = b(v)$ counts
   consecutive `.black` edges since the preceding `.red` edge. Target vector $|t_u\rangle = |r\rangle - |u\rangle$
   lies in $\mathrm{span}(I(x))$ if and only if $u$ is the unique leaf $\tilde{f}(x)$ reached on
   input $x$, with matching positive and negative witness complexities $wsize^+(x) = wsize^-(x)$.
2. **Quantum walk evaluation of G-colored decision trees** (`QuantumAmplification.lean`,
   `QuantumTreeWalk.lean`): a two-reflection quantum walk on the boundary-augmented wire space of
   the NBSP, combined with Householder clock averaging and four rounds of `Cslib.Quantum.twice`
   amplification in the `Cslib.Quantum.run` phase-oracle model, evaluates $\mathcal{T}$ in
   $O\!\left(\max_{x \in D} \big(G_x + \sum_{g = 0}^{G_x} \sqrt{T_{g, x}}\big)\right)$ quantum
   queries (**Theorem 2**).
3. **Greedy candidate splitting and Theorem 1** (`OracleIdentification.lean`): Hegedűs's greedy
   ordering (**Lemma 3**) produces a query order $\pi$ and prediction string $s$ satisfying
   $|C_j| \le |C| / \max\{2, j\}$. Iterating this ordering over unqueried coordinates yields a
   G-colored decision tree whose segment lengths $p_i = T_{i - 1, x} + 1 \ge 1$ satisfy
   $\sum p_i + T_{G_x, x} \le n$ and $\prod \max\{2, p_i\} \le M$. Solving Kothari's optimization
   bound and applying Theorem 2 establishes **Theorem 1** both per candidate set $C$ and for the
   worst-case complexity $Q(\mathrm{OIP}(M, n))$.

## Module Structure and Main Results

All declarations live in `namespace Papers.arxiv_2109_03902` across six modules under
`Papers/arxiv_2109_03902/`:

| Module | Source Reference | Key Lean Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §1–§2 (`OIP-PRA.tex:71-130`) | `HasBoundedErrorQuantumQueryAlg`, `quantumQueryComplexity`, `oipQueryComplexity`, `ComputesOn`, `Vertex`, `InternalVertex`, `LeafVertex`, `GColoring`, `blackStreak`, `redCount`, `blackRunLength`, `literalGColorCost`, `repairedGColorCost`, `shiftedGColorCost` |
| `SpanProgram.lean` | §2 (`OIP-PRA.tex:133-220`) | `edgeWeight`, `edgeInputVec`, `negWitness`, `targetVec_mem_span_availableSet_iff`, `wsizePos_eq_wsizeNeg`, `wsizePos_le_three_mul_repairedGColorCost`, `wsize_le_three_mul` |
| `QuantumAmplification.lean` | §2 (`OIP-PRA.tex:219-221`) | `norm_cesaro_sub_le`, `clockRefl`, `clockRefl_apply_zero`, `parkToBudget`, `run_parkToBudget`, `amplify_four_rounds` |
| `QuantumTreeWalk.lean` | Theorem 2 (`OIP-PRA.tex:113-120`) | `thm_binaryClassical2quantumW`, `thm_binaryClassical2quantumW_shifted`, `thm_binaryClassical2quantumW_literal_of_pos_runs` |
| `GColorCounterexample.lean` | §2 (`OIP-PRA.tex:118, 212-215`) | `not_exists_universal_bound_literalGColorCost`, `nonvacuity_thm_binaryClassical2quantumW` |
| `OracleIdentification.lean` | Theorem 1 & Lemma 3 (`OIP-PRA.tex:88-90, 235-272`) | `hegedusPiece`, `lem_oip_set`, `kothari_opt_bound`, `thm_OIP`, `thm_OIP_worstCase`, `nonvacuity_thm_OIP` |

## Formalization Notes

### Zero-Length Black Segments ($T_{g, x} = 0$) in Theorem 2 (`OIP-PRA.tex:118, 212-215`)

In Section 2 (`OIP-PRA.tex:207`), the witness size along path $P_x$ evaluates to

$$wsize^+(x) = \sum_{g = 0}^{G_x - 1} \left(\frac{1}{\sqrt{T_{g, x} + 1} - \sqrt{T_{g, x}}} + \sqrt{T_{g, x}}\right) + \sqrt{T_{G_x, x}} = \sum_{g = 0}^{G_x - 1} \left(\sqrt{T_{g, x} + 1} + 2\sqrt{T_{g, x}}\right) + \sqrt{T_{G_x, x}}.$$

In `OIP-PRA.tex:212-215` (`arXiv:2109.03902v1`), factoring $\sqrt{T_{g, x}}$ out of
$(\sqrt{T_{g, x} + 1} - \sqrt{T_{g, x}})^{-1}$ divides inside the radical by $T_{g, x}$, which
assumes $T_{g, x} \ge 1$. When a `.red` edge occurs immediately at the root or immediately after
another `.red` edge, the intermediate black-edge count is $T_{g, x} = 0$, where the red-edge
contribution to $wsize^+(x)$ is $(\sqrt{1} - \sqrt{0})^{-1} = 1$ rather than $0$.

- **Compiled counterexample to the unshifted formula**: on the depth-$n$ classical decision list
  computing $\mathrm{OR}_n = \text{Cslib.threshold } n\ 1$ on $D_f = \{0, 1\}^n$ with the
  valid G-coloring that guesses `true` at every internal node (`false` edges colored `.red`, `true`
  edges colored `.black` leading directly to a leaf), every input $x \in \{0, 1\}^n$ traverses at
  most one `.black` edge, so $\sum_{g = 0}^{G_x} \sqrt{T_{g, x}} \le 1$ for all $x$, whereas
  bounded-error quantum evaluation of $\mathrm{OR}_n$ requires $\Omega(\sqrt{n})$ queries
  (`Papers.arxiv_2109_03902.not_exists_universal_bound_literalGColorCost`).
- **Sharp repair and equivalence**: including the $O(G_x)$ unit contributions from red edges gives
  the sharp bound $O\!\left(\max_{x \in D} \big(G_x + \sum_{g = 0}^{G_x} \sqrt{T_{g, x}}\big)\right) =
  \Theta\!\left(\max_{x \in D} \big(\sum_{g = 0}^{G_x - 1} \sqrt{T_{g, x} + 1} + \sqrt{T_{G_x, x}}\big)\right)$,
  proved in `Papers.arxiv_2109_03902.thm_binaryClassical2quantumW` and
  `Papers.arxiv_2109_03902.thm_binaryClassical2quantumW_shifted` (with non-vacuity witness
  `Papers.arxiv_2109_03902.nonvacuity_thm_binaryClassical2quantumW`), together with the unshifted
  specialization `Papers.arxiv_2109_03902.thm_binaryClassical2quantumW_literal_of_pos_runs` when
  $T_{g, x} \ge 1$ on all red-terminated segments.
- **Zero-bit inputs ($n = 0$)**: `Cslib.Quantum.State n W` uses `Fin n` for the query register, so
  `HasBoundedErrorQuantumQueryAlg` uses `Cslib.Quantum.run` for $0 < n$ and zero-bit quantum state
  preparation and measurement on $\mathbb{C}^d$ for $n = 0$. Consequently, Theorem 2
  (`thm_binaryClassical2quantumW`, `thm_binaryClassical2quantumW_shifted`,
  `thm_binaryClassical2quantumW_literal_of_pos_runs`) holds for all $n \in \mathbb{N}$ without an
  extra $0 < n$ hypothesis.

### Theorem 1 Conventions (`OIP-PRA.tex:88-90`)

- **Logarithm base and $0 < n$ guard**: `thm_OIP` and `thm_OIP_worstCase` express the bound using
  the natural logarithm `Real.log` (which is $\Theta$-equivalent to $\log_2$ on $1 \le n < M \le 2^n$
  and absorbed into `oipConstant = 256000`) and include `0 < n` explicitly so that $n < M \le 2^n$
  forces $M \ge 2$, $\log M > 0$, and $n / \log M \ge 1$ (avoiding $\log 1 = 0$ division at
  $(n, M) = (0, 1)$).
- **Theorem 1 holds unmodified**: in the proof of Theorem 1 (`OIP-PRA.tex:247-260`), $p_i \ge 1$
  denotes the 1-based query position of the $i$-th mismatch within stage $i$, so there are
  $T_{i - 1, x} = p_i - 1$ preceding `.black` queries and $\sqrt{T_{i - 1, x} + 1} = \sqrt{p_i}$
  holds identically even when $p_i = 1$ ($T_{i - 1, x} = 0$). Consequently, Theorem 1
  (`Papers.arxiv_2109_03902.thm_OIP` and `Papers.arxiv_2109_03902.thm_OIP_worstCase`) holds
  literally as stated ($0 < n$, $n < M \le 2^n$).
