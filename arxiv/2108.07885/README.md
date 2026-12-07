# A Note on the Permuted Puzzles Toy Conjecture

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Keller Blackwell and Mary Wootters, *"A Note on the Permuted Puzzles Toy Conjecture"* (`arXiv:2108.07885v2`).

## Formalization Notes

Source: Keller Blackwell and Mary Wootters, *"A Note on the Permuted Puzzles Toy Conjecture"*, `arXiv:2108.07885v2` (`note.tex`).

All compiled theorem, proposition, and claim statements in `note.tex` hold mathematically as stated under the paper's standing parameter regime ($|\mathbb{F}| = q \approx \lambda^2$, $m = \lambda^{100}$). One intermediate inequality step inside the proof of Claim 1 (``) contains a minor equality-versus-disequality transcription slip that does not affect the conclusion of Claim 1 or Proposition 1:

### 1. Proof of Claim 1 (``, `note.tex`, lines 76–77)

- **Compiled text (`note.tex`, lines 76–77)**: Fix $v \notin K$ and $a, b, b' \in \mathbb{F}$ with $v_{(a, b)} \neq v_{(a, b')}$. After writing $\Pr[A_i^T v = 0 \mid X_i = x] = \Pr[v_{(a, f_i(a))} = -x]$ on line 74, lines 76–77 state:
  > *"Since $v_{(a,b)} \neq v_{(a,b')}$, there is at least a $1 - 1/q$ chance that $v_{a, f_i(a)} \neq -x$, if $f_i = q_i$ is a uniformly random function. Thus, for all $i \in [m]$ and for all $x \in \mathbb{F}_q$, $\Pr[v_{(a, f_i(a))} \neq -x] \leq 1 - 1/q$."*
- **Mathematical note**: Because $v_{(a, b)} \neq v_{(a, b')}$ only rules out $\beta \mapsto v_{(a, \beta)}$ being identically equal to $-x$, at least one element $\beta_0 \in \mathbb{F}$ satisfies $v_{(a, \beta_0)} \neq -x$, so $|\{\beta \in \mathbb{F} : v_{(a, \beta)} = -x\}| \le q - 1$. Consequently, for uniformly random $f_i : \mathbb{F} \to \mathbb{F}$:
  - the disequality event satisfies $\Pr[v_{(a, f_i(a))} \neq -x] \ge 1/q$ rather than $\ge 1 - 1/q$ (nor $\le 1 - 1/q$ for all $x \in \mathbb{F}_q$); and
  - the **equality** event needed immediately on line 79 ($\Pr[A_i^T v = 0 \mid X_i = x] = \Pr[v_{(a, f_i(a))} = -x] \le 1 - 1/q$) satisfies $\Pr[v_{(a, f_i(a))} = -x] \le 1 - 1/q$ for every $x \in \mathbb{F}$.
- **Counterexamples on $\mathbb{F}_4$ ($\lambda = 2$, $q = \lambda^2 = 4$) and amended lemmas (`Papers/arxiv_2108_07885/AttackAnalysis.lean`)**:
  - `Papers.arxiv_2108_07885.errata_claim1_line76_counterexample`: over $\mathbb{F}_4 = \mathrm{GaloisField}\, 2\, 2$ ($|\mathbb{F}_4| = 4 = 2^2$), taking $v(\alpha, \beta) = \mathbf{1}[(\alpha, \beta) = (0, 1)] \notin K$ with $(a, b, b') = (0, 0, 1)$ and $x = 0$ gives $\Pr[v(0, g(0)) \neq -0] = 1/4 < 3/4 = 1 - 1/|\mathbb{F}_4|$.
  - `Papers.arxiv_2108_07885.errata_claim1_line77_counterexample`: over $\mathbb{F}_4 = \mathrm{GaloisField}\, 2\, 2$, taking the same $v \notin K$ and choosing $\omega \in \mathbb{F}_4 \setminus \{0, 1\}$ with $x = -\omega$ gives $\Pr[v(0, g(0)) \neq -x] = 1 > 3/4 = 1 - 1/|\mathbb{F}_4|$.
  - `Papers.arxiv_2108_07885.prob_coord_eq_neg_le` and `Papers.arxiv_2108_07885.prob_coord_ne_neg_ge` establish the sharp bounds $\Pr[v(a, g(a)) = -x] \le 1 - 1/|\mathbb{F}|$ and $\Pr[v(a, g(a)) \neq -x] \ge 1/|\mathbb{F}|$, from which line 79 (`prob_row_sum_eq_zero_le`), Claim 1 (`claim_one`, `claim_one_exp`, `claim_one_of_card_eq_sq`), and Proposition 1 (`proposition_one`, `proposition_one_of_card_eq_sq`) follow directly as stated.

## Source & Attribution

- **Title**: *A Note on the Permuted Puzzles Toy Conjecture*
- **Author(s)**: Keller Blackwell, Mary Wootters
- **Copyright**: Copyright © 2021 Keller Blackwell, Mary Wootters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07885 (`arXiv:2108.07885v2`); arXiv cs.CR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in `note.tex` (`arXiv:2108.07885v2`) are formalized in `namespace Papers.arxiv_2108_07885` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or unproved hypotheses:

1. **Permuted-Puzzle Ensembles and Matrix-Rank Distinguisher (`Section 2`, `note.tex:29–63`)**:
   - The full-graph polynomial ensemble `case1Dist F d m` (drawing $m$ i.i.d. uniform polynomials $p_1, \dots, p_m \in \mathbb{F}[X]$ of degree $\le d$ and a uniform permutation $\pi \in S_{\mathbb{F} \times \mathbb{F}}$, outputting $S_i = \{\pi(x, p_i(x)) : x \in \mathbb{F}\}$) and the random-function ensemble `case2Dist F m` (drawing $m$ i.i.d. uniform functions $q_1, \dots, q_m : \mathbb{F} \to \mathbb{F}$ and uniform $\pi$, outputting $T_i = \{\pi(x, q_i(x)) : x \in \mathbb{F}\}$).
   - The indicator matrix $M \in \mathbb{F}^{m \times (\mathbb{F} \times \mathbb{F})}$ (`indicatorMatrix`), unpermuted graph matrix $A$ (`graphMatrix`), column-permutation identity $\mathrm{rank}(M) = \mathrm{rank}(A)$ (`rank_indicatorMatrix_permutedGraphSet`), rank threshold $q^2 - q + 1$ (`rankThreshold`), distinguisher (`distinguisher`, `distinguisherBool`), and the $(q - 1)$-dimensional subspace $K \le \mathbb{F}^{\mathbb{F} \times \mathbb{F}}$ (`zeroSumRowSubspace`, `finrank_zeroSumRowSubspace`).
2. **Probabilistic and Linear-Algebraic Attack Analysis (`Claim 1` `` and `Proposition 1`, `note.tex:49–99`)**:
   - **Claim 1 (``)**: Under uniform random functions $f_1, \dots, f_m : \mathbb{F} \to \mathbb{F}$, $\mathrm{Ker}(A) = K$ holds with probability at least $1 - \exp(q^2 \log q - m / q)$ (`claim_one_general`), specializing for $m = \lambda^{100}$ and $\lambda + 1 < q < 2\lambda^2$ (as well as the exact $q = \lambda^2$ case with no auxiliary hypotheses) to both $\ge 1 - \exp(-\lambda^{97})$ (`claim_one_exp`, `claim_one_of_card_eq_sq`) and the stated $\ge 1 - \lambda^{-97}$ bound (`claim_one`).
   - **Case (1) Polynomial Sum Vanishing**: When $d < q - 1$, every $p \in \mathbb{F}[X]$ of degree $\le d$ satisfies $\sum_{\alpha \in \mathbb{F}} p(\alpha) = 0$ (`sum_eval_eq_zero_of_mem_degreeLE`), placing the second-coordinate vector $v_{(\alpha, \beta)} = \beta \notin K$ inside $\mathrm{Ker}(A)$ (`zeroSumRowSubspace_lt_ker_graphMatrix_of_degreeLE`) and forcing $\mathrm{rank}(M) = \mathrm{rank}(A) \le q^2 - q < q^2 - q + 1$ (`rank_graphMatrix_lt_rankThreshold_of_degreeLE`).
   - **Proposition 1**: The distinguisher outputs Case (1) with probability $1$ on Case (1) and outputs Case (2) with probability at least $1 - \exp(-\lambda^{97})$ on Case (2), both for every fixed permutation $\pi \in S_{\mathbb{F} \times \mathbb{F}}$ and under the full Case (2) ensemble (`proposition_one`, `proposition_one_of_card_eq_sq`).
3. **Polynomial-Size Boolean Circuit Synthesis and Unconditional Refutation of Toy Conjecture 1 (`Section 2`, `note.tex:29–46, 97`)**:
   - Streaming staircase Gaussian elimination over $\mathbb{F}$ (`card_pivots_insertAllRows_eq_rank`) and one-hot finite-field gate synthesis show that `distinguisherBool` is computed by a De Morgan Boolean circuit family of explicit polynomial size $2560 \lambda^{114} + 160 \lambda^8 + 10$ whenever $|\mathbb{F}| \le 2\lambda^2$ and $m = \lambda^{100}$ (`hasCircuitSize_distinguisherBool_poly`).
   - Combining polynomial circuit size with Proposition 1 refutes `PermutedPuzzlesToyConjectureFor F` (``, Toy Conjecture 4.6 of Boyle–Ishai–Pass–Wootters, TCC 2017) for every quadratic finite-field ensemble `IsQuadraticFieldEnsemble F` (`not_permutedPuzzlesToyConjectureFor`), unconditionally refutes `PermutedPuzzlesToyConjecture` via the explicit Bertrand prime-field ensemble `BertrandField` (`not_permutedPuzzlesToyConjecture`), and also refutes computational indistinguishability along exact $|\mathbb{F}_\lambda| = \lambda^2$ binary extension fields $\mathbb{F}_{2^{2k}}$ for $\lambda = 2^k$ (`not_computationallyIndistinguishableOn_exactSqField`).
4. **Replacement Permuted Puzzles Toy Conjecture (`Section 3`, `note.tex:101–112`)**:
   - Formal statement of the replacement conjecture `NewPermutedPuzzlesToyConjectureFor` / `NewPermutedPuzzlesToyConjecture` (where evaluation subsets $\Omega^{(1)}, \dots, \Omega^{(m)} \subseteq \mathbb{F}$ of size $100 \lambda$ are resampled independently and uniformly), together with formal verification (`exists_newCase1_support_sndCoordVec_not_mem_ker`, `eventually_exists_newCase1_support_sndCoordVec_not_mem_ker`) that the second-coordinate vector $v_{(\alpha, \beta)} = \beta$ no longer universally annihilates polynomial subgraphs once $1 \le k < |\mathbb{F}|$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_07885.lean` | Top-level umbrella re-exporting all formalization modules |
| `Papers/arxiv_2108_07885/Defs.lean` | Permuted-graph and resampled-subgraph ensembles, matrices $M$ and $A$, rank distinguisher, and subspace $K$ |
| `Papers/arxiv_2108_07885/AttackAnalysis.lean` | Proof of Claim 1 (``), Case (1) polynomial vanishing, and Proposition 1 |
| `Papers/arxiv_2108_07885/RankCircuit.lean` | Streaming staircase Gaussian elimination and polynomial De Morgan circuit size of `distinguisherBool` |
| `Papers/arxiv_2108_07885/Conjectures.lean` | Quadratic field ensembles, formal statement and refutation of Conjecture 1 (``), and Section 3 replacement conjecture |

Reusable complexity and circuit-composition infrastructure developed for this formalization lives in `PaperLib/Computability/Circuit/MultiOutput.lean` and `PaperLib/Computability/Complexity/ComputationalIndistinguishability.lean`. Formalization notes on compiled source text are recorded in `## Formalization Notes`.
