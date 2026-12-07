# Fractal Uncertainty Principle for Discrete Cantor Sets with Random Alphabets (`arXiv:2107.08276v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Suresh Eswarathasan and Xiaolong Han, *Fractal uncertainty principle for discrete Cantor sets with random alphabets* (`arXiv:2107.08276v1`).

## Formalization Notes

The following five statement discrepancies, typographical slips, and intermediate-inequality notes were identified while formalizing compiled `main.tex` (`arXiv:2107.08276v1`). In each case, the main probabilistic fractal uncertainty principle (Theorem 1.2), expected exponent bound (Theorem 1.3), and open quantum map spectral-gap corollary (Corollary 1.5) remain valid as stated.

### 1. Multiplicative Prefactor in Theorem 1.1 and Definition of $\beta^s$

- **Source location**: `main.tex` (`arXiv:2107.08276v1`), Section 1, lines 132–137 (Theorem 1.1 and definition of $\beta^s(M, \mathcal{A})$).
- **Note**: Theorem 1.1 states that for $M \ge 3$ and $1 < \mathrm{Card}(\mathcal{A}) < M$, there exists $\beta > \max(0, 1/2 - \delta)$ such that $r_k \le N^{-\beta}$ for all $k \in \mathbb{N}$ (omitting a multiplicative constant $C > 0$, unlike Dyatlov–Jin `[DJ1, Theorem 2]`, which proves $r_k \le C N^{-\beta}$). The subsequent definition
  $$\beta^s(M, \mathcal{A}) := \sup\{\beta \ge 0 : r_k \le N^{-\beta} \text{ for all } k \in \mathbb{N}\}$$
  requires $C = 1$ at $k = 1$, for which strict improvement over $\max(0, 1/2 - \delta)$ can fail at level $k = 1$:
  - For $M = 4$ and $\mathcal{A} = \{0, 2\}$ ($\delta = 1/2$), every product $a b$ ($a, b \in \mathcal{A}$) is divisible by $4$, so $r_1(4, \{0, 2\}) = 1$ and $\beta^s(4, \{0, 2\}) = 0$.
  - For $M = 9$ and $\mathcal{A} = \{0, 3\}$ ($\delta = \log 2 / \log 9 < 1/2$), every product $a b$ ($a, b \in \mathcal{A}$) is divisible by $9$, so $r_1(9, \{0, 3\}) = 2/3 = 9^{-(1/2 - \delta)}$ and $\beta^s(9, \{0, 3\}) = 1/2 - \delta$.
- **Lean counterexamples & amended theorem**:
  - Counterexamples: `Papers.arxiv_2107_08276.counterexample_thm_DJ_four_even`, `Papers.arxiv_2107_08276.counterexample_sharpFUPExponent_not_pos_four_even`, and `Papers.arxiv_2107_08276.counterexample_thm_DJ_nine_zero_three` in `Papers/arxiv_2107_08276/RandomFUP.lean`.
  - Amended statement: `Papers.arxiv_2107_08276.dyatlov_jin_fup_repaired` (including the existential multiplicative constant $C > 0$, while keeping $\beta^s$ in `fup_random_alphabets` and `expectation_sharpFUPExponent_ge` at its literal $C = 1$ definition, where the level-$1$ Schur bound gives $r_1 \le M^{-\beta}$ with constant $1$).

### 2. Factor-`2` Comparison Between Partial Permutations and Alphabets in Section 2.3

- **Source location**: `main.tex` (`arXiv:2107.08276v1`), Section 2.3, lines 412–423 (proof of Theorem 2.1).
- **Note**: For the forgetful surjection $P \colon \Pi(M, A) \to \mathbb{A}(M, A)$ sending an injective tuple $\pi$ to its image $\mathrm{Im}(\pi)$, lines 412–422 write $d^p(\pi_1, \pi_2) \ge d(P(\pi_1), P(\pi_2))$ and $\|F^p\|_{\mathrm{Lip}} \le \|F\|_{\mathrm{Lip}}$ for $F^p = F \circ P$. Replacing a single coordinate of $\pi_1$ changes $\pi_1$ at $1$ index ($d^p = 1$) while replacing one element of $\mathrm{Im}(\pi_1)$ by another changes the symmetric difference by $2$ ($d = 2$). Thus the sharp inequalities include a factor of $2$:
  $$d(P(\pi_1), P(\pi_2)) \le 2\, d^p(\pi_1, \pi_2) \qquad \text{and} \qquad \|F \circ P\|_{\mathrm{Lip}} \le 2\, \|F\|_{\mathrm{Lip}}.$$
- **Lean counterexamples & amended theorem**:
  - Counterexamples on $\Pi(3, 2)$ and $\mathbb{A}(3, 2)$: `Papers.arxiv_2107_08276.exists_dist_perm_lt_dist_alphabet` (with $\pi_1 = (0, 1)$, $\pi_2 = (0, 2)$) and `Papers.arxiv_2107_08276.exists_finLipschitzNorm_comp_permToAlphabet_gt` (with $F = \mathbf{1}_{\{0, 1\}}$) in `Papers/arxiv_2107_08276/AlphabetConcentration.lean`.
  - Sharp factor-`2` bounds and main theorem: `Papers.arxiv_2107_08276.dist_permToAlphabet_le_two_mul_dist`, `Papers.arxiv_2107_08276.finLipschitzNorm_comp_permToAlphabet_le`, and `Papers.arxiv_2107_08276.concentration_alphabet_space` (proved directly via complex swap-Lipschitz concentration on uniform $A$-element subsets, preserving the exact constant $16 A \|F\|_{\mathrm{Lip}}^2$ in Theorem 2.1).

### 3. Divisibility Condition in Proposition 3.2

- **Source location**: `main.tex` (`arXiv:2107.08276v1`), Section 3, lines 478–494 (Proposition 3.2).
- **Note**: Proposition 3.2 assumes only $m \in \mathbb{Z} \setminus \{0\}$ and asserts that the exponential sum $F(\mathcal{A}) = \sum_{j \in \mathcal{A}} e^{2\pi i m j / M}$ has expectation $0$ and satisfies $|F(\mathcal{A})| \le L \sqrt{A}$ outside a set of probability at most $2 e^{-L^2/16}$. When $M \mid m$ (with $m \ne 0$, e.g., $m = M$), every root of unity equals $1$, so $F(\mathcal{A}) = A$ identically and $\mathbb{E}(F) = A \ne 0$; for $M = 26$, $A = 25$, $L = 4$, and $m = 26$, $|F(\mathcal{A})| = 25 > 20 = 4\sqrt{25}$ for every alphabet $\mathcal{A} \in \mathbb{A}(26, 25)$. In the proof of Theorem 1.2, Proposition 3.2 is only applied to $m \in \{-M + 1, \dots, -1, 1, \dots, M - 1\}$, where $M \nmid m$ holds automatically.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2107_08276.counterexample_prop_exp_dvd` in `Papers/arxiv_2107_08276/ExponentialSum.lean`.
  - Amended statement: `Papers.arxiv_2107_08276.exists_good_alphabet_expSum` (assuming `¬ ((M : ℤ) ∣ m)`).

### 4. Parameter Regime and Sign Display in Theorem 1.2

- **Source location**: `main.tex` (`arXiv:2107.08276v1`), Section 1 ("Outline of the proof", line 304) and Section 3 (proof of Theorem 1.2, lines 521–529).
- **Formalization note**: In Section 3, line 521, the bound $A / M + L A^{3/2} / M \le 2 L A^{3/2} / M$ requires $L A^{1/2} \ge 1$ (which holds for all $L \ge 1$ since $A \ge 2$, and in particular whenever the tail bound $4 M e^{-M^{4\varepsilon}/64} < 1$ is nontrivial, since $M \ge 3$ forces $M^{4\varepsilon} > 128$ and hence $L = M^{2\varepsilon}/2 > 5 > 2$). In Section 1 ("Outline of the proof", line 304), the printed display $r_1 \le_\varepsilon M^{-(1/2 - 3\delta/4 + \varepsilon)}$ contains a sign typo inside the parentheses for $M^{-(1/2 - 3\delta/4 - \varepsilon)}$ (consistent with the proof in Section 3 and the statement of Theorem 1.2). `Papers.arxiv_2107_08276.fup_random_alphabets` handles both the trivial regime $4 M e^{-M^{4\varepsilon}/64} \ge 1$ (where $\mathbb{G} = \emptyset$ suffices) and the nontrivial regime rigorously.

### 5. Sign and Formula Typos in the Open Quantum Map Setup (Theorem 1.4 and Corollary 1.5)

- **Source location**: `main.tex` (`arXiv:2107.08276v1`), Section 1, lines 272, 280 (Theorem 1.4), and 289 (Corollary 1.5).
- **Notes**:
  - Line 272 writes $\varkappa_{M,\mathcal{A}}(x,\xi) = (Mx - a, (\xi + 1)/M)$ on $(a/M, (a+1)/M) \times (0, 1)$, a typographical slip for $(\xi + a)/M$ (the classical open baker's map whose trapped set is $\mathcal{C}_\infty \times \mathcal{C}_\infty$). `Fourier.openBakersMap` uses $(\xi + a)/M$.
  - In Theorem 1.4 (line 280), the displayed limiting spectral radius bound writes $\limsup_{N\to\infty} \max\{|\lambda| : \lambda \in \mathrm{Sp}(B_N)\} \le M^\beta$ with a missing minus sign for $M^{-\beta}$ (since $\|B_N\| \le 1$, the bound $\le M^\beta$ would be vacuous for $M \ge 3, \beta > 0$, whereas the statement text "spectral gap of $\beta$", `[DJ1, Theorem 1]`, and Corollary 1.5 all require $\le M^{-\beta}$). `Papers.arxiv_2107_08276.dyatlov_jin_open_quantum_spectral_gap` proves the genuine $M^{-\beta}$ spectral-radius bound and the $\beta$ spectral-gap lower bound.
  - In Corollary 1.5 part (ii) (line 289), "expectation of the spectral map" is a typographical slip for "expectation of the spectral gap".

## Source & Attribution

- **Title**: *Fractal uncertainty principle for discrete Cantor sets with random alphabets*
- **Author(s)**: Suresh Eswarathasan, Xiaolong Han
- **Copyright**: Copyright © 2021 Suresh Eswarathasan, Xiaolong Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08276 (`arXiv:2107.08276v1`, submitted 2021-07-17; published version in *Mathematical Research Letters*, 2023, DOI: `10.4310/mrl.2023.v30.n6.a2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formalized definitions and theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2107_08276`.

- **Included**: 100% of discrete Cantor fractal uncertainty principle, concentration of measure, and quantized open baker's map spectral-gap definitions, propositions, lemmas, theorems, and corollaries across Sections 1–3 of `arXiv:2107.08276v1`:
  - Section 1 discrete Cantor setup (Equations (1.2)–(1.6)), extreme alphabet cases ($\delta = 0$ and $\delta = 1$), Hilbert–Schmidt volume bound (Equation (1.7)), best-possible exponent upper bound (Equation (1.8)), constant-prefactor Dyatlov–Jin discrete Cantor FUP (Theorem 1.1), main probabilistic FUP for random alphabets (Theorem 1.2), expected sharp FUP exponent lower bound (Theorem 1.3), Dyatlov–Jin spectral gaps of open quantum maps (Theorem 1.4), and spectral gaps of open quantum maps associated with random alphabets (Corollary 1.5, parts (i) and (ii)).
  - Section 2 concentration of measure via metric space length (Definition 2.2, Theorem 2.3), Hamming partial permutations (Theorem 2.4), and fixed-size alphabets under the symmetric-difference metric (Theorem 2.1).
  - Section 3 scale submultiplicativity (Proposition 3.1), level-1 restricted DFT and Gram matrix entry formulas, square-root cancellation for exponential sums over random alphabets (Proposition 3.2), and the proof of Theorem 1.2.
  - Section 4 (`Future investigations`) contains expository discussion and no formal theorem statements.

## Module Structure

| Module | Source Section | Main Declarations (`Papers.arxiv_2107_08276.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_08276/MetricConcentration.lean` | Sections 2.1–2.2 (Definition 2.2, Theorem 2.3, Theorem 2.4) | `HasMetricLengthAtMost`, `finLipschitzNorm`, `finset_concentration_of_hasMetricLengthAtMost`, `HammingPartialPerm`, `hasMetricLengthAtMost_hammingPartialPerm`, `hammingPartialPerm_concentration`, `IsComplexSwapLipschitz`, `powersetCard_complex_concentration` |
| `Papers/arxiv_2107_08276/AlphabetConcentration.lean` | Section 2 (Theorem 2.1) | `Alphabet`, `alphabetProb`, `alphabetExpectation`, `permToAlphabet`, `concentration_finite_metric_space`, `concentration_perm_space`, `concentration_alphabet_space`, `dist_permToAlphabet_le_two_mul_dist`, `finLipschitzNorm_comp_permToAlphabet_le` |
| `Papers/arxiv_2107_08276/ExponentialSum.lean` | Section 3 (Proposition 3.1, Proposition 3.2) | `cantorNorm_submultiplicative`, `cantorNorm_le_pow`, `alphabetDFTMatrix`, `alphabetExpSum`, `alphabetDFTMatrix_mul_conjTranspose_apply`, `alphabetExpectation_expSum_eq_zero`, `finLipschitzNorm_expSum_le_one`, `exists_good_alphabet_expSum` |
| `Papers/arxiv_2107_08276/RandomFUP.lean` | Sections 1 & 3 (Theorem 1.1, Theorem 1.2, Theorem 1.3) | `cantorNorm_eq_of_card_one`, `cantorNorm_eq_one_of_card_base`, `cantorNorm_volume_bound`, `sharpFUPExponent_le_best_possible`, `dyatlov_jin_fup_repaired`, `fup_random_alphabets`, `fup_random_alphabets_asymptotic`, `expectation_sharpFUPExponent_ge`, `expectation_sharpFUPExponent_eventually_ge` |
| `Papers/arxiv_2107_08276/OpenQuantumMap.lean` | Section 1 (Theorem 1.4, Corollary 1.5) | `alphabetENNRealExpectation`, `dyatlov_jin_open_quantum_spectral_gap`, `dyatlov_jin_open_quantum_spectral_gap_dim`, `open_quantum_spectral_gap_random_alphabets`, `expectation_open_quantum_spectral_gap_ge`, `expectation_open_quantum_spectral_gap_eventually_ge`, `intended_domain_open_quantum_map_ten_three` |
