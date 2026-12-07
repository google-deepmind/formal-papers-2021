# Formalization of *The Number of Optimal Strategies in the Penney-Ante Game*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder contains a Lean 4 formalization of every compiled definition, lemma, proposition,
theorem, corollary, exact table verification, and open-conjecture predicate from Reed Phillips and
A. J. Hildebrand, *The Number of Optimal Strategies in the Penney-Ante Game* (`arXiv:2107.06952`).

All proofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), including self-contained proofs of Conway's algorithm and Csirik's characterization
of optimal Player I strategies.

## Source & Attribution

- **Title**: *The Number of Optimal Strategies in the Penney-Ante Game*
- **Author(s)**: Reed Phillips, A. J. Hildebrand
- **Copyright**: Copyright © 2021 Reed Phillips, A. J. Hildebrand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06952 (`arXiv:2107.06952v1`); Integers 21 (2021), Paper No. A27, 26 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Core model**: Length-`n` binary strings are represented as `Fin n → Bool` (`true` for $H$,
  `false` for $T$), equipped with the fair i.i.d. coin-flip probability measure
  `fairCoinMeasure` built from `ProbabilityTheory.bernoulliMeasure` and `Measure.infinitePi`.
- **Main results proved**:
  - Conway numbers, bounds, and Example 2.2 (`Defs.lean`).
  - Conway's algorithm (`conway_algorithm`) via finite-horizon betting telescoping, plus exact
    winning matrices and optimal strategy counts $c_3 = 4$, $c_4 = 2$ for Tables 1–3
    (`ConwayAlgorithm.lean`).
  - Autocorrelation/prefix-suffix correspondence (Lemma 2.4) and forward-propagation
    autocorrelation classification (Lemma 2.5), together with formal witnesses and repairs for
    minor statement discrepancies (`ConwayLemmas.lean`; see [Formalization Notes](#formalization-notes)).
  - Csirik's characterization of optimal Player I strategies for $n \ge 5$ (`prop_csirik_optimal_strategies`),
    worst-case winning probability (`prop_csirik_winning_probability`), and $p_n^{\mathrm{opt},\mathrm{opt}}$
    (`poptopt_formula`) (`CsirikCharacterization.lean`).
  - Corollary 3.2 (`prop_csirik_corollary`), recurrence relation Theorem 1 (`thm_cn_recurrence`),
    and exact counts $c_n$ for $3 \le n \le 25$ matching Tables 4–5 (`Recurrence.lean`).
  - Initial bounds (Lemma 4.1), convergence rates (Lemmas 4.2–4.3), asymptotic formula
    Theorem 2 (`thm_cn_asymptotic`), series identity Theorem 3 (`thm_alpha_series`), and rigorous
    bounds $0.040625 < \alpha < 0.040626$ (`Asymptotics.lean`).
  - Flipped Penney-Ante analysis (Lemma 6.1, Theorem 4 `thm_flipped_optimal_moves`), length-5
    best-response verification matching Table 8 (`table_flipped_optimal_responses_five` and
    `table_flipped_optimal_responses_five_counterexample`), and Section 7 open conjectures defined
    as `Prop` predicates (`FlippedGame.lean`).
- **Notes on experimental tables and presentation**:
  - In Section 7, Tables 6–7 (`table:random-I-table` and `table:random-II-table1`) and Figure 1
    (`RandomGraph.eps.png`) present experimental numerical data supporting the three asymptotic
    conjectures; those simulation plots and numeric tables are not claimed as theorems in the
    source and are represented through the exact formula `poptopt_formula` and the conjecture
    definitions `ConjRandOpt`, `ConjRandOptStrong`, and `ConjOptRand`.
  - In Table 8 (`table:flipped-optimal-responses`, row `HHHHH`), the source lists `HHHHH`
    alongside `HHHHT` and `TTTTT`, whereas the Penney-Ante game requires Player II to pick a
    string `B ≠ A`; `table_flipped_optimal_responses_five_counterexample` witnesses that self-play
    is excluded and has probability `0`, and `table_flipped_optimal_responses_five` characterizes
    `IsFlippedBestResponseII` under `B ≠ A`, yielding `HHHHT` and `TTTTT` with winning probability
    $1/2$ (see [Formalization Notes](#formalization-notes)).
  - Minor typos in intermediate proof prose (`penney-ante-final.tex:1091`, $XA_1, A_2Y$ for
    $A_1X, YA_2$; `penney-ante-final.tex:1415`, lower summation limit $i=1$ for $i=4$) do not
    affect the mathematical statements or proofs.

## Modules

All declarations live in `namespace Papers.arxiv_2107_06952`:

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2107_06952/Defs.lean) | Conway numbers, `fairCoinMeasure`, stopping times, $c_n$, $c_m^*$, game values, flipped game |
| [ConwayAlgorithm.lean](Papers/arxiv_2107_06952/ConwayAlgorithm.lean) | `conway_algorithm` (Prop 2.3), Tables 1–3, $c_3 = 4$, $c_4 = 2$ |
| [ConwayLemmas.lean](Papers/arxiv_2107_06952/ConwayLemmas.lean) | Lemmas 2.4–2.5, word-splitting API, errata counterexamples and repairs |
| [CsirikCharacterization.lean](Papers/arxiv_2107_06952/CsirikCharacterization.lean) | Csirik characterization (Prop 3.1), optimal win prob, `poptopt_formula` |
| [Recurrence.lean](Papers/arxiv_2107_06952/Recurrence.lean) | `prop_csirik_corollary` (Cor 3.2), `thm_cn_recurrence` (Thm 1), Tables 4–5 ($n \le 25$) |
| [Asymptotics.lean](Papers/arxiv_2107_06952/Asymptotics.lean) | Lemmas 4.1–4.3, `thm_cn_asymptotic` (Thm 2), `thm_alpha_series` (Thm 3), bounds on $\alpha$ |
| [FlippedGame.lean](Papers/arxiv_2107_06952/FlippedGame.lean) | Lemma 6.1, `thm_flipped_optimal_moves` (Thm 4), Table 8 ($n = 5$), Section 7 conjectures |

## Source Correspondence

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
| Definition 2.1 (`def:conway-number`) | `conwayMatch`, `conwayDelta`, `conwayNumber`, `autocorrelation` |
| Example 2.2 | `example_conwayNumber_HHTHT_HTHTT` |
| Tables 1–3, $c_3 = 4$, $c_4 = 2$ | `table_prob_matrix_three`, `table_optimal_responses_three`, `table_optimal_responses_four`, `optStratCount_three`, `optStratCount_four` |
| Proposition 2.3 (`eq:conway-algorithm`) | `conway_algorithm`, `penneyAnteWinProb_eq_conway`, `penneyAnteOdds_eq_conway` |
| Lemma 2.4 (`lem:autocorr-sum`) | `lem_autocorr_sum_empty`, `lem_autocorr_sum_prefix_suffix`, `lem_autocorr_sum_counterexample` |
| Lemma 2.5 (`lem:correctAutocorrelation`) | `lem_correctAutocorrelation_i`, `lem_correctAutocorrelation_i_counterexample`, `lem_correctAutocorrelation_ii`, `lem_correctAutocorrelation_iii` |
| Proposition 3.1 (`prop:csirik-theorem3`) | `prop_csirik_optimal_strategies`, `prop_csirik_winning_probability` |
| Corollary 3.2 (`prop:csirik-corollary`) | `prop_csirik_corollary` |
| Theorem 1 (`thm:cn-recurrence`) | `thm_cn_recurrence`, `optStratCount_odd_recurrence`, `optStratCount_even_recurrence` |
| Tables 4–5 (`table:cn-initial-values`, `table:cn-binary-values`) | `optStratCount_table4_values`, `optStratCount_table5_values` |
| Lemma 4.1 (`lem:cn-initial-bounds`) | `lem_cn_initial_bounds`, `dn_initial_bounds` |
| Lemma 4.2 (`lem:dn-convergence1`) | `alpha`, `tendsto_dn_alpha`, `alpha_pos`, `dn_sub_alpha_isBigO`, `lem_dn_convergence1` |
| Lemma 4.3 (`lem:dn-asymptotic2`) | `dn_even_asymptotic`, `dn_odd_asymptotic`, `lem_dn_asymptotic2` |
| Theorem 2 (`thm:cn-asymptotic`) | `thm_cn_asymptotic`, `thm_cn_asymptotic_even`, `thm_cn_asymptotic_odd`, `alpha_bounds` |
| Lemma 5.1 (`lem:alpha-cn-sum`) | `lem_alpha_cn_sum` |
| Theorem 3 (`thm:alpha-series`) | `summable_cn_div_four_pow`, `thm_alpha_series` |
| Lemma 6.1 (`lem:flipped-game-odds`) | `lem_flipped_game_odds_allTrue`, `lem_flipped_game_odds_allFalse`, `lem_flipped_game_odds_other` |
| Theorem 4 (`thm:flipped-optimal-moves`) | `thm_flipped_optimal_moves`, `flippedWorstWinProb_optimal` |
| Equation (`eq:poptopt-formula`) | `poptopt_formula`, `poptopt_formula_sub` |
| Conjectures 7.1–7.3 & Table 8 | `ConjRandOpt`, `ConjRandOptStrong`, `ConjOptRand`, `ConjFlippedOptimalResponses`, `table_flipped_optimal_responses_five`, `table_flipped_optimal_responses_five_counterexample` |

## Formalization Notes

During the formalization of Reed Phillips and A. J. Hildebrand, *The Number of Optimal Strategies
in the Penney-Ante Game* (`arXiv:2107.06952`; *Integers* 21 (2021), Paper No. A27), four minor
statement discrepancies were identified in `penney-ante-final.tex`
and repaired in the Lean formalization (with all downstream results proved).

### 1. Argument order in Lemma 2.4 (``)

- **Location**: `penney-ante-final.tex:769-780` (vs. proof at line 810).
- **Discrepancy**: The statement asserts that for any prefix $X$ and suffix $Y$ of length less than
  $m$, pairs $(A_1, A_2)$ of length-$m$ strings where $A_1$ begins with $X$, $A_2$ ends with $Y$,
  and $C(A_1, A_2) = k$ correspond bijectively to length-$2m$ strings $A$ beginning with $X$, ending
  with $Y$, and satisfying $C(A, A) \equiv k \pmod{2^m}$. While the bijection holds with $C(A_1, A_2)$
  when $X$ and $Y$ are empty (by swapping $A_1$ and $A_2$), it requires $C(A_2, A_1) = k$ when $X$ or
  $Y$ is nonempty, as used in the paper's own proof at line 810.
- **Counterexample & Repair (`Papers/arxiv_2107_06952/ConwayLemmas.lean`)**:
  - `lem_autocorr_sum_counterexample` verifies that for $m = 2$, $X = H$, $Y = H$, $k = 1$, there
    is $1$ pair $(A_1, A_2) = (HT, TH)$ satisfying $C(A_1, A_2) = 1$, whereas $3$ strings $A$ of
    length $4$ with prefix $H$ and suffix $H$ satisfy $C(A, A) \equiv 1 \pmod 4$.
  - `lem_autocorr_sum_empty` proves the unrestricted correspondence and
    `lem_autocorr_sum_prefix_suffix` proves the general prefix/suffix correspondence with
    `conwayNumber P.2 P.1 = k` ($C(A_2, A_1) = k$).

### 2. Exponent in Lemma 2.5(i) (``)

- **Location**: `penney-ante-final.tex:829`.
- **Discrepancy**: The prose description in part (i) matches the binary string $100\dots 01$ of
  length $2m$, which represents $2^{2m-1} + 1$, whereas the decimal formula at line 829 prints
  $2^{2m} + 1$.
- **Counterexample & Repair (`Papers/arxiv_2107_06952/ConwayLemmas.lean`)**:
  - `lem_correctAutocorrelation_i_counterexample` verifies at $m = 2$ that $A = HTTH$ has
    $C(A, A) \equiv 1 \pmod 4$ and $C(A, A) = 2^{2m-1} + 1 = 9 \ne 17 = 2^{2m} + 1$.
  - `lem_correctAutocorrelation_i` proves the sharp statement `autocorrelation A = 2 ^ (2 * m - 1) + 1`.

### 3. Numerical value and binary expansion of $\alpha$ (``, ``)

- **Location**: `penney-ante-final.tex:493` (``) and lines 1619, 1625
  (``).
- **Discrepancy**: Theorem 2 (``) displays $\alpha = 0.040602\dots$ (whereas
  the abstract at line 139 writes $\alpha \approx 0.04062\dots$). In addition, the binary expansion
  in Section 7 (``, line 1619) omits two leading zeros after the binary
  point ($0.00101\dots_2$ instead of $0.0000101\dots_2$), shifting the reported $1$-bit positions
  at line 1625 by $2$.
- **Witness & Bounds (`Papers/arxiv_2107_06952/Asymptotics.lean`)**:
  - `alpha_bounds` certifies $0.040625 < \alpha < 0.040626$ directly from `thm_alpha_series`.
  - `alpha_gt_eq_alpha_values` proves $0.040603 < \alpha$ (showing $0.040602\dots$ underestimates
    $\alpha$), and `alpha_binary_range` proves $2^{-5} < \alpha < 2^{-4}$ (showing the leading
    $1$-bit is at position $5$ rather than position $3$).

### 4. Self-response entry in Table 8 (``)

- **Location**: `penney-ante-final.tex:1820` (row 1 of Table 8).
- **Discrepancy**: Row 1 lists `HHHHH` alongside `HHHHT` and `TTTTT` as a best response string to
  `HHHHH` with winning probability $1/2$. However, the rules of both the standard and flipped
  Penney-Ante games require Player II to pick a string $B \ne A$ (`penney-ante-final.tex:163`,
  `1455`, and Lemma 6.1(i) at lines `1469-1475`, which lists only `TT...T` and `HH...HT` as best
  responses to `HH...H`), and self-play `A = B = HHHHH` yields winning probability $0$ rather than
  $1/2$.
- **Counterexample & Repair (`Papers/arxiv_2107_06952/FlippedGame.lean`)**:
  - `table_flipped_optimal_responses_five_counterexample` proves
    `¬ IsFlippedBestResponseII HHHHH HHHHH ∧ penneyAnteWinProb HHHHH HHHHH = 0`.
  - `table_flipped_optimal_responses_five` verifies all 16 rows under `IsFlippedBestResponseII`
    (requiring $B \ne A$), yielding `HHHHT` and `TTTTT` with winning probability $1/2$ in row 1.
