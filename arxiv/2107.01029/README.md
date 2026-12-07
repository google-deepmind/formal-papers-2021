# Words in Random Binary Sequences I (`arXiv:2107.01029v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Ennis, William Holland, Omer Mujawar, Aadit Narayanan, Frank
Neubrander, Marie Neubrander, and Christina Simino, *Words in Random Binary Sequences I*
(`arXiv:2107.01029v1`), carried out under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Tail probability formula in Corollary 3.5 (`PaperFinalEdits.tex`, Section 3, Corollary 3.5, ``, line 508 and proof lines 537–538)**
   - **Statement in source**: For $W = HTH$, Corollary 3.5 states
     $$p_W(\ge N) = \frac{6 a_W(N) - a_W(N - 1)}{2^{N - 1}}.$$
   - **Note**: In the proof at lines 535–538, setting $m = N - 1$ gives
     $$p_{HTH}(> m) = R_m\!\left(\frac{1}{2}\right) = \left(\frac{1}{2}\right)^m \left(4 a_{m+1} + 2(-a_m + a_{m-1}) + a_m\right) = \left(\frac{1}{2}\right)^m \left(4 a_{m+1} - a_m + 2 a_{m-1}\right).$$
     At line 537, the term $+2 a_{m-1}$ was inadvertently transcribed as $+2 a_{m+1}$, simplifying to $(1/2)^m (6 a_{m+1} - a_m)$ instead of $(1/2)^m (4 a_{m+1} - a_m + 2 a_{m-1})$. Using the Theorem 3.1 recurrence $a_{m+2} = 2 a_{m+1} - a_m + a_{m-1}$, the exact numerator is
     $$4 a_{m+1} - a_m + 2 a_{m-1} = 2(2 a_{m+1} - a_m + a_{m-1}) + a_m = 2 a_{m+2} + a_m,$$
     which for $N = m + 1 \ge 2$ yields
     $$p_{HTH}(\ge N) = \frac{2 a_{HTH}(N + 1) + a_{HTH}(N - 1)}{2^{N - 1}}.$$
   - **Counterexample**: At $N = 3$, since $a_{HTH}(1) = a_{HTH}(2) = 0$ and $a_{HTH}(3) = 1$, no sequence of length $1$ or $2$ contains $HTH$, so $p_{HTH}(\ge 3) = 1$. By contrast, the printed expression evaluates to $(6 a_{HTH}(3) - a_{HTH}(2)) / 2^2 = 6 / 4 = 3 / 2 \ne 1$. This counterexample is formalized in `Papers.arxiv_2107_01029.probAtLeast_HTH_three_ne_paper_formula` (`Papers/arxiv_2107_01029/ThreeLetterHTH.lean`).
   - **Formalization**: The corrected identity
     $$p_W(\ge N) = \frac{2 a_W(N + 1) + a_W(N - 1)}{2^{N - 1}} \quad (N \ge 2)$$
     is proved for $W = HTH$ in `Papers.arxiv_2107_01029.probAtLeast_HTH` and for its bit-complement dual $W = THT$ in `Papers.arxiv_2107_01029.probAtLeast_THT` (`Papers/arxiv_2107_01029/ThreeLetterHTH.lean`), preserving the numerical evaluation $p_{HTH}(\ge 22) = 170625 / 2097152 \approx 0.1$ (`probAtLeast_HTH_twentyTwo`).

2. **Minor notation note in the proof of Theorem 3.1(I) (`PaperFinalEdits.tex`, Section 3, lines 307–310)**
   - In the proof of Theorem 3.1(I), the subsets $\mathcal{N}_n^{THT}$ and $\mathcal{N}_n^{HHT}$ introduced on line 304 are written as $\mathcal{N}_n^{HT}$ on lines 307–310; the bijections onto $\mathcal{N}_{n-2}$ and $\mathcal{N}_{n-3}$ and the resulting recurrence $a_{HHH}(n + 3) = a_{HHH}(n + 2) + a_{HHH}(n + 1) + a_{HHH}(n)$ hold verbatim (`avoidHHHSetTHT_card`, `avoidHHHSetHHT_card`, and `firstAppearanceCount_HHH_add_three` in `Papers/arxiv_2107_01029/ThreeLetterRecurrences.lean`).

## Source & Attribution

- **Title**: *Words in Random Binary Sequences I*
- **Author(s)**: Christian Ennis, William Holland, Omer Mujawar, Aadit Narayanan, Frank Neubrander, Marie Neubrander, Christina Simino
- **Copyright**: Copyright © 2021 Christian Ennis, William Holland, Omer Mujawar, Aadit Narayanan, Frank Neubrander, Marie Neubrander, Christina Simino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.01029 (`arXiv:2107.01029v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

For a finite binary word $W \in \{H, T\}^N$, let $a_W(n)$ denote the number of length-$n$ coin-flip
sequences in which $W$ appears for the first time at the $n$-th toss, and let
$p_W(n) = a_W(n) (1/2)^n$ be the corresponding first-appearance probability under fair coin
flips. Using combinatorial bijections on prefix-avoiding binary sequences and ordinary generating
functions $f_W(x) = \sum_{n=1}^\infty a_W(n) x^n$, the paper derives linear recurrences, closed-form
Binet/Cardano rounding formulas, rational generating functions, waiting-time expectations $\mu_W$,
variances $\mathrm{Var}_W$, standard deviations $\sigma_W$, and exact tail probabilities
$p_W(\ge N)$ for all two-letter and three-letter binary words.

All definitions, propositions, lemmas, theorems, corollaries, 15-term count tables, and
bit-complement dualities in `arXiv:2107.01029v1` (`PaperFinalEdits.tex`) are formalized and proved
unconditionally in Lean 4 under standard Lean axioms. One minor algebraic slip in the tail-probability
expression of Corollary 3.5 (``) is documented in `## Formalization Notes` with a compiling
counterexample at $N = 3$ and a proof of the sharp amended identity.

## Module Structure

- `Papers/arxiv_2107_01029.lean`: top-level module importing all formalization files.
- `Papers/arxiv_2107_01029/Defs.lean`: coin alphabet `{H, T}` (`Bool`), target words (`wordHT`,
  `wordHH`, `wordHHH`, `wordHTT`, `wordHHT`, `wordHTH`, and bit-complement duals), first-appearance
  predicate `FirstAppearsAt`, sequence sets `firstAppearanceSet`, counts `firstAppearanceCount`,
  probabilities `firstAppearanceProb`, `probAtMost`, `probAtLeast`, moments `expectedFlips`,
  `varianceFlips`, `stdDevFlips`, and generating functions `partialGenFun`, `genSeries`, `genFun`,
  `genFunRadius`.
- `Papers/arxiv_2107_01029/GeneratingFunctions.lean`: radius of convergence bounds
  $\frac{1}{2} \le R(f_W) \le 1$, Proposition 1.1 (``), derivative evaluation bridges
  at $x = 1/2$, and Proposition 3.2 (``, ``) on third-order linear
  recurrences.
- `Papers/arxiv_2107_01029/TwoLetterWords.lean`: Theorem 2.1 (``, ``),
  Corollary 2.2 ($W = HT$), Corollary 2.3 (``, $W = HH$), and bit-complement duals
  ($W \in \{TH, TT\}$).
- `Papers/arxiv_2107_01029/ThreeLetterRecurrences.lean`: Theorem 3.1 (Parts I, II, and III), the
  Section 1 / Section 3 table of first 15 counts for $1 \le n \le 15$, and bit-complement dual
  recurrences for $\{TTT, THH, TTH, THT\}$.
- `Papers/arxiv_2107_01029/ThreeLetterHHH.lean`: Corollary 3.3 (``) for $W = HHH$ and
  bit-complement dual $W = TTT$ (Cardano roots of $x^3 + x^2 + x - 1 = 0$, nearest-integer
  rounding formula, rational generating function, $\mu_{HHH} = 14$, $\sigma_{HHH} = \sqrt{142}$,
  and $p_{HHH}(\ge N) = (2 a_{HHH}(N + 2) - a_{HHH}(N - 1)) / 2^{N - 1}$).
- `Papers/arxiv_2107_01029/ThreeLetterHHT.lean`: Corollary 3.4 (``) for
  $W \in \{HHT, HTT\}$ and bit-complement duals $\{TTH, THH\}$ ($a_W(n) = F_n - 1$, rounding
  formula, rational generating function, $\mu_W = 8$, $\sigma_W = \sqrt{24}$, and
  $p_W(\ge N) = (2 a_W(N + 1) - a_W(N - 1)) / 2^{N - 1}$).
- `Papers/arxiv_2107_01029/ThreeLetterHTH.lean`: Corollary 3.5 (``) for $W = HTH$ and
  bit-complement dual $W = THT$ (Cardano roots of $x^3 - x^2 + 2x - 1 = 0$, nearest-integer
  rounding formula for $n \ge 3$, rational generating function, $\mu_{HTH} = 10$,
  $\sigma_{HTH} = \sqrt{58}$, counterexample at $N = 3$ to the printed tail formula, and sharp
  identity $p_{HTH}(\ge N) = (2 a_{HTH}(N + 1) + a_{HTH}(N - 1)) / 2^{N - 1}$).

## Source-to-Lean Map

| Paper Reference (`PaperFinalEdits.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, eqs. `(\ref{prob})`, `(\ref{gf})`, line 151 | `firstAppearanceProb`, `probAtMost`, `probAtLeast`, `expectedFlips`, `varianceFlips`, `stdDevFlips`, `partialGenFun`, `genFun`, `half_le_genFunRadius`, `genFunRadius_le_one` |
| Proposition 1.1 (``, lines 152–172) | `probAtMost_eq_partialGenFun`, `expectedFlips_eq_half_deriv`, `varianceFlips_eq`, `stdDevFlips_eq` |
| Theorem 2.1 (``, ``, lines 178–208) | `firstAppearanceCount_HT_succ`, `firstAppearanceCount_HT_add_two`, `firstAppearanceCount_HH_add_two`, `firstAppearanceCount_HH_eq_fib` |
| Corollary 2.2 (lines 211–227) | `firstAppearanceCount_HT_eq`, `partialGenFun_HT`, `genFun_HT`, `expectedFlips_HT`, `varianceFlips_HT`, `stdDevFlips_HT`, `probAtLeast_HT`, `probAtLeast_HT_eq`, `probAtLeast_HT_seven` |
| Corollary 2.3 (``, lines 232–275) | `firstAppearanceCount_HH_round`, `partialGenFun_HH`, `genFun_HH`, `expectedFlips_HH`, `varianceFlips_HH`, `stdDevFlips_HH`, `probAtLeast_HH`, `probAtLeast_HH_twelve`, `abs_probAtLeast_HH_twelve_sub` |
| Theorem 3.1 & 15-term table (lines 107–118, 278–339) | `firstAppearanceCount_threeLetter_init`, `firstAppearanceCount_HHH_add_three`, `firstAppearanceCount_HTT_add_three`, `firstAppearanceCount_HHT_add_three`, `firstAppearanceCount_HTH_add_three`, `firstAppearanceCount_*_table15` |
| Proposition 3.2 (``, ``, lines 342–385) | `rec3_partialGenFun`, `rec3_tendsto_partialGenFun`, `rec3_hasSum_of_tendsto_rem`, `rec3_hasSum_of_bound`, `rec3_closedForm` |
| Corollary 3.3 (``, lines 389–437) | `hhh_factor`, `firstAppearanceCount_HHH_round`, `partialGenFun_HHH`, `genFun_HHH`, `expectedFlips_HHH`, `varianceFlips_HHH`, `stdDevFlips_HHH`, `probAtLeast_HHH`, `probAtLeast_HHH_thirty`, `abs_probAtLeast_HHH_thirty_sub` |
| Corollary 3.4 (``, lines 439–488) | `firstAppearanceCount_HHT_eq_fib_sub_one`, `firstAppearanceCount_HHT_closedForm`, `firstAppearanceCount_HHT_round`, `partialGenFun_HHT`, `genFun_HHT`, `expectedFlips_HHT`, `varianceFlips_HHT`, `stdDevFlips_HHT`, `probAtLeast_HHT`, `probAtLeast_HHT_fifteen` (and `HTT`, `TTH`, `THH`) |
| Corollary 3.5 (``, lines 492–540) | `hth_factor`, `firstAppearanceCount_HTH_round`, `partialGenFun_HTH`, `genFun_HTH`, `expectedFlips_HTH`, `varianceFlips_HTH`, `stdDevFlips_HTH`, `probAtLeast_HTH_three_ne_paper_formula`, `probAtLeast_HTH`, `probAtLeast_HTH_twentyTwo`, `abs_probAtLeast_HTH_twentyTwo_sub` |
