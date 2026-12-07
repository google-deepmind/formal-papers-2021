# Formalization of *Bertrand's analysis of baccarat* (`arXiv:2107.00198v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bertrand's analysis of baccarat*
- **Author(s)**: Stewart N. Ethier
- **Copyright**: Copyright © 2021 Stewart N. Ethier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00198 (`arXiv:2107.00198v6`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, probability calculations, optimal Banker decision matrices, historical comparisons, and $2 \times 2$ zero-sum game equilibria across Sections 1--4 of `main.tex` (`arXiv:2107.00198v6`) are formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms, no external `megatheorem`s, and no open-conjecture hypotheses.

All declarations live strictly inside `namespace Papers.arxiv_2107_00198` and build on canonical upstream carriers:

- `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Constructions`) and `PMF.uniformFintype` (`PaperLib.InformationTheory.Entropy.Shannon`) for the single-card distribution `cardPMF`, two-card modulo-10 convolution `twoCardPMF`, and six-deck 52-card shoe uniform pushforwards.
- `GameTheory.IsBestResponse`, `GameTheory.IsNashEquilibrium`, `GameTheory.StrictlyDominatesOn` (`PaperLib.Optimization.GameTheory.Basic`), `GameTheory.zeroSumPayoff`, `GameTheory.IsSaddlePointOn`, `GameTheory.maximinValue`, `GameTheory.minimaxValue`, `GameTheory.matrixBilinearPayoff` (`PaperLib.Optimization.GameTheory.ZeroSum`), and `GameTheory.IsMixedNashEquilibrium` (`PaperLib.Optimization.GameTheory.NashEquilibrium`).
- `Convexity.StdSimplex ℝ (Fin 2)` (`Convexity.StdSimplex.barycenter`, `Convexity.StdSimplex.duple`, `Convexity.StdSimplex.single`) for mixed strategies in the `(1/2, 1/2)` Bayes mixture and the $2 \times 2$ matrix games.

## Formalization Notes

None.

## Module Map

- **`Papers/arxiv_2107_00198.lean`**: Umbrella module re-exporting all submodules.
- **`Papers/arxiv_2107_00198/Defs.lean`**: Modulo-10 arithmetic, sign function `sgnRat`, `cardPMF`, `twoCardPMF`, Banker conditional expectations `bankerCondExp` (`b_{u,v}`), Banker strategies (`BankerStrategy`, `bestResponseMatrix`, `puntoBancoMatrix`), and `nonNaturalWeight`.
- **`Papers/arxiv_2107_00198/PayoffDefs.lean`**: Win/tie/loss payoff indicators, `twoCardPMF` convolution identity, conditional payoff functionals `playerFivePayoff` (`condWin`, `condTie`, `condLoss`, `condExp`, `badoureauChances`), linearity and partition identities, and full-coup payoffs `fullGamePayoff`.
- **`Papers/arxiv_2107_00198/CardShoe.lean`**: Six-deck 52-card shoe `Fin 6 × Fin 4 × Fin 13`, denomination valuation `cardDenomValue`, `PMF.uniformFintype` pushforwards to `cardPMF` and `twoCardPMF`, and real-valued `PMF` expectation identities for `playerFivePayoff` and `fullGamePayoff`.
- **`Papers/arxiv_2107_00198/BestResponseCore.lean`**: Explicit $8 \times 11$ matrices `explicitD0` and `explicitD1`, strict no-tie separation across all 88 entries, characterization of the four differing entries `(3, 9), (4, 1), (5, 4), (6, \varnothing)`, and equivalence with Badoureau's four prose rules (`badoureauStrategy`).
- **`Papers/arxiv_2107_00198/BestResponse.lean`**: Full-coup linear decomposition `fullGameBankerExp_eq_sum_bankerCondExp` and `fullGameExp_eq_neg_sum_bankerCondExp`, and global best-response optimality in `GameTheory.IsBestResponse`.
- **`Papers/arxiv_2107_00198/StrictDominance.lean`**: Strict-dominance elimination (`GameTheory.StrictlyDominatesOn`, with explicit non-vacuity witness) reducing Banker's $2^{88}$ pure strategies to $2^4 = 16$.
- **`Papers/arxiv_2107_00198/BertrandExact.lean`**: Badoureau's modified $\bm{D}_1$ (`badoureauFrom`, `badoureauD1`), congruence lemmas, exact rational values `(5a)`--`(5d)`, and 6-decimal approximations `(6a)`--`(6d)` of $W_{u,v}, T_{u,v}, L_{u,v}, E_{u,v}, C_{u,v}$.
- **`Papers/arxiv_2107_00198/BertrandProblems.lean`**: Strict strategic ordering (`bertrand_expectations_strict_chain`, `frank_declaration_draw_better`, `deception_stand_optimal`), Badoureau's `(7a)`--`(7d)` fractions, Dormoy's `(5, 4)` and `(6, 6)` expectations and rounded numbers, and comparison with Bertrand's `(8a)`--`(8d)`.
- **`Papers/arxiv_2107_00198/BorelMixture.lean`**: Non-natural conditional probabilities (`89/137`, `105/137`, `48/137`, `32/137`), exact `(1/2, 1/2)` Bayes mixture `mixedHalfCondExp` vs. Dormoy's unweighted `dormoyHalfCondExp`, and unique best-response optimality of `puntoBancoMatrix` ($\bm{D}_{1/2}$).
- **`Papers/arxiv_2107_00198/BorelPuntoBanco.lean`**: Conditional payoffs under $\bm{D}_{1/2}$ (`E_{0,1/2} = -44/1781`, `E_{1,1/2} = 287/23153`) and Badoureau's naive averaging errors and spurious ordering reversal.
- **`Papers/arxiv_2107_00198/FullGamePayoffs.lean`**: Full-coup payoff identities, exact values (`\eqref{Bertrand1rev}` and all `(u, v)` pairs), and the full-coup strict expectation chain.
- **`Papers/arxiv_2107_00198/BorelAnalysis.lean`**: Complete game-theoretic solutions (strict pure duality gaps, absence of pure equilibria, unique mixed saddle point / Nash equilibrium in `GameTheory.zeroSumPayoff`, and minimax values `341/22194 > 0` and `-9860911/781943058 < 0`) for both $2 \times 2$ zero-sum games.
