# On the Theory of Stochastic Automata (`arXiv:2103.14423v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Merve Nur Cakir, Mehwish Saleemi, and Karl-Heinz Zimmermann,
*On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`).

## Formalization Notes

The following discrepancies were noted when formalizing the compiled source of
Merve Nur Cakir, Mehwish Saleemi, and Karl-Heinz Zimmermann,
*On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, `main.tex`).
Each entry cites the exact compiled location in `arXiv:2103.14423v1`, gives a compiling Lean
witness on genuine stochastic automata or acceptors, and points to the amended theorem.

### 1. Algorithm `` Tests `S`-Equivalence Rather Than Equivalence (Ch. 3, lines 1429–1442)

- **Source statement (`arXiv:2103.14423v1`, Ch. 3, lines 1427–1442)**: Algorithm ``
  states in its `ENSURE` clause that it returns `1` if `A` and `B` are *equivalent*
  (`\mathcal{D}_A = \mathcal{D}_B`) and `0` otherwise, by comparing the state-behavior sets
  `\mathcal{S}_A = \mathcal{S}_B`.
- **Note**: Comparing `\mathcal{S}_A = \mathcal{S}_B` decides `S`-equivalence (`SEquiv`),
  which is strictly stronger than equivalence (`AutomatonEquiv`) in general.
- **Lean witness (`Papers/arxiv_2103_14423/Minimality.lean`)**: On the 3-state reduced automaton
  `StochasticAutomaton.exampleMinA` and its 2-state minimal counterpart
  `StochasticAutomaton.exampleMinB1` from Chapter 5 (lines 2202–2259),
  `StochasticAutomaton.exampleMinA_automatonEquiv_B1` proves `exampleMinA.AutomatonEquiv exampleMinB1`
  while `StochasticAutomaton.exampleMinA_not_sEquiv_B1` proves `¬ exampleMinA.SEquiv exampleMinB1`.
- **Amended characterization**: For *minimal* stochastic automata, equivalence and `S`-equivalence
  coincide (`StochasticAutomaton.automatonEquiv_iff_sEquiv_of_isMinimal`, Proposition
  ``).

### 2. Extreme-Point Criterion in Proposition ``, Item 2 (Ch. 5, line 2447)

- **Source statement (`arXiv:2103.14423v1`, Ch. 5, lines 2443–2450)**: For an arbitrary stochastic
  automaton `A`, item 2 of Proposition `` states that `A` is not minimal if and
  only if one of the generating vectors `h_1, \dots, h_n` of the convex hull `C_A` is not a vertex
  of `C_A`.
- **Note**: Under the standard set-theoretic notion of vertex (`Set.extremePoints ℝ C_A`),
  if `A` is not reduced and two distinct states share an identical row vector that is an extreme
  point of `C_A`, then `A` is not minimal even though every generating vector lies in
  `C_A.extremePoints ℝ`.
- **Lean witness (`Papers/arxiv_2103_14423/StrongReduction.lean`)**:
  `StochasticAutomaton.exampleTwoIdenticalStates_not_isMinimal_all_extremePoints` constructs a
  two-state stochastic automaton `exampleTwoIdenticalStates` with identical transitions whose
  simplex `C_A` is a singleton, proving `¬ exampleTwoIdenticalStates.IsMinimal` while
  `∀ s : Fin 2, exampleTwoIdenticalStates.hMatrix s ∈ exampleTwoIdenticalStates.resultSimplex.extremePoints ℝ`.
- **Amended statements**:
  - For reduced automata: `StochasticAutomaton.not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced`.
  - For arbitrary automata: `StochasticAutomaton.not_isMinimal_iff_not_isReduced_or_notMem_extremePoints`
    (equivalently `StochasticAutomaton.isMinimal_iff_row_notMem_convexHull` in `Minimality.lean`).

### 3. Nonzero-Emission Hypothesis in Observable Next-State Equivalence (Ch. 7, lines 2795–2800)

- **Source statement (`arXiv:2103.14423v1`, Ch. 7, lines 2795–2800)**: For observable stochastic
  automata `A` and `B` with mappings `\gamma_A` and `\gamma_B`, the proposition states: "For all
  `s \in S_A`, `s' \in S_B`, `a \in \Sigma`, and `b \in \Omega`, if `p_A(b, s' \mid a, s) \ne 0`
  and the states `s` and `s'` are equivalent, the states `\gamma_A(b, a, s)` and `\gamma_B(b, a, s')`
  are also equivalent."
- **Note**: Because `s' \in S_B`, `p_A(b, s' \mid a, s)` is ill-typed when `S_A \ne S_B`.
  The proof (lines 2805–2813) uses the nonzero one-step emission condition
  `s \cdot \eta_A(b \mid a) \ne 0` (equivalently `p_A(b, \gamma_A(b, a, s) \mid a, s) \ne 0`).
  Omitting a nonzero-emission condition leaves `\gamma_A(b, a, s)` and `\gamma_B(b, a, s')`
  unconstrained and potentially inequivalent.
- **Lean witness and repair (`Papers/arxiv_2103_14423/Observability.lean`)**:
  - Necessity witness: `StochasticAutomaton.observable_next_not_stateEquiv_of_zero_emission` exhibits
    observable automata with equivalent states `s, s'` and `A.stepResultVector b a s = 0` whose
    assigned images `\gamma_A(b, a, s)` and `\gamma_B(b, a, s')` are not equivalent.
  - Amended theorem: `StochasticAutomaton.IsObservableWith.stateEquiv_next`, using the hypothesis
    `A.stepResultVector b a s ≠ 0`.

### 4. Reduced vs. Minimal Automaton in Observable-to-Determined Example (Ch. 7, lines 3040–3072)

- **Source statement (`arXiv:2103.14423v1`, Ch. 7, line 3057)**: For the three-state observable
  automaton `A` (`exampleDetObsA`), the text describes the two-state determined automaton `B`
  (`exampleDetB`) as "the associated reduced stochastic automaton" of `A`.
- **Note**: `A` is already reduced (all three states have distinct one-step output
  probabilities `1`, `0`, and `1/2`), whereas `B` is the *minimal* automaton equivalent to `A`
  (obtained by eliminating `s_3`, which is equivalent to `(1/2, 1/2, 0)`), and `A` and `B` are not
  `S`-equivalent.
- **Lean witness (`Papers/arxiv_2103_14423/Observability.lean`)**:
  `StochasticAutomaton.exampleDetObsA_isReduced`, `StochasticAutomaton.exampleDetObsA_automatonEquiv_B`,
  `StochasticAutomaton.exampleDetB_isMinimal`, and `StochasticAutomaton.exampleDetObsA_not_sEquiv_B`.

### 5. Representative Dependence of `p_{2,B}` in Mealy Reduction Proof (Ch. 8, line 3147)

- **Source statement (`arXiv:2103.14423v1`, Ch. 8, lines 3129–3151)**: In proving that every
  stochastic Mealy automaton has an `S`-equivalent reduced stochastic Mealy automaton, line 3147
  asserts that both `p_{1,B}(b \mid a, Z_i) = p_{1,A}(b \mid a, z_i)` and
  `p_{2,B}(Z_j \mid a, Z_i) = \sum_{z \in Z_j} p_{2,A}(z \mid a, z_i)` are independent of the
  chosen representative `z_i \in Z_i`.
- **Note**: While `p_{1,A}(b \mid a, z_i)` is indeed independent of `z_i \in Z_i`
  (`StochasticAutomaton.IsMealyWith.p₁_eq_of_stateEquiv`), the class-transition probability
  `p_{2,B}(Z_j \mid a, Z_i)` can depend on `z_i` when the equivalence-class result vectors are
  linearly dependent. The proposition itself remains true by fixing one representative per
  equivalence class as in `StochasticAutomaton.reduce`.
- **Lean witness and proof (`Papers/arxiv_2103_14423/MealyMoore.lean`)**:
  - Witness: `StochasticAutomaton.mealy_reduce_p₂_rep_dependent` constructs a five-state stochastic
    Mealy automaton with two equivalent states having different class-transition sums for `p₂`.
  - Theorem: `StochasticAutomaton.IsMealy.reduce` and
    `StochasticAutomaton.exists_isReduced_isMealy_sEquiv`.

### 6. Base Case `i = 0` in the Displayed `P(a^i)` Matrix of Example `` (Ch. 9, lines 4832–4840)

- **Source statement (`arXiv:2103.14423v1`, Ch. 9, lines 4832–4840)**: For `i \ge 0`, the displayed
  matrix for `P(a^i)` sets rows `s_3, s_4, s_5` to `(0, 0, 0, 0, 1)`.
- **Note**: At `i = 0`, `a^0 = \epsilon` has `P(\epsilon) = I_5`, whose `(s_3, s_3)` and
  `(s_4, s_4)` entries are `1` rather than `0`. The displayed formula holds for all `i \ge 1`, and
  row `s_1` agrees for all `i \ge 0`, so the acceptance probability formula for `\pi P(a^i b^j) f`
  and the recognized language `L_{A, 1/2}` are unaffected.
- **Lean witness and amended statements (`Papers/arxiv_2103_14423/PadicAcceptors.lean`)**:
  - Witness: `exampleRatAcceptor_wordMatrix_zero_ne` (`exampleRatAcceptor.wordMatrix [] 2 2 ≠ 0`).
  - Amended formulas: `exampleRatAcceptor_wordMatrix_false_succ` (for `i + 1`),
    `exampleRatAcceptor_wordMatrix_false_row0` (row `0` for all `i ≥ 0`), and
    `exampleRatAcceptor_acceptedLanguage_half`.

### 7. Final Denominator `3^{n-1}` vs. `3^n` in Cantor Discontinuum Example (Ch. 9, lines 5050–5054)

- **Source statement (`arXiv:2103.14423v1`, Ch. 9, lines 5049–5054)**: For `x = x_1 \dots x_n \in \{0, 2\}^*`,
  the acceptance probability is written as
  `\pi P(x) f = x_n / 3 + x_{n-1} / 3^2 + \dots + x_1 / 3^{n-1}`.
- **Note**: The final denominator is `3^n`, not `3^{n-1}`; on the length-1 word `x = 2`,
  `x_1 / 3^{1 - 1} = 2`, whereas `\pi P(2) f = 2 / 3`.
- **Lean witness and amended statement (`Papers/arxiv_2103_14423/RabinTheorem.lean`)**:
  - Witness: `cantorAcceptor_acceptProb_singleton_true` (`cantorAcceptor.acceptProb [true] = 2 / 3`).
  - Amended formula: `cantorAcceptor_acceptProb`, followed by
    `closure_range_cantorAcceptor_acceptProb` and `dense_isIsolatedCutPoint_cantorAcceptor`.

## Source & Attribution

- **Title**: *On the Theory of Stochastic Automata*
- **Author(s)**: Merve Nur Cakir, Mehwish Saleemi, Karl-Heinz Zimmermann
- **Copyright**: Copyright © 2021 Merve Nur Cakir, Mehwish Saleemi, Karl-Heinz Zimmermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14423 (`arXiv:2103.14423v1`); arXiv cs.FL (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical chapters (Chapters 2 through 9) of
`arXiv:2103.14423v1`, including every compiled definition, lemma, proposition, theorem, corollary,
and worked example. All declarations live inside `namespace Papers.arxiv_2103_14423`, are exported
by `Papers/arxiv_2103_14423.lean`, and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms or open conjectures.

Canonical mathematical carriers are reused from Mathlib and PaperLib:
- square and rectangular row-stochastic matrices via `Matrix.rowStochastic` and
  `ProbabilityTheory.IsStochasticMatrix`,
- permutation matrices via `Equiv.Perm.permMatrix` and `Matrix.IsPermutationMatrix`,
- ShortLex-ordered words over matched input-output pairs via `FreeMonoid.DegLex`,
- probability simplices, convex hulls, extreme points, and affine spans via `Convexity.StdSimplex`,
  `convexHull`, `Set.extremePoints`, and `vectorSpan`,
- deterministic finite automata, regular languages, and Myhill–Nerode left quotients via `DFA`,
  `Language`, `Language.IsRegular`, and `Language.leftQuotient`,
- Cantor's middle-thirds discontinuum via `cantorSet`.

Minor statement and example discrepancies identified in `arXiv:2103.14423v1`, together with
compiling Lean counterexamples and amended statements, are documented in
`## Formalization Notes`.

## Module Map

| Chapter (`arXiv:2103.14423v1`) | Lean Module | Key Results |
|:--- |:--- |:--- |
| Ch. 2: Stochastic Automata | `Papers/arxiv_2103_14423/Basic.lean` | `StochasticAutomaton`, `wordProb`, `hasSum_wordProb`, `wordProb_append`, `wordMatrix_append`, `equivSubstochasticMatrices`, `binarySymmetricChannel`, `arbitrarilyVaryingChannel` |
| Ch. 3: Equivalence | `Papers/arxiv_2103_14423/Equivalence.lean` | `StateDistribution`, `equivStdSimplex`, `resultVector`, `resultVector_append`, `DistEquiv`, `StateEquiv`, `Covers`, `AutomatonEquiv`, `SEquiv`, `automatonEquiv_iff_covers`, `covers_iff_forall_state`, `SEquiv.automatonEquiv`, `exampleCh3_stepResultVectors` |
| Ch. 4 (Part 1): Reduction | `Papers/arxiv_2103_14423/Reduction.lean` | `IsReduced`, `card_eq_of_isReduced_of_sEquiv`, `reduce`, `exists_isReduced_sEquiv`, `kDistEquiv_iff_distEquiv`, `kDistEquiv_iff_distEquiv_add`, `exampleTightBound_tight`, `AutomatonIso`, `exampleRedB_not_iso_B'` |
| Ch. 4 (Part 2): Basis Matrix `H_A` | `Papers/arxiv_2103_14423/BasisMatrix.lean` | `MatchedWord` (`FreeMonoid.DegLex`), `greedyBasisSet`, `hMatrix`, `rank_hMatrix`, `distEquiv_self_iff_vecMul_hMatrix`, `hMatrix_perm_of_isReduced_of_sEquiv`, `exists_sEquiv_of_stepMatrix_mul_hMatrix`, `stepMatrix_mul_hMatrix_of_stateEquiv`, `isReduced_of_rank_hMatrix`, `exampleRedA_hMatrix`, `exampleReducedNotFullRank` |
| Ch. 5 (Part 1): Minimality | `Papers/arxiv_2103_14423/Minimality.lean` | `IsMinimal`, `isPermutationMatrix_of_isStochasticMatrix_mul_eq_one`, `automatonEquiv_iff_sEquiv_of_isMinimal`, `exists_isMinimal_automatonEquiv`, `isMinimal_iff_row_notMem_convexHull`, `exampleMinA_automatonEquiv_B1`, `exampleMinA_not_sEquiv_B1` |
| Ch. 5 (Part 2): Strong Reduction & Simplex | `Papers/arxiv_2103_14423/StrongReduction.lean` | `evenAutomatonA`, `evenAutomatonB`, `evenAutomatonA_not_iso_B`, `evenAutomatonA_hMatrix`, `evenAutomatonA_resultSimplex_finrank`, `IsStronglyReduced`, `isStronglyReduced_iff_rank_hMatrix`, `isStronglyReduced_of_isReduced_card_two`, `resultSimplex`, `exampleRedB_hMatrix`, `exampleRedB_resultSimplex_finrank`, `not_isReduced_iff_exists_row_eq`, `not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced`, `not_isStronglyReduced_iff_finrank_vectorSpan_lt` |
| Ch. 6: Coverings | `Papers/arxiv_2103_14423/Coverings.lean` | `IsStochasticImage`, `covers_iff_isStochasticImage`, `hMatrix_eq_submatrix_of_isStochasticImageBy`, `hMatrix_eq_mul_of_linearIndependent`, `isStochasticImage_iff_exists_mul_hMatrix`, `IsSHom`, `IsSEpi`, `IsSHom.wordProb_eq_sum_fiber`, `IsSHom.stateEquiv`, `IsSEpi.sEquiv`, `exampleCovPhi_isSEpi` |
| Ch. 7: Observability & Determinism | `Papers/arxiv_2103_14423/Observability.lean` | `IsObservable`, `isObservable_iff_card_nonzero_le_one`, `IsObservableWith.wordProb_ne_zero_imp`, `IsObservableWith.stateEquiv_next`, `IsStateDetermined`, `isStateDetermined_iff_existsUnique_inputMatrix_eq_one`, `IsOutputDetermined`, `IsOutputDetermined.reduce`, `IsDetermined`, `isDetermined_iff_isObservable_and_isOutputDetermined`, `isReduced_iff_isMinimal_of_isDetermined` |
| Ch. 8: Stochastic Mealy & Moore Automata | `Papers/arxiv_2103_14423/MealyMoore.lean` | `IsMealy`, `isMealy_iff_mul_marginals`, `IsStateDetermined.isMealy`, `IsOutputDetermined.isMealy`, `isObservable_iff_isStateDetermined_of_isMealy`, `IsMealy.reduce`, `IsMoore`, `mooreAutomaton`, `isMoore_mooreAutomaton`, `exists_isMoore_sEquiv`, `exampleDetObsA_not_sEquiv_isMealy` |
| Ch. 9 (Part 1): Stochastic Acceptors | `Papers/arxiv_2103_14423/AcceptorsBasic.lean` | `StochasticAcceptor`, `wordProb_append`, `wordMatrix_append`, `acceptProb`, `IsDeterministic`, `ofDFA`, `acceptedLanguage`, `IsStochasticLanguage`, `isRegularAcceptor_iff_isRegular`, `powersetDFA`, `isRegular_acceptedLanguage_zero`, `exampleSA0_powerset`, `exists_singleInit_deterministic_of_isDeterministic` |
| Ch. 9 (Part 2): `p`-Adic Acceptors | `Papers/arxiv_2103_14423/PadicAcceptors.lean` | `padicAcceptor`, `padicFrac`, `padicAcceptor_acceptedLanguage`, `isRegular_padicAcceptor_acceptedLanguage_iff`, `uncountable_stochasticLanguage`, `exampleRatAcceptor`, `exampleRatAcceptor_acceptedLanguage_half`, `exampleRatAcceptor_not_isRegular` |
| Ch. 9 (Part 3): Normalization & Rabin's Theorem | `Papers/arxiv_2103_14423/RabinTheorem.lean` | `exists_acceptor_acceptedLanguage_eq`, `IsLambdaStochastic.of_cutPoint`, `singleInitAcceptor`, `exists_singleInit_acceptor`, `IsIsolatedCutPoint`, `isRegular_of_isIsolatedCutPoint`, `cantorAcceptor`, `closure_range_cantorAcceptor_acceptProb`, `isIsolatedCutPoint_of_notMem_cantorSet`, `dense_isIsolatedCutPoint_cantorAcceptor` |

## Verification

Build and check axioms for the full paper umbrella with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2103_14423'
```
