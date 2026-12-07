# Variable Reduction for Quadratic Unconstrained Binary Optimization (`arXiv:2105.07032`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Sections 1 and 2 of Amit Verma and Mark Lewis,
*Variable Reduction For Quadratic Unconstrained Binary Optimization* (`arXiv:2105.07032`,
`ReducedSlacksv8.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Variable Reduction For Quadratic Unconstrained Binary Optimization*
- **Author(s)**: Amit Verma, Mark Lewis
- **Copyright**: Copyright © 2021 Amit Verma, Mark Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07032 (`arXiv:2105.07032v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algebraic identities, and theoretical
lemmas in Sections 1 and 2 of `ReducedSlacksv8.tex` (`arXiv:2105.07032v1`), stated on canonical
`PaperLib.Optimization.Qubo.Basic` and `PaperLib.Optimization.MixedIntegerQuadratic.Defs`
carriers under standard Lean axioms:

- **QUBO definitions (`Papers/arxiv_2105_07032/Defs.lean`)**:
  - Real-valued and exact integer linear forms (`intLinForm`, `linFormInt`, `multiIntLinForm`)
    on binary vectors `UnitCommitment.IsBinaryVec`, base problem $\min x^\top Q x$ s.t.
    $a^\top x \le b$ (`baseFeasibleSet`, Eq. `\ref{base}`), scaled problem $\min x^\top Q x$ s.t.
    $a^\top x / \rho \le b / \rho$ (`transformedFeasibleSet`, Eq. `\ref{transform}`),
    multi-constraint counterparts (`multiBaseFeasibleSet`, `multiTransformedFeasibleSet`),
    constrained optimality (`IsConstrainedOptimal`), objective spread (`quboSpread`), minimum
    binary slack counts (`minSlackVars`, `slackPadding`), adjusted penalty weight
    $M' = \rho^2 M$ (`transformedPenaltyWeight`), and penalized QUBO objectives
    (`paddedPenalizedQubo`, `paddedPenalizedTransformedQubo`, `penalizedTransformedQubo`).
- **Canonical QUBO and MIQP bridges (`Papers/arxiv_2105_07032/QuboBridges.lean`)**:
  - Direct bridges (`mem_multiBaseFeasibleSet_iff_mem_mixedIntFeasibleSet`,
    `multiBaseFeasibleSet_eq_mixedIntFeasibleSet`, `isConstrainedOptimal_iff_mem_mixedIntQuadOptSet`,
    `isQUBOMinSol_iff_isConstrainedOptimal_univ`) connecting `baseFeasibleSet`,
    `multiBaseFeasibleSet`, and `IsConstrainedOptimal` to `Optimization.mixedIntQuadObj`,
    `Optimization.mixedIntFeasibleSet`, `Optimization.mixedIntQuadOptSet`, and
    `Optimization.Qubo.IsQUBOMinSol`, maximization equivalence (`IsConstrainedMaximal`,
    `isConstrainedMaximal_iff_isConstrainedOptimal_neg`, Section 3 line 186), and finiteness and
    non-emptiness bounds (`quboSpread_nonneg`, `quboObj_sub_le_quboSpread`,
    `exists_isConstrainedOptimal_of_nonempty`, `exists_isConstrainedOptimal_multi_of_nonempty`).
- **Binary slack encoding and augmented QUBO matrix (`Papers/arxiv_2105_07032/SlackEncoding.lean`)**:
  - Complement substitution $y_i = 1 - x_i$ (`complementNegCoeffs`, `isBinaryVec_complementNegCoeffs`,
    `mem_baseFeasibleSet_iff_complementNegCoeffs`) converting arbitrary integer linear inequalities
    into equivalent inequalities with non-negative coefficients.
  - Naive one-hot slack coverage (`naiveSlackVal`, `exists_oneHot_naiveSlackVal_eq`,
    `eq_nat_of_oneHot_naiveSlackVal`, `le_iff_exists_oneHot_naiveSlackVal_eq`), Section 1 worked
    knapsack example $x_1 + 2 x_2 + 6 x_3 + 10 x_4 \le 15$ (`example_section1_knapsack15`), binary
    power-of-two slack range coverage $\sum_{j=0}^{m-1} 2^j = 2^m - 1$ (`sum_two_pow_fin`,
    `binaryAncillaVal_le_of_isBinaryVec`, `exists_isBinaryVec_binaryAncillaVal_eq_nat`,
    `binaryAncillaVal_injective_on_isBinaryVec`) via `Optimization.Qubo.binaryAncillaVal`, and
    constant-offset padding (`le_iff_exists_padded_binaryAncilla`).
  - Explicit $(n + m) \times (n + m)$ augmented QUBO matrices (`augmentedRealQuboMatrix`,
    `augmentedQuboMatrix`, `augmentedTransformedQuboMatrix`), symmetry preservation, quadratic
    expansion identities (`quboObj_augmentedRealQuboMatrix`, `quboObj_augmentedQuboMatrix`,
    `quboObj_augmentedTransformedQuboMatrix`), and quadratic interaction pair reduction
    (`addedQuadraticPairs`, `example_section2_quadratic_pair_reduction`).
- **Penalty threshold and $M' = \rho^2 M$ scaling (`Papers/arxiv_2105_07032/PenaltyEquivalence.lean`)**:
  - Exact penalty threshold equivalence `paddedPenalizedQubo_exact_equivalence` and unconstrained
    minimizer characterization `isQUBOMinSol_augmentedQuboMatrix_iff` for $M > \mathrm{quboSpread}(Q)$.
  - Penalty coefficient adjustment $M' = \rho^2 M$ (`penalizedTransformedQubo_eq_scaled_base`,
    `paddedPenalizedTransformedQubo_eq_scaled_base`), zero-penalty divisibility characterization
    (`exists_zero_transformed_penalty_iff`), positive residual penalty $\ge M > 0$ when
    $\rho \nmid a^\top x$ (`positive_transformed_penalty_of_not_dvd`), and exact penalized QUBO and
    augmented matrix optimality transfer under $\rho \mid a^\top x^*$
    (`penalizedTransformedQubo_opt_of_dvd`, `isQUBOMinSol_augmentedTransformedQuboMatrix_iff`).
- **Equality-constraint and multi-constraint penalty equivalence (`Papers/arxiv_2105_07032/MultiConstraintPenalty.lean`)**:
  - Exact penalty threshold equivalence for single- and multi-row linear equality constraints
    $A x = b$ (`eqFeasibleSet`, `penalizedEqQubo_exact_equivalence`, `multiEqFeasibleSet`,
    `multiPenalizedEqQubo_exact_equivalence`, Section 1 line 131).
  - Multi-constraint padded penalized QUBO and $\rho$-scaling (`multiPaddedPenalizedQubo`,
    `multiPaddedPenalizedTransformedQubo`, `multiPaddedPenalizedQubo_exact_equivalence`,
    `multiPaddedPenalizedTransformedQubo_eq_scaled_base`,
    `exists_zero_multiTransformed_penalty_iff`, `multiPenalizedTransformedQubo_opt_of_dvd`,
    Section 1 line 142 and Section 2 lines 173, 179), with concrete 2-constraint non-vacuity
    witnesses (`example_multiEq_penalized_opt_witness`,
    `example_multiConstraint_penalized_opt_witness`).
- **Slack reduction, Lemma 1, and prime coverage (`Papers/arxiv_2105_07032/VariableReduction.lean`)**:
  - Slack count reductions `minSlackVars_div_le`, `minSlackVars_div_two_pow_le`,
    `minSlackVars_div_le_sub_log` ($\lceil \log_2(\lfloor b/\rho \rfloor + 1) \rceil \le
    \lceil \log_2(b + 1) \rceil - \lfloor \log_2 \rho \rfloor$),
    `minSlackVars_two_pow_sub_one_div` (exact reduction from $k$ to $k - r$ slack variables when
    $b = 2^k - 1$ and $\rho = 2^r$), and `minSlackVars_self_div` (best-case $\rho = b$ reduction to
    $1$ slack variable).
  - $\rho = 1$ recovery (`transformedFeasibleSet_one`, `transformedPenaltyWeight_one`,
    `paddedPenalizedTransformedQubo_one`), feasible set invariance
    (`baseFeasibleSet_eq_transformedFeasibleSet`,
    `multiBaseFeasibleSet_eq_multiTransformedFeasibleSet`), and **Lemma 1** (`lemma1_paper`,
    `lemma1_exact_iff`, `multiLemma1_paper`, `multiLemma1_exact_iff`).
  - Prime divisibility and optimality coverage (`exists_prime_dvd_linFormInt`,
    `exists_prime_penalizedTransformedQubo_opt`,
    `exists_prime_or_one_penalizedTransformedQubo_opt`, boundary witness
    `not_exists_prime_dvd_one_witness`), worked Section 2 constraint $3 x_1 + 5 x_2 + 4 x_3 \le 7$
    (`example_section2_exact_reduction`, `example_section2_penalized_opt_witness`), fractional
    residual penalty witness (`example_section2_fractional_penalty_witness`), and penalized optimum
    mismatch witness when $\rho \nmid a^\top x^*$ (`example_section2_penalized_opt_mismatch_witness`).

Section 3 of `ReducedSlacksv8.tex` reports empirical tabu-search experiments on Quadratic Knapsack
Problem (QKP) and ORLIB benchmark instances (with six unbundled empirical plot `.png` files and
maximization sense $\max x^\top Q x$ proved equivalent under $Q \mapsto -Q$ in
`isConstrainedMaximal_iff_isConstrainedOptimal_neg`) and contains no formal mathematical theorems;
those computational benchmarks are outside the scope of this formalization.

## Formalization Notes

- **Boundary case $a^\top x^* = 1$ in prime enumeration (`ReducedSlacksv8.tex:176`, `arXiv:2105.07032v1`)**:
  Section 2 remarks that with integer coefficients, $A x^*$ is a multiple of a prime number so that
  enumerating $\rho$ over all primes guarantees recovering the optimal solution. Under strictly
  positive integer coefficients $a_i > 0$ and $x^* \in \{0, 1\}^n$, every value
  $a^\top x^* \in \mathbb{N} \setminus \{1\}$ is divisible by a prime (including $0$), whereas
  $a^\top x^* = 1$ has no prime divisor and requires including the unreduced parameter $\rho = 1$.
  `Papers.arxiv_2105_07032.not_exists_prime_dvd_one_witness` provides a concrete constrained-optimal
  binary witness on $x_1 + 5 x_2 + 4 x_3 \le 7$ at $x^* = (1, 0, 0)$ with $a^\top x^* = 1$,
  `Papers.arxiv_2105_07032.exists_prime_dvd_linFormInt` and
  `Papers.arxiv_2105_07032.exists_prime_penalizedTransformedQubo_opt` prove the sharp prime
  coverage and optimality recovery statements for all $a^\top x^* \neq 1$, and
  `Papers.arxiv_2105_07032.exists_prime_or_one_penalizedTransformedQubo_opt` proves unconditional
  recovery over $\{1\} \cup \{\text{primes}\}$.
- **Role of integrality hypotheses in Lemma 1 (`ReducedSlacksv8.tex:166-171`, `arXiv:2105.07032v1`)**:
  For the unpenalized constrained problems (`\ref{base}`) and (`\ref{transform}`), dividing by any
  positive integer $\rho > 0$ preserves real inequalities unconditionally. We formalize both the
  paper's statement under the integrality hypotheses $a^\top x^* / \rho \in \mathbb{Z}$ and
  $b / \rho \in \mathbb{Z}$ (`Papers.arxiv_2105_07032.lemma1_paper`,
  `Papers.arxiv_2105_07032.multiLemma1_paper`) and the unconditional equivalence
  (`Papers.arxiv_2105_07032.lemma1_exact_iff`,
  `Papers.arxiv_2105_07032.multiLemma1_exact_iff`), while
  `Papers.arxiv_2105_07032.exists_zero_transformed_penalty_iff`,
  `Papers.arxiv_2105_07032.positive_transformed_penalty_of_not_dvd`,
  `Papers.arxiv_2105_07032.penalizedTransformedQubo_opt_of_dvd`, and
  `Papers.arxiv_2105_07032.example_section2_penalized_opt_mismatch_witness` establish the exact
  role of $\rho \mid a^\top x^*$ in achieving zero residual penalty and matching optimal solutions
  in the binary-slack penalized QUBO with $M' = \rho^2 M$.
- **Worked Section 2 numerical details (`ReducedSlacksv8.tex:160,163`, `arXiv:2105.07032v1`)**:
  Line 160 displays two-decimal truncations ($0.42, 0.71, 0.57$) for $3/7, 5/7, 4/7$, whereas the
  formalization uses exact rational division `intLinForm a x / (ρ : ℝ)`. Line 163 informally writes
  "ten new quadratic terms" when reducing from $m = 3$ to $m' = 1$ slack variables on $n = 3$
  decision variables; the exact reduction in off-diagonal quadratic interaction pairs is
  $(3 \cdot 3 + \binom{3}{2}) - (3 \cdot 1 + \binom{1}{2}) = 9$
  (`Papers.arxiv_2105_07032.example_section2_quadratic_pair_reduction`), with $2$ diagonal slack
  terms ($11$ upper-triangular entries or $20$ directed matrix entries).

## Module Structure

- `Papers/arxiv_2105_07032.lean` — Root module importing the six development files.
- `Papers/arxiv_2105_07032/Defs.lean` — Linear forms, base/scaled feasible sets, optimality
  predicates, slack counts, and penalized QUBO objectives.
- `Papers/arxiv_2105_07032/QuboBridges.lean` — Bridges to `Optimization.mixedIntFeasibleSet`,
  `Optimization.mixedIntQuadOptSet`, and `Optimization.Qubo.IsQUBOMinSol`, maximization
  equivalence, `quboSpread` bounds, and optimum existence.
- `Papers/arxiv_2105_07032/SlackEncoding.lean` — Complement variable substitution, naive one-hot
  and binary slack coverage, Section 1 knapsack example, constant padding, and explicit
  $(n + m) \times (n + m)$ augmented QUBO matrices.
- `Papers/arxiv_2105_07032/PenaltyEquivalence.lean` — Exact penalty threshold $M > \mathrm{quboSpread}(Q)$,
  penalty scaling $M' = \rho^2 M$, zero-penalty divisibility, and single-constraint optimality
  transfer for both penalized objectives and augmented QUBO matrices.
- `Papers/arxiv_2105_07032/MultiConstraintPenalty.lean` — Exact penalty equivalence for linear
  equality constraints $A x = b$, multi-constraint padded and $\rho$-scaled penalized QUBO
  optimality transfer, and concrete 2-constraint non-vacuity witnesses.
- `Papers/arxiv_2105_07032/VariableReduction.lean` — General logarithmic slack reduction counts,
  $\rho = 1$ recovery, Lemma 1 (`lemma1_paper`, `lemma1_exact_iff`, `multiLemma1_paper`,
  `multiLemma1_exact_iff`), prime enumeration optimality coverage, and worked Section 2 examples.
