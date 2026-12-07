# On the Complexity of SAT (`arXiv:2111.06967`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Fabio Romano, *"On the complexity of SAT"* (`arXiv:2111.06967`), proving unconditionally under standard Lean axioms that no deterministic Turing machine can accept `SAT` with polynomial time complexity in the number of Boolean variables of its input.

## Source & Attribution

- **Title**: *On the complexity of SAT*
- **Author(s)**: Fabio Romano
- **Copyright**: Copyright © 2021 Fabio Romano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.06967 (`arXiv:2111.06967v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Formalization Author**: Google DeepMind
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)

## Structure of the Formalization

All definitions and theorems live in `namespace Papers.arxiv_2111_06967`, exported by `Papers/arxiv_2111_06967.lean`:

- **`Papers/arxiv_2111_06967/Syntax.lean`** — Section 1 (`on_the_complexity_of_sat.tex:37-105`) and Proposition `prop:bool_exp_subset` (`on_the_complexity_of_sat.tex:191-197`):
  - 8-symbol alphabet `SatSymbol` (`card_satSymbol : Fintype.card SatSymbol = 8`), binary-indexed variables `varWord` / `IsBoolVar` (`isBoolVar_iff_exists_varWord`, `varWord_injective`),
  - inductive string language `IsBoolExprStr` and precedence-stratified AST `StratExpr` / `BoolExpr` (`¬ > ∧ > ∨`) with unique parsing (`StratExpr.toWord_injective`, `isBoolExprStr_iff_mem_range_toWord`),
  - expression length `StratExpr.length`, bounded-length sets `boolExpLe`, truth evaluation `StratExpr.eval`, `Satisfies`, `IsSatisfiable`, and `SAT ⊆ Σ*`,
  - **Proposition `prop:bool_exp_subset`** (`prop_bool_exp_subset`): `boolExpLe n ⊆ ⋃ k ≤ n, wordsOfLength k`.
- **`Papers/arxiv_2111_06967/BooleanFunctions.lean`** — Section 3 (`on_the_complexity_of_sat.tex:131-187`) and Section 4 counting and simplification lemmas (`on_the_complexity_of_sat.tex:203-331`):
  - `BoolFunc` (`Cslib.BooleanFunction`), arity-independent equivalence `BoolFuncEquiv` (`isEquivalence_boolFuncEquiv`), expression interpretation `BoolExpr.interp`, functional completeness of `{¬, ∧, ∨}` (`exists_boolExpr_equiv`), minimal expression length `funcLength`, and `boolFunctions` (`ncard_boolFunctions`),
  - **Lemma `lemma:card_compare`** (`lemma_card_compare`): for every polynomial `P`, there exists `N ≥ 1` with `|BoolExp_≤(P(N))| < |BoolFunctions(N)|`,
  - **Proposition `prop:diff_exp_for_diff_func`** (`prop_diff_exp_for_diff_func`): distinct `n`-ary Boolean functions cannot share a representing Boolean expression,
  - **Lemma `lemma:func_length_greater_poly`** (`lemma_func_length_greater_poly`): for every polynomial `P`, there exists `N ≥ 1` and `f : 𝔹^N → 𝔹` with `P(N) < length(f)`,
  - **Lemma `lemma:simplification`** (`lemma_simplification`): any expression representing an `n`-ary function (`n ≥ 1`) with maximum variable index `> n` simplifies to a strictly shorter expression with all variable indices `≤ n`.
- **`Papers/arxiv_2111_06967/Main.lean`** — Section 1 Turing machine definitions (`on_the_complexity_of_sat.tex:107-117`) and Main Theorem (`on_the_complexity_of_sat.tex:333-345`):
  - deterministic Turing machine acceptance `language` on `Turing.MultiTapeTM`, `HasTimeComplexity`, `HasPolyVarTimeComplexity`, and `InClassP`,
  - input-prefix lower bound (`computes_append_of_runsInTime_le`, `length_lt_of_runsInTime_of_sat`),
  - **Main Theorem** (`no_poly_var_time_sat_dtm`, `not_exists_poly_var_time_sat_dtm`, and the `Cslib.PolynomiallyBounded` strengthening `no_polynomiallyBounded_var_time_sat_dtm`),
  - non-vacuity witnesses (`sat_nontrivial`, `lemma_simplification_nonvacuity`, `inClassP_and_polyVarTime_nonvacuity`).

## Formalization Notes

All statements and proofs in `arXiv:2111.06967` are mathematically sound and formalized faithfully under standard Lean axioms. The following representation choices make implicit details of the paper explicit:

1. **Precedence and unique parsing (`on_the_complexity_of_sat.tex:53,65-77`)**: The inductive string grammar `IsBoolExprStr` generates the exact same language as the precedence-stratified right-associative AST `BoolExpr` (`isBoolExprStr_iff_mem_range_toWord`), and `StratExpr.toWord_injective` establishes unique parseability under `¬ > ∧ > ∨`, ensuring well-defined truth evaluation `StratExpr.eval` and interpretation `BoolExpr.interp`.
2. **Positive natural-number convention (`on_the_complexity_of_sat.tex:91`)**: Following the paper's standing convention `0 ∉ ℕ`, positive arity `0 < n` is stated explicitly where required (notably in functional completeness and `lemma_simplification`, which uses `x_1` when a simplified expression reduces to a constant).
3. **Constant-expression length bound in Lemma `lemma:simplification` (`on_the_complexity_of_sat.tex:328`)**: When substituting `0` for variables with index `> n` reduces `F` to a constant truth value, any semantically constant Boolean expression must contain at least one negation and at least one binary operator (hence at least two variable occurrences), and since `F` contains a variable `x_k` with `k > n ≥ 1` (length `≥ 3`), `|F| ≥ 7 > 6 = |x_1 ∧ ¬x_1| = |x_1 ∨ ¬x_1|`.
4. **Deterministic Turing machine model (`on_the_complexity_of_sat.tex:107-117,344`)**: Deterministic Turing machines are formalized via `Turing.MultiTapeTM` from `Cslib` over the 8-symbol alphabet `SatSymbol`. For Definition 1.11 (`InClassP`), acceptance is defined relative to a single fixed accepting output string `yes : List Symbol` (`language tm {yes} = L`), ensuring `InClassP` is non-degenerate (rather than existentially quantifying over an unrestricted `accept : Set (List Symbol)`). For the negative main theorem (`no_poly_var_time_sat_dtm` and its corollaries), the result is strengthened by quantifying universally over arbitrary work-tape count `k`, state space `State`, and accepting output set `accept : Set (List SatSymbol)`. Using `Turing.MultiTapeTM.matches_runFrom_append` from `CslibFrontier`, any machine halting within `|E|` steps on a Boolean expression `E` produces the same output on `E ++ "(" ∉ SAT` and on `E ++ "∨x1" ∈ SAT`, yielding the strict bound `|E| < t` regardless of whether `E` is satisfiable or unsatisfiable.
