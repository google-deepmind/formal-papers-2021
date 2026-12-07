# Lean 4 Formalization of `arXiv:2111.14477v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Santanu Mondal, Krishnendu Paul, and Shameek Paul,
*Zero-sum constants related to the Jacobi symbol* (`arXiv:2111.14477v3`). All results are
formalized inside `namespace Papers.arxiv_2111_14477` on shared canonical `Mathlib` and
`PaperLib` carriers **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external axiomatized theorems.

## Source & Attribution

- **Title**: *Zero-sum constants related to the Jacobi symbol*
- **Author(s)**: Santanu Mondal, Krishnendu Paul, Shameek Paul
- **Copyright**: Copyright © 2021 Santanu Mondal, Krishnendu Paul, Shameek Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14477 (`arXiv:2111.14477v3`); arXiv math.NT (2021, v3 updated 2023-02-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers **100%** of the compiled definitions, observations, lemmas,
propositions, corollaries, remarks, and theorems in `main.tex`
(`arXiv:2111.14477v3`), organized on canonical `PaperLib` weighted zero-sum carriers:

- **Section 1 (Introduction & weighted zero-sum preliminaries)**:
  `obs2`, `dun`, `dq`, `clb`, `dadd`, `cun`, `un`, `cq`, `q`, `intro_coincidence_remark`.
- **Section 2 (Weight-set `S(n)` & prime-power tools)**:
  `jacobiUnitHom`, `jacobiKernel` (`S(n)`), `indexs`, `indexs_squarefree`, `obs`, `u2s`,
  `lifts'`, `gri`, `cm'`, `kneser`, `cm`, and `cm_small_prime_remark`.
- **Section 3 (The constants `D_{S(n)}(n)` and `C_{S(n)}(n)`)**:
  `gs`, `gs'`, `dsn`, `csn`, and `dsn_csn_nonvacuity_witness`.
- **Section 4 (Weight-set `L(n; p)` & CRT lifting)**:
  `jacobiAltUnitHom`, `jacobiAltKernel` (`L(n; p)`), `indexl`, `jacobiAltKernel_prime`, `s2l`,
  `u2l`, `obs3`, `crt_jacobiAltKernel`, and `gl'`.
- **Section 5 (The constants `D_{L(n; p)}(n)` and `C_{L(n; p)}(n)`)**:
  `gl_of_atMostOneUnit`, `gl` (repaired second disjunct), `gl_literal_counterexample`,
  `gl_literal_false`, `gl_second_disjunct_witness`, `ld`, `ld2`, `lc`, `lc2`, and
  `ld_lc_nonvacuity_witness`.
- **Section 6 (Concluding remarks)**:
  `n15_sharpness` (`S(15) = {1, 2, 4, 8}`, `[1, 1, 1]` sharpness), `sandwiched_weight_coincidence`,
  and `concluding_remarks_nonvacuity_witness`.

## Formalization Notes

1. **Omitted `7 ≤ p` hypothesis in the second disjunct of Lemma 5.1 (`main.tex:449-451`, `arXiv:2111.14477v3`)**:
   In `main.tex:450`, the second disjunct states: *"or suppose there is a prime divisor `p` of `n/p'` such that at least three terms of `S` are coprime to `p`"*, and the proof (`main.tex:458`) invokes Lemma 3.2 on `n' = n/p'`, which assumes prime divisors are at least `7`. Without `7 ≤ p` on the chosen prime divisor `p ∣ n/p'`, the unguarded statement does not hold: for `n = 35`, `p' = 7`, `p = 5`, and `S = [1, 1, 1]`, all standing and local hypotheses of Lemma 5.1 hold, yet `S` has no `L(35; 7)`-weighted zero-sum (`L(35; 7)` projects modulo `5` into `Q_5 = {1, 4}`).
   - `Papers.arxiv_2111_14477.gl_literal_counterexample` and `Papers.arxiv_2111_14477.gl_literal_false` (`DavenportAlt.lean`) formalize this counterexample and refutation under standard Lean axioms.
   - `Papers.arxiv_2111_14477.gl` (`DavenportAlt.lean`) restores the sharp hypothesis `7 ≤ p` on the existential prime `p ∈ (n / p').primeFactors` (verified via `isWeightedZeroSum_jacobiKernel_of_three_coprime`, which does not require other prime divisors of `n / p'` to be `≥ 7`) while preserving the unguarded first disjunct (`gl_of_atMostOneUnit`, plus `gl_second_disjunct_witness`). All downstream theorems (`ld`, `ld2` in `DavenportAltEval.lean`; `lc`, `lc2` in `ConsecAlt.lean`), which already assume every prime divisor of `n` is at least `7`, compile cleanly from the repaired lemma.

## Module Map

- **`Papers/arxiv_2111_14477.lean`**: Root umbrella module re-exporting the formalization.
- **`Papers/arxiv_2111_14477/Defs.lean`**: Section 1 Davenport/supermultiplicativity wrappers
  (`obs2`, `dun`, `dq`, `clb`, `dadd`) and definitions and APIs of `jacobiKernel` (`S(n)`) and
  `jacobiAltKernel` (`L(n; p')`).
- **`Papers/arxiv_2111_14477/UnitConsec.lean`**: Section 1 consecutive-zero-sum evaluations
  `cun`, `un` (Theorem 1.5), `cq`, `q` (Theorem 1.6), and infix-map lifting `exists_infix_of_infix_map`.
- **`Papers/arxiv_2111_14477/JacobiLifting.lean`**: Observation 2.4 (`obs`), CRT unit
  construction, and Section 2 & 4 lifting/CRT lemmas (`u2s`, `lifts'`, `s2l`, `u2l`, `obs3`,
  `crt_jacobiAltKernel`, `gl'`).
- **`Papers/arxiv_2111_14477/DavenportJacobi.lean`**: Proposition 2.2 (`indexs`), prime-power
  tools (`gri`, `cm'`, `kneser`, `cm`, `cm_small_prime_remark`), `gs`, `gs'`, and `dsn`.
- **`Papers/arxiv_2111_14477/ConsecJacobi.lean`**: Section 3 consecutive zero-sum theorem `csn`
  (Theorem 3.4) and `dsn_csn_nonvacuity_witness`.
- **`Papers/arxiv_2111_14477/DavenportAlt.lean`**: Proposition 4.2 (`indexl`), `gl_of_atMostOneUnit`,
  repaired `gl` (Lemma 5.1), `gl_literal_counterexample`, `gl_literal_false`, and `gl_second_disjunct_witness`.
- **`Papers/arxiv_2111_14477/DavenportAltEval.lean`**: Section 5 Davenport-constant evaluations
  `ld` (Theorem 5.2) and `ld2` (Theorem 5.3).
- **`Papers/arxiv_2111_14477/ConsecAlt.lean`**: Section 5 consecutive zero-sum theorems `lc`
  (Theorem 5.4), `lc2` (Theorem 5.5), and `ld_lc_nonvacuity_witness`.
- **`Papers/arxiv_2111_14477/ConcludingRemarks.lean`**: Section 1 coincidence remark
  `intro_coincidence_remark`, Section 6 `n = 15` sharpness `n15_sharpness`,
  `sandwiched_weight_coincidence`, and `concluding_remarks_nonvacuity_witness`.

Canonical weighted-sequence and Davenport/consecutive-zero-sum foundations are imported from:
- `PaperLib.Combinatorics.Additive.UnitDavenport`
- `PaperLib.Combinatorics.Additive.QuadraticDavenport`
- `PaperLib.Combinatorics.Additive.WeightedZeroSum`
- `PaperLib.Combinatorics.Additive.ModularWeights`
