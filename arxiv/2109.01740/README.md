# Exact Recursive Calculation of Circulant Permanents (`arXiv:2109.01740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exact recursive calculation of circulant permanents: A band of different diagonals inside a uniform matrix*
- **Author(s)**: Vitaly V. Kocharovsky, Vladimir V. Kocharovsky, Vladimir Yu. Martyanov, Sergey V. Tarasov
- **Copyright**: Copyright © 2021 Vitaly V. Kocharovsky, Vladimir V. Kocharovsky, Vladimir Yu. Martyanov, Sergey V. Tarasov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.01740 (`arXiv:2109.01740v1`); DOI: https://doi.org/10.3390/e23111423; arXiv cond-mat.stat-mech (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, lemmas, propositions, theorems, remarks, and appendix formulas of `main.tex` (`arXiv:2109.01740v1`) inside `namespace Papers.arxiv_2109_01740` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It builds on canonical upstream definitions including `Matrix.permanent`, `Matrix.rowCirculant`, `Real.upperIncompleteGamma`, `derangements`, `numDerangements`, `Nat.rencontreNumber`, and `MvPolynomial`.

Where the preprint omits explicit index lower bounds on identities or recurrences (such as `1 ≤ n` for `D_{n,0} = ⌊n! / e⌉` in ``, `6 ≤ n` for the 4th-order classical ménage recurrence ``, `7 ≤ n` for the 4th-order 3-ménage recurrence ``, and `11 ≤ n` in ``, which holds down to `8 ≤ n`), those index bounds are stated explicitly in the Lean theorems and shown sharp via small-`n` counterexamples (`numDerangements_zero_ne_round_factorial_div_exp`, `menage_rec_five_ne`, `menageThree_rec_five_ne`, `menageThree_rec_six_ne`, `straightMenageThree_rec_seven_ne`). Typographical discrepancies in the preprint (including Remark 3.3's `\ref{REB_(n)}` citation slip for `\ref{REB}`) are documented with compiling counterexamples and proved repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2109_01740/Defs.lean) | Sec. 2 (Defs. 1–9) | `perm`, `det`, `circulant`, `circulant_dft_eq`, `bandCirc`, `matA`, `matB`, `matAPrime`, `matR`, `colOnes`, `sumColOnes`, `starTuple`, `minor1`, `minor2` |
| [`DefectExpansion.lean`](Papers/arxiv_2109_01740/DefectExpansion.lean) | Sec. 3 (Lemmas 1–2) | Row/column Laplace expansion, `perm_eq_add_sum_row_defect`, `perm_eq_add_sum_col_defect`, `perm_eq_add_sum_row_col_defect` |
| [`BandOne.lean`](Papers/arxiv_2109_01740/BandOne.lean) | Sec. 4 (`k = 1, 0`) | Proposition 1 (`proposition_1_recurrence`, `C1_eq_exp_mul_upperIncompleteGammaInt`, `C1_eq_exp_mul_upperIncompleteGamma`), Remarks 1.1–1.5 (polynomial, derangements including `numDerangements_eq_round_factorial_div_exp`, rencontres, rescaled `C'_n`, `per J = n!`, `remark_1_4_counterexample_n1`) |
| [`BandTwo.lean`](Papers/arxiv_2109_01740/BandTwo.lean) | Sec. 5 (`k = 2`) | Proposition 2 (`C2_eq_of_two_le`, `A2_rec_of_two_le`, `A2Sum_rec_of_two_le`, `A2ColOne_rec_of_two_le`), Remark 2.1 (`C2_eq_sum_menagePolyCoeff`), Remark 2.2 (`menageNumber`, `straightMenageNumber`, `menageNumber_eq_card_twoDiscordant`, `straightMenageNumber_eq_card_straightTwoDiscordant`, `menageNumber_rec`, `menage_rec_five_ne`) |
| [`BandThree.lean`](Papers/arxiv_2109_01740/BandThree.lean) | Sec. 6 & Appendix (`k = 3`) | Main Theorem (`c3_formula_k3`, `rea_eq`, `reb_eq`, `rea_sum_eq`, `reb_sum_eq`, `rec_eq`, `rea_colTwo_eq`), Eqs. (50)–(59) (`a3Col_eq_c3Col`, `a3Col_eq_c3Col_expanded`, etc.), Remark 3.1, Appendix `(*)`-conjugates (`rea_star_eq`, `rea_sum_star_eq`, `rea_colTwo_star_eq`) |
| [`MenageThree.lean`](Papers/arxiv_2109_01740/MenageThree.lean) | Sec. 6, Remark 3.5 | `menageThree`, `straightMenageThree`, combinatorial characterizations, reduced zero-band system (`b3Sum_zero_rec`, `b3Sum_zero_printed_seven_ne`), `straightMenageThree_rec`, `straightMenageThree_rec_ge_eight`, `menageThree_rec` |
| [`Conclusions.lean`](Papers/arxiv_2109_01740/Conclusions.lean) | Remark 3.3, Sec. 7, Errata | `b3Sum_eq_via_reb`, closed `B_{(n)}`-free system (`reaSum_elim_b3Sum`, `reaSum_star_elim_b3Sum`, `rebSum_elim_b3Sum`, `rec_elim_b3Sum`), `remark_3_3_rebSum_noneliminating_n7`, trivariate permanental polynomial (`band3PermPoly`, `C3_eq_sum_menageThreePolyCoeff`, `totalDegree_band3PermPoly`, `menageThree_eq_polyCoeff`), witnesses `circulant_dft_plusSign_counterexample_n3`, `matR_printed_formula_counterexample_n4` |

## Verification

Verified under Lean 4 (`v4.36.0`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2109_01740'
lake exe axioms --module 'Papers.arxiv_2109_01740'
```

## Formalization Notes

All items below refer strictly to the compiled source `main.tex` (`arXiv:2109.01740v1`). Each note identifies a minor typographical discrepancy in a displayed equation together with a Lean counterexample theorem and the corresponding repaired formalization, all proved under standard Lean axioms.

1. **Definition 2, Eq. (``, line 79): sign in DFT eigenvalue exponent**
   - **Printed text**: Defines row-circulant entries `c_p^q \equiv c_{q-p \pmod n} = \frac{1}{n} \sum_{l=1}^n \lambda_l e^{2\pi i (q-p)(l-1)/n}` with `\lambda_l = \sum_{j=0}^{n-1} c_j e^{2\pi i j(l-1)/n}`.
   - **Discrepancy**: Because both exponentials carry a `+` sign, the DFT inverse relation sums over `l` to `(1/n) \sum_l e^{2\pi i (j + q - p)(l-1)/n}` and therefore recovers `c_{p-q \pmod n}` (the transpose) rather than `c_{q-p \pmod n}` whenever `c` is non-symmetric. Matching `c_p^q = c_{q-p \pmod n}` requires a minus sign `-2\pi i j(l-1)/n` in `\lambda_l`.
   - **Counterexample witness**: `Papers.arxiv_2109_01740.circulant_dft_plusSign_counterexample_n3` (`Conclusions.lean`), for `n = 3`, `v = ![0, 1, 0]`, `(p, q) = (0, 1)`: `circulant v 0 1 = 1` whereas the printed `+2\pi i` DFT sum evaluates to `0`.
   - **Repaired formalization**: `circulantEigenvalue` and `circulant_dft_eq` (`Defs.lean`).

2. **Definition 5, Eq. (``, line 120): `c_l^1` vs. `\tilde{c}_l^1` in matrix `R`**
   - **Printed text**: `r_p^q = \tilde{c}_p^q + \sum_{l=2}^n (1 - c_l^1) \delta_{p,l} \delta_{q,1}`.
   - **Discrepancy**: Line 123 states in prose that `R` is obtained from the shifted circulant `\tilde{C}` by replacing all entries in the first column except `(1, 1)` with `1`. That requires subtracting `\tilde{c}_l^1` rather than `c_l^1` (e.g., at `p = 2, q = 1` for `n \ge 4`, `\tilde{c}_2^1 = c_0` whereas `c_2^1 = 1`).
   - **Counterexample witness**: `Papers.arxiv_2109_01740.matR_printed_formula_counterexample_n4` (`Conclusions.lean`), at `n = 4`, `(c₀, c₁, c₂) = (2, 3, 5)`, and 0-based entry `(1, 0)` (2nd row, 1st column): the printed formula gives `2` whereas the prose definition gives `1`.
   - **Repaired formalization**: `matR` (`Defs.lean`), used in `r3_eq`, `r3_laplace_row_zero`, and `c3ColOne_eq_r3` (`BandThree.lean`).

3. **Remark 1.4, Eq. (``, line 266): swapped `c` and `c₀` in rencontres sum and integrand**
   - **Printed text**: `C'_n = \sum_{j=0}^n D_{n,j} c^j c_0^{n-j} = \int_0^\infty (c - c_0 + c t)^n e^{-t} \, dt`.
   - **Discrepancy**: Since `D_{n,j}` counts permutations with `j` fixed points (contributing `j` factors of `c_0` and `n - j` off-diagonal factors of `c`), the correct sum is `\sum_{j=0}^n D_{n,j} c^{n-j} c_0^j` and the matching Laplace integrand is `(c_0 - c + c t)^n e^{-t}`.
   - **Counterexample witness**: `Papers.arxiv_2109_01740.remark_1_4_counterexample_n1` (`BandOne.lean`), at `n = 1`, `c₀ = 0`, `c = 1`: `per C'_1 = 0`, whereas the printed sum evaluates to `1` and the printed integral evaluates to `2`.
   - **Repaired formalization**: `perm_rescaledDiag1_eq_sum_rencontres` and `perm_rescaledDiag1_eq_integral` (`BandOne.lean`).

4. **Section 6, Remark 3.5, Eq. (``, line 549): coefficient `-2 B_{(n-2)}` vs. `-B_{(n-2)}`**
   - **Printed text**: `B_{(n)} = (n - 3) C^{(1)}_{n-1} + 2 A_{n-1} + 2 A_{(n-1)} - 2 B_{(n-2)} - 2 A_{n-3}`.
   - **Discrepancy**: Specializing Eq. (``, line 431) at `c₀ = c₁ = c₂ = 0` yields `-(1 - c₀)(1 - c₂) B_{(n-2)} = -B_{(n-2)}`, with coefficient `-1` rather than `-2`. (The downstream recurrences `` and `` depend on the true `-B_{(n-2)}` coefficient.)
   - **Counterexample witness**: `Papers.arxiv_2109_01740.b3Sum_zero_printed_seven_ne` (`MenageThree.lean`), at `n = 7`: `B_{(7)} = 278` whereas the printed right-hand side evaluates to `272`.
   - **Repaired formalization**: `b3Sum_zero_rec` (`MenageThree.lean`).

5. **Section 6, Remark 3.3 (line 525): `(\ref{REB_(n)})` vs. `(\ref{REB})` for eliminating `B_{(n)}`**
   - **Printed text**: *"solve Eq.~(\ref{REB_(n)}) for the variable `B_{(n)}` in terms of the basis permanents and exclude it from the system by plugging in it into the Eqs.~(\ref{REA_(n)})-(\ref{REC})..."*
   - **Discrepancy**: Eq. (``, line 429) expresses `B_{(n)}` in terms of `C^{(1)}_{n-1}`, `A_{n-1}`, `A(*)_{n-1}`, `A_{(n-1)}`, `A(*)_{(n-1)}`, `B_{(n-2)}`, `A_{n-3}`, and `A(*)_{n-3}` — not purely in terms of the basis permanents `(A, A(*), B)` — so substituting `(\ref{REB_(n)})` leaves nonzero `B_{(n-2)}`, `B_{(n-3)}`, and `B_{(n-4)}` terms uneliminated (cf. Remark 3.5, line 572, which solves `\ref{3menageREB}` rather than `\ref{3menageREB_(n)}`). By contrast, solving Eq. (``, line 415) for `B_{(n)}` expresses `B_{(n)}` purely in terms of basis permanents `B`, `A`, `A(*)`, and substituting into `(\ref{REA_(n)})`, `(\ref{*REA_(n)})`, `(\ref{REB_(n)})`, and `(\ref{REC})` eliminates `B_{(·)}` completely to yield the closed six-equation fourth-order system in `(A_n, A(*)_n, A_{(n)}, A(*)_{(n)}, B_n, C^{(1)}_n)` (`7 ≤ n`).
   - **Counterexample witness**: `Papers.arxiv_2109_01740.remark_3_3_rebSum_noneliminating_n7` (`Conclusions.lean`), for `(c₀, c₁, c₂) = (2, 3, 5)` at `n = 7`: `B_{(4)} = 139 ≠ 0` and `B_{(5)} = 1443 ≠ 0`, so substituting `(\ref{REB_(n)})` into `(\ref{REA_(n)})` and `(\ref{REC})` leaves nonzero `B_{(·)}` terms, whereas `b3Sum_eq_via_reb` expresses `B_{(m)}` cleanly in terms of `A`, `A(*)`, `B` for `5 ≤ m`.
   - **Repaired formalization**: `b3Sum_eq_via_reb`, `reaSum_elim_b3Sum`, `reaSum_star_elim_b3Sum`, `rebSum_elim_b3Sum`, and `rec_elim_b3Sum` (`Conclusions.lean`).
