# Formalization of `arXiv:2112.02533` — *Partial sums of Horadam sequences: sum-free representations via generating functions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Helmut Prodinger, *Partial sums of Horadam
sequences: sum-free representations via generating functions*
([`arXiv:2112.02533`](https://arxiv.org/abs/2112.02533)), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No substantive mathematical divergences from the source preprint were required. Routine implicit
domain conventions from the informal text (nonzero denominators `1 - p - q ≠ 0` and `(2 : K) ≠ 0`,
nonzero discriminant `p ^ 2 + 4 * q ≠ 0` for the Binet quotient, and `1 ≤ n` for `n - 1` on `ℕ`)
are stated explicitly in the Lean theorems; see `## Scope & Mathematical Notes` below for details.

## Source & Attribution

- **Title**: *Partial sums of Horadam sequences: sum-free representations via generating functions*
- **Author(s)**: Helmut Prodinger
- **Source**: [https://arxiv.org/abs/2112.02533](https://arxiv.org/abs/2112.02533) (`arXiv:2112.02533v2`,
  submitted `2021-12-05`, updated `2021-12-22`)
- **Copyright**: Copyright © 2021 Helmut Prodinger (retained by the author under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2112_02533.lean` and
  `Papers/arxiv_2112_02533/*.lean`) and accompanying `README.md` files are an
  AI-generated formalization adapted from the source preprint: informal definitions, generating-function
  identities, and sum-free formulas were translated and proved in Lean 4. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Scope & Mathematical Notes

- All compiled results in Sections 1–2 of `main.tex` are formalized
  faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Routine implicit domain assumptions from the source text are stated explicitly:
  - Nonzero denominators `1 - p - q ≠ 0` and `(2 : K) ≠ 0` in the divided field partial-fraction and
    sum-free formulas (while the cleared-denominator identities `two_mul_one_sub_mul_horadamPartialSum`,
    `two_mul_horadam_eq`, and `two_mul_one_sub_C_mul_mk_horadamPartialSum_eq` hold unconditionally over
    arbitrary commutative rings, and `sharpness_one_sub_sub_eq_zero` witnesses the `1 - p - q = 0`
    boundary).
  - Nonzero discriminant `p ^ 2 + 4 * q ≠ 0` (or `0 < p ^ 2 + 4 * q` over `ℝ`, or `lam ≠ mu`) when
    expressing `F_n` via the Binet quotient `(λ^n - μ^n) / (λ - μ)`, whereas the recurrence-defined
    `horadamFib` and `horadamLucas` hold unconditionally including parabolic (`p^2 + 4q = 0`) and
    elliptic (`p^2 + 4q < 0`) parameters.
  - Index bound `1 ≤ n` in `S_{n + m} - S_{n - 1}` on `ℕ` (alongside the `n = 0` identity
    `horadamWindowSum_zero_left` and bilateral `n = 0` extension `horadamWindowSum_zero_left_eq_bilateral`
    when `q ≠ 0`).

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2112_02533/HoradamBasis.lean` | Section 1: basis sequences `horadamFib` (`F_n`) and `horadamLucas` (`L_n`), characteristic polynomial `horadamCharPoly`, real and complex characteristic roots, Binet formulas, basis decomposition `W_n = (b - a p / 2) F_n + (a / 2) L_n`, partial sums `horadamPartialSum`, and window sums `horadamWindowSum`. |
| `Papers/arxiv_2112_02533/GeneratingFunctionSums.lean` | Section 2: formal power series `W(z)`, `F(z)`, `L(z)`, `S(z)` in `R⟦X⟧`, two-term and three-term partial fractions, exponential growth bounds and convergent `HasSum`/`tsum` identities over `ℝ` and `ℂ`, sum-free closed forms for `S_n` and `S_{n + m} - S_{n - 1}` (division-free, field, `ℝ`/`ℂ`/`ℚ`, Binet-root, bilateral `n = 0`), Fibonacci/Lucas/Pell/parabolic/elliptic specializations, and sharpness witness. |
| `Papers/arxiv_2112_02533.lean` | Umbrella module re-exporting `HoradamBasis` and `GeneratingFunctionSums`. |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1, Horadam recurrence `W_n` (lines 74–77) | `HoradamBasis.lean` | `LinearRecurrence.horadam` (`PaperLib`), `horadam_zero`, `horadam_one`, `horadam_add_two` |
| Sec. 1, characteristic eq. & roots `λ, μ` (lines 79–86) | `HoradamBasis.lean` | `horadamCharPoly`, `horadamRootPlus`, `horadamRootMinus`, `horadamComplexRootPlus`, `horadamComplexRootMinus`, `horadamCharPoly_eq_mul_of_vieta` |
| Sec. 1, `F_n`, `L_n`, Binet formulas & initial values (lines 87–92) | `HoradamBasis.lean` | `horadamFib`, `horadamLucas`, `sub_mul_horadamFib_eq`, `horadamFib_eq_div_of_vieta`, `horadamFib_real_eq_div`, `horadamFib_complex_eq_div`, `horadamLucas_eq_add_pow_of_vieta` |
| Sec. 1, basis representation `W_n = (b - ap/2) F_n + (a/2) L_n` (lines 93–95) | `HoradamBasis.lean` | `two_mul_horadam_eq`, `horadam_eq_sub_mul_horadamFib_add_mul_horadamLucas`, `horadam_eq_binet_basis_of_vieta`, `horadam_real_eq_binet_basis`, `horadam_complex_eq_binet_basis` |
| Sec. 1, window sum & `S_n` (lines 96–105) | `HoradamBasis.lean` | `horadamPartialSum`, `horadamWindowSum`, `horadamWindowSum_eq_sub`, `sum_Icc_horadam_eq_sub` |
| Sec. 2, generating functions `W(z), F(z), L(z)` (lines 108–116) | `GeneratingFunctionSums.lean` | `horadamDenomPoly`, `horadamNumPoly`, `coe_horadamDenomPoly_mul_mk_horadam`, `mk_horadam_eq`, `mk_horadamFib_eq`, `mk_horadamLucas_eq`, `hasSum_horadam_mul_pow`, `hasSum_horadamFib_mul_pow`, `hasSum_horadamLucas_mul_pow` |
| Sec. 2, `S(z)` & two-term partial fraction (lines 118–120) | `GeneratingFunctionSums.lean` | `one_sub_X_mul_mk_horadamPartialSum`, `mk_horadamPartialSum_eq`, `C_one_sub_mul_mk_horadamPartialSum_eq`, `mk_horadamPartialSum_eq_partialFraction`, `hasSum_horadamPartialSum_mul_pow`, `hasSum_horadamPartialSum_mul_pow_partialFraction` |
| Sec. 2, three-term `F(z)`/`L(z)` decomposition of `S(z)` (lines 121–124) | `GeneratingFunctionSums.lean` | `two_mul_one_sub_C_mul_mk_horadamPartialSum_eq`, `mk_horadamPartialSum_eq_basis`, `hasSum_horadamPartialSum_mul_pow_basis`, `tsum_horadamPartialSum_eq_tsum_basis` |
| Sec. 2, sum-free closed form for `S_n` (lines 125–128) | `GeneratingFunctionSums.lean` | `two_mul_one_sub_mul_horadamPartialSum`, `horadamPartialSum_eq`, `horadamPartialSum_real_eq`, `horadamPartialSum_complex_eq`, `horadamPartialSum_rat_eq`, `horadamPartialSum_eq_binet_of_vieta`, `horadamPartialSum_real_eq_binet`, `horadamPartialSum_complex_eq_binet` |
| Sec. 2, consecutive-term sum `S_{n+m} - S_{n-1}` (lines 129–133) | `GeneratingFunctionSums.lean` | `two_mul_one_sub_mul_horadamWindowSum`, `two_mul_one_sub_mul_horadamPartialSum_sub`, `horadamWindowSum_eq`, `horadamPartialSum_sub_eq`, `horadamWindowSum_eq_binet_of_vieta`, `horadamWindowSum_zero_left_eq_bilateral` |
