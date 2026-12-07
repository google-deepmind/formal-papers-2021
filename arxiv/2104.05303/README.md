# Arithmetic Properties For $(r,s)$-Regular Partition Functions With Distinct Parts

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two statement discrepancies in `main.tex` (`arXiv:2104.05303v2`, Rinchin Drema and Nipen Saikia, *Arithmetic Properties For $(r,s)$-Regular Partition Functions With Distinct Parts*) were identified during formalization and repaired using the standard bilateral summations. Each discrepancy is accompanied by a compiling counterexample in `Papers/arxiv_2104_05303/Defs.lean`.

### 1. One-Sided Summation Range in Equation `(2.2)` (`\eqref{e0}`)

- **Source location**: `main.tex`, Section 2, lines 218–221 (`\eqref{e0}` in `arXiv:2104.05303v2`).
- **Source statement**:
  $$\phi(q) := f(q, q) = \sum_{n=0}^{\infty} q^{n^2} = (-q; q^2)_\infty^2 (q^2; q^2)_\infty = \frac{f_2^5}{f_1^2 f_4^2}.$$
- **Note**: Although $f(a, b)$ is defined as a bilateral sum over $n \in \mathbb{Z}$ in `\eqref{eq2}` (line 215), `\eqref{e0}` prints the lower limit $n = 0$ instead of $n = -\infty$, omitting the negative-index contributions $n < 0$ (where $(-n)^2 = n^2$ doubles every positive-degree coefficient).
- **Counterexample (`Papers/arxiv_2104_05303/Defs.lean`)**:
  - `oneSidedPhiSeries` formalizes $\sum_{n=0}^\infty X^{n^2}$ (`oneSidedPhiSeries_eq_tsum`).
  - `errata_eq_2_2_one_sided_ne` and `errata_eq_2_2_tsum_ne` prove in $\mathbb{Z}\llbracket X \rrbracket$ that
    `PowerSeries.coeff 1 (PowerSeries.ramanujanPhi ℤ) = 2` whereas
    `PowerSeries.coeff 1 (∑' n : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (n ^ 2)) = 1`, hence
    `PowerSeries.ramanujanPhi ℤ ≠ ∑' n : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (n ^ 2)`.
- **Amended formalization**: `ramanujanPhi_eq_ramanujanTheta` (`PowerSeries.ramanujanPhi R = ramanujanTheta X X`), `ramanujanPhi_eq_eulerProd`, and `PowerSeries.ramanujanPhi_eq_tsum` (`∑' n : ℤ, X ^ (n.natAbs ^ 2)`).

### 2. One-Sided Summation Range in Equation `(2.4)` (`\eqref{l2}`)

- **Source location**: `main.tex`, Section 2, lines 226–227 (`\eqref{l2}` in `arXiv:2104.05303v2`).
- **Source statement**:
  $$f(-q) := f(-q, -q^2) = \sum_{n=0}^{\infty} (-1)^n q^{n(3n-1)/2} = (q; q)_\infty = f_1.$$
- **Note**: Euler's pentagonal number theorem requires the bilateral sum over $n \in \mathbb{Z}$: restricting to $n \ge 0$ omits all negative-index generalized pentagonal exponents $n(3n-1)/2$ for $n < 0$ (namely $2, 7, 15, 26, \dots$). Consistent with this, "pentagonal number" in Theorem 1.1 (`\eqref{e2}`) and Theorem 1.7 (`\eqref{i5}`) refers to generalized pentagonal numbers $k(3k-1)/2$ for $k \in \mathbb{Z}$, not solely $k \in \mathbb{N}$.
- **Counterexample (`Papers/arxiv_2104_05303/Defs.lean`, `RemainingCongruences.lean`)**:
  - `oneSidedPentagonalSeries` formalizes $\sum_{n=0}^\infty (-1)^n X^{n(3n-1)/2}$ (`oneSidedPentagonalSeries_eq_tsum`).
  - `errata_eq_2_4_one_sided_ne` and `errata_eq_2_4_tsum_ne` prove in $\mathbb{Z}\llbracket X \rrbracket$ that
    `PowerSeries.coeff 2 (eulerProd ℤ 1) = -1` (from $k = -1$) whereas
    `PowerSeries.coeff 2 (∑' n : ℕ, (-1 : ℤ) ^ n • (PowerSeries.X : ℤ⟦X⟧) ^ (n * (3 * n - 1) / 2)) = 0`, hence
    `eulerProd ℤ 1 ≠ ∑' n : ℕ, (-1 : ℤ) ^ n • (PowerSeries.X : ℤ⟦X⟧) ^ (n * (3 * n - 1) / 2)`.
  - `two_mem_range_pentagonal_and_not_nat` and `thm9_generalized_pentagonal_witness` further verify that $n = 2 = \mathrm{pentagonal}(-1)$ is not of the form $k(3k-1)/2$ for any $k \in \mathbb{N}$, yet satisfies $a_{2,5}(4 \cdot 2) = a_{2,5}(8) = 1 \equiv 1 \pmod 2$ and $a_{4,9}(48 \cdot 2 + 1) \equiv 1 \pmod 2$.
- **Amended formalization**: `eulerProd_one_eq_ramanujanTheta`, `hasSum_eulerProd_one`, and `eulerProd_one_eq_tsum` (`eulerProd R 1 = ∑' n : ℤ, n.negOnePow • X ^ pentagonal n`), with `thm1_eq_e2` and `thm9_eq_i5` stated using `n ∈ Set.range pentagonal`.

## Source & Attribution

- **Title**: *Arithmetic Properties For $(r,s)$-Regular Partition Functions With Distinct Parts*
- **Author(s)**: Rinchin Drema, Nipen Saikia
- **Copyright**: Copyright © 2021 Rinchin Drema, Nipen Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.05303 (`arXiv:2104.05303v2`); *Rend. Mat. Appl. (7)*, Volume 43 (2022), 23–35
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2104.05303v2` (Drema–Saikia, *Arithmetic Properties For $(r,s)$-Regular Partition Functions With Distinct Parts*), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven hypotheses.

All combinatorial objects, generating series, $q$-series dissections, and congruence families are stated on canonical `Mathlib` and `PaperLib` carriers (`Nat.Partition`, `PowerSeries`, `PowerSeries.dissect`, `PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi`, `PowerSeries.pentagonalSeries`, `pentagonal`, `QAnalogue.jacobiTerm`, `legendreSym`, and `ZMod`) inside `namespace Papers.arxiv_2104_05303`.

### Formalization Notes

- **Generalized pentagonal numbers**: In Theorems 1.1 (`\eqref{e2}`) and 1.7 (`\eqref{i5}`), "pentagonal number" refers to the bilateral generalized pentagonal numbers $k(3k-1)/2$ for $k \in \mathbb{Z}$ (`Set.range pentagonal`), not solely $k \in \mathbb{N}$ (for instance, $n = 2 = (-1)(3(-1)-1)/2$ gives $a_{2,5}(8) = 1 \equiv 1 \pmod 2$ and $a_{4,9}(97) \equiv 1 \pmod 2$).
- **Section 2 summation limits**: Equations `\eqref{e0}` and `\eqref{l2}` in Section 2 print one-sided sums $\sum_{n=0}^\infty$ where bilateral sums $\sum_{n=-\infty}^\infty$ are required; see `## Formalization Notes` for verified counterexamples and bilateral formalizations.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2104_05303.lean](Papers/arxiv_2104_05303/) | Root module exporting all formalization leaves |
| [Defs.lean](Papers/arxiv_2104_05303/Defs.lean) | Dilated Euler products $f_k$, $b_\ell(n)$, $a_{r,s}(n)$ on `Nat.Partition`, generating function `\eqref{eq1}` and specializations, Ramanujan theta functions (`\eqref{eq2}`, `\eqref{e0}`, `\eqref{l1}`, `\eqref{l2}`, `\eqref{h20}`), Section 2 formalization notes counterexamples, `SeriesModEq`, Frobenius congruence `\eqref{y7}` |
| [Dissections.lean](Papers/arxiv_2104_05303/Dissections.lean) | Cui–Gu $p$-dissection of $f_1$ for primes $p \ge 5$ (Lemma 2.1, `\eqref{u10}`) and modular non-congruence of non-central exponents |
| [PrimeExtraction.lean](Papers/arxiv_2104_05303/PrimeExtraction.lean) | Quadratic index uniqueness and prime-dissection extraction for $f_u f_v$ when $\left(\frac{-uv}{p}\right) = -1$ |
| [QuintupleAndDissections.lean](Papers/arxiv_2104_05303/QuintupleAndDissections.lean) | Watson's quintuple product identity, Rogers–Ramanujan series $R(X)$, Ramanujan's $5$-dissection (`\eqref{g1}`) and $7$-dissection (`\eqref{u7}`) of $f_1$, and $5$-dissection of $f_4^3$ |
| [TwoDissections.lean](Papers/arxiv_2104_05303/TwoDissections.lean) | Shared power-series dissection infrastructure and $2$-dissections for $1/f_1^2$ (`\eqref{t1}`), $f_3^3/f_1$ (`\eqref{t5}`), and $f_9/f_1$ (`\eqref{t2}`) |
| [TwoDissectionsFiveSeven.lean](Papers/arxiv_2104_05303/TwoDissectionsFiveSeven.lean) | $2$-dissections for $f_1 f_7$ (`\eqref{t6}`), $f_5/f_1$ (`\eqref{t4}`), and $f_1 f_5^3$ (`\eqref{t3}`) |
| [TwoFive.lean](Papers/arxiv_2104_05303/TwoFive.lean) | Section 3 congruences modulo $2$ and $4$ for $a_{2,5}(n)$ (Theorems 1.1–1.3) and non-vacuity/concrete witnesses |
| [RemainingCongruences.lean](Papers/arxiv_2104_05303/RemainingCongruences.lean) | Sections 4–6 parity congruences for $a_{2,7}(n)$ (Theorem 1.4), $a_{4,5}(n)$ (Theorems 1.5–1.6), and $a_{4,9}(n)$ (Theorem 1.7), plus witnesses |

## Source-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Sec. 1, `\eqref{pngeni}`–`\eqref{9}` | Euler products $f_k$ and partition series $1/f_1$ | `eulerProd`, `partitionSeries_eq_ringInverse_eulerProd_one` | `Defs.lean` |
| Sec. 1, `\eqref{lregularintro}` | $\ell$-regular partitions $b_\ell(n)$ and series $f_\ell/f_1$ | `lRegularPartitions`, `lRegularCount`, `lRegularSeries_eq_eulerProd` | `Defs.lean` |
| Sec. 1, line 92 | Benchmark values $a_{2,5}(13) = 2$, $a_{2,5}(8) = 1$ | `regDistinctCount_two_five_thirteen`, `regDistinctCount_two_five_eight` | `Defs.lean` |
| Sec. 1, `\eqref{eq1}` | $(r,s)$-regular distinct partitions $a_{r,s}(n)$ and GF | `regDistinctPartitions`, `regDistinctCount`, `regDistinctSeries_eq_tprod_mul_inverse`, `regDistinctSeries_eq_eulerProd` | `Defs.lean` |
| Sec. 1, Theorem 1.1 (`\eqref{e1}`–`\eqref{e2}`) & Sec. 3 (`\eqref{j1}`–`\eqref{s3}`) | Parity of $a_{2,5}(4n+2)$ and $a_{2,5}(4n)$ | `regDistinctSeries_two_five_two_dissection`, `dissect_two_zero_regDistinctSeries_two_five_mod_two`, `thm1_eq_e1`, `thm1_eq_e2`, `thm1` | `TwoFive.lean` |
| Sec. 1, Theorem 1.2 (`\eqref{e8}`–`\eqref{e9b}`) & Sec. 3 (`\eqref{s4}`–`\eqref{yu1}`) | Infinite mod-$2$ families for $a_{2,5}(n)$ ($p > 5$, $\left(\frac{-10}{p}\right)=-1$) | `thm3_eq_e8`, `thm3_eq_s12`, `thm3_eq_e9`, `thm3_eq_e8a`, `thm3_eq_yu1`, `thm3_eq_e9b`, `thm3`, `thm3_nonvacuous_witness` | `TwoFive.lean` |
| Sec. 1, Theorem 1.3 (`\eqref{e10}`–`\eqref{e13}`) & Sec. 3 (`\eqref{s14}`–`\eqref{s19}`) | Infinite mod-$4$ families for $a_{2,5}(n)$ along powers of $5$ | `thm4_eq_e10`, `thm4_eq_e11`, `thm4_eq_e12`, `thm4_eq_e13`, `thm4`, `thm4_concrete_witness` | `TwoFive.lean` |
| Sec. 1, Theorem 1.4 (`\eqref{f1}`–`\eqref{f2a}`) & Sec. 4 (`\eqref{s20}`–`\eqref{jk1}`) | Infinite mod-$2$ families for $a_{2,7}(n)$ ($p > 7$, $\left(\frac{-14}{p}\right)=-1$) | `regDistinctSeries_two_seven_mod_two`, `thm5_eq_f1`, `thm5_eq_f2`, `thm5_eq_f1a`, `thm5_eq_f2a`, `thm5`, `thm5_nonvacuous_witness` | `RemainingCongruences.lean` |
| Sec. 1, Theorem 1.5 (`\eqref{c3}`–`\eqref{c4}`) & Sec. 5 (`\eqref{s29}`–`\eqref{s33}`) | Infinite $5$-adic mod-$2$ families for $a_{4,5}(n)$ | `regDistinctSeries_four_five_two_dissection`, `thm7_eq_c3`, `thm7_eq_c4`, `thm7` | `RemainingCongruences.lean` |
| Sec. 1, Theorem 1.6 (`\eqref{c1}`–`\eqref{c2}`) & Sec. 5 (`\eqref{s34}`–`\eqref{s35}`) | Infinite mod-$2$ families for $a_{4,5}(n)$ ($p > 5$, $\left(\frac{-5}{p}\right)=-1$) | `thm8_eq_c1`, `thm8_eq_c2`, `thm8`, `thm8_nonvacuous_witness` | `RemainingCongruences.lean` |
| Sec. 1, Theorem 1.7 (`\eqref{i1}`–`\eqref{i5}`) & Sec. 6 (`\eqref{s36}`–`\eqref{s45}`) | Arithmetic-progression and $4$-adic mod-$2$ congruences for $a_{4,9}(n)$ | `regDistinctSeries_four_nine_two_dissection`, `thm9_eq_i1`–`thm9_eq_i5`, `thm9`, `thm9_generalized_pentagonal_witness` | `RemainingCongruences.lean` |
| Sec. 2, `\eqref{eq2}`, `\eqref{e0}`, `\eqref{l1}`, `\eqref{l2}`, `\eqref{h20}` | General theta series $f(a,b)$, $\phi$, $\psi$, $f(-q)$, Jacobi triple product | `ramanujanTheta`, `ramanujanPhi_eq_eulerProd`, `ramanujanPsi_eq_eulerProd`, `eulerProd_one_eq_ramanujanTheta`, `ramanujanTheta_eq_tprod` | `Defs.lean` |
| Sec. 2, Lemma 2.1 (`\eqref{u10}`) | Cui–Gu $p$-dissection of $f_1$ for primes $p \ge 5$ | `pStar`, `cui_gu_exponent_not_modEq`, `eulerProd_one_eq_cui_gu_dissection` | `Dissections.lean` |
| Sec. 2, Lemma 2.2 (`\eqref{u7}`) | Ramanujan $7$-dissection of $f_1$ | `ramanujanA`, `ramanujanB`, `ramanujanC`, `eulerProd_one_eq_seven_dissection` | `QuintupleAndDissections.lean` |
| Sec. 2, Lemma 2.3 (`\eqref{g1}`) | Ramanujan $5$-dissection of $f_1$ via $R(q^5)$ | `rogersRamanujanR`, `eulerProd_one_eq_five_dissection`, `eulerProd_one_eq_five_dissection_mul` | `QuintupleAndDissections.lean` |
| Sec. 2, Lemma 2.4 (`\eqref{t1}`–`\eqref{t6}`) | $2$-dissections of $1/f_1^2$, $f_9/f_1$, $f_1 f_5^3$, $f_5/f_1$, $f_3^3/f_1$, $f_1 f_7$ | `two_dissection_inv_eulerProd_one_sq`, `two_dissection_eulerProd_nine_div_one`, `two_dissection_eulerProd_three_cube_div_one` (`TwoDissections.lean`); `two_dissection_eulerProd_one_mul_five_cube`, `two_dissection_eulerProd_five_div_one`, `two_dissection_eulerProd_one_mul_seven` (`TwoDissectionsFiveSeven.lean`) | `TwoDissections.lean`, `TwoDissectionsFiveSeven.lean` |
| Sec. 2, `\eqref{y7}` | Frobenius congruence $f_t^{2m} \equiv f_{2t}^m \pmod 2$ | `SeriesModEq`, `eulerProd_pow_two_mul_mod_two` | `Defs.lean` |

## Verification

All declarations build cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2104_05303'
```
