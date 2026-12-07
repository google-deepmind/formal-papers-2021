# Formalization of `arXiv:2104.11701`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a question of Luca and Schinzel over Segal-Piatetski-Shapiro sequences*
- **Author(s)**: Jean-Marc Deshouillers, Mehdi Hassani, Mohammad Nasiri-Zare
- **Copyright**: Copyright © 2022 Jean-Marc Deshouillers, Mehdi Hassani, Mohammad Nasiri-Zare (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11701 (`arXiv:2104.11701v2`); DOI: https://doi.org/10.1007/s11139-022-00684-z; The Ramanujan Journal (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) all mathematical definitions, intermediate lemmas, propositions, and theorems of `arXiv:2104.11701` (`main.tex`), including:

1. **Taylor expansion, large-prime Mertens tail, and fractional-part preliminaries** (`Papers/arxiv_2104_11701/TaylorFloor.lean`):
   - Truncated Taylor expansion of $(m + h)^c$ with sharp remainder bounds $0 \le r_c(m, h) \le \gamma_c(\lfloor c \rfloor + 1) h^{\lfloor c \rfloor + 1} m^{\{c\} - 1} \le h^{\lfloor c \rfloor + 1} m^{\{c\} - 1}$ (Equation (2)).
   - Asymptotic lower bound $\prod_{p \mid n,\, p \ge (\log n)^\alpha} (1 - 1 / p) \ge C$ for every $\alpha > 0$ and $C \in (0, \min(\alpha, 1))$ (Lemma 4).
   - Elementary integral and fractional part identities (Equations (9)–(11) and Lemma 5) and modulo-$1$ density criteria in `UnitAddCircle`.
2. **Erdős–Turán–Koksma–Szüsz inequality, higher-derivative van der Corput bound, and fractional-power exponential sums** (`Papers/arxiv_2104_11701/TrigSum.lean`, building on `PaperLib.NumberTheory.Discrepancy.ErdosTuranKoksma` and `PaperLib.NumberTheory.ExponentialSum.HigherDeriv`):
   - Normalized extreme $L_\infty$ box discrepancy $D_N(X)$ (Equation (3)) and the multidimensional Erdős–Turán–Koksma–Szüsz inequality (Lemma 1).
   - Uniform higher-derivative van der Corput bound on dyadic intervals $(N, 2N]$ (Lemma 3).
   - Uniform exponential sum estimate $\bigl|\sum_{n = N + 1}^{2N} \mathrm{e}(\sum_{\ell=0}^{\lfloor c \rfloor} a_\ell n^{c - \ell})\bigr| \le B N^{1 - \theta(c)}$ with $\theta(c) = 2^{-(c+2)}\|c\|$ (Lemma 2).
3. **Modulo-$1$ density for polynomial totient sums** (`Papers/arxiv_2104_11701/PolynomialDensity.lean`):
   - Theorem 1: for every nonconstant polynomial $G \in \mathbb{Z}[X]$ taking positive values at positive integers, $\bigl(\sum_{m \le n} \varphi(G(m)) / G(m)\bigr)_{n \ge 1}$ is dense modulo $1$.
4. **Local linear approximation of $\lfloor (m + h)^c \rfloor$ modulo $R$** (`Papers/arxiv_2104_11701/LinearApprox.lean`):
   - Fractional-part congruence criterion (Lemma 6), normalized box discrepancy decay $D_N(X) = o_c(R^{-(c+1)})$ (Lemma 7), Theorem 3 (Equation (1)) establishing $\lfloor (m + h)^c \rfloor \equiv r + h \pmod{R}$ for all $1 \le h \le H$ with $1 \le m \le R^{\beta(c)}$ ($\beta(c) = 2^{c+2}(c+2)^2 / \|c\|$), and the consecutive residue block $(1, 2, \dots, H)$ corollary.
5. **Main density theorem over Segal–Piatetski-Shapiro sequences** (`Papers/arxiv_2104_11701/MainTheorem.lean`):
   - Fundamental totient-ratio block inequality (Equations (13) and (14)) and Theorem 2: for every real $c > 1$, $\bigl(\sum_{m \le n} \varphi(\lfloor m^c \rfloor) / \lfloor m^c \rfloor\bigr)_{n \ge 1}$ is dense modulo $1$.

## Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Equation (2)) | `Papers/arxiv_2104_11701/TaylorFloor.lean` | `gammaCoeff`, `taylorRem`, `add_rpow_eq_sum_gammaCoeff_add_taylorRem`, `taylorRem_bounds` |
| Section 2.4 (Lemma 4) | `Papers/arxiv_2104_11701/TaylorFloor.lean` | `exists_prod_primeFactors_ge_log_rpow_ge` |
| Section 2.5 (Equations (9)–(11), Lemma 5) | `Papers/arxiv_2104_11701/TaylorFloor.lean` | `natCast_mul_floor_le_floor_mul`, `fract_natCast_mul_le`, `floor_sum_eq_sum_floor_of_sum_fract_lt_one`, `floor_natCast_mul_eq_of_mul_fract_lt_one`, `floor_modEq_and_fract_lt_of_fract_div_mem_Ico` |
| Section 2.2 (Equation (3), Lemma 1) | `Papers/arxiv_2104_11701/TrigSum.lean` | `boxDiscrepancy`, `boxDiscrepancy_eq_sSup`, `boxDiscrepancy_le_etks` |
| Section 2.3 (Lemma 3, Lemma 2) | `Papers/arxiv_2104_11701/TrigSum.lean` | `exists_const_vanDerCorput_dyadic`, `trigSavingExp`, `exists_trigSum_rpow_tuple_le` |
| Section 1, Theorem 1 | `Papers/arxiv_2104_11701/PolynomialDensity.lean` | `polyRootPrimes`, `exists_finset_polyRootPrimes_prod_lt`, `exists_block_totient_div_eval_poly`, `dense_addCircle_sum_totient_div_eval_poly` |
| Section 3 (Lemma 6, Lemma 7, Theorem 3) | `Papers/arxiv_2104_11701/LinearApprox.lean` | `linApproxExp`, `floor_add_natCast_rpow_modEq_of_fract_bounds`, `boxDiscrepancy_linApproxTuple_le`, `isLittleO_boxDiscrepancy_linApproxTuple`, `exists_le_rpow_forall_Icc_floor_add_rpow_modEq`, `exists_le_rpow_forall_Icc_floor_add_rpow_modEq_self` |
| Section 4 (Equations (13)–(14), Theorem 2) | `Papers/arxiv_2104_11701/MainTheorem.lean` | `exists_block_totient_div_floor_rpow`, `dense_addCircle_sum_totient_div_floor_rpow`, `subset_closure_fract_sum_totient_div_floor_rpow`, `exists_ge_one_abs_fract_sum_totient_div_floor_rpow_sub_lt` |

## Formalization Notes

- **Lemma 3 (van der Corput bound, Equation (6))**: In the source manuscript, the left-hand side of Equation (6) omits the modulus bars around the complex exponential sum $\sum_{n=N+1}^{2N} \mathrm{e}(f(n))$. Since the right-hand side is real and nonnegative, the formalization (`exists_const_vanDerCorput_dyadic`) bounds the norm `‖∑ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp (f n)‖` under the standard hypothesis $f \in C^{q+2}([N, 2N])$.
- **Lemma 7 (Discrepancy decay, Equation (12))**: The source manuscript writes $D_N(X) = o_{c,H}(R^{c+1})$ with a missing minus sign in the exponent; the subsequent step in Subsection 3.3 requires $D_N(X) = o_c(R^{-(c+1)})$ to compare against the box volume $\lambda(I) \gg_{c,H} R^{-(\lfloor c \rfloor + 1)}$. In `LinearApprox.lean`, `boxDiscrepancy_linApproxTuple_le` proves the stronger explicit bound $O_c(R^{-(c+2)})$ (independent of $H$), and `isLittleO_boxDiscrepancy_linApproxTuple` derives $D_N(X) = o_c(R^{-(c+1)})$.
- **Standing conventions made explicit**: Following the standing non-integer convention declared in Section 1 of the paper, `exists_le_rpow_forall_Icc_floor_add_rpow_modEq` (Theorem 3), `exists_trigSum_rpow_tuple_le` (Lemma 2), and `isLittleO_boxDiscrepancy_linApproxTuple` (Lemma 7) include the explicit hypothesis `∀ k : ℕ, c ≠ (k : ℝ)`. Positive-integer hypotheses (`1 ≤ H`, `1 ≤ R`, `r < R`, `1 ≤ m` in Lemma 6 `floor_add_natCast_rpow_modEq_of_fract_bounds`, and `1 ≤ N` in Lemma 1 `boxDiscrepancy_le_etks`) are likewise stated explicitly.
