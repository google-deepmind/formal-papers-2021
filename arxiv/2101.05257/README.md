# Irrationality and Transcendence Criteria for Infinite Series (`arXiv:2101.05257`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Angeliki Koutsoukou-Argyraki, Wenda Li, and Lawrence C. Paulson,
*Irrationality and Transcendence Criteria for Infinite Series in Isabelle/HOL* (`arXiv:2101.05257v2`,
updated 2021-04-26; published in *Experimental Mathematics*, vol. 31, no. 2, 2022, pp. 401–412,
DOI `10.1080/10586458.2021.1980465`).

## Formalization Notes

Source checked: `main.tex` (Angeliki Koutsoukou-Argyraki, Wenda Li,
and Lawrence C. Paulson, *Irrationality and Transcendence Criteria for Infinite Series in
Isabelle/HOL*, `arXiv:2101.05257v2`, updated 2021-04-26).

1. **Section 3.2, Equation (1): Sign of $R_N$ in the necessity-direction proof sketch of
   Theorem 3.1.**

   In the discussion of the construction of $\{c_n\}$ for Theorem 3.1 (Erdős–Straus Theorem 2.1),
   the paper defines the remainder sequence $R_n$ satisfying
   $R_{n+1} = \alpha_n R_n - (B b_{n+1}) / \alpha_{n+1}$ (Equation (2)) and
   $c_n - (B b_n)/\alpha_n = R_n$, which corresponds to the tail
   $R_n = \bigl(\prod_{i < n} \alpha_i\bigr) B \sum_{k > n} b_k / \prod_{i \le k} \alpha_i$.
   Equation (1) states that $(B b_N)/\alpha_N - R_N$ is an integer, whereas
   the base-case identity from multiplying the rational series $A/B$ by $\prod_{i < N} \alpha_i$
   is $(B b_N)/\alpha_N + R_N \in \mathbb{Z}$, matching $c_N - (B b_N)/\alpha_N = R_N$ with
   $c_N \in \mathbb{Z}$.

   - **Formal counterexample (`Papers.arxiv_2101_05257.sign_erratum_witness` in
     `Papers/arxiv_2101_05257/ErdosStraus.lean`)**: Taking $\alpha_n = n + 3$, $b_n = n + 2$,
     $B = 1$, and $c_n = 1$ (which satisfies every hypothesis of `erdos_straus_thm_2_1`, including
     $\alpha_n > 0$, $\alpha_n > 1$ eventually, and $|b_n| / (\alpha_{n-1}\alpha_n) \to 0$, with
     $\sum_{n=0}^\infty (n + 2)/\prod_{i=0}^n (i + 3) = 1 \in \mathbb{Q}$ and
     $B b_n = c_n \alpha_n - c_{n+1}$ with $|c_{n+1}| = 1 < \alpha_n / 2$), for every $N \ge 2$
     the tail evaluates to $R_N = 1 / (N + 3)$ with $|R_N| < 1 / 4$, satisfying
     $c_N - (B b_N)/\alpha_N = R_N$ and $\alpha_N R_N - (B b_{N+1})/\alpha_{N+1} = R_{N+1}$, with
     $(B b_N)/\alpha_N + R_N = 1 \in \mathbb{Z}$ whereas
     $(B b_N)/\alpha_N - R_N = (N + 1)/(N + 3) \notin \mathbb{Z}$.
   - **Amended formalization (`Papers.arxiv_2101_05257.erdos_straus_thm_2_1`)**: Proved in full
     using $c_N = (\prod_{i < N} \alpha_i) A - Z_{\mathrm{pre}}$ so that
     $c_N = (B b_N)/\alpha_N + R_N$ (`hcN_eq`).

*(Note: Section 5.2.2 of the paper explicitly identifies an issue in the 2005 proof by Hančl and
Rucki rather than a formalization note in `arXiv:2101.05257` itself; this is formalized faithfully in
`Papers.arxiv_2101_05257.counterexA` and
`Papers.arxiv_2101_05257.not_forall_gt_one_eventually_ratio_counterexA` in
`Papers/arxiv_2101_05257/HanclRucki.lean`.)*

## Source & Attribution

- **Title**: *Irrationality and Transcendence Criteria for Infinite Series in Isabelle/HOL*
- **Author(s)**: Angeliki Koutsoukou-Argyraki, Wenda Li, Lawrence C. Paulson
- **Copyright**: Copyright © 2021 Angeliki Koutsoukou-Argyraki, Wenda Li, Lawrence C. Paulson
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05257 (`arXiv:2101.05257v2`, updated 2021-04-26); DOI:
  https://doi.org/10.1080/10586458.2021.1980465; *Experimental Mathematics* 31:2 (2022), 401–412
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical theorems, corollaries, asymptotic prerequisites,
counterexamples, and non-vacuity witnesses in Sections 3, 4, 5, and the Appendix of
`main.tex`, proved completely with zero `sorry`s in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, unlike the source
Isabelle/HOL formalization (which imported Roth's theorem as a locale assumption in Section 5),
Roth's theorem (`Papers.arxiv_2101_05257.roth_theorem_pair`) and all prime-number asymptotics
are proved unconditionally from `PaperLib` and `Mathlib` without custom axioms or
megatheorems. (Sections 1, 2, 6, and 7 are non-theorem expository narrative on Isabelle/HOL,
de Bruijn factors, and conclusions.)

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2101_05257.PrimeAsymptotics` | Section 3.2 | `tendsto_nth_prime_atTop`, `tendsto_nth_prime_div_mul_log`, `tendsto_nthPrimeOne_div_mul_log`, `tendsto_nth_prime_succ_div`, `eventually_nth_prime_double_sub_div_sqrt_lt`, `eventually_mul_log_add_one_lt_sqrt_div_four` |
| `Papers.arxiv_2101_05257.ErdosStraus` | Section 3 | `summable_div_prod_of_tendsto_zero`, `erdos_straus_thm_2_1`, `sign_erratum_witness`, `erdos_straus_cor_2_10`, `erdos_straus_thm_3_1`, `erdos_straus_thm_3_1_witness` |
| `Papers.arxiv_2101_05257.Hancl` | Section 4 & Appendix | `hancl_tprod_tail_lt_sup`, `summable_hancl_series`, `hancl_tail_tsum_le`, `hancl_thm_3`, `hancl_cor_2`, `hancl_cor_2_witness` |
| `Papers.arxiv_2101_05257.HanclRucki` | Section 5 | `roth_theorem_pair`, `summable_of_liminf_gt_one`, `hancl_rucki_thm_2_1`, `summable_of_rpow_step_ge_add_one`, `hancl_rucki_thm_2_2`, `counterexA`, `counterexA_transcendental`, `not_forall_gt_one_eventually_ratio_counterexA`, `hancl_rucki_thm_2_1_witness`, `hancl_rucki_thm_2_2_witness` |
| `Papers.arxiv_2101_05257` | Umbrella | Re-exports `PrimeAsymptotics`, `ErdosStraus`, `Hancl`, and `HanclRucki` |

## Main Results

1. **Erdős–Straus (1974) Irrationality Criteria (`ErdosStraus.lean`)**:
   - `erdos_straus_thm_2_1`: rationality characterization for $\sum b_n / \prod_{i=0}^n \alpha_i$
     under $|b_n| / (\alpha_{n-1}\alpha_n) \to 0$.
   - `erdos_straus_cor_2_10`: irrationality when $b_n > 0$, $\alpha_n \le \alpha_{n+1}$,
     $\lim (b_{n+1} - b_n)/\alpha_n \le 0$, and $\liminf \alpha_n/b_n = 0$.
   - `erdos_straus_thm_3_1`: irrationality of $\sum p_n / \prod_{i=0}^n \alpha_i$ for monotone
     $\alpha_n$ satisfying $p_n/\alpha_n^2 \to 0$ and $\liminf \alpha_n/p_n = 0$, derived from the
     Prime Number Theorem (`tendsto_nth_prime_div_mul_log`).
2. **Hančl (2002) Irrationality Criterion (`Hancl.lean`)**:
   - `hancl_thm_3`: irrationality of $\sum b_n / a_n$ for rapidly growing integer sequences
     satisfying $A / a_n^{1/2^n} > \prod_{j=n}^\infty d_j$ and $\lim_{n \to \infty} d_n^{2^n} / b_n = \infty$.
   - `hancl_cor_2`: explicit geometric specialization $d_n = 1 + (2/3)^n$, witnessed at $A = 2$
     by `hancl_cor_2_witness`.
3. **Hančl–Rucki (2005) Transcendence Criteria (`HanclRucki.lean`)**:
   - `roth_theorem_pair`: Roth's theorem proved unconditionally from `PaperLib`.
   - `hancl_rucki_thm_2_1` & `hancl_rucki_thm_2_2`: transcendence criteria under
     $\liminf (\alpha_{k+1}/\alpha_k)(b_k/b_{k+1}) > 1$ and the $1+\varepsilon$ root gap condition.
   - `counterexA` & `not_forall_gt_one_eventually_ratio_counterexA`: formalization of Section 5.2.2
     showing that the universal `∀ A > 1` intermediate ratio claim fails on `counterexA`, while
     `hancl_rucki_thm_2_1` still applies (`counterexA_transcendental`).

## Related formalizations

- **Companion Isabelle/AFP formalization (Angeliki Koutsoukou-Argyraki, Wenda Li, Lawrence C. Paulson)** ([https://isa-afp.org/entries/Grothendieck_Schemes.html](https://isa-afp.org/entries/Grothendieck_Schemes.html)) — Original Isabelle/AFP formalization referenced in arXiv:2101.05257; this Lean 4 package is an independent AI-generated formalization from the paper.
