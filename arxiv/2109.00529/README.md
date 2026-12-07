# Formalization of `arXiv:2109.00529v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. B. Paris, *The asymptotic expansion of the Bateman and Havelock
functions of large order and argument* (`arXiv:2109.00529v1`), carried out inside
`namespace Papers.arxiv_2109_00529` and exported by `Papers/arxiv_2109_00529.lean`.

## Verification Scope

All definitions, steepest-descent contour decompositions, Lagrange-inversion coefficient
recurrences and closed forms, all-orders asymptotic expansions (Theorems 1–7, Section 1 exact
identities, Section 6 Airy reductions, Appendix A fixed-order expansions, and Appendix B
steepest-descent path equations), and counterexample verifications for eight minor typographical
and prefactor discrepancies in `arXiv:2109.00529v1` (detailed in
[Formalization Notes](#formalization-notes)) are proved with zero `sorry`s strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms.

Section 5 of the paper consists solely of numerical illustration tables (Tables 1–3) comparing the
asymptotic expansions against floating-point evaluations and carries no additional formal theorem
obligations.

## Module Map

- `Papers/arxiv_2109_00529.lean`: Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2109_00529/Defs.lean`: Section 1 integrals `batemanK` ($k_\nu(x)$, Eq. 1.1) and
  `havelockH` ($h_\nu(x)$, Eq. 1.2), uniform bounds, symmetries, Bateman ODE solutions, Sections
  2–4 phase functions and saddle constants ($\phi, \psi, \psi_-, u_0, \Phi, \Psi, \beta, \Omega$),
  Appendix B steepest-descent path equations and vertical asymptotes (``, ``),
  and Section 6 uniform Airy variable $\zeta(a)$, exact $\mathrm{Ai}(0)$ evaluation, $\zeta(a)/(1-a)
  \to 1$ limit, and leading-term reductions to Theorems 1–3 (``).
- `Papers/arxiv_2109_00529/Coefficients.lean`: All-orders Lagrange-inversion coefficient sequences
  `coeffHavelockFixed` ($c_k(\nu)$, Appendix A), `coeffC` ($C_k(a)$, Eq. 3.2), `coeffB` ($B_k$,
  Eq. 2.11), and `coeffSaddleNorm` generating `coeffA` ($A_{2k}(a)$, Eq. 2.3), `coeffAhatEven`
  ($\hat{A}_{2k}(a)$, Eq. 2.8), and `coeffAhatOdd` ($\hat{A}_{2k+1}(a)$, Eq. 3.6), together with
  all displayed closed-form rational formulas and the Appendix A $c_7(\nu)$ erratum witness.
- `Papers/arxiv_2109_00529/ContourLemma.lean`: Holomorphy on the vertical strip
  $\lvert\Re u\rvert < \pi/2$, radial-primitive Cauchy contour telescoping, complex tangent and
  phase real/imaginary part formulas, and horizontal/vertical tail decay estimates.
- `Papers/arxiv_2109_00529/SaddleLaplace.lean`: Half-line gamma/Laplace moments, lower incomplete
  gamma tail bounds, Grönwall-type differential remainder bounds, and polynomial-saddle Laplace
  expansion lemmas.
- `Papers/arxiv_2109_00529/SaddlePolynomial.lean`: Polynomial Riccati ODE remainder bounds for the
  imaginary-axis (`coeffC`), coalesced double-saddle (`coeffB`), and quadratic-saddle
  (`coeffSaddleNorm`) Lagrange-inversion polynomials.
- `Papers/arxiv_2109_00529/SaddleContourBridge.lean`: Phase-replacement remainder bounds, unified
  imaginary-axis Laplace expansion (`integral_exp_tanh_sub_isBigO`), and the $a = 1$ coalesced
  double-saddle master expansion (`hasAllOrdersPoincareExpansion_integral_exp_batemanPsi_one`).
- `Papers/arxiv_2109_00529/SaddleQuadraticBridge.lean`: Quadratic-saddle master steepest-descent
  expansions for $0 < a < 1$ (`hasAllOrdersPoincareExpansion_saddle_lt_one`) and $a > 1$
  (`integral_exp_batemanPsi_gt_one_sub_isBigO`).
- `Papers/arxiv_2109_00529/BatemanLargeOrder.lean`: Section 2 **Theorem 1** ($a > 1$,
  `batemanK_large_order_gt_one_isBigO`), **Theorem 2** ($0 < a < 1$,
  `hasAllOrdersPoincareExpansion_batemanK_large_order_lt_one`,
  `hasAllOrdersPoincareExpansion_batemanK_large_order_lt_one_gamma`), and **Theorem 3** ($a = 1$,
  `hasAllOrdersPoincareExpansion_batemanK_equal_order`, `batemanK_equal_order_five_term_isBigO`,
  and erratum disproof `not_batemanK_equal_order_printed_49771_isBigO`).
- `Papers/arxiv_2109_00529/HavelockLargeOrder.lean`: Section 3 **Theorem 4** ($a > 1$,
  `havelockH_large_order_gt_one_isBigO`), **Theorem 5** ($0 < a < 1$,
  `hasAllOrdersPoincareExpansion_havelockH_saddle_lt_one`,
  `havelockH_large_order_lt_one_incompleteGamma_isBigO`,
  `hasAllOrdersPoincareExpansion_havelockH_large_order_lt_one`, and erratum disproof
  `not_havelockH_saddle_lt_one_printed_prefactor_isBigO`), **Theorem 6** ($a = 1$,
  `hasAllOrdersPoincareExpansion_havelockH_equal_order`, `havelockH_equal_order_eight_term_isBigO`,
  and erratum disproof `not_havelockH_equal_order_printed_two_div_35_isBigO`), and Section 1
  Eq. (1.7) / **Appendix A** fixed-order expansions of $h_\nu(\pm x)$
  (`hasAllOrdersPoincareExpansion_havelockH_fixed_order`,
  `hasAllOrdersPoincareExpansion_havelockH_fixed_order_neg`).
- `Papers/arxiv_2109_00529/NegativeIdentities.lean`: Finite-height rectangle contour identities for
  negative argument, exact $k_0(-x) = k_0(x) = e^{-x}$, repaired vanishing $k_{2n}(-x) = 0$
  ($n \ge 1$), repaired Eq. (1.4) Kummer $U$ identity (`batemanK_neg_eq_kummerU`), leading
  fixed-order asymptotic Eq. (1.6) (`tendsto_batemanK_neg_fixed_order_div`), and Section 1 erratum
  disproofs (`batemanK_zero_neg_ne_zero`, `batemanK_neg_ne_printed_kummerU_without_inv_pi`).
- `Papers/arxiv_2109_00529/NegativeArgument.lean`: Section 4 master vertical-saddle expansion
  (`hasAllOrdersPoincareExpansion_vertical_saddle`), **Theorem 7** for $k_\nu(-x)$ and $h_\nu(-x)$
  (`batemanK_neg_large_order_isBigO`, `hasAllOrdersPoincareExpansion_havelockH_neg_large_order`,
  `havelockH_neg_large_order_sub_imAxis_isBigO`), and Section 4 erratum disproofs
  (`not_batemanK_neg_large_order_printed_pos_a_isBigO`,
  `not_havelockH_neg_large_order_printed_k_exp_isBigO`).

## Source & Attribution

- **Title**: *The asymptotic expansion of the Bateman and Havelock functions of large order and argument*
- **Author(s)**: R B Paris
- **Copyright**: Copyright © 2021 R B Paris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00529 (`arXiv:2109.00529v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records minor typographical and prefactor discrepancies found in the compiled LaTeX
source `BatemanHavelockFns.tex` of R. B. Paris, *The asymptotic
expansion of the Bateman and Havelock functions of large order and argument*
(`arXiv:2109.00529v1`). Each item is minor and locally repairable: all seven main theorems and
companion expansions hold after the sharp repairs below, and every discrepancy is verified by a
public counterexample theorem proved under standard Lean axioms inside
`namespace Papers.arxiv_2109_00529`.

### 1. Missing factor `1 / \pi` in Eq. (1.4) and `n = 0` boundary in line 97

- **Location**: `BatemanHavelockFns.tex:95–97` (Eq. (1.4), ``, and the following sentence,
  `arXiv:2109.00529v1`; propagated to Eq. (1.6), ``, `BatemanHavelockFns.tex:102`).
- **Printed statement**:
  $k_\nu(-x) = e^{-x}\,\Gamma(\tfrac{1}{2}\nu)\,\sin(\tfrac{1}{2}\pi\nu)\,U(\tfrac{1}{2}\nu, 0, 2x)$
  for $x > 0$, followed by "$k_{2n}(-x) = 0$, $n = 0, 1, 2, \ldots$".
- **Discrepancy**:
  1. For $\nu > 0$ and $x > 0$, the exact contour-to-Laplace evaluation carries an overall factor
     of $1/\pi$:
     $k_\nu(-x) = \frac{1}{\pi} e^{-x}\,\Gamma(\tfrac{1}{2}\nu)\,\sin(\tfrac{1}{2}\pi\nu)\,U(\tfrac{1}{2}\nu, 0, 2x)$,
     which also carries over to the leading fixed-order expansion Eq. (1.6) (``).
  2. At $n = 0$ ($\nu = 0$), the integral yields $k_0(-x) = k_0(x) = e^{-x} > 0$, so
     $k_{2n}(-x) = 0$ holds for positive integers $n \ge 1$ rather than $n = 0$.
- **Formal counterexamples**:
  - `Papers.arxiv_2109_00529.batemanK_neg_ne_printed_kummerU_without_inv_pi` (all $\nu > 0, x > 0$
    with $\sin(\pi\nu/2) \ne 0$) and concrete witness
    `Papers.arxiv_2109_00529.batemanK_neg_ne_printed_kummerU_witness` at $\nu = 1, x = 1$.
  - `Papers.arxiv_2109_00529.batemanK_zero_neg_ne_zero` ($k_0(-x) \ne 0$ for all $x > 0$).
- **Repaired theorems**:
  - `Papers.arxiv_2109_00529.batemanK_neg_eq_kummerU` (with factor $1/\pi$),
  - `Papers.arxiv_2109_00529.batemanK_zero_neg_eq_exp_neg` ($k_0(-x) = e^{-x}$),
  - `Papers.arxiv_2109_00529.batemanK_two_mul_nat_neg_eq_zero` ($k_{2n}(-x) = 0$ for $n \ge 1$),
  - `Papers.arxiv_2109_00529.tendsto_batemanK_neg_fixed_order_div` (leading order of Eq. (1.6)
    with factor $1/\pi$).

### 2. Typographical numerator `49771` vs. `49711` in Theorem 3, Eq. (2.14)

- **Location**: `BatemanHavelockFns.tex:264` (Theorem 3, Eq. (2.14), ``,
  `arXiv:2109.00529v1`).
- **Printed statement**: The $\nu^{-4}$ term inside the braces of Eq. (2.14) is printed as
  $-\frac{49771}{11790625\,\nu^4}\Gamma(\tfrac{13}{3})$.
- **Discrepancy**: Eq. (2.11) (``, `BatemanHavelockFns.tex:245`) and the corresponding
  term of Theorem 6 Eq. (3.10) (`BatemanHavelockFns.tex:409`) both have the exact numerator
  $49711$, giving $B_6 = -\frac{49711\mu}{11790625}$. Using `49771` leaves an uncancelled
  $O(\nu^{-13/3})$ error and fails to satisfy the $O(\nu^{-17/3})$ remainder bound.
- **Formal counterexample**:
  `Papers.arxiv_2109_00529.not_batemanK_equal_order_printed_49771_isBigO`.
- **Repaired theorem**:
  `Papers.arxiv_2109_00529.batemanK_equal_order_five_term_isBigO` (together with the all-orders
  expansion `Papers.arxiv_2109_00529.hasAllOrdersPoincareExpansion_batemanK_equal_order`).

### 3. Prefactor and exponent in the odd-order saddle series of Theorem 5, Eqs. (3.7)–(3.8)

- **Location**: `BatemanHavelockFns.tex:375, 386–395` (Section 3.2, Eqs. (3.7)–(3.8),
  `` and ``, `arXiv:2109.00529v1`).
- **Printed statement**: The odd-order half-saddle contribution is written in Eq. (3.7) and
  Theorem 5 Eq. (3.8) as
  $\frac{(1-a)^{-1/4}}{\pi\sqrt{ax}}\,e^{-x\Psi(a)} \sum_{k=0}^\infty \frac{(-1)^k k!\,\hat{A}_{2k+1}(a)}{x^k}$.
- **Discrepancy**: With the normalization of the explicit odd coefficients $\hat{A}_{2k+1}(a)$
  displayed in Eq. (3.6) (``, `BatemanHavelockFns.tex:377–383`), e.g.
  $\hat{A}_1(a) = \frac{3a-2}{3a(1-a)}$, the odd-power series of $\frac{du}{dw}$ carries no outer
  factor $(1-a)^{-1/4}/\sqrt{a}$, and the Gaussian moment
  $\int_0^\infty e^{-xw^2} w^{2k+1}\,dw = \frac{k!}{2 x^{k+1}}$ contributes $x^{-(k+1)}$ rather than
  $x^{-(k + 1/2)}$. Thus the true exponentially small saddle expansion is
  $\frac{1}{\pi} e^{-x\Psi(a)} \sum_{k=0}^\infty \frac{(-1)^k k!\,\hat{A}_{2k+1}(a)}{x^{k+1}}$.
- **Formal counterexample**:
  `Papers.arxiv_2109_00529.not_havelockH_saddle_lt_one_printed_prefactor_isBigO` (at $a = 1/2$).
- **Repaired theorems**:
  `Papers.arxiv_2109_00529.hasAllOrdersPoincareExpansion_havelockH_saddle_lt_one`,
  `Papers.arxiv_2109_00529.havelockH_large_order_lt_one_incompleteGamma_isBigO`, and
  `Papers.arxiv_2109_00529.hasAllOrdersPoincareExpansion_havelockH_large_order_lt_one`.

### 4. Typographical denominator `2 / 35` vs. `2 / 25` in Theorem 6, Eq. (3.10)

- **Location**: `BatemanHavelockFns.tex:409` (Theorem 6, Eq. (3.10), ``,
  `arXiv:2109.00529v1`).
- **Printed statement**: The $\nu^{-2}$ term inside the first pair of braces of Eq. (3.10) is
  printed as $+\frac{2}{35\nu^2}\Gamma(\tfrac{7}{3})$ (and the leading outer factor prints
  $x^{1/3}$ in place of $\nu^{1/3}$).
- **Discrepancy**: From Eq. (2.11) (``), $B_3 = \frac{2\mu}{25}$, so the coefficient
  of $\Gamma(\tfrac{7}{3})\nu^{-7/3}$ is $\frac{2}{25}$, not $\frac{2}{35}$. Using `2 / 35` leaves
  an uncancelled $O(\nu^{-7/3})$ error and fails to satisfy the $O(\nu^{-17/3})$ remainder bound.
- **Formal counterexample**:
  `Papers.arxiv_2109_00529.not_havelockH_equal_order_printed_two_div_35_isBigO`.
- **Repaired theorem**:
  `Papers.arxiv_2109_00529.havelockH_equal_order_eight_term_isBigO` (together with the
  all-orders expansion `Papers.arxiv_2109_00529.hasAllOrdersPoincareExpansion_havelockH_equal_order`).

### 5. Missing minus sign in `\hat{A}_{2k}(a)` in Theorem 7, Eqs. (4.5)–(4.6)

- **Location**: `BatemanHavelockFns.tex:474, 479` (Theorem 7, Eqs. (4.5)–(4.6), `` and
  ``, `arXiv:2109.00529v1`).
- **Printed statement**: Both Eqs. (4.5) and (4.6) print $\hat{A}_{2k}(a)$ in the vertical-saddle
  series for $k_\nu(-x)$ and $h_\nu(-x)$.
- **Discrepancy**: As correctly derived in Eq. (4.1) (``, `BatemanHavelockFns.tex:443,
  448`), the vertical-saddle coefficients are $\hat{A}_{2k}(-a)$ (which is smooth for all
  $a > 0$, whereas $\hat{A}_{2k}(a)$ is singular at $a = 1$ and disagrees with $\hat{A}_{2k}(-a)$
  even for $0 < a < 1$).
- **Formal counterexamples**:
  - `Papers.arxiv_2109_00529.coeffAhatEven_neg_one_ne_coeffAhatEven_one` ($a = 1$),
  - `Papers.arxiv_2109_00529.coeffAhatEven_neg_half_ne_coeffAhatEven_half` ($a = 1/2$),
  - `Papers.arxiv_2109_00529.not_batemanK_neg_large_order_printed_pos_a_isBigO` ($a = 1/2$,
    $N = 2$ remainder failure).
- **Repaired theorems**:
  `Papers.arxiv_2109_00529.batemanK_neg_large_order_isBigO` and
  `Papers.arxiv_2109_00529.havelockH_neg_large_order_sub_imAxis_isBigO`.

### 6. Typographical exponent `x^k (1+a)^k` vs. `x^{2k} (1+a)^{2k}` in Theorem 7, Eq. (4.6)

- **Location**: `BatemanHavelockFns.tex:480` (Theorem 7, Eq. (4.6), ``,
  `arXiv:2109.00529v1`).
- **Printed statement**: The imaginary-axis series of Eq. (4.6) is printed as
  $-\frac{2}{\pi x(1+a)} \sum_{k=0}^\infty \frac{(2k)!\,C_k(-a)}{x^k (1+a)^k}$.
- **Discrepancy**: As correctly derived in Eq. (4.4) (``, `BatemanHavelockFns.tex:467`)
  with $\lambda = x(1+a)$, the denominator in the $k$-th term is $\lambda^{2k+1} =
  x^{2k+1}(1+a)^{2k+1}$ rather than $x^{k+1}(1+a)^{k+1}$. Using $(x(1+a))^{k+1}$ introduces a
  spurious $O(x^{-2})$ term at $k = 1$ and fails the $O(x^{-3})$ remainder bound.
- **Formal counterexample**:
  `Papers.arxiv_2109_00529.not_havelockH_neg_large_order_printed_k_exp_isBigO` ($a = 1, N = 2$).
- **Repaired theorem**:
  `Papers.arxiv_2109_00529.hasAllOrdersPoincareExpansion_havelockH_neg_large_order`.

### 7. Missing square exponent in `c_7(\nu)` in Appendix A

- **Location**: `BatemanHavelockFns.tex:655` (Appendix A, `arXiv:2109.00529v1`).
- **Printed statement**: $c_7(\nu) = \nu(8448 + 2464\nu + 112\nu^4 + \nu^6)$.
- **Discrepancy**: From the generating function $\frac{e^{\nu\,\mathrm{artanh}\,w}}{1-w^2} =
  \sum_{k=0}^\infty \frac{c_k(\nu)}{k!} w^k$ (recurrence
  $c_{k+2}(\nu) = \nu c_{k+1}(\nu) + (k+1)(k+2) c_k(\nu)$), $c_7(\nu)$ is an odd polynomial in
  $\nu$: $c_7(\nu) = \nu(8448 + 2464\nu^2 + 112\nu^4 + \nu^6)$. (In addition, line 640 ``
  prints $+$ instead of $-$ between the two exponentials for $h_\nu(x)$, though the sign in
  Section 3 line 277 and the subsequent proof in Appendix A are consistent.)
- **Formal counterexample**:
  `Papers.arxiv_2109_00529.coeffHavelockFixed_seven_erratum_witness` ($c_7(2) = 40320 \ne 30464$).
- **Repaired theorem**:
  `Papers.arxiv_2109_00529.coeffHavelockFixed_seven` (together with
  `Papers.arxiv_2109_00529.hasAllOrdersPoincareExpansion_havelockH_fixed_order` and
  `Papers.arxiv_2109_00529.hasAllOrdersPoincareExpansion_havelockH_fixed_order_neg`).

### 8. Sign flip in the definition of `c` in Appendix B

- **Location**: `BatemanHavelockFns.tex:682` (Appendix B, `arXiv:2109.00529v1`).
- **Printed statement**: $c = \sqrt{a-1} - a\arctan\sqrt{a-1} > 0$ for $a > 1$ (and line 690
  writes "$\eta = 1$" for the limiting asymptote $\tanh\eta = \pm 1$, i.e. $\eta \to \pm\infty$).
- **Discrepancy**: For every $a > 1$, $\sqrt{a-1} - a\arctan\sqrt{a-1} < 0$; the positive constant
  consistent with Section 2.1 (`BatemanHavelockFns.tex:143`), $\Im\psi(u_0) = -c$, and Eq. (B.1)
  (``) is $c(a) = a\arctan\sqrt{a-1} - \sqrt{a-1} > 0$.
- **Formal counterexample**:
  `Papers.arxiv_2109_00529.saddlePhi0_neg` ($\sqrt{a-1} - a\arctan\sqrt{a-1} < 0$ for all
  $a > 1$).
- **Repaired theorems**:
  `Papers.arxiv_2109_00529.steepestAsymptoteC_pos`,
  `Papers.arxiv_2109_00529.steepestPath_im_eq_iff_tanh_sq`, and
  `Papers.arxiv_2109_00529.steepestPathRhsSq_eq_one_iff`.
