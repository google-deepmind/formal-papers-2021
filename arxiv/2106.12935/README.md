# $(p, q)$-Analogues of the Generalized Touchard Polynomials and Stirling Numbers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lahcen Oussi, *$(p, q)$-analogues of the generalized Touchard polynomials and Stirling numbers* (`arXiv:2106.12935`, `arXiv:2106.12935v2`, `main.tex`).

## Source & Attribution

- **Title**: *$(p, q)$-analogues of the generalized Touchard polynomials and Stirling numbers*
- **Author(s)**: Lahcen Oussi
- **Copyright**: Copyright © 2021 Lahcen Oussi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12935 (`arXiv:2106.12935`, `arXiv:2106.12935v2`, 2021-06-24); DOI: https://doi.org/10.1016/j.indag.2021.12.009
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2106_12935/*.lean` and their imported `PaperLib` prerequisites are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or external assumptions.

The formalization covers every mathematical definition, proposition, theorem, corollary, example, and specialization in Sections 2 and 3 of `main.tex`:

- **Sections 1 & 4** are introductory survey and concluding remarks/open questions (historical Spivey specializations Eqs. (7) and (13) are proved in Remark 3.19 via `genPqSpivey_order_one` and `genPqSpivey_one_left`, and the classical Dobiński formula of Remark 3.21 is proved unconditionally in `bellPoly_eq_classical_dobinski`).
- **Domain conventions**: Analytic identities involving real-exponent powers $X^m$ and the $(p, q)$-derivative $D_{p,q}$ are stated on the positive half-line $x > 0$ (or `{x : ℝ // 0 < x} → ℂ`) where $x^m$ and $(p - q)x$ are well-behaved, and identities involving the twin $(p, q)$-exponential series $e_{p,q}(x)$ and $E_{p,q}(-p^n x)$ carry the exact convergence bounds required for Cauchy reciprocity $e_{p,q}(x) E_{p,q}(-x) = 1$. The polynomial generalized Spivey identity (`tildeGenPqBellPolyTwoBaseReal_add_deg` and `genPqSpivey`) is proved for all $x \in \mathbb{R}$, $p, q > 0$ ($p \neq q$), $m \neq 0$, and $n, l \in \mathbb{N}$ without any convergence restriction.
- **Discrepancies**: Five mathematical discrepancies in the compiled preprint—concerning single-base vs. two-base Stirling/Bell parameters (and the single-base operator associativity obstruction), Examples 3.10, Proposition 3.14, Lemma 3.17's proof formula, and Lemma 3.18 / Theorem 3.16 / Proposition 3.20 / Remark 3.21—are documented with compiling counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2106_12935`)

- [`GeneralizedStirling.lean`](Papers/arxiv_2106_12935/GeneralizedStirling.lean): Section 2 Proposition 2.1 (`pqStirlingSecond`, `pqBellNumber`, `coordMul_pqDeriv_iter_of_ne_zero`) and Section 3.1 (`comm_pow_of_pqWeyl`, `cor_pqDeriv_coordMul_pow`, `genPqStirlingTwoBase`, `genPqStirling`, `genPqBellPoly`, `genPqBellNumber`, Examples 3.4, Theorem 3.5 `genPqStirling_succ_of_pos`, Corollary 3.6 `genPqStirling_eq_pow_mul_one`, Remark 3.7 `genPqStirlingReal_zero_one`, two-base normal ordering `mul_pow_of_pqWeyl_twoBase` / `posDeformedPqDerivEnd_normal_order`, normal-ordering uniqueness `genPqStirlingTwoBase_unique_of_pos`, and the single-base associativity obstruction `assoc_obstruction_single_p` / `no_single_base_posEnd`).
- [`TouchardPolynomials.lean`](Papers/arxiv_2106_12935/TouchardPolynomials.lean): Section 3.2 Definition 3.8 through Remark 3.15 (`rpowMulPqDeriv`, `pqTouchard`, `pqTouchard_one_left`, `pqTouchard_order_zero`, `pqTouchard_order_one`, `pqTouchard_order_one_Icc`, `pqDeriv_rpowMul_eq`, `rpowMulPqDeriv_iter_apply`, `genPqStirlingTwoBaseReal_eq_single_le_two`, `pqTouchard_eq_rpow_mul_tildeGenPqBellPoly`, `pqTouchard_succ`, `pqTouchard_succ_one_left`, plus compiling counterexamples for Discrepancies 1–3).
- [`SpiveyAndDobinski.lean`](Papers/arxiv_2106_12935/SpiveyAndDobinski.lean): Section 3.2 Theorem 3.16 through Remark 3.21 (`spiveyParam`, Lemma 3.17 `rpowMulPqDeriv_iter_comp_rpowMul` and `rpowMulPqDeriv_iter_comp_rpowMul_eq_sum`, repaired Lemma 3.18 `pqTouchard_add_deg`, polynomial Spivey identity `tildeGenPqBellPolyTwoBaseReal_add_deg`, repaired Theorem 3.16 `genPqSpivey` and `genPqSpivey_choose_sub`, Remark 3.19 `genPqSpivey_order_one` and `genPqSpivey_one_left`, repaired Proposition 3.20 `tildeGenPqBellPolyTwoBaseReal_eq_dobinski` and `tildeGenPqBellNumberTwoBaseReal_eq_dobinski`, Remark 3.21 `tildePqBellPoly_eq_dobinski` and `bellPoly_eq_classical_dobinski`, joint non-vacuity check `joint_nonvacuity_spivey_dobinski`, plus compiling counterexamples for Discrepancies 4–5).

### Upstream `PaperLib` Dependencies

- `PaperLib.Analysis.QCalculus.TwinNumber`: twin-basic $(p, q)$-numbers `pqInt`, factorials `pqFactorial`, Gaussian binomials `pqBinom`, and real-exponent `[x]_{p,q}` (`pqNumber`).
- `PaperLib.Analysis.QCalculus.BenaoumBinomial`: Benaoum $(q, h)$-binomials `qhBinom`, twin-basic `pqhBinom`, noncommutative $(q, h)$-binomial theorems (`add_pow_of_qcomm_sq`, `add_pow_of_pqcomm_sq`), and $(p, q, h)$-reduction formulas.
- `PaperLib.Analysis.QCalculus.PostQuantumDeriv`: Fibonacci scaling `fibScale`, coordinate and real-power multiplication `coordMul` / `rpowMul`, $(p, q)$-derivative `pqDeriv`, Leibniz formula, and Weyl--Fibonacci commutation laws.
- `PaperLib.Analysis.QCalculus.PostQuantumExp`: twin $(p, q)$-exponential series `pqExpLittle` / `pqExpBig`, exact convergence disks, Cauchy reciprocity `pqExpBig_neg_mul_pqExpLittle`, and iterated differentiation `pqDeriv_iter_pqExpLittle`.
- `PaperLib.Combinatorics.Enumerative.QStirling`: single-base $q$-Stirling numbers `QAnalogue.qStirlingSecond`.

## Formalization Notes

This note documents five mathematical discrepancies identified while formalizing Lahcen Oussi, *$(p, q)$-analogues of the generalized Touchard polynomials and Stirling numbers* (`arXiv:2106.12935`, `arXiv:2106.12935v2`, `main.tex`). Each item cites the compiled source location, states the mathematical difference, and points to a compiling counterexample and verified repair in `Papers/arxiv_2106_12935/`.

---

### 1. Single-Base vs. Two-Base Generalized Stirling Parameters & Operator Associativity Obstruction

- **Compiled locations (`arXiv:2106.12935v2`)**:
  - Section 3.1 Eqs. (33)–(35) (`main.tex:327–329`), Definition 3.3 (Eq. (39), `main.tex:358–363`), Theorem 3.5 proof (`main.tex:402–409`).
  - Section 3.2 Proposition 3.11 (Eq. (46), `main.tex:466–492`), Theorem 3.13 (Eq. (47), `main.tex:496–513`), Lemma 3.18 (`main.tex:627–678`), Theorem 3.16 (`main.tex:539–548`), and Proposition 3.20 (Eqs. (54)–(55), `main.tex:696–714`).
- **Nature of the discrepancy**:
  1. In Section 3.1 (`main.tex:327–329`), the paper posits operators $U, V, W_p$ satisfying $U V - q V U = h V^s W_p$, $W_p V = p V W_p$, and $U W_p = p W_p U$. On any associative algebra where $W_p V^s = p^s V^s W_p$ (including multiplication $V^\alpha f(x) = x^\alpha f(x)$ and Fibonacci dilation $W_p f(x) = f(px)$ on $(0, \infty)$), comparing $(U W_p) V^1$ with $U (W_p V^1)$ yields $p(p^s - 1) h V^s W_p^2 = 0$, so no non-degenerate $(X, N_p)$-realization satisfies $U W_p = p W_p U$ when $p \neq 1$, $s \neq 0$, and $h \neq 0$. Instead, $U = h X^s D_{p,q}$ satisfies $U W_p = p^{1-s} W_p U$, producing the two-base generalized Stirling numbers $\mathfrak{S}_{s; h}(n, k \mid p^{1-s}, p, q)$.
  2. In Proposition 3.11 (`main.tex:486–491`), substituting $U = D_{p,q}$, $V = X^m$, $W_p = N_p$, and $s = (m-1)/m$ yields $D_{p,q} X^{m\alpha} - (q^m)^\alpha X^{m\alpha} D_{p,q} = [m]_{p,q} [\alpha]_{p^m, q^m} (X^m)^{s+\alpha-1} N_p$ and $D_{p,q} N_p = p N_p D_{p,q}$. Here the $(p,q)$-number in the commutator carries base $(p^m, q^m)$ rather than $(p, q^m)$, whereas $N_p$-commutation carries base $p = (p^m)^{1-s}$. Consequently, Proposition 3.11 Eq. (46), Theorem 3.13 Eq. (47), Lemma 3.18, Theorem 3.16, and Proposition 3.20 hold with the two-base coefficients $\mathfrak{S}_{\frac{m-1}{m}; [m]_{p,q}}(n, k \mid p, p^m, q^m)$ (and $\tilde{\mathfrak{S}}$, $\tilde{\mathfrak{B}}$) rather than single-base $(p, q^m)$ once $n \ge 3$, $p \neq 1$, and $m \neq 0, 1$ (for $n \le 2$ they coincide: `genPqStirlingTwoBaseReal_eq_single_le_two`).
- **Compiling obstructions & counterexamples**:
  - `Papers.arxiv_2106_12935.assoc_obstruction_single_p` and `Papers.arxiv_2106_12935.no_single_base_posEnd` (`GeneralizedStirling.lean`).
  - `Papers.arxiv_2106_12935.discrepancy_prop311_eq313_counterexample` and `Papers.arxiv_2106_12935.discrepancy_thm313_eq314_counterexample` (`TouchardPolynomials.lean`, evaluated at $(p, q, m, n, x) = (1/2, 1/4, 2, 3, 1)$).
  - `Papers.arxiv_2106_12935.discrepancy_prop320_dobinski_counterexample` (`SpiveyAndDobinski.lean`, evaluated at $(p, q, m, n, x) = (1/2, 1/4, 2, 3, 1)$).
- **Verified repairs**: `genPqStirlingTwoBase`, `mul_pow_of_pqWeyl_twoBase`, `posDeformedPqDerivEnd_normal_order`, and `genPqStirlingTwoBase_unique_of_pos` in `GeneralizedStirling.lean`; `rpowMulPqDeriv_iter_apply`, `pqTouchard_eq_rpow_mul_tildeGenPqBellPoly`, and `pqTouchard_eq_rpow_mul_sum` in `TouchardPolynomials.lean`.

---

### 2. Examples 3.10: $m = 0$ Argument in $E_{p,q}$ and $m = 1$ Summation Lower Bound

- **Compiled locations (`arXiv:2106.12935v2`)**: Section 3.2 Examples 3.10 (`main.tex:450–464`).
- **Nature of the discrepancy**:
  - For $m = 0$ (`main.tex:452`), the intermediate expression prints $E_{p,q}(-x) D_{p,q}^n e_{p,q}(x)$ instead of $E_{p,q}(-p^n x) D_{p,q}^n e_{p,q}(x)$, which differs from $p^{\binom{n}{2}}$ whenever $p \neq 1$, $n \ge 1$, and $x \neq 0$ within the convergence disk.
  - For $m = 1$ (`main.tex:460`), the second-to-last line starts the sum at $k = 1$ ($\sum_{k=1}^n \tilde{S}_{p,q}(n, k) x^k$), which vanishes at $n = 0$ whereas $T_{0; p, q}^{(1)}(x) = \tilde{B}_0(p, q; x) = 1$ (additionally `main.tex:459` prints $\tilde{S}_{p, k}(n, k)$ for $\tilde{S}_{p, q}(n, k)$).
- **Compiling counterexamples**:
  - `Papers.arxiv_2106_12935.discrepancy_example_m0_intermediate` (`TouchardPolynomials.lean`, at $(p, q, n, x) = (1/2, 1/4, 1, 1)$).
  - `Papers.arxiv_2106_12935.discrepancy_example_m1_zero` (`TouchardPolynomials.lean`, at $(p, q, n, x) = (1/2, 1/4, 0, 1)$).
- **Verified repairs**: `pqTouchard_order_zero` (for all $n \ge 0$), `pqTouchard_order_one` (sum starting at $k = 0$ for all $n \ge 0$), and `pqTouchard_order_one_Icc` (sum over $k \in \{1, \dots, n\}$ for $n \ge 1$) in `TouchardPolynomials.lean`.

---

### 3. Proposition 3.14 Eq. (48): Omitted Factor $p^n$ Before $N_p$

- **Compiled locations (`arXiv:2106.12935v2`)**: Section 3.2 Proposition 3.14 (Eq. (48), `main.tex:515–534`).
- **Nature of the discrepancy**: Since $(D_{p,q} e_{p,q}(p^n \cdot))(x) = p^n e_{p,q}(p^{n+1} x)$ (from Eq. (29), `main.tex:299–301`, or dilation scaling + Eq. (25), `main.tex:283–285`), the $(p, q)$-Leibniz step (`main.tex:529`) produces a factor $p^n$ on $e_{p,q}(p^{n+1} x) T_{n; p, q}^{(m)}(px)$. Lines 518 and 529–531 omit this $p^n$, printing $N_p$ in place of $p^n N_p$.
- **Compiling counterexample**: `Papers.arxiv_2106_12935.discrepancy_prop314_eq315_counterexample` (`TouchardPolynomials.lean`, disproving the $p^n$-omitted formula at $(p, q, n, x) = (1/2, 1/4, 1, 1)$ for both $m = 0$ and $m = 1$).
- **Verified repairs**: `pqTouchard_succ` (general $p$) and `pqTouchard_succ_one_left` ($p = 1$, Remark 3.15) in `TouchardPolynomials.lean`.

---

### 4. Lemma 3.17 Proof: Explicit Formula for $\binom{n}{n-k}_{(p,q,h)}$

- **Compiled locations (`arXiv:2106.12935v2`)**: Section 3.2 Lemma 3.17 proof (`main.tex:600–609`).
- **Nature of the discrepancy**: Using $\binom{n}{r}_{q/p} = p^{-r(n-r)} \binom{n}{r}_{p,q}$ and $[j]_{q/p} = p^{1-j} [j]_{p,q}$ for $r = n - k$, the $(p, q, h)$-binomial coefficient is
  $$
  \begin{bmatrix} n \\ n - k \end{bmatrix}_{(p, q, h)} := \begin{bmatrix} n \\ n - k \end{bmatrix}_{(q / p, h)} = p^{-k(n - k)} \begin{bmatrix} n \\ n - k \end{bmatrix}_{p, q} \prod_{j=0}^{n - k - 1} \left(1 + h p^{1 - j} [j]_{p, q}\right),
  $$
  whereas `main.tex:606–609` writes $p^{k(k-1)} \binom{n}{n-k}_{p,q} \prod_{j=0}^{k-1} (1 + h p^{1-n} [j]_{p,q})$. (Lemma 3.17's theorem statements Eq. (50) and Eq. (51) themselves hold with $\binom{n}{n-k}_{(p^{m-1}, q^{m-1}, h_{m,s}(p,q))}$ interpreted via the definition $\binom{n}{n-k}_{(q/p, h)}$.)
- **Compiling counterexample**: `Papers.arxiv_2106_12935.discrepancy_pqhBinom_formula_counterexample` (`SpiveyAndDobinski.lean`, at $(p, q, h, n, k) = (2, 1, 1, 2, 1)$: $\binom{2}{1}_{(2,1,1)} = 3/2 \neq 3$).
- **Verified repairs**: `QCalculus.pqhBinom_sub_eq_zpow_mul_pqBinom` (`PaperLib.Analysis.QCalculus.BenaoumBinomial`) and `rpowMulPqDeriv_iter_comp_rpowMul_eq_sum` (`SpiveyAndDobinski.lean`).

---

### 5. Lemma 3.18, Theorem 3.16, Proposition 3.20, and Remark 3.21

- **Compiled locations (`arXiv:2106.12935v2`)**:
  - Theorem 3.16 (Eq. (49), `main.tex:539–548`, and proof `main.tex:679–688`).
  - Lemma 3.18 (Eq. (52), `main.tex:627–678`).
  - Proposition 3.20 (Eq. (54), Eq. (55), `main.tex:696–714`).
  - Remark 3.21 (`main.tex:715–719`).
- **Nature of the discrepancy**:
  1. **Lemma 3.18**: Besides inheriting two-base $(p, p^m, q^m)$ Stirling numbers and omitting the exponent $n - k$ on $[j + l(m-1)]_{p,q}^{n-k}$ throughout the proof (`main.tex:644–676`), Eq. (52) writes $h_{m, s}(p, q)$ without specifying $s = j + (m - 1) l$ and writes $p^{(m-k)(m-1)}$ (`main.tex:633`, vs. $p^{(n-k)(m-1)}$ in `main.tex:649–676`). Tracking the triangular factor $p^{(m-1)\binom{n-k}{2}}$ from $(X^{m-1} N_p)^{n-k}$ (`QCalculus.rpowMul_fibScale_iter_of_pos`) and $(p^l)^{k(1-m)} = p^{-kl(m-1)}$ from $(X^m D_{p,q})^k$ applied to $e_{p,q}(p^l \cdot)$ (`rpowMulPqDeriv_iter_comp_mul_left`), the exact $p$-exponent in Eq. (52) is $(m - 1)\bigl(\binom{n-k}{2} - k l\bigr)$.
  2. **Theorem 3.16**: Eq. (49) (`main.tex:541–547`) omits the factor $[j + (m-1)l]_{p,q}^{n-k}$ (and Eq. (53) in the proof, `main.tex:681–686`, omits the exponent $n - k$), uses single-base $\tilde{\mathfrak{B}}$ / $\tilde{\mathfrak{S}}$, and prints $p^{(m-1)((n-k)(1+k)+kl)}$ instead of $p^{(m-1)\left(\binom{n-k}{2} + k(n-k)\right)} = p^{(m-1)\left(\binom{n}{2} - \binom{k}{2}\right)}$, which arises by multiplying $p^{(m-1)(\binom{n-k}{2} - kl)}$ by $(p^{n-k+l})^{k(m-1)}$ from $T_{k; p, q}^{(m)}(p^{n-k+l} x) = (p^{n-k+l} x)^{k(m-1)} \tilde{\mathfrak{B}}_{\frac{m-1}{m}; [m]_{p,q} \mid k; p, p^m, q^m}(p^{n-k+l} x)$.
  3. **Proposition 3.20**: The generalized Dobiński formula requires $m \neq 0$ (inherited from Theorem 3.13), two-base $\tilde{\mathfrak{B}}_{\frac{m-1}{m}; [m]_{p,q} \mid n; p, p^m, q^m}$, and the convergence disk $\max(1, \max(p, q)^n) \lvert (p - q) x \rvert < \max(p, q)$ on $x > 0$ (with $\max(1, \max(p, q)^n) \lvert p - q \rvert < \max(p, q)$ at $x = 1$).
  4. **Remark 3.21**: The classical Bell-polynomial Dobiński formula (`main.tex:717`) prints $B_n(x) = \frac{1}{e} \sum_{k \ge 0} \frac{k}{k!} x^k$, missing both the exponent $n$ in $k^n$ and the variable $x$ in $e^{-x}$ ($B_n(x) = e^{-x} \sum_{k \ge 0} \frac{k^n}{k!} x^k$).
- **Compiling counterexamples**:
  - `Papers.arxiv_2106_12935.discrepancy_lem318_eq319_counterexample` (`SpiveyAndDobinski.lean`, at $(p, q, m, n, l, x) = (1/2, 1/4, 2, 1, 1, 1)$).
  - `Papers.arxiv_2106_12935.discrepancy_thm316_eq316_counterexample` (`SpiveyAndDobinski.lean`, at $(p, q, m, n, l) = (1/2, 1/4, 2, 1, 1)$: $33/64 \neq 25/32$).
  - `Papers.arxiv_2106_12935.discrepancy_prop320_dobinski_counterexample` (`SpiveyAndDobinski.lean`, at $(p, q, m, n, x) = (1/2, 1/4, 2, 3, 1)$).
  - `Papers.arxiv_2106_12935.discrepancy_rem321_classical_counterexample` (`SpiveyAndDobinski.lean`, at $(n, x) = (2, 1)$: $2 \neq 1$).
- **Verified repairs**: `pqTouchard_add_deg`, `tildeGenPqBellPolyTwoBaseReal_add_deg`, `genPqSpivey`, `genPqSpivey_choose_sub`, `tildeGenPqBellPolyTwoBaseReal_eq_dobinski`, `tildeGenPqBellNumberTwoBaseReal_eq_dobinski`, `tildePqBellPoly_eq_dobinski`, and `bellPoly_eq_classical_dobinski` in `SpiveyAndDobinski.lean`.
