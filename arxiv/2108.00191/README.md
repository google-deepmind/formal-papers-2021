# Formalization of `arXiv:2108.00191v1` — *Proof of the Bessenrodt--Ono inequality by Induction*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All theorem, proposition, conjecture-boundary, and table statements in `arXiv:2108.00191v1`
(`main.tex`) hold verbatim as stated without any modified
hypotheses. In Sections 3.1, 3.2, and 3.3, three inline numerical cutoffs inside the inductive
proofs require slightly larger finite base checks before the logarithmic dominance step takes over:

1. **Section 3.1, Eq. (3.3) (``, `main.tex`
   lines 595–597 and 610–615, `arXiv:2108.00191v1`)**:
   - **Source text**: Under the standing assumptions $1 \le b \le a$, $a + b > N_0 = 14$, and
     $x > 3$, lines 610–615 note $200 (1 + \ln 20) < 800$ and $P_8(3) = 810$, and conclude that
     Eq. ``,
     $$\frac{b P_b(x)}{2 a^2} \bigl( -2 a^2 (1 + \ln(a + b)) + P_{a - 1}(x) \bigr),$$
     is positive for all $a \ge 8$.
   - **Adjustment & verification**: Since Eq. `` evaluates $P_{a - 1}(x)$, the
     value $P_8(3) = 810$ corresponds to $a = 9$ rather than $a = 8$. At $a = b = 8$
     ($a + b = 16 > 14$) and $x = 301 / 100 > 3$, one has
     $P_7(301 / 100) < 2 \cdot 8^2 (1 + \ln 16)$
     (`Papers.arxiv_2108_00191.eval_dArcais_seven_lt_two_mul_sq_mul_one_add_log_eight`). The
     sharp threshold for Eq. `` (at $b = a$) is $a \ge 9$
     (`Papers.arxiv_2108_00191.two_mul_sq_mul_one_add_log_lt_eval_dArcais_of_nine_le`), while
     Eq. `` holds as stated for $a \ge 12$
     (`Papers.arxiv_2108_00191.two_mul_sq_mul_one_add_log_lt_sum_three_pow`) and the Section 3.1
     Proposition holds verbatim (`Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_three_lt`).

2. **Section 3.2, Eq. (3.6) (``, `main.tex`
   lines 670 and 676–677, `arXiv:2108.00191v1`)**:
   - **Source text**: Under the standing assumptions $1 \le b \le a$ and $a + b > N_0 = 28$,
     lines 676–677 state that Eq. ``,
     $$\frac{b P_b(2)}{2 a^2} \left( -3 a^2 (1 + \ln(2 a)) +
       \sum_{\ell = 1}^5 \frac{2^\ell}{\ell!} \binom{a - 2}{\ell - 1} \right),$$
     is positive for all $a \ge 15$.
   - **Adjustment & verification**: For $15 \le a \le 39$ (for instance at $a = b = 15$ with
     $a + b = 30 > 28$ and at $a = b = 39$ with $a + b = 78 > 28$), the parenthesized expression in
     Eq. `` is negative
     (`Papers.arxiv_2108_00191.sum_two_pow_lt_three_mul_sq_mul_one_add_log_fifteen` and
     `Papers.arxiv_2108_00191.sum_two_pow_lt_three_mul_sq_mul_one_add_log_thirty_nine`), and it
     is strictly positive for all $a \ge 40$
     (`Papers.arxiv_2108_00191.three_mul_sq_mul_one_add_log_lt_sum_two_pow`). Prior to replacing
     $P_{a - 1}(2)$ by the $5$-term binomial sum, $-3 a^2 (1 + \ln(2 a)) + P_{a - 1}(2)$ is
     negative at $a = 15$
     (`Papers.arxiv_2108_00191.eval_dArcais_two_lt_three_mul_sq_mul_one_add_log_fifteen`) and
     strictly positive for all $a \ge 16$
     (`Papers.arxiv_2108_00191.three_mul_sq_mul_one_add_log_lt_eval_dArcais_two`). Checking
     $5 \le a + b \le 30$ finitely establishes the Section 3.2 Theorem verbatim
     (`Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_pos`).

3. **Section 3.3, proof of Theorem 1.4 (``, `main.tex`
   lines 737–741 and 760–783, Eq. ``, `arXiv:2108.00191v1`)**:
   - **Source text**: Under the standing assumptions $1 \le b \le a$, $a + b > N_0 = 28$, and
     $x > 1.8 = 9 / 5$, lines 737–741 bound $R_{3, 1}$ from below by
     $(\sigma(a - 3) P_{3, 1}(x) + \sigma(a - 2) P_{2, 1}(x)) / a$, leading to coefficient $3.8$ in
     Eq. ``, and lines 778–783 write
     $450 (1 + \ln 30) < 2000 < P_{15}(1.8)$ to conclude that Eq. `` is
     positive for $a \ge 15$.
   - **Adjustment & verification**: In $R_{3, 1} = \sum_{k = k_0}^{a - 1} f_k(a, b)$, the index
     $k = a - 1$ contributes $(a - k, b) = (1, b)$, where $P_{1, b}(9 / 5) < 0$ for
     $b \in \{1, 2, 3\}$; at $a = 29, b = 1$ ($a + b = 30 > 28$) and $x = 181 / 100 > 9 / 5$,
     $R_{3, 1}$ is strictly smaller than the two-term expression on line 740
     (`Papers.arxiv_2108_00191.sum_dArcaisRightTerm_lt_two_term_bound_twenty_nine_one`).
     Likewise, on lines 778–783, $3.8 \cdot 15^2 = 855$ (rather than $2 \cdot 15^2 = 450$) and
     $a = 15$ evaluates $P_{14}(x)$, so at $a = b \in \{15, 16, 17, 18\}$ ($a + b \ge 30 > 28$) and
     $x = 181 / 100 > 9 / 5$, $-3.8 a^2 (1 + \ln(a + b)) + P_{a - 1}(x) < 0$
     (`Papers.arxiv_2108_00191.eval_dArcais_lt_nineteen_fifths_mul_sq_mul_one_add_log_fifteen`
     and `Papers.arxiv_2108_00191.eval_dArcais_lt_nineteen_fifths_mul_sq_mul_one_add_log_eighteen`),
     whereas positivity holds for $a \ge 19$
     (`Papers.arxiv_2108_00191.nineteen_fifths_mul_sq_mul_one_add_log_lt_eval_dArcais`) and Eq.
     `` holds as stated for $a \ge 30$
     (`Papers.arxiv_2108_00191.nineteen_fifths_mul_sq_mul_one_add_log_lt_sum_pow`). Retaining the
     $k = a - 1$ summand via coefficient $5$ for $a \ge 20$
     (`Papers.arxiv_2108_00191.five_mul_sq_mul_one_add_log_lt_eval_dArcais`) together with the
     shifted-polynomial certificate for $1 \le a, b \le 19$
     (`Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_le_nineteen`) establishes
     Theorem 1.4 (``) verbatim
     (`Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_nine_fifths_lt`).

## Source & Attribution

- **Title**: *Proof of the Bessenrodt--Ono inequality by Induction*
- **Author(s)**: Bernhard Heim, Markus Neuhauser (`NOTICE` metadata: Bernhard Heim, Markus Neuhauseer)
- **Copyright**: Copyright © 2021 Bernhard Heim, Markus Neuhauser / Markus Neuhauseer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00191 (`arXiv:2108.00191v1`, `main.tex`); DOI: https://doi.org/10.1007/s40993-021-00301-w; *Research in Number Theory* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

This directory (`Papers/arxiv_2108_00191/`, exported via `Papers/arxiv_2108_00191.lean` in
`namespace Papers.arxiv_2108_00191`) formalizes `arXiv:2108.00191v1` in Lean 4 under standard
Lean axioms.

- **Open conjectures**: Section 1 states two `\begin{conjecture}` blocks for context: the
  Chern--Fu--Tang colored-partition Turán inequality (``, noting its circle-method proof
  by Bringmann--Kane--Rolen--Tripp) and the open Heim--Neuhauser polynomized Turán conjecture
  (``). The open main clause of `` is defined as the
  canonical predicate `Polynomial.HeimNeuhauserConjecture : Prop` in
  `PaperLib.Combinatorics.Enumerative.DArcais`. Its two boundary clauses ($b = 0$ for $x \ge 3$
  and $(a, b) = (6, 4)$ for $x \ge x_{6, 4}$ with $2 < x_{6, 4} < 3$) and the $(6, 4)$
  colored-partition cases ($k \ge 3$ and reversal at $k = 2$) are proved unconditionally under
  standard Lean axioms, while the general colored-partition inequality (``) is deduced
  conditionally from an explicit `(h : Polynomial.HeimNeuhauserConjecture)` binder
  (`Papers.arxiv_2108_00191.weightedPartitionCount_turan_le_of_heimNeuhauserConjecture` and
  `Papers.arxiv_2108_00191.card_coloredPartition_turan_le_of_heimNeuhauserConjecture`).

## Canonical Carriers & Conventions

- **Integer partitions (`p(n)`)**: `Fintype.card n.Partition`
  (`Mathlib.Combinatorics.Enumerative.Partition.Basic`).
- **`k`-colored partitions (`p_{-k}(n)`)**: both
  `Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ k) n)` and
  `Combinatorics.weightedPartitionCount (fun _ ↦ k) n`
  (`PaperLib.Combinatorics.Enumerative.ColoredPartition`).
- **Divisor sums (`σ(n)`)**: `ArithmeticFunction.sigma 1 n`
  (`Mathlib.NumberTheory.ArithmeticFunction.Defs`).
- **Associated Laguerre polynomials (`L_n^{(1)}(x)`)**: `Polynomial.genLaguerre K 1 n`
  (`PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`).
- **D'Arcais / Nekrasov--Okounkov polynomials (`P_n(x)`), Bessenrodt--Ono difference polynomials
  (`P_{a, b}(x)`), and Turán difference polynomials (`Δ_{a, b}(x)`)**: `Polynomial.dArcais`,
  `Polynomial.dArcaisBessenrodtOno`, and `Polynomial.dArcaisTuranDelta`
  (`PaperLib.Combinatorics.Enumerative.DArcais`).

Throughout `main.tex`, $\mathbb{N} = \{1, 2, 3, \dots\}$ follows the
positive-integer convention (explicitly confirmed in Section 3.1 lines 537 and 543 and Section 3.3
line 703, whereas $0$ is included explicitly as "$a > b \ge 0$ be integers" on line 236).
Accordingly, $a, b \in \mathbb{N}$ is formalized with explicit `(ha : 1 ≤ a) (hb : 1 ≤ b)` binders
on `ℕ`.

## Module Structure

- `PaperLib/Combinatorics/Enumerative/DArcais.lean`: Reusable paper-independent theory of
  Euler's divisor-sum partition recurrence (`Nat.Partition.mul_card_eq_sum_Icc_sigma`), strict
  integral-comparison bound $\sigma(n) < n (1 + \ln n)$
  (`ArithmeticFunction.sigma_one_lt_mul_one_add_log`), D'Arcais polynomials $P_n(X)$
  (`Polynomial.dArcais`), Chu--Vandermonde convolution
  $P_n(x + y) = \sum_{i + j = n} P_i(x) P_j(y)$ (`Polynomial.eval_add_dArcais`), specialization
  $P_n(k) = p_{-k}(n)$ (`Polynomial.eval_natCast_dArcais_eq_card_coloredPartition`), associated
  Laguerre lower bound $P_n(x) \ge \frac{x}{n} L_{n - 1}^{(1)}(-x) = \sum_{k = 1}^n
  \binom{n - 1}{k - 1} \frac{x^k}{k!}$ (`Polynomial.mul_eval_neg_genLaguerre_one_le_eval_dArcais`),
  difference polynomials $P_{a, b}(X)$ and $\Delta_{a, b}(X)$, and the open conjecture predicate
  `Polynomial.HeimNeuhauserConjecture`.
- `Papers/arxiv_2108_00191/BessenrodtOno.lean`: Section 2 inductive proof of the Bessenrodt--Ono
  partition inequality (`Papers.arxiv_2108_00191.card_add_lt_mul`), Table 1 (`0 ≤ n ≤ 10`,
  `Papers.arxiv_2108_00191.card_partition_zero_to_ten`), $p(b + 1) < 2 p(b)$ (`b ≥ 2`,
  `Papers.arxiv_2108_00191.card_succ_lt_two_mul`), the `L + R` partition recurrence decomposition,
  Eq. (2.17) (``) for `a ≥ 1093`, and boundary sharpness witnesses at `(2, 7)` and
  `(1, 9)`.
- `Papers/arxiv_2108_00191/TwoColoredAndTuran.lean`: Section 3.2 proof of the $2$-colored
  Bessenrodt--Ono inequality $P_{a, b}(2) > 0$ for $a, b \ge 1, a + b \ge 5$
  (`Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_pos`), Table 2 (`1 ≤ a, b ≤ 4`),
  largest real root `Papers.arxiv_2108_00191.dArcaisTuranLargestRoot`, and unconditional proof of
  the $(6, 4)$ Turán clause on $[x_{6, 4}, \infty)$ with $2 < x_{6, 4}$.
- `Papers/arxiv_2108_00191/DArcaisRecurrence.lean`: General Euler--D'Arcais `L + R` recurrence
  decomposition, closed forms and monotonicity on $[9 / 5, \infty)$ of low-index polynomials,
  Section 3.1 Proposition (`P_{a, b}(x) > 0` for $a, b \ge 1, x > 3$,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_three_lt`), unconditional proof of
  the $b = 0$ Turán clause on $[3, \infty)$, upper bound $x_{6, 4} < 3$, unconditional $(6, 4)$
  colored-partition Turán inequality for $k \ge 3$ (and reversal at $k = 2$), and conditional
  deduction of colored-partition log-concavity from `Polynomial.HeimNeuhauserConjecture`.
- `Papers/arxiv_2108_00191/DArcaisShifted.lean`: Shifted D'Arcais polynomial positivity certificate
  at $x_0 = 9 / 5$ for $1 \le a, b \le 19, a + b \ge 5$
  (`Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_le_nineteen`) and $9$-term binomial
  lower bounds above $9 / 5$.
- `Papers/arxiv_2108_00191/MainResults.lean`: Proof of Theorem 1.4 (``,
  $P_a(x) P_b(x) > P_{a + b}(x)$ for $a, b \ge 1, a + b > 4, x > 9 / 5$,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_nine_fifths_lt`), largest real root theory
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot` and Table 3 bounds, Heim--Neuhauser
  theorem for $x > 2$ (`Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_two_lt`), forward and
  biconditional Chern--Fu--Tang theorems
  (`Papers.arxiv_2108_00191.card_coloredPartition_add_lt_mul_iff` and
  `Papers.arxiv_2108_00191.weightedPartitionCount_add_lt_mul_iff`), and joint intended-domain
  witness `Papers.arxiv_2108_00191.exists_heimNeuhauser_main_witness`.
