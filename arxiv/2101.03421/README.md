# Integral Representations of $\zeta(n)$ via Nielsen Polylogarithms (`arXiv:2101.03421`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Xiaowei Wang's preprint *On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's
Generalized Polylogarithms And The Related Partition Problem* ([`arXiv:2101.03421`](https://arxiv.org/abs/2101.03421)),
based on the source file `Integral_Representation_zeta.tex`.

## Source & Attribution

- **Title**: *On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized Polylogarithms And The Related Partition Problem*
- **Author(s)**: Xiaowei Wang
- **Copyright**: Copyright © 2021 Xiaowei Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03421 (`arXiv:2101.03421v1`, submitted 2021-01-09); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Obstruction Scope (Theorem 11 & Remark 2)**: As noted in Remark 2 of `arXiv:2101.03421`,
  unknown algebraic relations among odd zeta values could a priori yield $\mathbb{Q}(\pi)$-linear
  combinations of $Lz(a, b)$ outside the partition-represented relation. Accordingly, Theorem 11 is
  proved unconditionally in the formal polynomial ring $\mathbb{Q}(\pi)[Z_3, Z_5, \dots]$
  (`exists_not_mem_formalLzSpan`, `exists_odd_not_mem_formalLzSpan`) for all $N \ge 20$ (including
  $N > 20$), and conditional real-number corollaries (`partZetaProd_not_mem_span_of_injOn` and
  `partZetaProd_not_mem_span_of_linearIndependent`) derive real non-representability in $\mathbb{R}$
  over $\mathbb{Q}(\pi)$ under injectivity of `evalOddZeta` on weight $\le N$ or
  $\mathbb{Q}(\pi)$-linear independence of odd-zeta monomials of weight $\le N$.
- **Statement Discrepancies & Repairs**: Seven items covering analytic domain conditions and
  statement or proof discrepancies in the compiled LaTeX source (the $\|x + y\| < 1$ convergence
  condition in Section 3 Equations (1)–(2), together with six items in Lemma 2, Theorem 8,
  Proposition 3, Section 5 at $N = 6$, and the proof of Theorem 11) are documented with repaired
  formal statements and compiling counterexamples in `## Formalization Notes`. Theorem 7 is also
  strengthened from $a \le b$ to all positive integers $a, b \ge 1$.

## Formalization Notes

The notes below record analytic domain refinements and statement/proof-step discrepancies found
while formalizing Xiaowei Wang's preprint *On Some Integral Representation Of $\zeta(n)$ Involving
Nielsen's Generalized Polylogarithms And The Related Partition Problem* (`arXiv:2101.03421`, source
file `Integral_Representation_zeta.tex`).
Each item below identifies the exact compiled source location, describes the discrepancy, points to
the relevant Lean 4 declarations (and compiling counterexamples where applicable) inside
`Papers.arxiv_2101_03421`, and summarizes the repaired Lean 4 statement.

---

### 1. Analytic Domain and Convergence Condition in Section 3 Equations (1)–(2) (lines 214–252)

- **Source location**: Section 3, Equations (1)–(2), `Integral_Representation_zeta.tex`, lines 214–252 (`arXiv:2101.03421`).
- **Note**: Line 214 specifies only $|x|, |y| < 1$ when stating Equation (1) and applying Theorem 1
  to $\Gamma(1 + x)$, $\Gamma(1 + y)$, and $\Gamma(1 + x + y)$ in Equation (2). However:
  1. Equation (1), $(1 + x + y)B(1 + x, 1 + y) = \Gamma(1 + x)\Gamma(1 + y)/\Gamma(1 + x + y)$,
     additionally requires $1 + x + y \neq 0$ (for example, at $x = y = -1/2$, we have
     $|x| = |y| = 1/2 < 1$ while $1 + x + y = 0$ is a pole of $\Gamma(1 + x + y)$).
  2. Applying Theorem 1 (`gamma_one_add_eq_exp_zeta_tsum`, whose disc of convergence is $\|z\| < 1$)
     to $\Gamma(1 + x + y)$ in Equation (2) requires $\|x + y\| < 1$ (which also ensures
     $\mathrm{Re}(1 + x + y) > 0$ and $1 + x + y \neq 0$). When $\|x\|, \|y\| < 1$ but
     $\|x + y\| \ge 1$ (for instance at $x = y = 3/4$), the Taylor series for $\log\Gamma(1 + x + y)$
     in Equation (2) diverges. (Note that Lemma 1, Equation (3), and Theorem 7 depend only on
     Taylor coefficients at $(0, 0)$ and are unaffected.)
- **Formalized statement**: [`nielsenBetaProd_eq_gamma_div`](Papers/arxiv_2101_03421/BetaGenerating.lean) explicitly
  requires `0 < (1 + x).re`, `0 < (1 + y).re`, and `1 + x + y ≠ 0`, while
  [`summable_nielsenExponent_term`](Papers/arxiv_2101_03421/BetaGenerating.lean),
  [`nielsenBetaProd_eq_exp_nielsenExponent`](Papers/arxiv_2101_03421/BetaGenerating.lean),
  [`hasProd_nielsenBetaProd`](Papers/arxiv_2101_03421/BetaGenerating.lean), and
  [`hasSum_nielsenBetaProd_partGe`](Papers/arxiv_2101_03421/PartitionRelation.lean) include the explicit convergence guard
  `‖x + y‖ < 1` alongside `‖x‖ < 1` and `‖y‖ < 1`.

---

### 2. Index Upper Bound in Lemma 2 (lines 310 and 321)

- **Source location**: Section 3, Lemma 2, `Integral_Representation_zeta.tex`, lines 310 and 321 (`arXiv:2101.03421`).
- **Note**: The constraint set $\mathfrak{S}(\mu)$ is written with $1 \le \ell_{ji} \le n_j$,
  whereas each factor $P_{n_j}(x, y) = (x + y)^{n_j} - x^{n_j} - y^{n_j}$ expands over
  $1 \le \ell_{ji} \le n_j - 1$ (as written on line 317 of the proof). Allowing $\ell_{ji} = n_j$
  adds spurious boundary terms $\binom{n_j}{n_j} = 1$ corresponding to the absent $y^{n_j}$ term.
- **Counterexample**: [`lemma2_unrepaired_counterexample`](Papers/arxiv_2101_03421/BinomialExpansion.lean) shows at $K = 1$,
  $n_0 = 2$, $k_0 = 2$, $\lambda = 1$, $\mu = 3$ (satisfying $n_0 \ge 2$, $k_0 \ge 1$,
  $\lambda + \mu = n_0 k_0 = 4$, and $\lambda\mu = 3 \ne 0$) that the true coefficient of $x y^3$ in
  $P_2(x, y)^2 = 4 x^2 y^2$ is $0$, whereas summing over `unrepairedBinomIndexSet`
  ($1 \le \ell_{ji} \le n_j$) evaluates to $4$.
- **Formalized statement**: [`binomIndexSet`](Papers/arxiv_2101_03421/BinomialExpansion.lean) requires
  `1 ≤ ℓ j i ∧ ℓ j i ≤ n j - 1`, under which [`coeff_prod_symmetricDiffPoly_pow`](Papers/arxiv_2101_03421/BinomialExpansion.lean)
  and [`coeff_prod_symmetricDiffPoly_pow_eq_zero`](Papers/arxiv_2101_03421/BinomialExpansion.lean) hold verbatim.

---

### 3. Sum-Product Ordering in Theorem 8 (lines 404 and 408)

- **Source location**: Section 3, Theorem 8, `Integral_Representation_zeta.tex`, lines 404 and 408 (`arXiv:2101.03421`).
- **Note**: Both displayed formulas for $c_b(X)$ place the summation
  $\sum_{\ell \in \mathfrak{S}(b)}$ inside the product $\prod_{j=1}^J$ (and inside
  $\prod_{(n, k) \in \mathrm{Supp}(X)}$), multiplying independent sums over $\ell$ across the $J$
  distinct part sizes instead of summing the product over $\ell \in \mathfrak{S}(b)$.
- **Counterexample**: [`thm8_inner_sum_counterexample`](Papers/arxiv_2101_03421/BinomialExpansion.lean) exhibits the
  partition $X = \{3, 4\} \in \mathcal{P}_2(7)$ at $N = 7$, $b = 4$ (satisfying
  $\|X\| = 2 \le 4 \le 7 - \|X\| = 5$): the true partition coefficient is
  `partitionCoeff 4 X = -5 / 2`, whereas the inner-sum expression `unrepairedInnerSumCoeff 4 X`
  evaluates to $-5$.
- **Formalized statement**: [`partitionCoeff_eq_binomIndexSum`](Papers/arxiv_2101_03421/BinomialExpansion.lean) and
  [`partitionCoeff_eq_factorial_form`](Papers/arxiv_2101_03421/BinomialExpansion.lean) place `∑ ℓ ∈ binomIndexSet ...`
  outside the product over $j \in \{0, \dots, J - 1\}$.

---

### 4. Summation Range of $\mathfrak{S}(b)$ in Theorem 8 (line 412)

- **Source location**: Section 3, Theorem 8, `Integral_Representation_zeta.tex`, line 412 (`arXiv:2101.03421`).
- **Note**: The definition of $\mathfrak{S}(b)$ on line 412 writes the uniform bound
  $1 \le \ell \le b - 1$ (and omits `= b` from the sum $\sum_{j, i} \ell_{ji}$) rather than the
  part-wise bound $1 \le \ell_{ji} \le n_j - 1$ with $\sum_{j, i} \ell_{ji} = b$. Even with the
  sum constraint `= b` restored, the bound $\ell_{ji} \le b - 1$ excludes $\ell = b$ on one-part
  partitions (for example $\{3\}$ at $b = 1$, or $\{4\}$ at $b = 2$ where $1 \le b - 1$ also holds).
- **Counterexamples**:
  - [`thm8_bound_b_sub_one_counterexample`](Papers/arxiv_2101_03421/BinomialExpansion.lean) shows at $N = 3$, $b = 1$,
    $X = \{3\}$ that `partitionCoeff 1 X = 1` whereas `unrepairedBoundBSubOneCoeff 1 X = 0`.
  - [`thm8_bound_b_sub_one_counterexample_le`](Papers/arxiv_2101_03421/BinomialExpansion.lean) shows with nondegenerate
    $a = b = 2$, $1 \le b - 1$, and $\|X\| = 1 \le 2 \le 4 - \|X\| = 3$ at $N = 4$, $X = \{4\}$ that
    `partitionCoeff 2 X = -3 / 2` whereas `unrepairedBoundBSubOneCoeff 2 X = 0`.
- **Formalized statement**: Both [`partitionCoeff_eq_binomIndexSum`](Papers/arxiv_2101_03421/BinomialExpansion.lean) and
  [`partitionCoeff_eq_factorial_form`](Papers/arxiv_2101_03421/BinomialExpansion.lean) sum over
  `binomIndexSet (partSize X) (partSizeMult X) b`.

---

### 5. Sign discrepancy and Missing Diagonal Factor in Proposition 3 (lines 457, 461, and 487–497)

- **Source location**: Section 4, Proposition 3, `Integral_Representation_zeta.tex`, lines 457, 461,
  and 487–497 (`arXiv:2101.03421`).
- **Note**:
  1. **Sign discrepancy in Case II ($N = 2n$, $n \ge 2$) and the unified formula**: for even $N = 2n$, the
     sign factor $(-1)^{N + \|X\|}$ equals $(-1)^{2n + 1} = -1$ on the one-part partition $\{2n\}$
     (giving $c_2(\{2n\}) = -(n - 1/2)$ rather than $+(n - 1/2)$) and equals $(-1)^{2n + 2} = +1$
     on distinct two-part partitions $\{j, 2n - j\}$ with $2 \le j < n$ (giving $+1$ rather than
     $-1$). Likewise, the unified formula on line 461 omits the alternating factor $(-1)^{a + 1}$.
  2. **Missing $\frac{1}{2}$ multiplicity factor at the diagonal $\{n, n\}$**: for $N = 2n$, the
     diagonal partition $X_{2,n} = \{n, n\}$ has one distinct part size $n$ of multiplicity $k_1 = 2$
     rather than two distinct parts of multiplicity $1$, so
     $c_2(\{n, n\}) = \frac{1}{2!\, n^2}\binom{n}{1}^2 = +\frac{1}{2}$ rather than $\pm 1$. Lines
     457, 483, 488, and 492 include $j = n$ inside the unscaled sum $\sum_{j=2}^n \zeta(j)\zeta(2n-j)$
     without separating this diagonal term, and line 461 omits the even-parity diagonal adjustment.
- **Counterexamples**: [`nielsenLz_two_two`](Papers/arxiv_2101_03421/TwoPartFormula.lean) proves
  $Lz(2, 2) = -\frac{1}{4}\mathrm{Re}\,\zeta(4)$. At $n = 2$ ($a = 2$, $N = 4$):
  - [`prop3_even_unrepaired_counterexample`](Papers/arxiv_2101_03421/TwoPartFormula.lean) shows the unmodified Case II right-hand
    side equals $-\mathrm{Re}\,\zeta(4) \ne Lz(2, 2)$;
  - [`prop3_unified_unrepaired_counterexample`](Papers/arxiv_2101_03421/TwoPartFormula.lean) shows the unmodified unified
    right-hand side equals $-\mathrm{Re}\,\zeta(4) \ne Lz(2, 2)$;
  - [`prop3_even_sign_only_repair_counterexample`](Papers/arxiv_2101_03421/TwoPartFormula.lean) shows that correcting only the
    overall sign without separating the $\frac{1}{2}$ diagonal term gives
    $+\mathrm{Re}\,\zeta(4) \ne Lz(2, 2)$.
- **Formalized statement**:
  - Case I ($N = 2n + 1$, $n \ge 1$) holds as stated in [`nielsenLz_two_mul_sub_one_two`](Papers/arxiv_2101_03421/TwoPartFormula.lean).
  - Amended Case II ($N = 2n$, $n \ge 2$) is proved in [`nielsenLz_two_mul_sub_two_two`](Papers/arxiv_2101_03421/TwoPartFormula.lean):
    $$Lz(2n - 2, 2) = -\left(n - \frac{1}{2}\right)\mathrm{Re}\,\zeta(2n) +
      \sum_{j=2}^{n-1} \mathrm{Re}\,\zeta(j)\,\mathrm{Re}\,\zeta(2n - j) +
      \frac{1}{2}(\mathrm{Re}\,\zeta(n))^2.$$
  - Repaired unified formula ($a \ge 1$) is proved in [`nielsenLz_two_right`](Papers/arxiv_2101_03421/TwoPartFormula.lean):
    $$Lz(a, 2) = (-1)^{a+1}\left(\frac{a + 1}{2}\mathrm{Re}\,\zeta(a + 2) -
      \sum_{j=2}^{\lfloor(a+1)/2\rfloor} \mathrm{Re}\,\zeta(j)\,\mathrm{Re}\,\zeta(a + 2 - j) -
      \mathbf{1}_{2 \mid a}\frac{1}{2}(\mathrm{Re}\,\zeta(a/2 + 1))^2\right).$$

---

### 6. Missing Symmetric Terms in Section 5 ($N = 6$) Equation (3) (line 652)

- **Source location**: Section 5 ($N = 6$), `Integral_Representation_zeta.tex`, line 652 (`arXiv:2101.03421`).
- **Note**: Line 652 writes the degree-$6$ generating identity with only
  $Lz(5, 1)x^5 y + Lz(4, 2)x^4 y^2 + Lz(3, 3)x^3 y^3$ on the left-hand side while retaining the full
  symmetric polynomial $D_{6,1}P_6 + D_{2,1}D_{4,1}P_2 P_4 + D_{3,2}P_3^2 + D_{2,3}P_2^3$ on the
  right-hand side, omitting $Lz(2, 4)x^2 y^4 + Lz(1, 5)x y^5$.
- **Counterexample**: [`section5_N6_line652_counterexample`](Papers/arxiv_2101_03421/Examples.lean) proves the truncated
  polynomial identity fails because the coefficient of $x y^5$ on the right-hand side is
  $Lz(1, 5) = -\mathrm{Re}\,\zeta(6) \ne 0$.
- **Formalized statement**: [`eq_three_six_repaired`](Papers/arxiv_2101_03421/Examples.lean) restores the full symmetric
  left-hand side $\sum_{j=1}^5 Lz(6 - j, j) x^{6-j} y^j$, matching all Section 5 $N = 6$ evaluations
  ([`nielsenLz_five_one_eq_neg_zeta_six`](Papers/arxiv_2101_03421/Examples.lean),
  [`nielsenLz_four_two_eq_pi`](Papers/arxiv_2101_03421/Examples.lean), [`nielsenLz_three_three_eq_pi`](Papers/arxiv_2101_03421/Examples.lean), and
  [`integral_log_sq_log_one_sub_sq_eq_six_zeta_three_sq`](Papers/arxiv_2101_03421/Examples.lean)).

---

### 7. Two-Part Odd-Partition Bound in the Proof of Theorem 11 (line 768)

- **Source location**: Section 5, proof of Theorem 11 (Case II, $N = 2M$),
  `Integral_Representation_zeta.tex`, line 768 (`arXiv:2101.03421`).
- **Note**: Line 768 states that $r_4 = |\mathcal{P}_{\mathcal{O},3}^4(2M)|$ grows faster
  than $M$ and concludes that there exists $M_2$ with
  $M_2 - 2 + 1 < |\mathcal{P}_{\mathcal{O},3}^2(2M_2)|$ for $M > M_2$ (writing
  $\mathcal{P}_{\mathcal{O},3}^2$ in place of $\mathcal{P}_{\mathcal{O},3}^4$ or $|T(2M)|$). In
  reality, two-part odd partitions of $2M$ with parts $\ge 3$ are bounded linearly:
  $|\mathcal{P}_{\mathcal{O},3}^2(2M)| \le \lfloor (M - 1) / 2 \rfloor \le M - 1$.
- **Counterexample**: [`card_partOddGeCard_three_two_even_le`](Papers/arxiv_2101_03421/Obstruction.lean) proves
  $|\mathcal{P}_{\mathcal{O},3}^2(2M)| \le (M - 1) / 2$, and
  [`thm11_line768_r2_bound_counterexample`](Papers/arxiv_2101_03421/Obstruction.lean) proves
  $\neg (M - 2 + 1 < |\mathcal{P}_{\mathcal{O},3}^2(2M)|)$ for all $M \ge 2$.
- **Resolution**: Theorem 11 itself stands unconditionally (indeed for all $N \ge 20$), because
  $|T(2M)| \ge r_2 + r_4 > M - 1$ for every $M \ge 10$ ([`card_oddTargetSet_even_gt`](Papers/arxiv_2101_03421/Obstruction.lean)),
  yielding [`exists_odd_not_mem_formalLzSpan`](Papers/arxiv_2101_03421/Obstruction.lean) and
  [`exists_not_mem_formalLzSpan`](Papers/arxiv_2101_03421/Obstruction.lean).

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2101_03421` and are re-exported by
[`Papers/arxiv-2101.03421.lean`](Papers/arxiv_2101_03421/).

| Module | Contents & Main Declarations | Source Correspondence |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2101_03421/Preliminaries.lean) | $\log \Gamma(1+z)$ Taylor series (`gamma_one_add_eq_exp_zeta_tsum`); multiplicity coordinates, support, norm, and restricted/odd/even partition sets (`partMult`, `partSupp`, `partNorm`, `partGe`, `partGeCard`, `partOddGe`, `partEvenGe`, `partOddGeCard`, `partEvenGeCard`); integrals $lz(a, b)$ (`lzIntegral`) and $Lz(a, b)$ (`nielsenLz`), symmetry, integration by parts, and `MultipleZeta` bridges | Section 2: Theorem 1, Definitions 2–6, Proposition 1 |
| [`BinomialExpansion.lean`](Papers/arxiv_2101_03421/BinomialExpansion.lean) | Symmetric difference polynomials $P_n$ (`symmetricDiffPoly`); repaired index set `binomIndexSet` and product expansion (`coeff_prod_symmetricDiffPoly_pow`); partition binomial and rational coefficients (`partBinomCoeff`, `partitionCoeff`, `partitionCoeff_eq_binomIndexSum`, `partitionCoeff_eq_factorial_form`); Lemma 2 and Theorem 8 counterexamples | Section 3: $P_n$, Lemma 2, $C_b(X)$, Theorem 8 |
| [`SeriesSymmetry.lean`](Papers/arxiv_2101_03421/SeriesSymmetry.lean) | Composition-harmonic sums $S_n^{(k)}$ (`compHarmonicSum`); power series $(-\log(1 - X))^k$; `MultipleZeta.multipleHarmonicUnit` bridge; real convergence (`hasSum_compHarmonicSum_mul_pow`); MZV evaluation (`tsum_compHarmonicSum_div_factorial_eq_multipleZeta`); series symmetry (`symmetry_series_representation`) and $\zeta(a + 1)$ corollary (`zeta_succ_eq_compHarmonicSum`) | Section 4: Example 9, Theorem 10 (series part) and Corollary |
| [`BetaGenerating.lean`](Papers/arxiv_2101_03421/BetaGenerating.lean) | Generating function $f(x, y) = (1 + x + y)B(1 + x, 1 + y)$ (`nielsenBetaProd`), Gamma quotient (`nielsenBetaProd_eq_gamma_div`), exponential/infinite-product factorization (`hasProd_nielsenBetaProd`), ray power series of $B(1+wu, 1+wv)$, and Leibniz differentiation under the integral (`iteratedDeriv_nielsenBetaProd_eq_nielsenLz`) | Section 3: Equation (1), product expansion, Lemma 1 |
| [`PartitionRelation.lean`](Papers/arxiv_2101_03421/PartitionRelation.lean) | Partition-indexed series expansion (`hasSum_nielsenBetaProd_partGe`); degree-$N$ polynomial identity (`sum_partGe_two_poly_eq_nielsenLz`); complex and real partition-represented relations (`ofReal_nielsenLz_eq_sum_partitionCoeff`, `nielsenLz_eq_sum_partitionCoeff`, `nielsenLz_eq_sum_partitionCoeff_le_right`, `nielsenLz_eq_sum_partitionCoeff_le_min`) | Section 3: Equations (2)–(3), Theorem 7 (generalized to $a, b \ge 1$) |
| [`Properties.lean`](Papers/arxiv_2101_03421/Properties.lean) | Bose–Einstein integral for $Lz(a, 1)$ (`nielsenLz_one_right_eq_bose_integral`, `nielsenLz_one_right_eq_zeta`); Euler identity $\zeta(3) = \zeta(2, 1)$ via $Lz(2, 1) = Lz(1, 2)$ (`zeta_three_eq_multipleZeta_two_one`); Laplace-integral bridge from $Lz(a, b)$ to $\sum S_n^{(b)} / n^a$ (`nielsenLz_eq_tsum_compHarmonicSum`); trigonometric substitution $t = \sin^2\theta$ (`lzIntegral_eq_trig_integral`, `nielsenLz_eq_trig_integral`) | Section 4: Proposition 2, Example 9, Theorem 10 integral bridge, Proposition 4 |
| [`TwoPartFormula.lean`](Papers/arxiv_2101_03421/TwoPartFormula.lean) | Case I odd two-part formula (`nielsenLz_two_mul_sub_one_two`), amended Case II even formula (`nielsenLz_two_mul_sub_two_two`), repaired unified formula (`nielsenLz_two_right`), $Lz(2, 2) = -\frac{1}{4}\zeta(4)$, and three Proposition 3 counterexamples | Section 4: Proposition 3 |
| [`Obstruction.lean`](Papers/arxiv_2101_03421/Obstruction.lean) | Ring $\mathbb{Q}(\pi)[Z_3, Z_5, \dots]$ (`FormalZetaPoly`) over `QPi`, even-odd splitting, target set `oddTargetSet` bounds for $N \ge 20$, unconditional formal obstruction (`exists_not_mem_formalLzSpan`), Remark 2 conditional real-span corollaries, and the line-768 $r_2$-bound counterexample (`thm11_line768_r2_bound_counterexample`) | Section 5: Theorem 11 and Remark 2 |
| [`Examples.lean`](Papers/arxiv_2101_03421/Examples.lean) | Exact evaluations, logarithmic integrals, multiple zeta identities, and $\pi$-simplified expressions for $N = 3, 4, 5, 6, 7, 8, 9$, including `partGe_two_six_supports`, repaired `eq_three_six_repaired`, and `section5_N6_line652_counterexample` | Section 5: $N = 3, \dots, 9$ |

## Canonical Shared Carriers Reused

- Partitions: `Nat.Partition N`, `Nat.Partition.indiscrete` (`Mathlib.Combinatorics.Enumerative.Partition.Basic`).
- Analytic special functions & constants: `riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`), `Complex.Gamma`, `Complex.betaIntegral` (`Mathlib.Analysis.SpecialFunctions.Gamma.Beta`), `Real.eulerMascheroniConstant` (`Mathlib.NumberTheory.Harmonic.EulerMascheroni`), `TauCeti.taylorSeries` (`TauCeti.Analysis.Analytic.TaylorSeries`), and `TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries`.
- Multiple zeta values & even zeta formulas: `MultipleZeta.multipleZeta`, `MultipleZeta.nielsenPolylog`, `MultipleZeta.multipleHarmonicUnit`, `MultipleZeta.multipleZeta_two_one_eq_three` (`PaperLib.NumberTheory.MultipleZeta.Duality`), and `Harmonic.riemannZeta_*` (`PaperLib.NumberTheory.Harmonic.OddHarmonic`).
- Algebraic structures: `MvPolynomial`, `PowerSeries`, and `IntermediateField.adjoin ℚ {(Real.pi : ℝ)}`.
