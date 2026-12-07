# Formalization of `arXiv:2103.15291v2` — *Recurrence relations of poly-Cauchy numbers by the $r$-Stirling transform*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file documents mathematical statement discrepancies encountered while formalizing Takao Komatsu,
*Recurrence relations of poly-Cauchy numbers by the $r$-Stirling transform* (`arXiv:2103.15291v2`,
`main.tex`). Every item below affects compiled text prior to
`\end{document}`, is verified by a compiling Lean 4 counterexample satisfying all standing and local
assumptions of the paper (in `namespace Papers.arxiv_2103_15291`), and is paired with the proved
amended theorem.

---

### 1. Exponent of $q$ in Theorem 5 (``, Section 5, line 543)

- **Source location**: `main.tex`, Section 5, Theorem 5
  (``, lines 540–545), in `arXiv:2103.15291v2`.
- **Note**: For integers $n, r, k$ with $n \ge r \ge 1$ and $q \in \mathbb{R}$, line 543
  prints
  $$\sum_{j=r}^n \genfrac{\{}{\}}{0pt}{}{n}{j}_r c_j^{(k)}(q) = \sum_{\ell=1}^r (-1)^{r-\ell}\genfrac{[}{]}{0pt}{}{r}{\ell}\sum_{i=0}^{n-r+\ell}\binom{n-r+\ell}{i}\frac{q^{n-i}}{(i+1)^k},$$
  with exponent $q^{n-i}$ instead of $q^{n-r+\ell-i}$. The proof of Theorem 5 on line 563 and the
  $k = 1$ specialization in the Remark on line 552 both use the intended exponent $q^{n-r+\ell-i}$
  (which coincides with $q^{n-i}$ when $r = 1$ or $q = 1$, and is also required for the $q = 0$
  specialization on line 554 to recover Theorem 1).
- **Lean counterexamples**:
  - `sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_neg_one`
    (`Papers/arxiv_2103_15291/MainResults.lean`): at $(n, r, k, q) = (2, 2, 1, -1)$, the left-hand
    side equals $5/6$, whereas the printed right-hand side with $q^{n-i}$ equals $-1/6$.
  - `sum_rStirlingSecond_mul_polyCauchyFirstPoly_printed_counterexample_two`
    (`Papers/arxiv_2103_15291/MainResults.lean`): at $(n, r, k, q) = (2, 2, 1, 2)$, the left-hand
    side equals $23/6$, whereas the printed right-hand side equals $4/3$.
- **Formalized statement**: `sum_rStirlingSecond_mul_polyCauchyFirstPoly` (and its polynomial form
  `sum_rStirlingSecond_mul_polyCauchyFirst_poly` in `ℚ[X]`) in
  `Papers/arxiv_2103_15291/MainResults.lean`, replacing $q^{n-i}$ by $q^{n-r+\ell-i}$.

---

### 2. Summation Range, Sign, and Monomial Exponent in Theorem 6 (``, Section 5, line 585)

- **Source location**: `main.tex`, Section 5, Theorem 6
  (``, lines 582–588), in `arXiv:2103.15291v2`.
- **Note**: For integers $n, r, k$ with $n \ge r \ge 1$ and $q \in \mathbb{R}$, line 585
  prints
  $$\sum_{j=r}^n \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(q) = \sum_{\ell=0}^{r-1} (-1)^{r-\ell}\genfrac{[}{]}{0pt}{}{r}{\ell}\sum_{i=0}^{n-r+\ell}\binom{n-r+\ell}{i}\frac{(-q)^{n-r-\ell} q^{-i}}{(i+1)^k}.$$
  Here the outer index range $0 \le \ell \le r - 1$ omits $\ell = r$ (while
  $\genfrac{[}{]}{0pt}{}{r}{0} = 0$ for $r \ge 1$), the outer sign is $(-1)^{r-\ell}$ rather than
  $(-1)^n$, and the power of $q$ is printed with negative exponents $(-q)^{n-r-\ell} q^{-i}$ rather
  than $q^{n-r+\ell-i}$.
- **Lean counterexamples**:
  - `sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_one`
    (`Papers/arxiv_2103_15291/MainResults.lean`): at $(n, r, k, q) = (1, 1, 1, 1)$, the left-hand
    side equals $-3/2$, whereas the printed right-hand side evaluates to $0$.
  - `sum_rStirlingSecond_mul_polyCauchySecondPoly_printed_counterexample_two`
    (`Papers/arxiv_2103_15291/MainResults.lean`): at $(n, r, k, q) = (2, 2, 1, 2)$, the left-hand
    side equals $53/6$, whereas the printed right-hand side evaluates to $5/8$.
- **Formalized statement**: `sum_rStirlingSecond_mul_polyCauchySecondPoly` (and its polynomial form
  `sum_rStirlingSecond_mul_polyCauchySecond_poly` in `ℚ[X]`) in
  `Papers/arxiv_2103_15291/MainResults.lean`:
  $$\sum_{j=r}^n \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)}(q) = \sum_{\ell=1}^r (-1)^n \genfrac{[}{]}{0pt}{}{r}{\ell}\sum_{i=0}^{n-r+\ell}\binom{n-r+\ell}{i}\frac{q^{n-r+\ell-i}}{(i+1)^k},$$
  which reduces at $q = 0$ to Theorem 3 (`sum_rStirlingSecond_mul_polyCauchySecondPoly_zero`).

---

### 3. Parity Factor in Corollary 1 (``, Section 6, line 627) and Unit-Cube Integral Displays (lines 602–620)

- **Source location**: `main.tex`, Section 6, lines 602–620 and
  Corollary 1 (``, lines 623–630), in `arXiv:2103.15291v2`.
- **Note**:
  1. In Corollary 1, the second identity (line 627) prints
     $\sum_{j=r}^n \genfrac{\{}{\}}{0pt}{}{n}{j}_r \widehat{c}_j^{(k)} = \widehat{c}_{r, n-r+1}^{(k)}$.
     By Theorem 3 (``, line 338), the left-hand side carries $(-1)^n$, whereas by the
     Stirling expansion on line 617, $\widehat{c}_{r, n-r+1}^{(k)}$ carries $(-1)^r$; the two sides
     therefore differ by the parity factor $(-1)^{n-r}$.
  2. In the background integral display for $\widehat{c}_{n, \alpha}^{(k)}$ on line 613, the leading
     factor of the integrand is printed as $(-x_1 \cdots x_k)^\alpha$ rather than
     $-(x_1 \cdots x_k)^\alpha$ (equivalently $(-1)^n (x_1 \cdots x_k)^\alpha \prod_{s=1}^{n-1}
     (x_1 \cdots x_k + s)$ for $n \ge 1$).
  3. On lines 602–605 and 611–614, the unit-cube integral displays are stated for all $n \ge 0$
     using $(x_1 \cdots x_k)^\alpha \prod_{s=1}^{n-1} (x_1 \cdots x_k \mp s)$. That integrand holds
     for all $n \ge 1$, whereas at $n = 0$ (where the trailing product is empty) the integral of
     $(x_1 \cdots x_k)^\alpha$ equals $(\alpha + 1)^{-k}$ rather than
     $c_{0,\alpha}^{(k)} = \widehat{c}_{0,\alpha}^{(k)} = \alpha^{-k}$, which corresponds to the
     exponent $\alpha - 1$ ($\int_{[0, 1]^k} (x_1 \cdots x_k)^{\alpha - 1}\,\mathrm{d}x =
     \alpha^{-k}$ for $\alpha > 0$).
- **Lean counterexamples**:
  - `sum_rStirlingSecond_mul_polyCauchySecond_printed_counterexample`
    (`Papers/arxiv_2103_15291/Annihilation.lean`): at $(n, r, k) = (2, 1, 1)$, the left-hand side of
    line 627 equals $1/3$, whereas $\widehat{c}_{1, 2}^{(1)} = -1/3$.
  - `integral_Icc_neg_sq_ne_shiftedPolyCauchySecond` (`Papers/arxiv_2103_15291/Defs.lean`): at
    $(n, k, \alpha) = (1, 1, 2)$, $\int_0^1 (-x)^2\,\mathrm{d}x = 1/3$, whereas
    $\widehat{c}_{1, 2}^{(1)} = -1/3$.
  - `integral_unitCube_shiftedPolyCauchyFirst_zero_printed_ne` (`Papers/arxiv_2103_15291/Defs.lean`):
    at $(n, k, \alpha) = (0, 1, 1)$, $\int_0^1 x^1\,\mathrm{d}x = 1/2$, whereas $c_{0, 1}^{(1)} = 1$.
- **Amended statements**: `sum_rStirlingSecond_mul_polyCauchySecond_eq_shifted` and
  `sum_rStirlingSecond_mul_polyCauchySecond_eq_integral_unitCube`
  (`Papers/arxiv_2103_15291/Annihilation.lean`), together with
  `integral_unitCube_shiftedPolyCauchyFirst` ($n \ge 1$),
  `integral_unitCube_shiftedPolyCauchyFirst_zero` ($n = 0$),
  `integral_unitCube_shiftedPolyCauchySecond` ($n \ge 1$),
  `integral_unitCube_shiftedPolyCauchySecond_zero` ($n = 0$), and
  `neg_integral_unitCube_neg_sub_eq_shiftedPolyCauchySecond` (`Papers/arxiv_2103_15291/Defs.lean`).

---

### 4. Cycle-Index Generating Series (Section 6, lines 639, 643) and Corollary 2 (``, lines 659–660)

- **Source location**: `main.tex`, Section 6, lines 638–644 and
  Corollary 2 (``, lines 652–663), in `arXiv:2103.15291v2`.
- **Note**:
  1. Line 639 prints $\sum_{i=0}^\infty \Omega_i(t)\frac{x^i}{i!} = \exp\!\left(\sum_{k=1}^\infty t_k \frac{x^k}{k!}\right)$
     (and line 643 prints $(t_2/2)^{a_1}$ for $(t_2/2)^{a_2}$), whereas the explicit partition sum
     on line 643 and Wang–Jia's harmonic identity (``, lines 647–649) use the
     cycle-index / modified Bell polynomial generated by
     $\exp\!\left(\sum_{k=1}^\infty t_k \frac{x^k}{k}\right)$.
  2. In Corollary 2 ($k \ge 1$), the second identity (line 659) inherits the $q^{n-i}$ exponent slip
     from Theorem 5 at $q = -1$, printing $(-1)^{n-r+\ell}$ instead of
     $(-1)^{r-\ell}(-1)^{n-r+\ell} = (-1)^n$; the third identity (line 660) inherits the outer
     summation range $0 \le \ell \le r - 1$ from Theorem 6 instead of $1 \le \ell \le r$.
- **Lean counterexamples**:
  - `cycleBellPoly_three_const_one_ne_bell` (`Papers/arxiv_2103_15291/HarmonicBell.lean`): at
    $(i, m, n) = (3, 1, 0)$ in ``, $\Omega_3(1, 1, 1) = 6$, whereas the exponential
    Bell number from $\exp(\sum_{k \ge 1} x^k / k!)$ is $B_3 = 5$.
  - `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_printed_counterexample`
    (`Papers/arxiv_2103_15291/Annihilation.lean`): at $(n, r, k) = (2, 2, 1)$, the left-hand side of
    line 659 equals $5/6$, whereas the printed right-hand side equals $-1/6$.
  - `sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_printed_counterexample`
    (`Papers/arxiv_2103_15291/Annihilation.lean`): at $(n, r, k) = (1, 1, 1)$, the left-hand side of
    line 660 equals $1/2$, whereas the printed right-hand side over $0 \le \ell \le 0$ equals $0$.
- **Amended statements**: `exp_subst_sum_div_eq_cycleBellSeries`,
  `cycleBellPoly_eq_sum_partitions`, and
  `factorial_mul_choose_mul_alternating_sum_eq_cycleBellPoly`
  (`Papers/arxiv_2103_15291/HarmonicBell.lean`), together with
  `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_eq_cycleBellPoly` and
  `sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_eq_cycleBellPoly`
  (`Papers/arxiv_2103_15291/Annihilation.lean`).

---

### 5. Upper Summation Limit in Theorem 8 (``, Section 7, line 712)

- **Source location**: `main.tex`, Section 7, Theorem 8
  (``, lines 709–715 and line 734), in `arXiv:2103.15291v2`.
- **Note**: For $n \ge k + 2$, line 712 prints
  $$\sum_{l=0}^k \genfrac{\{}{\}}{0pt}{}{n+1}{n-l+1}_{n-k} \widehat{c}_{n-l}^{(-k)} = 0,$$
  with upper limit $k$ rather than $k + 1$. Both the first line of the proof (line 733:
  $\sum_{l=0}^{k+1}$) and all three worked cases $k = 0, 1, 2$ in the Remark on lines 720–728
  include the $l = k + 1$ summand $\genfrac{\{}{\}}{0pt}{}{n+1}{n-k}_{n-k} \widehat{c}_{n-k-1}^{(-k)}
  = (n - k)^{k+1} \widehat{c}_{n-k-1}^{(-k)}$.
- **Lean counterexamples**:
  - `sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_one`
    (`Papers/arxiv_2103_15291/Annihilation.lean`): at $(k, n) = (1, 3)$ (satisfying $n \ge k + 2$
    and $k \ge 1$), the partial sum over $0 \le l \le 1$ equals $8 \ne 0$, while adding the $l = 2$
    term $-8$ yields $0$.
  - `sum_rStirlingSecond_mul_polyCauchySecond_neg_printed_counterexample_zero`
    (`Papers/arxiv_2103_15291/Annihilation.lean`): at $(k, n) = (0, 2)$, the partial sum over
    $l = 0$ equals $2 \ne 0$.
- **Formalized statement**: `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero` (for $n \ge k + 2$,
  and `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le` for $n \ge k + 1$) in
  `Papers/arxiv_2103_15291/Annihilation.lean`:
  $$\sum_{l=0}^{k+1} \genfrac{\{}{\}}{0pt}{}{n+1}{n-l+1}_{n-k} \widehat{c}_{n-l}^{(-k)} = 0.$$

---

### 6. Minor Notation & Boundary-Remark Slips (Section 2, lines 204 & 208; Section 3, lines 317 & 331)

- **Section 2, lines 204 & 208**: The display equations $\genfrac{\{}{\}}{0pt}{}{n}{m} =
  \genfrac{[}{]}{0pt}{}{n}{m}_0$ and $\genfrac{\{}{\}}{0pt}{}{n}{m} = \genfrac{[}{]}{0pt}{}{n}{m}_1$
  ($n > 0$) use the first-kind macro `\stf` in place of `\sts` on the right-hand side; witnessed at
  $(n, m) = (3, 1)$ by `stirlingSecond_three_one_ne_rStirlingFirst_zero_one`
  (`Papers/arxiv_2103_15291/Annihilation.lean`), with the intended specializations proved as
  `Nat.rStirlingSecond_zero_left` and `Nat.rStirlingSecond_one_left` in
  `PaperLib/Combinatorics/Enumerative/RStirling.lean`.
- **Section 3, Remark line 317**: In the $n = r - 1$ boundary check after Theorem 2, the first line
  prints $\sum_{\ell=0}^{r-1}$ before reindexing to $1 \le i + 1 \le \ell \le r$ on line 318;
  witnessed at $(r, k) = (1, 1)$ by `polyCauchyFirst_pred_printed_range_counterexample` and proved
  with $\sum_{\ell=1}^r$ in `polyCauchyFirst_pred_derivation`
  (`Papers/arxiv_2103_15291/MainResults.lean`).
- **Section 3, line 331**: In the $k = 1$ classical Cauchy generating display
  $\frac{x}{(1 + x)\log(1 + x)} = \sum_{n=0}^\infty \widehat{c}_n^{(k)} \frac{x^n}{n!}$, the
  superscript $(k)$ is printed instead of $\widehat{c}_n = \widehat{c}_n^{(1)}$; witnessed at
  $(n, k) = (1, 2)$ by `cauchySecond_one_ne_polyCauchySecond_two_one` ($\widehat{c}_1 = -1/2 \ne
  -1/4 = \widehat{c}_1^{(2)}$) and proved for $k = 1$ in
  `one_add_X_mul_log_mul_polyCauchySecondSeries_one` (`Papers/arxiv_2103_15291/Defs.lean`).

## Source & Attribution

- **Title**: *Recurrence relations of poly-Cauchy numbers by the $r$-Stirling transform*
- **Author(s)**: Takao Komatsu (Department of Mathematical Sciences, School of Science, Zhejiang Sci-Tech University)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (`SOURCE_LICENSE.txt`).
- **Source**: https://arxiv.org/abs/2103.15291 (`arXiv:2103.15291v2`, submitted 2021-03-28; arXiv math.NT (2021);main.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2103_15291/`, `Papers/arxiv_2103_15291.lean`, and `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:2103.15291v1`, including formal proofs and repairs of typographical discrepancies documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Root umbrella**: `Papers/arxiv_2103_15291.lean` (`Papers.arxiv_2103_15291`)
- **Formalized scope**: All Sections 1–7 of `arXiv:2103.15291v2` — including Broder's $r$-Stirling numbers of both kinds (recursive, combinatorial, generating-function, orthogonality, linear-inversion, and monotone-tuple product characterizations), poly-Cauchy numbers and polynomials of both kinds (with formal exponential generating power series), shifted poly-Cauchy numbers (with $k$-fold unit-cube Lebesgue integral representations for both $n \ge 1$ and $n = 0$), Wang–Jia cycle-index Bell polynomials (bridged to `PaperLib`'s `Combinatorics.completeBellPoly`) and generalized harmonic sum identities, Lemma 1, Theorems 1–8, Corollaries 1–2, and all worked special-case remarks and notices. All paper-specific declarations reside in `namespace Papers.arxiv_2103_15291`.
- **Statement discrepancies**: Six compiled-source typographical/index discrepancies (in Theorems 5, 6, and 8, Corollaries 1 and 2, and background/remark display lines) are documented with compiling Lean counterexamples and proved sharp amended theorems in [Formalization Notes](#formalization-notes).

---

## Mathematical Overview

1. **Broder's $r$-Stirling Numbers (`PaperLib/Combinatorics/Enumerative/RStirling.lean`, `PaperLib/Combinatorics/RStirlingFirst/Basic.lean`)**:
   - Defines unsigned $r$-Stirling numbers `Nat.rStirlingFirst`, `Nat.rStirlingSecond`, and signed `Nat.signedRStirlingFirst`, proving triangular recurrences, $r = 0$ and $r = 1$ classical Stirling reductions, and combinatorial enumerations of $r$-separated finite set partitions (`Finpartition.card_filter_card_parts_eq_rStirlingSecond`) and $r$-cycle-separated permutations (`Equiv.Perm.card_filter_orbitCount_pairwise_not_sameCycle`).
   - Establishes rising/falling Pochhammer polynomial generating functions, the formal column power-series identity `PowerSeries.prod_one_sub_mul_rStirlingSecondColSeries`, two-sided orthogonality, bidirectional $r$-Stirling linear inversion (`Nat.rStirling_inversion_iff`, `Nat.rStirling_succ_inversion_iff`), and Broder's monotone-tuple product formula (`Nat.rStirlingSecond_add_eq_sum_monotone_prod`).
2. **Poly-Cauchy Numbers, Polynomials, Generating Series & Unit-Cube Integrals (`Defs.lean`)**:
   - Defines `polyCauchyFirst`, `polyCauchySecond`, classical `cauchyFirst` and `cauchySecond`, `polyCauchyFirstQPoly`, `polyCauchySecondQPoly`, `polyCauchyFirstPoly`, `polyCauchySecondPoly`, and shifted `shiftedPolyCauchyFirst` and `shiftedPolyCauchySecond` for all integer indices $k \in \mathbb{Z}$.
   - Proves formal exponential generating power-series compositions $\mathrm{Lif}_k(\pm\log(1+X))$ (`subst_polylogFactorial_log`, `subst_polylogFactorial_neg_log`), classical $k = 1$ generating equations, $(1+X)^{\pm z}$ polynomial generating identities, and $k$-fold unit-cube Lebesgue integral representations (`integral_unitCube_shiftedPolyCauchyFirst`, `integral_unitCube_shiftedPolyCauchyFirst_zero`, `integral_unitCube_shiftedPolyCauchySecond`, `integral_unitCube_shiftedPolyCauchySecond_zero`).
3. **Cycle-Index Bell Polynomials & Wang–Jia Harmonic Identity (`HarmonicBell.lean`)**:
   - Defines `cycleBellPoly` over general semirings, proves its bridge `cycleBellPoly_eq_completeBellPoly` to `PaperLib`'s `Combinatorics.completeBellPoly`, its formal exponential generating identity $\sum_{i \ge 0} \Omega_i(t) X^i / i! = \exp(\sum_{k \ge 1} t_k X^k / k)$ (`exp_subst_sum_div_eq_cycleBellSeries`) and explicit partition-tuple expansion (`cycleBellPoly_eq_sum_partitions`), and Wang–Jia's generalized harmonic identity (`factorial_mul_choose_mul_alternating_sum_eq_cycleBellPoly`).
4. **$r$-Stirling Convolutions, Main Transform Identities & Annihilation Formulas (`StirlingIdentities.lean`, `MainResults.lean`, `Annihilation.lean`)**:
   - Proves Lemma 1 (`sum_stirlingFirst_mul_rStirlingFirst_of_le`, `sum_stirlingFirst_mul_rStirlingFirst_of_ge`), the shifted binomial-$r$-Stirling expansion `` (`stirlingFirst_eq_alternating_sum_choose_mul_rStirlingFirst`), and general $r$-Stirling transform master lemmas over arbitrary commutative rings.
   - Proves Theorems 1–4 (`sum_rStirlingSecond_mul_polyCauchyFirst`, `sum_rStirlingSecond_succ_mul_polyCauchyFirst`, `sum_rStirlingSecond_mul_polyCauchySecond`, `sum_rStirlingSecond_succ_mul_polyCauchySecond`), the repaired polynomial Theorems 5–6 (`sum_rStirlingSecond_mul_polyCauchyFirstPoly`, `sum_rStirlingSecond_mul_polyCauchySecondPoly`), the universal $q = 1$ second-kind non-equality (`sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ_of_le`), Corollaries 1–2, and the negative-index annihilation Theorems 7–8 (`sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero`, `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero`) together with their monotone-product forms and low-order recurrence specializations.

---

## Section-to-Module Correspondence

| Paper Section & Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 & 2: $r$-Stirling numbers, recurrences (``), OGFs, orthogonality (``, ``), inversion (``, ``) | `PaperLib/Combinatorics/Enumerative/RStirling.lean`, `PaperLib/Combinatorics/RStirlingFirst/Basic.lean` | `Nat.rStirlingFirst`, `Nat.rStirlingSecond`, `Nat.signedRStirlingFirst`, `Finpartition.card_filter_card_parts_eq_rStirlingSecond`, `Equiv.Perm.card_filter_orbitCount_pairwise_not_sameCycle`, `Nat.sum_rStirlingFirst_mul_X_pow`, `PowerSeries.prod_one_sub_mul_rStirlingSecondColSeries`, `Nat.sum_signedRStirlingFirst_mul_rStirlingSecond`, `Nat.sum_rStirlingSecond_mul_signedRStirlingFirst`, `Nat.rStirling_inversion_iff`, `Nat.rStirlingSecond_add_eq_sum_monotone_prod` |
| Sec. 1 & 3: Poly-Cauchy numbers $c_n^{(k)}$, $\widehat{c}_n^{(k)}$ (``, ``) & formal EGFs | `Papers/arxiv_2103_15291/Defs.lean` | `polyCauchyFirst`, `polyCauchySecond`, `cauchyFirst`, `cauchySecond`, `polylogFactorial`, `subst_polylogFactorial_log`, `subst_polylogFactorial_neg_log`, `log_mul_polyCauchyFirstSeries_one`, `one_add_X_mul_log_mul_polyCauchySecondSeries_one`, `cauchySecond_one_ne_polyCauchySecond_two_one` |
| Sec. 3: Theorems 1–4 (``, ``, ``, ``) & Remarks | `Papers/arxiv_2103_15291/MainResults.lean` | `sum_rStirlingSecond_mul_polyCauchyFirst`, `sum_rStirlingSecond_succ_mul_polyCauchyFirst`, `sum_rStirlingSecond_mul_polyCauchySecond`, `sum_rStirlingSecond_succ_mul_polyCauchySecond`, `sum_rStirlingSecond_four_mul_polyCauchyFirst`, `sum_rStirlingSecond_three_succ_mul_cauchyFirst`, `polyCauchyFirst_pred_derivation` |
| Sec. 4: Lemma 1 (``), ``, and `` | `Papers/arxiv_2103_15291/StirlingIdentities.lean`, `MainResults.lean` | `stirlingFirst_eq_sum_mul_rStirlingFirst`, `sum_stirlingFirst_mul_rStirlingFirst_of_le`, `sum_stirlingFirst_mul_rStirlingFirst_of_ge`, `stirlingFirst_six_three_decompositions`, `stirlingFirst_eq_alternating_sum_choose_mul_rStirlingFirst`, `polyCauchyFirst_eq_sum_rStirlingFirst` |
| Sec. 5: Poly-Cauchy polynomials (``, ``), Theorems 5–6 (``, ``), Remarks & Notice | `Papers/arxiv_2103_15291/Defs.lean`, `MainResults.lean` | `polyCauchyFirstQPoly`, `polyCauchySecondQPoly`, `polyCauchyFirstPoly`, `polyCauchySecondPoly`, `binomialSeries_mul_polyCauchyFirstSeries`, `binomialSeries_neg_mul_polyCauchySecondSeries`, `sum_rStirlingSecond_mul_polyCauchyFirstPoly`, `sum_rStirlingSecond_mul_polyCauchySecondPoly`, `sum_rStirlingSecond_mul_polyCauchyFirstPoly_one_left`, `sum_rStirlingSecond_mul_polyCauchyFirstPoly_one`, `sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ_of_le`, `sum_rStirlingSecond_mul_polyCauchySecondPoly_one_ne_succ` |
| Sec. 6: Shifted poly-Cauchy numbers, unit-cube integrals, Corollary 1 (``) | `Papers/arxiv_2103_15291/Defs.lean`, `Annihilation.lean` | `shiftedPolyCauchyFirst`, `shiftedPolyCauchySecond`, `integral_unitCube_shiftedPolyCauchyFirst`, `integral_unitCube_shiftedPolyCauchyFirst_zero`, `integral_unitCube_shiftedPolyCauchySecond`, `integral_unitCube_shiftedPolyCauchySecond_zero`, `sum_rStirlingSecond_mul_polyCauchyFirst_eq_shifted`, `sum_rStirlingSecond_mul_polyCauchySecond_eq_shifted` |
| Sec. 6: Cycle-index Bell polynomials, ``, Corollary 2 (``) | `Papers/arxiv_2103_15291/HarmonicBell.lean`, `Annihilation.lean` | `cycleBellPoly`, `cycleBellPoly_eq_completeBellPoly`, `exp_subst_sum_div_eq_cycleBellSeries`, `cycleBellPoly_eq_sum_partitions`, `factorial_mul_choose_mul_alternating_sum_eq_cycleBellPoly`, `sum_rStirlingSecond_succ_mul_polyCauchySecond_eq_cycleBellPoly`, `sum_rStirlingSecond_mul_polyCauchyFirstPoly_neg_one_eq_cycleBellPoly`, `sum_rStirlingSecond_mul_polyCauchySecondPoly_neg_one_eq_cycleBellPoly` |
| Sec. 7: Annihilation Theorems 7–8 (``, ``) & Remarks | `Papers/arxiv_2103_15291/Annihilation.lean` | `sum_rStirlingSecond_mul_polyCauchyFirst_neg_eq_zero`, `sum_monotone_prod_mul_polyCauchyFirst_neg_eq_zero`, `polyCauchyFirst_neg_three_recurrence`, `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero_of_le`, `sum_rStirlingSecond_mul_polyCauchySecond_neg_eq_zero`, `sum_monotone_prod_mul_polyCauchySecond_neg_eq_zero`, `polyCauchySecond_neg_two_recurrence`, `polyCauchy_annihilation_and_shifted_witness` |
