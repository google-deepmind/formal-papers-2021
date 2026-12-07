# Normality of the Thue–Morse Function for Finite Fields Along Polynomial Values (`arXiv:2106.12218`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Normality of the Thue-Morse function for finite fields along polynomial values*
- **Author(s)**: Mehdi Makhul, Arne Winterhof
- **Copyright**: Copyright © 2022 Mehdi Makhul, Arne Winterhof (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12218 (`arXiv:2106.12218v1`); DOI: https://doi.org/10.1007/s40993-022-00335-8; Research in Number Theory (Rank #121)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, character-sum reductions, pattern-count bounds, non-uniformity results, asymptotic $r$-normality and $p$-normality theorems, and non-coprime counterexamples of Mehdi Makhul and Arne Winterhof, *"Normality of the Thue-Morse function for finite fields along polynomial values"* (`arXiv:2106.12218`, `main.tex`).

- **Section coverage**: All mathematical definitions and theorems in **Sections 1.2–6** and **Section 7.1** are formalized. **Sections 7.2–7.5** of the paper consist of expository remarks on related literature (missing digits, restricted shift sets, Swaenepoel's optimal bounds, pseudorandom number generators, and the Rudin–Shapiro function) and do not contain theorems proved in the source paper.
- **Statement discrepancies**: Three statements in `main.tex` require side conditions or refinements (`Lemma \ref{th:momo}`, `Theorem \ref{Xd}` Part 1 and its $r$-normality remark, and `Theorem \ref{arb}` Part 3). Each discrepancy is documented with a compiling Lean counterexample on genuine finite-field objects and a repaired theorem; see [Formalization Notes](#formalization-notes) and [`Papers.arxiv_2106_12218.Errata`](Papers/arxiv_2106_12218/Errata.lean).
- **Strengthenings proved**:
  - `exists_patternSet_eq_empty_of_natDegree_lt_s` proves `Theorem \ref{arb}` Part 2 for **all** $1 \le d$ and $d + 1 \le s \le q$ (covering both $d < p$ and $d \ge p$, without requiring $\gcd(d, q) = 1$) via a finite-difference Reed–Muller box construction when $s \le r$ and pigeonhole cardinality when $s > r$.
  - `abs_card_patternSet_inv_sub_le` proves `Theorem \ref{inv}` for all $1 \le d < q$, including the boundary case $d = q - 1$ alongside the rational-function regime $1 \le d < q - 1$.
  - `monomial_exists_patternSet_eq_empty_of_injective` and `exists_patternSet_eq_empty_of_natDegree_mul_finrank_lt` hold for arbitrary $\alpha : \mathrm{Fin}\; s \to \mathbb{F}_q$ without requiring $s \le q$ or injectivity of $\alpha$, `monomial_patternSet_bound` drops the top-digit nonvanishing hypothesis $d_{n-1} \ne 0$, and `abs_card_patternSet_sub_le_of_coprime` holds for all $1 \le d$ coprime to $q$ without requiring $d < q$.

## Module Structure & Source Mapping

The top-level entry point [`Papers/arxiv_2106_12218.lean`](Papers/arxiv_2106_12218/) re-exports five modules inside `namespace Papers.arxiv_2106_12218`:

| Module | Source sections (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2106_12218/Defs.lean) | Sections 1.2 & 3 (`lines 90–109, 318–367`) | `dualBasis`, `dualBasisSum`, `dualBasisSum_ne_zero`, `thueMorse`, `thueMorse_eq_trace_dualBasisSum`, `patternSetFun`, `patternSet`, `linCombPoly`, `abs_card_patternSetFun_sub_le`, `abs_card_patternSet_sub_le`, `abs_card_patternSet_sub_le_weil`, `exists_patternSet_eq_empty_of_sum_mul_thueMorse_eq_const` |
| [`Monomials.lean`](Papers/arxiv_2106_12218/Monomials.lean) | Sections 1.3 & 4 (`lines 129–190, 369–498`) | `card_patternSet_X_pow_mul_prime_pow`, `monomial_patternSet_bound`, `monomial_patternSet_bound_digits`, `monomial_exists_patternSet_eq_empty`, `monomial_exists_patternSet_eq_empty_of_injective`, `corollary_monomial_dichotomy`, `monomial_r_normality_uniform`, `tendsto_card_patternSet_div_r_normality`, `monomial_p_normality_uniform`, `tendsto_card_patternSet_div_p_normality` |
| [`RationalFuncs.lean`](Papers/arxiv_2106_12218/RationalFuncs.lean) | Sections 1.3 & 5 (`lines 195–212, 501–561`) | `pow_card_sub_one_sub_eq_pow_inv`, `abs_card_patternSetFun_inv_sub_le_of_not_dvd`, `abs_card_patternSetFun_inv_sub_le`, `abs_card_patternSet_inv_sub_le`, `tendsto_card_patternSetFun_inv_div_atTop_r`, `tendsto_card_patternSetFun_inv_div_atTop_p` |
| [`ArbitraryPolys.lean`](Papers/arxiv_2106_12218/ArbitraryPolys.lean) | Sections 1.2, 1.3, 6 & 7.1 (`lines 112–122, 214–247, 563–708`) | `abs_card_patternSet_sub_le_of_coprime`, `dartyge_sarkozy_card_patternSet_sub_le`, `abs_card_patternSet_X_pow_prime_sub_le`, `exists_patternSet_eq_empty_of_natDegree_lt_s`, `exists_patternSet_eq_empty_of_natDegree_mul_finrank_lt`, `dichotomy_card_patternSet_of_natDegree_lt_prime`, `tendsto_card_patternSet_div_atTop_r`, `tendsto_card_patternSet_div_atTop_p`, `exists_patternSet_eq_empty_of_eq_inv_mul_pow_sub`, `counterexample_coprime_galoisField_2_4`, `exists_counterexample_coprime_galoisField_2_4` |
| [`Errata.lean`](Papers/arxiv_2106_12218/Errata.lean) | Counterexamples (`lines 129–148, 179–184, 232–236, 281–286`) | `exists_basis_dualBasisSum_eq_one`, `erratum_momo_counterexample`, `erratum_Xd_part1_counterexample_three`, `erratum_Xd_r_normality_disproof`, `erratum_Xd_part1_counterexample_seven`, `erratum_arb_part3_counterexample` |

### Shared Upstream Prerequisites

Canonical finite-field exponential sum bounds used across `Defs.lean`, `RationalFuncs.lean`, and `Errata.lean` are imported from `PaperLib` and `TauCeti`:

- `PaperLib.NumberTheory.ExponentialSum.WeilRationalBound`: Weil polynomial bound (`Polynomial.norm_expSum_le_sub_one_mul_sqrt`) and Moreno–Moreno rational exponential sum bounds (`ExponentialSum.norm_sum_traceAddChar_ratFunc_le`, `ExponentialSum.norm_sum_addChar_ratFunc_le`).
- `PaperLib.NumberTheory.GaussSum.TraceExponentialSum`: canonical finite-field additive trace character `FiniteField.traceAddChar`.
- `TauCeti.Data.Nat.Choose.Digits`: base-$p$ Lucas divisibility and Fine's count of nonzero binomial coefficients modulo $p$.

## Formalization Notes

All references below refer to the compiled source `main.tex` of Mehdi Makhul and Arne Winterhof, *"Normality of the Thue-Morse function for finite fields along polynomial values"* (`arXiv:2106.12218`, DOI `10.1007/s40993-022-00335-8`). Compiling counterexamples on genuine finite-field carriers satisfying all standing assumptions of the paper are proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2106_12218/Errata.lean).

---

### 1. General Nontrivial Additive Characters in the Moreno–Moreno Rational Bound (`Lemma \ref{th:momo}`)

- **Source location**: Section 2, `Lemma \ref{th:momo}` (`main.tex`, lines 281–286).
- **Statement in source**: The lemma allows $\psi$ to be any nontrivial additive character of $\mathbb{F}_q$ and assumes that $f(X)/g(X) \in \mathbb{F}_q(X)$ is not of the form $H(X)^p - H(X)$ over $\overline{\mathbb{F}_q}$, concluding that
  $$\left|\sum_{\xi \in \mathbb{F}_q,\, g(\xi) \ne 0} \psi\!\left(\frac{f(\xi)}{g(\xi)}\right)\right| \le (\deg(g) + s - 2)\sqrt{q} + 1.$$
- **Discrepancy**: Every nontrivial additive character $\psi$ of $\mathbb{F}_q$ has the form $\psi(\xi) = \psi_0(c \xi)$ for some $c \in \mathbb{F}_q^\times$, where $\psi_0$ is the canonical additive character. The Artin–Schreier obstruction must therefore be placed on the twisted rational function $c \cdot f(X) / g(X)$ rather than on $f(X)/g(X)$ itself (when $\psi = \psi_0$ as in Moreno–Moreno [momo, Theorem 2] and Section 5 of the paper, $c = 1$ and the condition coincides).
- **Lean counterexample**: [`erratum_momo_counterexample`](Papers/arxiv_2106_12218/Errata.lean) constructs $\mathbb{F}_8 = \mathrm{GaloisField}\; 2\; 3$, an element $\alpha \in \mathbb{F}_8 \setminus \mathbb{F}_2$, the nontrivial character $\psi(\xi) = \psi_0(\alpha \xi)$, $f(X) = \alpha^{-1}(1 + X)$, and $g(X) = X^2$ ($\deg f = 1 \le 2 = \deg g$, $s = 1$ root in $\overline{\mathbb{F}_8}$). We prove that $f/g$ is not of the form $H^2 - H$ over $\overline{\mathbb{F}_8}$, while $\alpha f(\xi)/g(\xi) = (\xi^{-1})^2 - \xi^{-1}$ for every $\xi \in \mathbb{F}_8^\times$, making the character sum equal $7 > \sqrt{8} + 1$.
- **Repaired formalization**: `ExponentialSum.norm_sum_addChar_ratFunc_le` in `PaperLib.NumberTheory.ExponentialSum.WeilRationalBound` imposes the Artin–Schreier condition on `C c * f / g` for $\psi = \psi_0(c \cdot -)$, and Section 5 of the paper invokes the canonical trace-character case `ExponentialSum.norm_sum_traceAddChar_ratFunc_le` ($c = 1$), which holds as used.

---

### 2. Missing Index Guard in Monomial Part 1 (`Theorem \ref{Xd}` Part 1 and $r$-Normality Remark)

- **Source location**: Section 1.3, `Theorem \ref{Xd}` Part 1 (`main.tex`, lines 129–148), Section 1.3 $r$-normality remark (lines 179–184), and Section 4 proof (lines 420–454).
- **Statement in source**: For $1 \le d < q$ with $d' = d / \gcd(d, q) = \sum_{i=0}^{n-1} d_i p^i$ ($d_0 d_{n-1} \ne 0$, $0 \le d_i < p$) and $n \ge 2$, letting $d_m = \dots = d_{m+k-1} = p - 1$ for $1 \le m \le m + k \le n - 1$, Part 1 asserts that for any $1 \le s \le \max\{d_0, (d_{m+k} + 1)p^k\}$ the bound
  $$\bigl||\mathcal{T}(\underline{c}, \mathcal{A}, X^d)| - p^{r-s}\bigr| \le (d' - 1)q^{1/2}$$
  holds, and lines 179–184 conclude $r$-normality as $r \to \infty$ whenever this condition on $s$ holds.
- **Discrepancy**: In Section 4, equation `\eqref{withbinom}` establishes vanishing of the power sums $\sum_{i=1}^s a_i \alpha_i^{\ell'}$ only for exponents $\ell' \le d' - (d' - d_0)/p - 1$. The second branch `\eqref{bin2}` substitutes $\ell' = p^m \ell$ for $0 \le \ell \le s - 1$, which exceeds $d' - (d' - d_0)/p - 1$ when $p^m (s - 1) > d' - (d' - d_0)/p - 1$ (for example, when $m + k = n - 1$ or when $(d_{m+k} + 1) p^{m+k} > d'$). Because the resulting power-sum vanishing can fail for those high exponents, the bound and $r$-normality can fail when $n \ge 2$, $s > d_0$, and $p^m (s - 1) > d' - (d' - d_0)/p - 1$.
- **Lean counterexamples**:
  - [`exists_basis_dualBasisSum_eq_one`](Papers/arxiv_2106_12218/Errata.lean) constructs an ordered $\mathbb{F}_p$-basis $\mathcal{B}$ of any finite field $\mathbb{F}_{p^r}$ ($r \ge 1$) with dual-basis multiplier $\delta = \sum_{i=1}^r \delta_i = 1$.
  - [`erratum_Xd_part1_counterexample_three`](Papers/arxiv_2106_12218/Errata.lean) treats $p = 2$, $r = 8$ ($q = 256$), $d = 3 = 1 + 1 \cdot 2$ ($n = 2$, $m = 1$, $k = 0$, $s = 2 \le (1 + 1) \cdot 2^0$), $\delta = 1$, $\mathcal{A} = \{0, 1\}$, and $\underline{c} = (0, 1)$. Here $\mathrm{Tr}((\xi + 1)^3) = \mathrm{Tr}(\xi^3) + \mathrm{Tr}(1) = \mathrm{Tr}(\xi^3)$ for even $r$, so $\mathcal{T}(\underline{c}, \mathcal{A}, X^3) = \emptyset$ and $|0 - 2^{8-2}| = 64 > (3 - 1)\sqrt{256} = 32$.
  - [`erratum_Xd_r_normality_disproof`](Papers/arxiv_2106_12218/Errata.lean) shows that the same construction gives $|\mathcal{T}(\underline{c}, \mathcal{A}, X^3)| / 2^{r-2} = 0$ for every even $r = 2t \ge 2$, refuting convergence to $1$ as $r \to \infty$ under the unguarded condition.
  - [`erratum_Xd_part1_counterexample_seven`](Papers/arxiv_2106_12218/Errata.lean) treats a maximal run of length $k = 1 > 0$: $p = 2$, $r = 14$ ($q = 16384$), $d = 7 = 1 + 1\cdot 2 + 1\cdot 4$ ($n = 3$, $m = 1$, $k = 1$, $s = 4 \le (1 + 1)\cdot 2^1$), $\delta = 1$, and $\mathcal{A} = \mathbb{F}_4 \subset \mathbb{F}_{2^{14}}$. Because $\sum_{\alpha \in \mathbb{F}_4} (\xi + \alpha)^7 = \xi^4 + \xi$, its trace is identically $0$, so $\mathcal{T}((0, 0, 0, 1), \mathbb{F}_4, X^7) = \emptyset$ and $|0 - 2^{10}| = 1024 > (7 - 1)\sqrt{16384} = 768$.
- **Repaired formalization**: [`monomial_patternSet_bound`](Papers/arxiv_2106_12218/Monomials.lean), [`monomial_patternSet_bound_digits`](Papers/arxiv_2106_12218/Monomials.lean), [`monomial_r_normality_uniform`](Papers/arxiv_2106_12218/Monomials.lean), and [`tendsto_card_patternSet_div_r_normality`](Papers/arxiv_2106_12218/Monomials.lean) adjoin the exact guard $p^m (s - 1) \le d' - (d' - d_0)/p - 1$ to the $n \ge 2$ branch, under which both the Weil bound and uniform $r$-normality hold.

---

### 3. Strictness of $s > d r$ in Arbitrary Polynomial Part 3 (`Theorem \ref{arb}` Part 3)

- **Source location**: Section 1.3, `Theorem \ref{arb}` Part 3 (`main.tex`, lines 232–236), vs. Section 6 proof (`main.tex`, line 678).
- **Statement in source**: Section 1.3 states Part 3 with the non-strict lower bound $q \ge s \ge d r$, whereas the Section 6 proof writes and uses the strict inequality $q \ge s > d r$ so that $s$ vectors in an $\mathbb{F}_p$-subspace of dimension at most $dr$ are linearly dependent.
- **Discrepancy**: At the boundary equality $s = dr$, linear dependence need not hold and every pattern $\underline{c} \in \mathbb{F}_p^s$ can occur.
- **Lean counterexample**: [`erratum_arb_part3_counterexample`](Papers/arxiv_2106_12218/Errata.lean) takes $p = 2$, $r = 1$ ($q = 2$, $\mathbb{F}_q = \mathbb{F}_2$), $f(X) = X$ ($d = 1$), $s = dr = 1$, and $\mathcal{A} = \{0\}$, where every $\underline{c} \in \mathbb{F}_2^1$ is attained at $\xi = c_1$.
- **Repaired formalization**: [`exists_patternSet_eq_empty_of_natDegree_mul_finrank_lt`](Papers/arxiv_2106_12218/ArbitraryPolys.lean) formalizes the strict condition $d r < s$ matching Section 6 (line 678).
