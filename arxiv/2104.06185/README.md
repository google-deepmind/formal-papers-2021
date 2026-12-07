# Formalization of *A General Formula for Asymptotes of Rational Polynomial Functions* (`arXiv:2104.06185v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Lam Mason and Asterios Skodras, *"A General Formula for Asymptotes of Rational
Polynomial Functions"*, `arXiv:2104.06185v1` (April 2021).

### 1. Lemma 2.1 Statement Exponent vs. Subsection 3.1 Proof (`main.tex`, lines 264, 270 vs. 313, 321)

- **Location in compiled source**: `main.tex`, Section 2, Equation
  (22) (line 264) and Lemma 2.1 (line 270), compared with Section 3, Subsection 3.1 (*"Proof of
  Lemma 2.1"*, lines 313 and 321).
- **Description**: In Equation (21) (line 261), the inductive difference is written as
  \[
    \frac{\sum_{r=0}^n a_r x^r}{x^{k-\varphi}\sum_{i=0}^{n-k} b_i x^i}
    - \frac{\sum_{\alpha=0}^{\varphi-1} b_{n-k}^{\varphi-1-\alpha}\theta_\alpha' x^{\varphi-\alpha}}{b_{n-k}^\varphi}.
  \]
  When combining these two fractions over the common denominator
  $b_{n-k}^\varphi x^{k-\varphi} \sum_{i=0}^{n-k} b_i x^i$, multiplying the second numerator by
  $x^{k-\varphi}$ shifts the power $x^{\varphi-\alpha}$ to
  $x^{\varphi-\alpha} \cdot x^{k-\varphi} = x^{k-\alpha}$. In the Proof of Lemma 2.1 (Subsection
  3.1, lines 313 and 321), the authors write the numerator with this shifted exponent $x^{k-\alpha}$:
  \[
    \sum_{r=0}^n a_r b_{n-k}^\varphi x^r
    - \left(\sum_{i=0}^{n-k} b_i x^i\right)
      \left(\sum_{\alpha=0}^{\varphi-1} b_{n-k}^{\varphi-1-\alpha}\theta_\alpha' x^{k-\alpha}\right),
  \]
  and prove that all terms of degree greater than $n - \varphi$ sum to zero (since the product of
  $b_{n-k-m} x^{n-k-m}$ and $\theta_{z-m}' x^{k-(z-m)}$ has degree
  $(n - k - m) + (k - z + m) = n - z$). In Equation (22) (line 264) and the display of Lemma 2.1
  (line 270), however, the unshifted exponent $x^{\varphi-\alpha}$ is printed in the second sum.
  When $\varphi = k$, the two exponents coincide ($x^{\varphi-\alpha} = x^{k-\alpha}$); when
  $1 \le \varphi < k$, the unshifted expression has second-term degree at most
  $(n - k) + \varphi < n$ and does not cancel the leading $a_n b_{n-k}^\varphi x^n$ term.
- **Formalization & compiling counterexample**:
  - `Papers.arxiv_2104_06185.lemma21Poly` and `Papers.arxiv_2104_06185.lemma_2_1`
    (`Papers/arxiv_2104_06185/Lemmas.lean`) formalize and prove the Subsection 3.1 polynomial
    cancellation identity (with $x^{k-\alpha}$) for all $\varphi \le k + 1$, together with
    `Papers.arxiv_2104_06185.coeff_lemma21Poly_sub` showing that the degree-$(n - \varphi)$
    coefficient equals $\theta_\varphi'$.
  - `Papers.arxiv_2104_06185.lemma_2_1_at_k` records the $\varphi = k$ case where the line 270
    and line 321 expressions agree verbatim.
  - `Papers.arxiv_2104_06185.lemma_2_1_unshifted_counterexample` and
    `Papers.arxiv_2104_06185.not_lemma_2_1_unshifted` provide compiling witnesses (over
    $\mathbb{Z}[X]$ and $\mathbb{R}[X]$ under all standing and local hypotheses) on the paper's
    own Example 1.1 ($a(x) = 8x^3 + 7$, $b(x) = x - 4$, $n = 3$, $k = 2$, $\varphi = 1$) showing
    that the degree-$3$ ($3 > n - \varphi = 2$) coefficient of the unshifted line 270 expression
    `lemma21UnshiftedPoly` is $8 \ne 0$, whereas the degree-$3$ coefficient of `lemma21Poly` is $0$.
  - `Papers.arxiv_2104_06185.not_lemma_2_1_unshifted_ge_two` records an additional refutation
    under the stricter inductive-step range $2 \le \varphi \le k$ ($\varphi - 1 \in \mathbb{Z}^+$
    on line 211), witnessed by $a(x) = x^4 + 1$, $b(x) = x - 1$, $n = 4$, $k = 3$, $\varphi = 2$,
    $m = 4$.

### 2. Minor Typographical Notes in Section 2 (`main.tex`, lines 264, 293, 296)

- In Equation (22) (`main.tex`, line 264), the denominator sum
  $x^{k-\varphi}\sum_{i=0}^{n-k} b_{n-k}^\varphi b_i x^i$ is printed with lower index $i = k$
  instead of $i = k - \varphi$ (`i = k` omits terms below $x^k$ when $\varphi \ge 1$). In
  `Papers.arxiv_2104_06185.tendsto_inductive_step`, the denominator is formalized directly as
  $b_{n-k}^\varphi b(x) x^{k-\varphi}$ (degree $n - \varphi$, supported on $[k - \varphi, n - \varphi]$).
- In Equations (23)--(24) (`main.tex`, lines 293 and 296), the left-hand side is printed as
  $\theta_\varphi'$ instead of $\theta_\varphi = \theta_\varphi' / b_{n-k}^{\varphi+1}$ (cf.
  Equation (10) on line 156 and line 213). `Papers.arxiv_2104_06185.tendsto_inductive_step`
  establishes convergence to `theta a b n k φ`.

## Source & Attribution

- **Title**: *A General Formula for Asymptotes of Rational Polynomial Functions*
- **Author(s)**: Lam Mason, Asterios Skodras
- **Copyright**: Copyright © 2021 Lam Mason, Asterios Skodras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06185 (`arXiv:2104.06185v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a Lean 4 formalization of `arXiv:2104.06185v1` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no megatheorems,
and no open-conjecture hypotheses.

For a rational polynomial function
\[
  f(x) = \frac{\sum_{r=0}^n a_r x^r}{\sum_{i=0}^{n-k} b_i x^i}
\]
with $k \le n$ and leading denominator coefficient $b_{n-k} \ne 0$ (and $b_i = 0$ for $i < 0$),
the paper proves that the degree-$k$ polynomial asymptote $g(x) = \sum_{\alpha=0}^k \theta_\alpha x^{k-\alpha}$
satisfying $\lim_{x \to \infty} (f(x) - g(x)) = 0$ has coefficients given by the $(\alpha + 1) \times (\alpha + 1)$
upper-Hessenberg determinants
\[
  \theta_\alpha = (-1)^\alpha \frac{
  \begin{vmatrix}
    a_n & a_{n-1} & \dots & a_{n-\alpha} \\
    b_{n-k} & b_{n-k-1} & \dots & b_{n-k-\alpha} \\
    0 & b_{n-k} & \dots & b_{n-k-\alpha+1} \\
    \vdots & \vdots & \ddots & \vdots \\
    0 & 0 & \dots & b_{n-k-1}
  \end{vmatrix}}{b_{n-k}^{\alpha+1}}.
\]

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2104_06185/Defs.lean` | Guarded numerator and denominator coefficient lookups (`numCoeff`, `denCoeff`), $(\alpha + 1) \times (\alpha + 1)$ upper-Hessenberg matrices (`asymptoteMatrix`) and their `Matrix.hessenbergColMatrix` bridge, intermediate bottom-row cofactor matrices (`bottomExpansionMatrix`), signed determinants (`thetaPrime`), asymptote coefficients (`theta`), determinantal asymptote polynomials (`asymptotePoly`), real rational evaluation (`rationalFun`), and the asymptote predicate (`IsAsymptote`). |
| `Papers/arxiv_2104_06185/Lemmas.lean` | Section 3 proofs of Lemma 2.2 (`det_asymptoteMatrix_succ`, `det_bottomExpansionMatrix_succ`, `det_asymptoteMatrix_iterated_bottom_expansion`, `lemma_2_2`) and Lemma 2.1 (`coeff_cancel_identity`, `lemma21Poly`, `lemma_2_1`, `coeff_lemma21Poly_sub`, `lemma_2_1_at_k`, and the unshifted-exponent counterexamples `lemma_2_1_unshifted_counterexample`, `not_lemma_2_1_unshifted`, `not_lemma_2_1_unshifted_ge_two`). |
| `Papers/arxiv_2104_06185/Asymptote.lean` | Section 2 inductive limit derivation and main determinantal asymptote theorems (`tendsto_rationalFun_div_pow_k`, `tendsto_rationalFun_step_one`, `tendsto_inductive_step`, `coeff_eq_theta_by_strong_induction`, `isAsymptote_asymptotePoly`, `isAsymptote_poly_iff_eq_asymptotePoly`), and Euclidean polynomial division equivalence (`degree_sub_mul_asymptotePoly_lt`, `asymptotePoly_eq_div`, `natDegree_asymptotePoly_eq`). |
| `Papers/arxiv_2104_06185/Examples.lean` | Horizontal ($k = 0$), oblique ($k = 1$), and curvilinear ($k = 2$) formulas (`asymptotePoly_horizontal`, `isAsymptote_horizontal`, `asymptotePoly_oblique`, `tendsto_oblique_slope`, `tendsto_oblique_intercept`, `tendsto_oblique_slope_of_isAsymptote`, `tendsto_oblique_intercept_of_isAsymptote`, `asymptotePoly_curvilinear`) and worked examples (`example_1_1_and_4_3`, `example_1_2_and_4_1`, `example_4_2`). |
| `Papers/arxiv_2104_06185.lean` | Top-level umbrella module re-exporting all leaf modules. |

See `## Formalization Notes` for formalization notes on the typographical exponent
discrepancy between the statement display of Lemma 2.1 (`main.tex`, line 270) and its proof in
Subsection 3.1 (`main.tex`, lines 313 and 321).
