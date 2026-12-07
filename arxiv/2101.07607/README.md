# Asymptotic Behavior of the Number of Distinct Values in a Sample from the Geometric Stick-Breaking Process (`arXiv:2101.07607v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pierpaolo De Blasi, Ramsés H. Mena, and Igor Prünster, *Asymptotic behavior of the number of distinct values in a sample from the geometric stick-breaking process* (`arXiv:2101.07607v1`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Asymptotic behavior of the number of distinct values in a sample from the geometric stick-breaking process*
- **Author(s)**: Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster
- **Copyright**: Copyright © 2021 Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07607v1 (`arXiv:2101.07607v1`, `knasymptotics-210119.tex`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, examples, and remarks in `knasymptotics-210119.tex` (`arXiv:2101.07607v1`) under standard Lean axioms:

1. **Multinomial Occupancy & Two-Term De Haan Expansion (Section 2 & Appendix)**:
   - Expected number of occupied boxes $\mathrm{E}(K_n)$, Poissonized mean $\Phi(t)$, Laplace–Stieltjes representation $\Phi(t) = t \int_0^1 \mathrm{e}^{-t x} \vec\nu(x)\,\mathrm{d}x$, and Poissonization error bound $|\mathrm{E}(K_n) - \Phi(n)| \le \frac{2}{n}\Phi(n)$ for both fixed and random frequency sequences.
   - Karlin's first-order asymptotic equivalences $\Phi(1/x) \sim \vec\nu(x)$ and $\mathrm{E}(K_n) \sim \vec\nu(1/n)$, and **Theorem 1** establishing $\mathrm{E}(K_n) = \vec\nu(1/n) - c \gamma \ell(1/n) + o(\ell(1/n))$ for Borel measurable signed slowly varying auxiliary functions $\ell$ and arbitrary $c \in \mathbb{R}$ via Bingham–Goldie–Teugels global Potter bounds and Laplace–Stieltjes remainder asymptotics.
2. **Geometric Stick-Breaking Process (Section 3 & Appendix)**:
   - Analytic properties of the kernel $f(t) = \mathrm{e}^{-t}/(-\log(1 - \mathrm{e}^{-t}))$ (**Lemma 1**), its primitive $F(x) = x - \gamma + O(\mathrm{e}^{-x})$, and integer-order fractional integrals ${}_\alpha F(x)$.
   - **Example 1** (fixed $p \in (0, 1)$): formal disproofs of the unaveraged floor asymptotics (`not_isDeHaanAtZero_tailCountFixed_gsbWeight_one` and `not_tendsto_expectedDistinctFixed_gsbWeight_sub_floor`; see [Formalization Notes](#formalization-notes)) together with sharp repairs (`isDeHaanAtZero_gsbContTail`, `isDeHaanAtZero_tailCountFixed_gsbWeight_log`, and `isBigO_expectedDistinctFixed_gsbWeight_sub`).
   - **Proposition 1** and **Remark 1**: uniform mixing prior $p \sim \mathrm{Uniform}(0, 1)$ yielding $\vec\nu(x) = \frac{1}{2}(\log(1/x))^2 - \gamma \log(1/x) + O(1)$ and $\mathrm{E}(K_n) = \frac{1}{2}(\log n)^2 + o(\log n)$.
   - **Example 2**, **Theorem 2**, and **Remark 2**: gamma-transformed priors $p = \mathrm{e}^{-X}$ with $X \sim \mathrm{ga}(m + 1, 1)$ ($m \in \mathbb{N}$), establishing $\vec\nu(x) = \frac{(\log(1/x))^{m+2}}{(m + 2)!} + O((\log x)^m)$ and $\mathrm{E}(K_n) = \frac{(\log n)^{m+2}}{(m + 2)!} + \gamma \frac{(\log n)^{m+1}}{(m + 1)!} + o((\log n)^{m+1})$, as well as the first-order power-logarithmic growth $\mathrm{E}(K_n) \sim \frac{1}{\Gamma(\rho + 3)}(\log n)^{\rho + 2}$ for non-integer shape $\rho > -1$.
3. **Negative Binomial Extension (Section 4 & Appendix)**:
   - Decreasing-frequency weight construction $w_j(p) = \sum_{r \ge j} \phi(r; p) / r$ and closed forms for shifted negative binomial distributions with scale parameters $s = 2, 3, 4$.
   - Exact inverse $m(x, p)$ for $s = 3$ via the lower Lambert $W$ branch $W_{-1}$, its two-term asymptotic expansion (Equation (11)), the threshold, main slice, and logarithmic kernel integrals (Equations (12), (13), and (14)), formal disproofs of the source paper's $O(\log\log(1/x))$ remainder in Equation (13) and the first display of Proposition 2 (`not_isBigO_nb3_main_slice_log_log` and `not_isBigO_meanTailCount_nb3_sub_log_log`; see [Formalization Notes](#formalization-notes)) together with the sharp $+\frac{1}{2}(\log\log(1/x))^2 + O(\log\log(1/x))$ repairs (`isBigO_nb3_main_slice_exact`, `isBigO_meanTailCount_nb3_sub_exact`), and **Proposition 2** establishing $\mathrm{E}(K_n) = \frac{1}{2}(\log n)^2 + \log n \log(\log n) - (1 + \log 2)\log n + o(\log n)$ under $p \sim \mathrm{Uniform}(0, 1)$.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2101_07607`](Papers/arxiv_2101_07607/) | Root export module re-exporting all formalization leaves |
| [`Occupancy.lean`](Papers/arxiv_2101_07607/Occupancy.lean) | Multinomial occupancy expectations, Poissonization bounds, and Laplace–Stieltjes tail identities |
| [`TwoTermExpansion.lean`](Papers/arxiv_2101_07607/TwoTermExpansion.lean) | Karlin first-order equivalences and Theorem 1 two-term de Haan expansion |
| [`KernelFunction.lean`](Papers/arxiv_2101_07607/KernelFunction.lean) | Kernel $f(t)$ (Lemma 1), primitive $F(x)$, and fractional integrals ${}_\alpha F(x)$ |
| [`GeometricStickBreaking.lean`](Papers/arxiv_2101_07607/GeometricStickBreaking.lean) | Section 3 geometric stick-breaking weights, Example 1 statement discrepancy disproofs & repairs, Proposition 1, Example 2, Theorem 2, and Remarks 1–2 |
| [`NegativeBinomialWeights.lean`](Papers/arxiv_2101_07607/NegativeBinomialWeights.lean) | Section 4 decreasing weights, shifted negative binomial $s = 2, 3, 4$ formulas, threshold $\tilde{x}$, and $W_{-1}$ inverse $m(x, p)$ |
| [`NegativeBinomialSurrogate.lean`](Papers/arxiv_2101_07607/NegativeBinomialSurrogate.lean) | Surrogate integral $m(x)$ for $s = 3$, sandwich bounds, threshold slice (Equation (12)), and logarithmic kernel integral (Equation (14)) |
| [`NegativeBinomialAsymptotics.lean`](Papers/arxiv_2101_07607/NegativeBinomialAsymptotics.lean) | Main slice estimate (Equation (13)) and Proposition 2 for $s = 3$ under uniform prior |
| [`NegativeBinomialRefinement.lean`](Papers/arxiv_2101_07607/NegativeBinomialRefinement.lean) | Exact $+\frac{1}{2}(\log\log(1/x))^2 + O(\log\log(1/x))$ sharp repairs and formal disproofs of the source $O(\log\log(1/x))$ remainder in Equation (13) and Proposition 2 |

## Formalization Notes

This section records statement discrepancies identified during the formalization of Pierpaolo De Blasi, Ramsés H. Mena, and Igor Prünster, *Asymptotic behavior of the number of distinct values in a sample from the geometric stick-breaking process* (`arXiv:2101.07607v1`, `knasymptotics-210119.tex`), together with compiling counterexamples and sharp repairs in [`GeometricStickBreaking.lean`](Papers/arxiv_2101_07607/GeometricStickBreaking.lean) and [`NegativeBinomialRefinement.lean`](Papers/arxiv_2101_07607/NegativeBinomialRefinement.lean).

### 1. Fixed-$p$ Geometric Stick-Breaking Tail and Unaveraged Floor Asymptotic (Section 3, Example 1, lines 308–315)

### Statement in Source

For fixed success probability $p \in (0, 1)$ and geometric frequencies $w_j(p) = p(1 - p)^{j-1}$ ($j \ge 1$), Example 1 (`knasymptotics-210119.tex`, lines 308–315 of `arXiv:2101.07607v1`) writes that the counting tail
\[
  \vec\nu(x, p) = \left\lfloor \frac{\log(x / p)}{\log(1 - p)} + 1 \right\rfloor \mathbf{1}_{\{p \ge x\}}
\]
is a de Haan slowly varying function at $0^+$ with auxiliary function $\ell(x) = 1$ and index $c = 1 / \log(1 - p)$, and deduces from Theorem 1 that
\[
  \mathrm{E}(K_n) = \left\lfloor \frac{\log(n p)}{|\log(1 - p)|} + 1 \right\rfloor + \frac{\gamma}{|\log(1 - p)|} + o(1) \qquad (n \to \infty).
\]

### Discrepancy and Counterexamples

Because $\vec\nu(x, p)$ takes integer values and jumps by $1$ at every threshold $x = p(1 - p)^k$ ($k \in \mathbb{N}$), neither relation holds without smoothing or averaging:

1. **Failure of de Haan slow variation with $\ell(x) = 1$**: For $p = 1/2$ and $\lambda = 3$, the difference quotient $(\vec\nu(3 x, 1/2) - \vec\nu(x, 1/2)) / 1$ equals $-2$ along the sequence $x_k = (1/2)^{k+2} \to 0^+$ and $-1$ along $y_k = \frac{5}{8}(1/2)^{k+1} \to 0^+$. Hence no index $c \in \mathbb{R}$ satisfies $\lim_{x \to 0^+} (\vec\nu(\lambda x, 1/2) - \vec\nu(x, 1/2)) = c \log \lambda$ for all $\lambda > 0$. This is proved in `Papers.arxiv_2101_07607.not_isDeHaanAtZero_tailCountFixed_gsbWeight_one`.
2. **Failure of the $o(1)$ floor asymptotic for $\mathrm{E}(K_n)$**: For $p = 1/2$, $\mathrm{E}(K_{n+1}) - \mathrm{E}(K_n) \to 0$ as $n \to \infty$, whereas the floor term $\lfloor \log(n / 2) / \log 2 + 1 \rfloor$ jumps upward by $1$ whenever $n + 1 = 2^{k+1}$ crosses a power of $2$. Consequently, the difference $\mathrm{E}(K_n) - \lfloor \log(n / 2) / \log 2 + 1 \rfloor - \gamma / \log 2$ cannot converge to $0$ (consistent with Theorem 1 of Archibald, Knopfmacher, and Prodinger (2006), where the $O(1)$ remainder contains a non-constant periodic Fourier fluctuation in $\log_2 n$). This is proved in `Papers.arxiv_2101_07607.not_tendsto_expectedDistinctFixed_gsbWeight_sub_floor`.

### Sharp Repairs

1. **Continuous unfloored tail**: Removing the floor discontinuity via `gsbContTail p x = Real.log (x / p) / Real.log (1 - p) + 1` restores de Haan slow variation at $0^+$ with auxiliary function $\ell(x) = 1$ and index $c = 1 / \log(1 - p)$ (`Papers.arxiv_2101_07607.isDeHaanAtZero_gsbContTail`), while truncation via `max 0 (gsbContTail p x)` is applied when comparing against the integer counting tail in the occupancy bound.
2. **Logarithmic auxiliary function and $O(1)$ occupancy remainder**: With auxiliary function $\ell(x) = -\log x$ and index $c = 0$, the discrete counting tail $\vec\nu(\cdot, p)$ belongs to de Haan's class at $0^+$ (`Papers.arxiv_2101_07607.isDeHaanAtZero_tailCountFixed_gsbWeight_log`), and applying Theorem 1 together with the $1$-bounded floor error yields the sharp $O(1)$ expansion
   \[
     \mathrm{E}(K_n) = \frac{\log(n p)}{|\log(1 - p)|} + \frac{\gamma}{|\log(1 - p)|} + O(1) \qquad (n \to \infty),
   \]
   proved in `Papers.arxiv_2101_07607.isBigO_expectedDistinctFixed_gsbWeight_sub`.

### 2. Negative Binomial ($s = 3$) Main-Slice and Tail Remainder Order (Section 4, Equation (13), lines 813–819, and Proposition 2, lines 725–731)

### Statement in Source

For the shifted negative binomial ($s = 3$) frequencies $w_j(p) = p(1 - p)^{j-1}(1 + jp)/2$ under the uniform prior $p \sim \mathrm{Uniform}(0, 1)$, Equation (13) (`knasymptotics-210119.tex`, lines 813–819 of `arXiv:2101.07607v1`) and the first display of Proposition 2 (lines 725–731) state an $O(\log\log(1/x))$ remainder as $x \to 0^+$:
\[
  \int_{\tilde{x}}^1 \left(m(x, p) - \frac{\log(x/p)}{\log(1 - p)}\right)\mathrm{d}p
  = \log\frac{1}{x} \log\log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x} + O\!\left(\log\log\frac{1}{x}\right),
\]
\[
  \vec\nu(x)
  = \frac{1}{2}\left(\log\frac{1}{x}\right)^2 + \log\frac{1}{x}\log\log\frac{1}{x}
    - \gamma \log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x} + O\!\left(\log\log\frac{1}{x}\right).
\]

### Discrepancy and Formal Disproofs

When integrating the fixed-$p$ Lambert $W_{-1}$ expansion in Equation (11) over $p \in [\tilde{x}, 1]$ at lines 841–853, the source proof treats the $W_{-1}$ remainder as $\frac{1}{\log(1-p)} O(\frac{\log\log(1/x)}{\log(1/x)})$ uniformly in $p$, rather than depending on $\log(p/x)$. In the exact fixed-point decomposition
\[
  m(x, p) - m_1(x, p)
  = -\frac{\log 2}{-\log(1 - p)}
    + \frac{\log(1 + p + p m_1(x, p))}{-\log(1 - p)}
    + \frac{\log(1 + p + p m(x, p)) - \log(1 + p + p m_1(x, p))}{-\log(1 - p)},
\]
the first two integrals yield $\log\frac{1}{x}\log\log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x} + O(\log\log\frac{1}{x})$ (`Papers.arxiv_2101_07607.isBigO_nb3_main_slice_sub_err`), while the positive third integrand behaves like $\frac{\log\log(p/x)}{p \log(p/x)}$ on $p \in [\mathrm{e}^8 x, 1/2]$ and integrates to
\[
  \int_{\mathrm{e}^8 x}^{1/2} \frac{\log\log(p/x)}{p \log(p/x)}\,\mathrm{d}p
  = \frac{1}{2}\left(\log\log\frac{1}{x}\right)^2 + O(1).
\]
Consequently, neither the main-slice integral nor $\vec\nu(x)$ has remainder $O(\log\log(1/x))$. Both $O(\log\log(1/x))$ claims are formally disproved under standard Lean axioms in:
- `Papers.arxiv_2101_07607.not_isBigO_nb3_main_slice_log_log` (disproving the $O(\log\log(1/x))$ bound in Equation (13)), and
- `Papers.arxiv_2101_07607.not_isBigO_meanTailCount_nb3_sub_log_log` (disproving the $O(\log\log(1/x))$ bound in the first display of Proposition 2).

### Sharp Repairs and Validity of the Occupancy Conclusion

Including the exact $+\frac{1}{2}(\log\log(1/x))^2$ term restores the $O(\log\log(1/x))$ remainder:
\[
  \int_{\tilde{x}}^1 \left(m(x, p) - \frac{\log(x/p)}{\log(1 - p)}\right)\mathrm{d}p
  = \log\frac{1}{x} \log\log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x}
    + \frac{1}{2}\left(\log\log\frac{1}{x}\right)^2 + O\!\left(\log\log\frac{1}{x}\right),
\]
\[
  \vec\nu(x)
  = \frac{1}{2}\left(\log\frac{1}{x}\right)^2 + \log\frac{1}{x}\log\log\frac{1}{x}
    - \gamma \log\frac{1}{x} - (1 + \log 2)\log\frac{1}{x}
    + \frac{1}{2}\left(\log\log\frac{1}{x}\right)^2 + O\!\left(\log\log\frac{1}{x}\right),
\]
proved in `Papers.arxiv_2101_07607.isBigO_nb3_main_slice_exact` and `Papers.arxiv_2101_07607.isBigO_meanTailCount_nb3_sub_exact` (which also imply the $O((\log\log(1/x))^2)$ bounds `isBigO_nb3_main_slice` and `isBigO_meanTailCount_nb3_sub`). Because $(\log\log(1/x))^2 = o(\log(1/x))$, the second assertion of Proposition 2 for $\mathrm{E}(K_n)$ (`Papers.arxiv_2101_07607.proposition_nb3_uniform_prior`) holds verbatim without modification.
