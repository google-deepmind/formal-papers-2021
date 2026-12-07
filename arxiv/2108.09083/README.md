# Stationarity of a Geometrically Discounted Unrestricted Autoregression Process

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, matrix perturbation analysis, and stationarity bounds in *A Theoretical Analysis of the Stationarity of an Unrestricted Autoregression Process* (`arXiv:2108.09083v1`).

## Formalization Notes

The following mathematical discrepancies appear in the compiled LaTeX source `paper.tex` (`arXiv:2108.09083`). Each over-broad claim is accompanied by a compiling counterexample on the paper's actual definitions in `Papers/arxiv-2108.09083/Errata.lean` and a sharp valid formulation in `Papers/arxiv-2108.09083/MatrixDecomp.lean` or `Papers/arxiv-2108.09083/Stationarity.lean`.

1. **Frobenius norm expansion multiplicity (`paper.tex`, Section 3, Lemma 1, lines 247–263)**
   - *Source statement*: When evaluating $K_m = \|R\|_F$ for $m = k$, the displayed sum writes $2(\delta - 1)^2$ for the $s = 1$ term and mixes $m - 3$ with $k - 3$ in the geometric-series expansion.
   - *Correction*: Counting all diagonal entries of $a_k^1$ and $a_k^2$, each power $s \in \{1, \dots, k - 2\}$ occurs $(k - 2 - s)$ times in $a_k^1$ and $(s + 2)$ times in $a_k^2$, giving total multiplicity $(k - 2 - s) + (s + 2) = k$ in each half of $R_k(\delta)$. Thus $K_k(\delta)^2 = 2k \sum_{s=1}^{k-2} (\delta^s - 1)^2$ (`frobeniusRadius_sq_eq_sum` and `frobeniusRadius_geom_closed_form` in `MatrixDecomp.lean`), and the uniform upper bound $K_k(\delta) \le \sqrt{2k(k-2)}$ for $0 < \delta < 1$ (`frobeniusRadius_le_bound`) holds as stated.

2. **Necessity direction of the Main Theorem (`paper.tex`, Section 3, Theorem, lines 346–352)**
   - *Source statement*: States that $0 < \beta < \frac{1}{\kappa_k(\delta) + 1}$ is both necessary and sufficient for the unrestricted AR($k$) process ($k > 1$, $\beta > 0$, $0 < \delta < 1$) to converge to stationarity.
   - *Counterexample & repair*: Sufficiency holds unconditionally (`theorem_stationarity_sufficient` in `Stationarity.lean`; in fact every $0 < \beta < 1$ and $0 < \delta < 1$ yields Schur stability by `arCharPoly_isSchurStable_of_lt_one`). Necessity does not hold: for $k = 3$, $\delta = 1/2$, and $\beta = 1/2$, the characteristic polynomial $a^3 + \frac{1}{2}a^2 + \frac{1}{2}a + \frac{1}{4} = (a + \frac{1}{2})(a^2 + \frac{1}{2})$ has roots $-1/2$ and $\pm i/\sqrt{2}$ (all of modulus strictly less than $1$), whereas $K_3(1/2) = \sqrt{3/2} > 1$ and $B_3 \ge 1$ give $\frac{1}{\kappa_3(1/2) + 1} < \frac{1}{2} = \beta$ (`counterexample_theorem_necessity` in `Errata.lean`).

3. **Unconditional coefficient-sum bound (`paper.tex`, Section 3, Corollary 1, lines 395–411)**
   - *Source statement*: States that stationarity of the AR($k$) model ($k > 1$) requires the sum of its coefficient magnitudes $\beta + \beta \sum_{j=0}^{k-2} \delta^j$ to be strictly less than $1$.
   - *Counterexample & repair*: For $k = 2$, $\delta = 1/2$, and $\beta = 3/4$, the perturbation matrix $R_2$ vanishes, so $\kappa_2(1/2) = 0$, $0 < \beta < \frac{1}{\kappa_2(1/2) + 1} = 1$, and the AR($2$) process is stationary, yet the sum of coefficient magnitudes is $2\beta = \frac{3}{2} \ge 1$ (`counterexample_corollary1_coeff_sum` in `Errata.lean`). Under the regime condition $\frac{2 - \delta - \delta^{k-1}}{1 - \delta} \le \kappa_k(\delta) + 1$ used in the proof (line 406), the strict inequality $\sum_{i=1}^k |b_i| < 1$ holds and is formalized in `corollary1_coeff_sum_lt_one` (`Stationarity.lean`).

4. **Unconditional lower bound on $\delta$ (`paper.tex`, Section 3, Corollary 2, lines 413–422)**
   - *Source statement*: States that in any stationary AR($k$) model ($k > 1$), $\delta > \left(1 + \frac{1}{\sqrt{2}}\frac{\beta - 1}{\beta}\right)^{\frac{1}{k-2}}$.
   - *Counterexample & repair*: For $k = 3$, $\beta = 9/10$, and $\delta = 1/100$, the AR($3$) process is Schur-stationary (`IsARStationary 3 (9 / 10) (1 / 100)`), whereas $\left(1 + \frac{1}{\sqrt{2}}\frac{9/10 - 1}{9/10}\right)^{\frac{1}{3-2}} = 1 - \frac{1}{9\sqrt{2}} > \frac{1}{100} = \delta$ (`counterexample_corollary2_unconditional` in `Errata.lean`). Under the perturbation hypothesis $\kappa_1(\delta) + 1 < \frac{1}{\beta}$ (which follows from $0 < \beta < \frac{1}{\kappa_k(\delta) + 1}$ whenever $\kappa_1(\delta) \le \kappa_k(\delta)$) and $k > 2$, the lower bound holds and is proved in `corollary2_delta_lower_bound` and `corollary2_delta_lower_bound_of_radius` (`Stationarity.lean`).

## Source & Attribution

- **Title**: *A Theoretical Analysis of the Stationarity of an Unrestricted Autoregression Process*
- **Author(s)**: Varsha S. Kulkarni
- **Copyright**: Copyright © 2021 Varsha S. Kulkarni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.09083 (`arXiv:2108.09083v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are proved in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Model & Matrix Constructions (`Defs.lean`)**: Defines the geometrically discounted autoregressive coefficients $b_1 = b_2 = -\beta$, $b_i = -\beta \delta^{i-2}$ ($i \ge 3$), the degree-$k$ characteristic polynomial $P_{k,\beta,\delta}(a) = a^k + \beta a^{k-1} + \beta a^{k-2} + \beta\delta a^{k-3} + \cdots + \beta\delta^{k-2}$, Schur root-location stability (`IsSchurStable` / `IsARStationary`), the $2k \times 2k$ Schur–Cohn matrix $A_k$, the unperturbed block matrix $v_m$, the additive perturbation matrix $R_k(\delta)$, the Frobenius norm $K_k(\delta)$, an explicit invertible eigenvector matrix $X_m$ diagonalizing $v_m$ over $\mathbb{C}$ (unitary at $m = 1$), its $\ell^2$ condition number $B_m$, and the Bauer–Fike perturbation radius $\kappa_k(\delta) = K_k(\delta) B_k$.
- **Matrix Decomposition & Lemma 1 (`MatrixDecomp.lean`)**: Proves the additive perturbation identity $A_k = \beta(v_k + R_k(\delta)) + (1 - \beta) I_{2k}$ (Eq. 6), the asymptotic decay of high-order lag coefficients (Section 3 Remark), the exact Frobenius norm formula $K_k(\delta)^2 = 2k \sum_{s=1}^{k-2} (\delta^s - 1)^2$, its geometric-series closed form (Eq. 7), and the uniform upper bound $K_k(\delta) \le \sqrt{2k(k-2)}$ for $0 < \delta < 1$ (Lemma 1).
- **Spectral Localization & Lemma 2 (`SpectralBounds.lean`)**: Proves the upper-triangular similarity reduction $\zeta_m^{-1} v_m \zeta_m = \bigl(\begin{smallmatrix} I_m + J_m & L_m^T \\ 0 & 0 \end{smallmatrix}\bigr)$, the exact diagonalization of $v_m$ with spectrum $\{m+1, 1, 0\}$, $B_m \ge 1$ and $B_1 = 1$, Bauer–Fike disk localization for $v_k + R_k(\delta)$ and $A_k$ (Lemma 2), and positivity of the determinant lower bound when $0 < \beta < \frac{1}{\kappa_k(\delta) + 1}$.
- **Stationarity Theorem & Corollaries (`Stationarity.lean`)**: Proves via Eneström–Kakeya root bounds and unit-circle zero-freeness that every root of $P_{k,\beta,\delta}$ lies strictly inside the open unit disk whenever $k \ge 2$, $0 < \beta < 1$, and $0 < \delta < 1$, establishing the sufficient stationarity condition $0 < \beta < \frac{1}{\kappa_k(\delta) + 1}$ (Theorem), the coefficient-sum bound $\sum_{i=1}^k |b_i| < 1$ in the valid geometric regime (Corollary 1), and the conditional lower bound on $\delta$ (Corollary 2).
- **Counterexamples (`Errata.lean`, `## Formalization Notes`)**: Formalizes explicit counterexamples showing why the necessity direction of the Theorem and the unconditional forms of Corollaries 1 and 2 require the sharpened hypotheses in `Stationarity.lean`.

The empirical Bombay Stock Exchange (BSE Sensex) regression illustration and Augmented Dickey–Fuller simulation table in the Appendix of `arXiv:2108.09083` are non-theorem numerical illustrations and are outside the formal theorem scope.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_09083.lean` | Top-level export importing all modules in `Papers.arxiv_2108_09083` |
| `Papers/arxiv_2108_09083/Defs.lean` | Model coefficients, characteristic polynomial, Schur–Cohn & perturbation matrices, canonical eigenvector matrix, and perturbation radius |
| `Papers/arxiv_2108_09083/MatrixDecomp.lean` | Additive matrix decomposition (Eq. 6), lag truncation remark, and Frobenius norm formulas & bound (Lemma 1, Eq. 7) |
| `Papers/arxiv_2108_09083/SpectralBounds.lean` | Similarity reduction, exact spectrum of $v_m$, Bauer–Fike localization (Lemma 2), and determinant lower bound |
| `Papers/arxiv_2108_09083/Stationarity.lean` | Eneström–Kakeya root stability, Theorem (sufficiency), Corollary 1 (valid geometric regime), and Corollary 2 (conditional $\delta$ bound) |
| `Papers/arxiv_2108_09083/Errata.lean` | Compiling counterexamples for Section 3 statement discrepancies |
| `## Formalization Notes` | Mathematical summary of compiled statement discrepancies and amended formulations |
