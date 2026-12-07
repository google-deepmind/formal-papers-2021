# A note on the unbiased estimation of mutual information (`arXiv:2105.08682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jake Witter and Conor Houghton, *A note on the unbiased estimation of
mutual information* (`arXiv:2105.08682v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Logarithm factor in the expanded bias formula (`WitterHoughtonNote2021.tex`, Eq. (9), line 154)**:
   - **Note**: Eq. (4) (`WitterHoughtonNote2021.tex`, line 120) defines the
     independence bias as
     $$I_b = \sum_{r=1}^h \mathbb{P}(h_y = r) \log_2 \frac{n_x r}{h},$$
     where $n_x = |\mathcal{X}|$ is the number of possible label values, and Eq. (7)
     (`WitterHoughtonNote2021.tex`, line 136) expands $\mathbb{P}(h_y = r) = \sum_{c=1}^{n_x} \frac{n_c}{n} \mathbb{P}(h_y = r \mid x = x_c)$.
     Substituting Eqs. (7)–(8) into Eq. (4) yields
     $$I_b = \sum_{r=1}^h \sum_{c=1}^{n_x} \frac{n_c}{n} \frac{\binom{n_c - 1}{r - 1}\binom{n - n_c}{h - r}}{\binom{n - 1}{h - 1}} \log_2 \frac{n_x r}{h}.$$
     However, Eq. (9) (`WitterHoughtonNote2021.tex`, line 154) prints $\log_2 \frac{n_c r}{h}$
     in place of $\log_2 \frac{n_x r}{h}$ (and writes $u(n-1, n_c-1, h-1)$ without the evaluation
     argument $r - 1$). When $n_c \ne n_x$, replacing $n_x$ by $n_c$ shifts the sum by
     $\sum_{c=1}^{n_x} \frac{n_c}{n} \log_2 \frac{n_c}{n_x}$ and violates $\mathbb{E}[I_0 - I_b] = 0$.
   - **Counterexample (`Papers/arxiv_2105_08682/Examples.lean`)**: For $n = 6$ distinct points in
     $\mathbb{R}$ with $n_x = 2$ binary labels (`Bool`, $n_{\mathrm{true}} = n_{\mathrm{false}} = 3$)
     and $h = 2$, `biasEstimate` equals $2/5$, whereas `printedEq9BiasEstimate` equals
     $2/5 + \log_2(3/2) \ne 2/5$ (`errata_printedEq9BiasEstimate_ne`), leaving a nonzero bias of
     $-\log_2(3/2)$ under uniform label permutations (`errata_perm_avg_printedEq9_sub_eq`,
     `errata_perm_avg_printedEq9_sub_ne_zero`).
   - **Resolution in formalization**: `biasEstimate` uses the factor $\log_2(n_x r / h)$ from
     Eqs. (4) and (7), restoring exact unbiasedness in `perm_avg_unbiasedMIEstimate_eq_zero` and
     `integral_unbiasedMIEstimate_eq_zero`.

2. **Minor notation slips (`WitterHoughtonNote2021.tex`, Eq. (3) and line 145)**:
   - Eq. (3) (`WitterHoughtonNote2021.tex`, line 85) writes $h_x(i)$ for the same-label neighbor
     count denoted $h_y(i)$ in Eq. (2) (`WitterHoughtonNote2021.tex`, line 81) and Eq. (4)
     (`WitterHoughtonNote2021.tex`, line 120); both refer to `sameLabelBallCount`.
   - Line 145 states "picking $r$ of the $n_c - 1$ distinguished point" where line 140 and
     Eq. (8) (`WitterHoughtonNote2021.tex`, line 149) correctly state $r - 1$ of the $n_c - 1$
     remaining points with label $x_c$.

3. **Tie-free hypothesis for exact unbiasedness (`WitterHoughtonNote2021.tex`, lines 161–174)**:
   - The null-law and unbiasedness theorems `perm_prob_sameLabelBallCount_eq_marginalNullProb`,
     `perm_avg_rawMIEstimate_eq_biasEstimate`, `perm_avg_unbiasedMIEstimate_eq_zero`, and
     `integral_unbiasedMIEstimate_eq_zero` explicitly assume the exact integer-ball condition
     `IsTieFreeAt y h` (`∀ i, strictInnerCount y h i + boundaryCount y h i = h`, equivalently
     `|(nnBall y h i)| = h`, so no boundary-straddling draws $b + c > h$ occur), or
     `∀ᵐ ω ∂P, IsTieFreeAt (Y ω) h` in the measure-theoretic setting, corresponding to the
     intended continuous-$Y$ regime (and also allowing ties where all $b$ boundary points fit
     inside the $h$-ball, illustrated by `multiBoundaryExact_isTieFreeAt`). Integrability of
     `unbiasedMIEstimate (X ω) (Y ω) h` is proved internally from the finite range of the
     indicator-valued estimator rather than assumed.
   - When boundary-straddling equidistant ties ($b + c > h$) occur, the fractional boundary
     tie-breaking rule (`WitterHoughtonNote2021.tex`, lines 161–174) can produce non-integer
     values of $h_y(i)$ and strictly breaks exact unbiasedness with respect to the integer
     hypergeometric bias $I_b$: for example, with $n = 3$, $h = 2$, $y = \texttt{![0, 1, 1]}$,
     and $x = \texttt{![true, true, false]}$, the uniform permutation average of $I_e$ is
     $\frac{2}{9}\log_2(3/2) - \frac{1}{9} > 0$
     (`tieUnbiasedFailure_perm_avg_unbiasedMIEstimate_pos`).

## Source & Attribution

- **Title**: *A note on the unbiased estimation of mutual information*
- **Author(s)**: Jake Witter, Conor Houghton
- **Copyright**: Copyright © 2021 Jake Witter, Conor Houghton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08682 (`arXiv:2105.08682v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Content & Module Map

Given $n$ paired observations $\{(x_1, y_1), \ldots, (x_n, y_n)\}$ where $x_i \in \mathcal{X}$
takes values in a finite discrete label space of size $n_x = |\mathcal{X}|$, $y_i \in \mathcal{Y}$
lies in a pseudometric or metric space, and $1 \le h \le n$ is the smoothing parameter:

- [`Papers/arxiv_2105_08682/Defs.lean`](Papers/arxiv_2105_08682/Defs.lean):
  - `kthRadius`, `strictInnerCount`, `boundaryCount`, and `ballWeight`: the $h$-nearest-neighbor
    ball around each seed point $y_i$, assigning weight $1$ to the $c < h$ strictly closer points
    and fractional weight $(h - c) / b$ to the $b$ equidistant boundary points (`WitterHoughtonNote2021.tex`,
    lines 161–174), reducing to integer cardinality in the boundary-tie-free case (`IsTieFreeAt`).
  - `sameLabelBallCount`: the same-label neighbor count $h_y(i)$ (`WitterHoughtonNote2021.tex`,
    Eq. (2)).
  - `rawMIEstimate`: the Kozachenko–Leonenko discrete-metric estimator
    $I_0 = \frac{1}{n} \sum_{i=1}^n \log_2 \frac{n_x h_y(i)}{h}$ (`WitterHoughtonNote2021.tex`,
    Eq. (3)).
  - `condNullProb` and `marginalNullProb`: the conditional hypergeometric null distribution
    $\mathbb{P}(h_y = r \mid x = x_c) = \frac{\binom{n_c - 1}{r - 1}\binom{n - n_c}{h - r}}{\binom{n - 1}{h - 1}}$
    (`WitterHoughtonNote2021.tex`, Eq. (8), bridged to `TauCeti.Probability.hypergeometricWeight`)
    and marginal null distribution $\mathbb{P}(h_y = r) = \sum_{c=1}^{n_x} \frac{n_c}{n} \mathbb{P}(h_y = r \mid x = x_c)$
    (`WitterHoughtonNote2021.tex`, Eqs. (5)–(7)).
  - `biasEstimate` and `unbiasedMIEstimate`: the exact independence bias
    $I_b = \sum_{r=1}^h \mathbb{P}(h_y = r) \log_2 \frac{n_x r}{h}$ (`WitterHoughtonNote2021.tex`,
    Eqs. (4) and (7)) and the bias-corrected estimator $I_e = I_0 - I_b$
    (`WitterHoughtonNote2021.tex`, Eq. (10)).
- [`Papers/arxiv_2105_08682/Unbiasedness.lean`](Papers/arxiv_2105_08682/Unbiasedness.lean):
  - `perm_prob_sameLabelBallCount_eq_marginalNullProb`: exact hypergeometric-mixture null
    distribution of $h_y(i)$ under uniform label permutations.
  - `perm_avg_rawMIEstimate_eq_biasEstimate` and `perm_avg_unbiasedMIEstimate_eq_zero`: exact
    finite-sample permutation identities $\mathbb{E}_{\sigma}[I_0(x_0 \circ \sigma, y, h)] = I_b(x_0, h)$
    and $\mathbb{E}_{\sigma}[I_e(x_0 \circ \sigma, y, h)] = 0$.
  - `integral_unbiasedMIEstimate_eq_zero` and `isExchangeable_of_iIndepFun_identDistrib`:
    measure-theoretic expectation $\mathbb{E}[I_e(X, Y, h)] = 0$ whenever $X \perp\!\!\!\perp Y$,
    $Y$ is almost surely tie-free at scale $h$, and $X$ has an exchangeable (in particular i.i.d.)
    distribution.
- [`Papers/arxiv_2105_08682/Examples.lean`](Papers/arxiv_2105_08682/Examples.lean):
  - Concrete 20-point realization of Figure 1 (`fig:dots`, `region.eps`) on
    `EuclideanSpace ℝ (Fin 2)` with $n = 20$, $n_x = 2$, $h = 7$, and $h_y(\blacktriangle) = 4$.
  - Fractional boundary-tie weight example ($c = 2, b = 2, h = 3$, boundary weight $1/2$).
  - Multi-boundary exactness example (`multiBoundaryExact_isTieFreeAt`, $b = 2$ with $c + b = h = 3$).
  - Counterexample to the literal Eq. (9) formula (`errata_printedEq9BiasEstimate_ne`, see
    `## Formalization Notes`).
  - Counterexample to exact permutation unbiasedness under fractional boundary tie-breaking
    (`tieUnbiasedFailure_perm_avg_unbiasedMIEstimate_pos`, see `## Formalization Notes`).

## Scope

All mathematical definitions, formulas, and unbiasedness claims in `WitterHoughtonNote2021.tex`
(`arXiv:2105.08682v1`) are formalized under standard Lean axioms. The paper's closing heuristic
suggestion to choose the smoothing parameter $h$ by maximizing $I_e$ (`WitterHoughtonNote2021.tex`,
lines 175–177) is an empirical recommendation rather than a mathematical theorem and is not
stated as a theorem here.
