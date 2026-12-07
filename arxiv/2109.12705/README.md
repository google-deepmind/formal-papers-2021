# The ordered Bell numbers as weighted sums of odd or even Stirling numbers of the second kind

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Sprittulla, *The ordered Bell numbers as weighted sums of odd or even Stirling numbers of the second kind* (`arXiv:2109.12705`, submitted 2021-09-26), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement and proof discrepancies observed in `main.tex` (`arXiv:2109.12705`, 2021-09-26), together with compiling counterexamples and amended statements in `Papers/arxiv_2109_12705/Errata.lean`.

### 1. Proof of Theorem 2 (`main.tex:180`): denominator discrepancy in $\mathcal{G}'(x)$

- **Source statement** (`main.tex:180`): After defining $\mathcal{B}(x) := \frac{1}{2 - e^x}$ (`main.tex:106`) and $\mathcal{G}(x) = x - \log(2 - e^x)$ (`main.tex:175`), the proof writes:
  $$\mathcal{G}'(x) = \frac{2}{e^x - 1} = 2\mathcal{B}(x).$$
- **Note**: Differentiating $x - \log(2 - e^x)$ yields $1 + \frac{e^x}{2 - e^x} = \frac{2}{2 - e^x} = 2\mathcal{B}(x)$ for $x < \log 2$, whereas $\frac{2}{e^x - 1}$ is undefined at $x = 0$ and differs from $\frac{2}{2 - e^x}$ for every $x \in (-\log 2, \log 2) \setminus \{\log(3/2)\}$.
- **Counterexample and formalization**: `erratum_proof_tmHn_deriv_ne_at_log_five_fourths` evaluates both sides at the interior point $x = \log(5/4)$ (where $2 - e^x = 3/4 \neq 0$ and $e^x - 1 = 1/4 \neq 0$), showing $\mathcal{G}'(\log(5/4)) = \frac{8}{3} \neq 8 = \frac{2}{e^{\log(5/4)} - 1}$; `erratum_proof_tmHn_deriv_ne_zero` checks $x = 0$; and `repaired_proof_tmHn_deriv` proves $\mathcal{G}'(x) = \frac{2}{2 - e^x}$ for all $x < \log 2$.

### 2. Remark 1 (`main.tex:190-197`): swapped generating functions for $H_e(n)$ and $H_o(n)$

- **Source statement** (`main.tex:185-197`): With $H_e(n) := \sum_{k=1}^{\lfloor n/2 \rfloor} (2k-1)!\, S(n, 2k)$ and $H_o(n) := \sum_{k=0}^{\lfloor n/2 \rfloor} (2k)!\, S(n, 2k+1)$, Remark 1 writes
  $$\sum_{n=0}^{\infty} \frac{x^n}{n!} H_e(n) = \mathrm{artanh}(e^x - 1) = \frac{1}{2} \log\left(\frac{e^x}{2 - e^x}\right), \qquad \sum_{n=0}^{\infty} \frac{x^n}{n!} H_o(n) = -\frac{1}{2} \log\bigl(e^x (2 - e^x)\bigr).$$
- **Note**: The two right-hand sides are interchanged. Since $H_e(1) = 0$ and $H_o(1) = 1$, whereas $\mathrm{artanh}(e^x - 1) = x + O(x^2)$ and $-\frac{1}{2}\log(e^x(2-e^x)) = \frac{1}{2}x^2 + O(x^3)$, the even sum pairs with $-\frac{1}{2}\log(e^x(2-e^x))$ and the odd sum pairs with $\mathrm{artanh}(e^x - 1)$.
- **Counterexample and formalization**: `erratum_remark1_formal_even_ne` and `erratum_remark1_formal_odd_ne` refute the literal formal identities in $\mathbb{Q}\llbracket X \rrbracket$ via their $X^1$ coefficients; `erratum_remark1_real_even_ne` and `erratum_remark1_real_odd_ne` refute both literal real-analytic equations at $x = \log(3/2) \in (-\log 2, \log 2)$ ($\frac{1}{2}\log(4/3) \neq \frac{1}{2}\log 3$); and `evenHarmonicSeries_eq`, `oddHarmonicSeries_eq`, `repaired_remark1_even_tsum`, and `repaired_remark1_odd_tsum` prove the swapped identities.

### 3. Remark 2 (`main.tex:203-208`): missing $k = 0$ term in the even Worpitzky sum

- **Source statement** (`main.tex:201-208`): With $W(n, k) := k!\, S(n+1, k+1)$, Remark 2 writes for $n \ge 1$:
  $$\sum_{k=1}^{\lfloor n/2 \rfloor} W(n, 2k) = \sum_{k=0}^{\lfloor n/2 \rfloor} W(n, 2k+1) = B(n).$$
- **Note**: The first sum starts at $k = 1$ rather than $k = 0$, omitting the $k = 0$ term $W(n, 0) = 0!\, S(n+1, 1) = 1$. Thus for every $n \ge 1$, $\sum_{k=1}^{\lfloor n/2 \rfloor} W(n, 2k) = B(n) - 1 \neq B(n)$.
- **Counterexample and formalization**: `erratum_remark2_worpitzky_examples` verifies the discrepancy at $n = 1$ ($0 \neq 1$), $n = 2$ ($2 \neq 3$), and $n = 3$ ($12 \neq 13$); `erratum_remark2_worpitzky_ne` disproves the $k = 1$ sum for every $n \ge 1$; and `sum_worpitzkyNumber_even` / `repaired_remark2_worpitzky_even` prove the identity with the lower limit $k = 0$.

## Source & Attribution

- **Title**: *The ordered Bell numbers as weighted sums of odd or even Stirling numbers of the second kind*
- **Author(s)**: Jacob Sprittulla
- **Copyright**: Copyright © 2021 Jacob Sprittulla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.12705 (`arXiv:2109.12705v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled definition, cited background identity, proof argument, theorem, and remark in `main.tex` (`arXiv:2109.12705`, lines 1–254 through `\end{document}`), built directly on the shared upstream carriers `Nat.stirlingSecond` and `Nat.orderedBell`:

- **Section 1 (Introduction)**:
  - Ordered Bell Stirling expansion `\eqref{eq:sum1}`: $B(n) = \sum_{k=0}^n k!\, S(n, k)$ (`orderedBell_eq_sum`).
  - **Theorem 1** (``, ``, ``): all four even/odd weighted Stirling representations of $B(n)$ for $n \ge 1$ (`theorem_4ways`, `theorem_4ways_int`).
- **Section 2 (Proof of the Theorem)**:
  - Exponential generating functions `\eqref{eq:gfB}` and `\eqref{eq:gfS}` both formally in $R\llbracket X \rrbracket$ and analytically on $|x| < \log 2$ (`two_sub_exp_mul_orderedBellSeries`, `hasSum_orderedBell_div_factorial`, `hasSum_stirlingSecond_div_factorial`).
  - Boyadzhiev's alternating identities `\eqref{eq:sum2}` and `\eqref{eq:sum3}` proved directly (`sum_neg_one_pow_factorial_mul_stirlingSecond`, `fubiniPoly_neg_one`, `sum_neg_one_pow_factorial_pred_mul_stirlingSecond`) and used to derive `\eqref{eq:sumk0}` and reduce `\eqref{eq:sum5}` to Theorem 2.
  - **Theorem 2** (``, ``): $H(n) = \sum_{k=1}^n (k-1)!\, S(n,k)$ equals $1$ at $n = 1$ and $2 B(n - 1)$ for $n \ge 2$ (`theorem_Hn`, `harmonicStirlingSum_eq_two_mul_orderedBell`), proved faithfully via $\mathcal{H}(x) = -\log(2 - e^x)$, $\mathcal{G}(x) = x - \log(2 - e^x)$, and $\mathcal{G}'(x) = \frac{2}{2 - e^x} = 2\mathcal{B}(x)$ (formal and real-analytic for $|x| < \log 2$).
  - Equation `\eqref{eq:sum5}`: $H_e(n) = H_o(n) = B(n - 1)$ for $n \ge 2$ (`eq_sum5`).
  - **Remark 1** (with swapped right-hand sides repaired): formal and real-analytic generating functions of $H_e(n)$ and $H_o(n)$ (`evenHarmonicSeries_eq`, `oddHarmonicSeries_eq`, `hasSum_evenHarmonicStirlingSum_div_factorial`, `hasSum_oddHarmonicStirlingSum_div_factorial`) and direct EGF deduction of `\eqref{eq:sum5}` without `\eqref{eq:sum3}` (`eq_sum5_of_egf`).
  - **Remark 2** (with lower index $k = 1$ repaired to $k = 0$): Worpitzky triangle $W(n, k) = k!\, S(n + 1, k + 1)$ (`worpitzkyNumber`) and even/odd Worpitzky parity sums (`sum_worpitzkyNumber_even`, `sum_worpitzkyNumber_odd`).

See `## Formalization Notes` and `Papers/arxiv_2109_12705/Errata.lean` for compiling counterexamples and amended statements for the three discrepancies in `main.tex`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_12705.lean` | Public root module re-exporting the formalization. |
| `Papers/arxiv_2109_12705/Defs.lean` | Canonical-carrier bridges, definitions of $H(n)$, $G(n)$, $H_e(n)$, $H_o(n)$, $W(n, k)$, parity-splitting bridge, and small evaluations. |
| `Papers/arxiv_2109_12705/BoyadzhievIdentities.lean` | Boyadzhiev identities `\eqref{eq:sum2}` and `\eqref{eq:sum3}`, parity identities `\eqref{eq:sumk0}`, and reduction of `\eqref{eq:sum5}` / `\eqref{eq:sumk1}`. |
| `Papers/arxiv_2109_12705/GeneratingFunctions.lean` | Formal and real-analytic EGFs `\eqref{eq:gfB}`, `\eqref{eq:gfS}`, $\mathcal{H}(x)$, $\mathcal{G}(x)$, $\mathcal{G}'(x) = 2\mathcal{B}(x)$, and Theorem 2 (``). |
| `Papers/arxiv_2109_12705/ParityGeneratingFunctions.lean` | Repaired Remark 1 formal and real-analytic generating functions for $H_e(n)$ and $H_o(n)$, and direct EGF proof of `\eqref{eq:sum5}`. |
| `Papers/arxiv_2109_12705/MainTheorems.lean` | Theorem 1 (``), Theorem 2 (``), `\eqref{eq:sum5}`, repaired Remark 2 Worpitzky sums, and non-vacuity checks. |
| `Papers/arxiv_2109_12705/Errata.lean` | Compiling counterexamples and amended statements for `main.tex:180`, Remark 1 (`190-197`), and Remark 2 (`203-208`). |
