# On the Differentiability of Interval Functions (`arXiv:2109.04878v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Walter F. Mascarenhas, *On the differentiability of interval functions*
(`arXiv:2109.04878v1`, `inter_deriv.tex`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Base-point subscript in Theorem `\ref{thm}` (`inter_deriv.tex:217, 221`)**:
   In the statement of Theorem `\ref{thm}` at an interior point $x \in \operatorname{int}(\Omega)$,
   the conditions on the perturbation $d$ are printed as $d(x) = 0$ (line 210) together with
   $d'_+(0) = 0$ (line 217) and $d'_-(0) = 0$ (line 221). As confirmed by the proof at line 400
   ($d(x) = d'_+(x) = 0$) and by Corollary `\ref{ufa}` at line 230 ($d(x) = d'(x) = 0$), the
   one-sided derivative conditions at $x$ are $d'_+(x) = 0$ and $d'_-(x) = 0$.
   - **Counterexample**: `Papers.arxiv_2109_04878.thm_literal_zero_subscript_counterexample` in
     [`Papers/arxiv_2109_04878/Counterexample.lean`](Papers/arxiv_2109_04878/Counterexample.lean) constructs an explicit
     example on $\Omega = (0, 2)$ at $x = 1$ with $\alpha \equiv 1$, $\beta \equiv 0$, $c \equiv 0$,
     $\mu = 1$, and $d(t) = 0$ for $t \le 1$ and $d(t) = f_{\mathrm{counter}}(t - 1)$ for $t > 1$,
     satisfying every hypothesis of the literal printed statement (including $d(1) = 0$ and
     $d'_+(0) = 0$) while neither endpoint admits a right-hand derivative at $x = 1$.
   - **Formalization**: `rightDifferentiableAt_endpoints_of_hasRightMarkovDerivAt` and
     `leftDifferentiableAt_endpoints_of_hasLeftMarkovDerivAt` in
     [`Papers/arxiv_2109_04878/MainTheorem.lean`](Papers/arxiv_2109_04878/MainTheorem.lean) assume `HasRightDerivAt d 0 x`
     ($d'_+(x) = 0$) and `HasLeftDerivAt d 0 x` ($d'_-(x) = 0$), respectively.

2. **Limit-point notation in one-sided difference quotients (`inter_deriv.tex:94-96, 162, 174`)**:
   The display equations defining $f'_-(x)$, $f'_+(x)$, $F'_+(x)$, and $F'_-(x)$ write
   $t \uparrow 0$ and $t \downarrow 0$ with numerator $(f(t) - f(x))/(t - x)$ and
   $(F(t) \ominus F(x))/(t - x)$. Following the rest of the paper (such as Equations `\eqref{equd}`
   and `\eqref{eqod}` at lines 351 and 357), these denote the one-sided limits $t \uparrow x$ and
   $t \downarrow x$, formalized via `HasDerivWithinAt ... (Iio x) x` and
   `HasDerivWithinAt ... (Ioi x) x` in [`Papers/arxiv_2109_04878/Defs.lean`](Papers/arxiv_2109_04878/Defs.lean).

## Source & Attribution

- **Title**: *On the differentiability of interval functions*
- **Author(s)**: Walter F. Mascarenhas
- **Copyright**: Copyright © 2021 Walter F. Mascarenhas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04878 (`arXiv:2109.04878v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Carrier Architecture

All interval-valued functions $F(t) = [f(t), g(t)]$ ($f(t) \le g(t)$) are modeled on the canonical
`NonemptyInterval ℝ` carrier (`PaperLib.Analysis.IntervalCalculus.MarkovDeriv`), using
`NonemptyInterval.markovSub` ($\ominus$) and `NonemptyInterval.HasMarkovDerivAt` /
`NonemptyInterval.HasMarkovDerivWithinAt` for the Markov derivative $F'(x)$ and its one-sided
analogs $F'_+(x)$ and $F'_-(x)$.

Every formalizable result in `inter_deriv.tex` is proved under
standard Lean axioms:

- **Markov's differentiable endpoint formula & Theorem `\ref{thmif}`** (Equations `\eqref{rightd}`,
  `\eqref{leftd}`, and the sufficiency direction of Inaccurate Theorem `\ref{wrong}`):
  existence of one-sided endpoint derivatives $f'_\pm(x), g'_\pm(x)$ implies existence of
  $F'_\pm(x) = [\min(f'_\pm(x), g'_\pm(x)), \max(f'_\pm(x), g'_\pm(x))]$.
- **Lemma `\ref{counter}` & refutation of Inaccurate Theorem `\ref{wrong}`**:
  explicit Dirichlet-type interval function $F(t) = [f(t), g(t)]$ on $(-1, 1)$ with
  $F'(0) = [0, 1]$ whose endpoints $f, g$ fail to possess left-hand or right-hand derivatives at
  $0$.
- **Theorem `\ref{thm}`**:
  under $\alpha(t) f(t) + \beta(t) g(t) = c(t) + d(t)$ with $\alpha, \beta, c$ continuous,
  $|\alpha(t)| + |\beta(t)| \le \mu$, $\mu |\alpha(t) - \beta(t)| \ge 1$, and $d(x) = d'_\pm(x) = 0$,
  existence of $F'_\pm(x)$ implies existence of $f'_\pm(x)$ and $g'_\pm(x)$.
- **Corollary (`\ref{ufa}`) & continuity specializations**:
  when $F'(x)$ exists at $x \in \operatorname{int}(\Omega)$ and $\alpha f + \beta g = c + d$ holds
  with $\alpha, \beta, c$ continuous, $\alpha(t) \ne \beta(t)$, and $d(x) = d'(x) = 0$ (in
  particular, when $f$, $g$, or $g - f$ is continuous on $\Omega$), all four one-sided endpoint
  derivatives exist and satisfy Equation `\eqref{ufa}`.
- **Lemma `\ref{lemCont}` & Corollary `\ref{simple}`**:
  existence of $F'(x)$ implies continuity of $f$ and $g$ at $x$; consequently, if $F'(x)$ exists
  for every $x \in (a, b)$, then $f'_\pm(x)$ and $g'_\pm(x)$ exist for every $x \in (a, b)$ and
  satisfy Equation `\eqref{ufa}`. (The unnumbered prose remark at lines 263–269 recalling the
  Denjoy–Young–Saks / Zajíček $\sigma$-porosity theorem for the non-differentiability locus
  $\mathcal{S}$ is narrative commentary.)

## Module Map

- [`Papers/arxiv_2109_04878.lean`](Papers/arxiv_2109_04878/): umbrella module re-exporting all four
  submodules.
- [`Papers/arxiv_2109_04878/Defs.lean`](Papers/arxiv_2109_04878/Defs.lean): `intervalOfEndpoints`, one-sided Markov and
  scalar derivative definitions, endpoint slope identities, Theorem `\ref{thmif}`, and the
  sufficiency direction of Inaccurate Theorem `\ref{wrong}`.
- [`Papers/arxiv_2109_04878/Counterexample.lean`](Papers/arxiv_2109_04878/Counterexample.lean): Lemma `\ref{counter}`,
  `not_only_if_inaccurate_thm`, Lemma `\ref{lemCont}`, and
  `thm_literal_zero_subscript_counterexample`.
- [`Papers/arxiv_2109_04878/MainTheorem.lean`](Papers/arxiv_2109_04878/MainTheorem.lean): Theorem `\ref{thm}` (right-hand
  and left-hand necessary conditions for one-sided endpoint differentiability).
- [`Papers/arxiv_2109_04878/Corollaries.lean`](Papers/arxiv_2109_04878/Corollaries.lean): Corollary (`\ref{ufa}`), its
  continuity specializations (`f`, `g`, or `g - f` continuous), and Corollary `\ref{simple}` on
  open intervals `(a, b)`.
- `## Formalization Notes`: typographical subscript notes on
  `arXiv:2109.04878v1`.
