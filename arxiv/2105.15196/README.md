# A Novel Second-Order Nonstandard Finite Difference Method for Solving One-Dimensional Autonomous Dynamical Systems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author**: Manh Tuan Hoang
* **Source**: `arXiv:2105.15196v3` (*Communications in Nonlinear Science and Numerical Simulation*, DOI: `10.1016/j.cnsns.2022.106654`)
* **Umbrella module**: `Papers.arxiv_2105_15196` (`Papers/arxiv-2105.15196.lean`)

## Source & Attribution

- **Title**: *A novel second-order nonstandard finite difference method for solving one-dimensional autonomous dynamical systems*
- **Author(s)**: Manh Tuan Hoang
- **Copyright**: Copyright © 2021 Manh Tuan Hoang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.15196 (`arXiv:2105.15196v3`); DOI: https://doi.org/10.1016/j.cnsns.2022.106654
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory formalizes Sections 2, 3, and 4 of `arXiv:2105.15196v3` in Lean 4 using standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external
megatheorems. Discrete stability notions reuse canonical `Dynamics.IsDiscreteLyapunovStable` and
`Dynamics.IsDiscreteLocallyAsymptoticallyStable` from
`PaperLib.Dynamics.DifferenceEquation.Stability`.

* **Formalized scope**: Every mathematical definition, lemma, proposition, theorem, remark
  construction, scalar benchmark ODE (logistic, Wood–Kojouharov, cubic, Mickens symmetric cubic,
  power/Bernoulli, modified Monod, and sine equations), and multi-dimensional extension (planar
  population-dynamics NSFD method, planar discrete indirect Lyapunov stability threshold, general
  $d$-dimensional orthant-preserving NSFD discretization, Lotka–Volterra, and SIRS models).
* **Empirical material outside formal theorem scope**: Floating-point error tables and MATLAB
  trajectory plots in Subsection 4.1 (Table 2 and Figures 1–2) are numerical illustrations rather
  than mathematical theorems; the underlying theoretical properties they illustrate (positivity,
  elementary stability, first- vs. second-order local truncation error, and exactness of `sNSFD3`)
  are proved analytically.
* **Statement and formula notes**: Several sign, coefficient, outer-factor, and step-ratio
  discrepancies in displayed formulas of `arXiv:2105.15196v3` are documented under
  `## Formalization Notes` below alongside compiling counterexamples and sharp repaired statements.
  In particular, evaluating Proposition 1's exponential denominator formula
  `(1 - exp(-h λ(y))) / λ(y)` with `λ(y) = -f'(y) + 2β f^-(y)` repairs the printed denominator
  signs across Section 4 and yields genuine positive, elementary stable, second-order schemes for
  every scalar benchmark model in the paper.

## Module Mapping

| Paper section | Module | Contents |
| :--- | :--- | :--- |
| Section 2 | `Preliminaries.lean` | Positivity-preserving schemes (Definition 1), continuous and discrete 1D nonlinear Lyapunov stability/instability and indirect linearization theorems (built on canonical `Dynamics.IsDiscreteLyapunovStable` and `Dynamics.IsDiscreteLocallyAsymptoticallyStable`), elementary stability (Definition 2), nonstandard denominators and schemes (Definition 3), and positive invariance of $[0, \infty)$ for $y' = f(y)$ iff $f(0) \ge 0$ (Lemma 1). |
| Subsection 3.1 | `Decomposition.lean` | Sign cones $\mathcal{F}^+, \mathcal{F}^-, \mathcal{B}^L$, additive $C^k$ sign decomposition for functions with finitely many zeros (Lemma 2, Remark 1), $C^1$ Hadamard quotient factorization, multiplicative-negative representation $f(y) = f^+(y) + y f^-(y)$ (Theorem 1, Remark 3), and explicit non-unique decompositions for $y - y^2$, $e^y - 1$, and $\sin y$ (Remark 2). |
| Subsection 3.2 (core scheme) | `Scheme.lean` | Truncation order `IsOrderAccurateOn` on local forward ODE solutions, `C^3` trajectory bootstrap, NSFD step map `nsfdStep`, unconditional positivity (Lemma 3), elementary stability under cleared-denominator bound $\varphi(h, y^*)(2\beta f^-(y^*) - f'(y^*)) < 2$ (Lemma 4), second-order accuracy and necessity (Lemma 5), and combined main theorem (Theorem 2). |
| Subsection 3.2 (Proposition 1 & witnesses) | `ExpDenominator.lean` | Exponential denominator `expDenominator` and Proposition 1 (`proposition1_expDenominator`, `nsfdStep_expDenominator_pos_elementaryStable_secondOrder`), unconditional existence of positive, elementary stable, second-order NSFD schemes (`exists_nsfdStep_pos_elementaryStable_secondOrder`), `(H1)`/`(H2)` sharpness counterexamples, and quotient-bound positive witness. |
| Subsection 4.1 | `LogisticModel.lean` | Exact flow of $y' = 2y - y^2$, second-order schemes `sNSFD1`, `sNSFD2`, `sNSFD3` via `expDenominator`, exactness of `sNSFD3` for all step sizes $h > 0$, Table 1 printed-denominator comparisons, and Wood–Kojouharov's first-order PESNSFD scheme. |
| Subsection 4.2 | `CubicModel.lean` | Cubic equation $y' = y(1 - y^2)$, second-order cubic NSFD scheme, Mickens' symmetric cubic scheme (first-order with $(1 - e^{-2h})/2$ and second-order with $h/(1 + 4h^2)$), and Proposition 2 for $y' = ay - by^m$ ($a, b > 0$, $m \ge 2$) with implicit-equation equivalence `powerBernoulliStep_eq_iff`. |
| Subsections 4.3 & 4.4 | `RationalTrigModels.lean` | Modified Monod equation $y' = \frac{(\lambda - 1)y - (\lambda + 1)y^2}{1 + y}$ ($\lambda > 1$) and sine equation $y' = \sin(\pi y)$ (across all infinitely many hyperbolic equilibria $\mathbb{N}$), comparing Mickens' first-order schemes with Proposition 1's second-order NSFD schemes. |
| Subsection 4.5 (planar) | `Systems.lean` | Banach-space truncation accuracy `IsSystemOrderAccurateOn`, planar population-dynamics NSFD scheme, outer-factor-repaired Theorem 3 and nullcline analysis, nonlinear planar discrete indirect Lyapunov stability under Jury conditions (using canonical `Dynamics.IsDiscreteLocallyAsymptoticallyStable`), step-scale threshold, competitive Lotka–Volterra instantiation, and non-D-stable Hurwitz counterexample. |
| Subsection 4.5 ($d$-dim) | `MultiDimSystems.lean` | General $d$-dimensional orthant-preserving NSFD discretization (`IsSystemPosMulNegDecomp`, `systemNSFDStep`), fixed-point preservation, second-order accuracy criterion and positive witness (`systemNSFDStep_secondOrder_positive_witness`), Lotka–Volterra, and SIRS models. |

## Key Formalized Results

* **Positive invariance on $[0, \infty)$**
  (`Papers.arxiv_2105_15196.isLocallyPositivelyInvariant_Ici_zero_iff`): for $f \in C^1(\mathbb{R})$,
  $[0, \infty)$ is locally positively invariant for $y' = f(y)$ if and only if $f(0) \ge 0$.
* **Multiplicative-negative decomposition**
  (`Papers.arxiv_2105_15196.exists_pos_mul_neg_decomp`): every $f \in C^2([0, \infty))$ with
  finitely many zeros on $[0, \infty)$ and $f(0) \ge 0$ admits $f(y) = f^+(y) + y f^-(y)$ on
  $[0, \infty)$ with $f^+, f^- \in C^1([0, \infty))$, $f^+ \ge 0$, and $f^- \le 0$.
* **Unconditional existence of second-order dynamically consistent NSFD schemes**
  (`Papers.arxiv_2105_15196.exists_nsfdStep_pos_elementaryStable_secondOrder`): for every
  $f \in C^2([0, \infty))$ satisfying $f(0) \ge 0$ with finitely many equilibria on $[0, \infty)$,
  all hyperbolic, there exists an explicit one-step NSFD scheme using
  `Papers.arxiv_2105_15196.expDenominator` that is simultaneously positivity-preserving,
  elementary stable relative to $[0, \infty)$, and accurate of order $2$ on $[0, \infty)$.
* **Planar outer-factor second-order characterization and discrete Jury threshold**
  (`Papers.arxiv_2105_15196.isSystemOrderAccurateOn_two_planarNSFDStep`,
  `Papers.arxiv_2105_15196.planarNSFDStep_order_two_eq_at`,
  `Papers.arxiv_2105_15196.discretePlanarIsLAS_planarNSFDStep_threshold`,
  `Papers.arxiv_2105_15196.planarCompetitiveLV_threshold_witness`): establishes the exact
  necessary and sufficient second-order Taylor conditions for the planar population-dynamics NSFD
  method and proves local asymptotic stability near Hurwitz interior equilibria below an explicit
  matched step-scale threshold.

## Formalization Notes

The following compiled-source statement and formula discrepancies in `arXiv:2105.15196v3`
(`TuanHM_ver2.tex`) were identified during formalization; each is
accompanied by a compiling standard-Lean-axioms counterexample and a sharp repaired theorem:

### 1. Subsection 3.1 — Intermediate Step in the Proof of Theorem 1

* **Source location**: `TuanHM_ver2.tex:258–266` (`arXiv:2105.15196v3`, Step 2 of the proof of
  Theorem 1).
* **Note**: For $f(0) > 0$, Step 2 sets $g(y) = f(y) - f(0)$ and applies Step 1 (which invokes
  Lemma 2) to $g$. Lemma 2 requires finitely many zeros on $[0, \infty)$, whereas
  $f(y) - f(0)$ may have infinitely many zeros even when $f \in C^2([0, \infty))$ has finitely many
  zeros and $f(0) > 0$ (e.g., $f(y) = 2 + \sin y$ has empty zero set on $[0, \infty)$ and
  $f(0) = 2 > 0$, while $f(y) - f(0) = \sin y$ vanishes at every $n\pi$, $n \in \mathbb{N}$).
* **Witness & proof**: `Papers.arxiv_2105_15196.finite_zeros_two_add_sin_and_infinite_level_set`
  exhibits this example, and `Papers.arxiv_2105_15196.exists_pos_mul_neg_decomp`
  (`Decomposition.lean`) proves Theorem 1 as stated directly via the $C^1$ Hadamard factorization
  $f(y) = f(0) + y r(y)$ without assuming finiteness of $\{y \ge 0 \mid f(y) = f(0)\}$.

### 2. Subsection 3.2 — Strict Positivity in `(H1)` and Cleared-Denominator Bound in Eq. (10), `(H2)`, and Proposition 1

* **Source location**: `TuanHM_ver2.tex:304–308` (Eq. (6)), `TuanHM_ver2.tex:340`,
  `TuanHM_ver2.tex:356–388` (Lemma 4, Eq. (10)),
  `TuanHM_ver2.tex:431–442` (Theorem 2, `(H1)` and `(H2)`), and
  `TuanHM_ver2.tex:445–465` (Proposition 1, Eq. (15);
  `arXiv:2105.15196v3`).
* **Discrepancy**:
  1. Condition `(H1)` (`TuanHM_ver2.tex:435`, and line 340) writes $\varphi(h, y) \ge 0$ for all
     $(h, y) \in \mathbb{R}^+ \times \mathbb{R}^+$. Allowing $\varphi(h, y) = 0$ at $h > 0$ and a
     non-equilibrium $y \ge 0$ ($f(y) \ne 0$) creates a spurious fixed point of Eqs. (8)–(9),
     breaking elementary stability even when `(H1)`–`(H4)` hold verbatim.
  2. On `TuanHM_ver2.tex:384` (proof of Lemma 4), $J(y^*) > -1$ at $y^* \in \Omega^s$
     ($f'(y^*) < 0$) is derived as $2 > \varphi(h, y^*)[2\beta f^-(y^*) - f'(y^*)]$. Dividing by
     $\lambda(y^*) := 2\beta f^-(y^*) - f'(y^*)$ to write Eq. (10) and `(H2)` as
     $\varphi(h, y^*) < \frac{2}{2\beta f^-(y^*) - f'(y^*)}$, and asserting $\lambda(y^*) > 0$ on
     line 460, assumes $2\beta f^-(y^*) > f'(y^*)$. Whenever $2\beta f^-(y^*) < f'(y^*) < 0$ (as in
     the Section 4 scalar examples), $\lambda(y^*) < 0$ makes the quotient $2/\lambda(y^*)$
     negative and incompatible with $\varphi(h, y^*) \ge 0$, even though the cleared-denominator
     inequality $\varphi(h, y^*)\lambda(y^*) < 2$ holds automatically.
* **Lean witnesses**:
  * `Papers.arxiv_2105_15196.not_isElementaryStableOn_cubicVanishDenom` (`ExpDenominator.lean`):
    for $y' = 1 - y^3$ with $f^+(y) = 1$, $f^-(y) = -y^2$, $\alpha = 0$, $\beta = 1$ (satisfying
    `(A1)`, `(A2)` with unique equilibrium $y^* = 1$ and $\lambda(1) = 1 > 0$, and `(H4)`), the
    $C^\infty$ denominator
    $\varphi(h, y) = \frac{h(1 - h)^2}{1 + (\frac{1}{2}y^2 - 2)h + 2h^2 + h^3}$ satisfies `(H1)`,
    literal `(H2)`, and `(H3)`, yet vanishes at $h = 1$ and fails elementary stability.
  * `Papers.arxiv_2105_15196.logisticNegativeRate_counterexample` (`ExpDenominator.lean`): for
    $f(y) = 2y - y^2$ with `sNSFD1` ($f^+(y) = 2y$, $f^-(y) = -y$, $\alpha = -1/4$, $\beta = 5/4$),
    `(A1)`, `(A2)`, `(H4)` hold and $\lambda(2) = -3 < 0$ at $y^* = 2 \in \Omega^s$, so Proposition
    1's positive denominator violates $\varphi(h, 2) < -2/3$ for every $h > 0$.
* **Repaired statements**: `Papers.arxiv_2105_15196.isElementaryStableOn_nsfdStep` and
  `Papers.arxiv_2105_15196.nsfdStep_pos_elementaryStable_secondOrder` (`Scheme.lean`), plus
  `Papers.arxiv_2105_15196.proposition1_expDenominator`,
  `Papers.arxiv_2105_15196.nsfdStep_expDenominator_pos_elementaryStable_secondOrder`, and
  `Papers.arxiv_2105_15196.expDenominator_mul_stability_lt_two` (`ExpDenominator.lean`), require
  $\varphi(h, y) > 0$ (continuous in $y$) for $h > 0$ and state `(H2)` in cleared-denominator form
  $\varphi(h, y^*)(2\beta f^-(y^*) - f'(y^*)) < 2$. A positive witness for the quotient-bound case
  $\lambda(y^*) > 0$ is provided by
  `Papers.arxiv_2105_15196.cubicDecay_lt_div_elementaryStable_witness`.

### 3. Subsection 4.1 — Denominator Exponent Signs in Table 1 and Line 539

* **Source location**: `TuanHM_ver2.tex:497`, `500`, `502` (Table 1) and `TuanHM_ver2.tex:539`
  (`arXiv:2105.15196v3`).
* **Discrepancy**: For $f(y) = 2y - y^2$, Proposition 1 (Eq. (15)) gives
  $\varphi(h, y) = \frac{1 - e^{-h\lambda(y)}}{\lambda(y)}$ with
  $\lambda(y) = -f'(y) + 2\beta f^-(y)$:
  * For `sNSFD1` ($\beta = 5/4$), $\lambda(y) = -(2 + \frac{1}{2}y)$ gives
    $\frac{e^{(2 + 0.5y)h} - 1}{2 + 0.5y} > 0$, whereas line 497 prints
    $\frac{1 - e^{(2 + 0.5y)h}}{2 + 0.5y} < 0$, which fails positivity and elementary stability.
  * For `sNSFD2` ($\beta = 5/4$) and `sNSFD3` ($\beta = 1$), $\lambda(y) = -(2 + 3y)$ and
    $\lambda(y) = -2$ give $\frac{e^{(2 + 3y)h} - 1}{2 + 3y}$ and $\frac{e^{2h} - 1}{2}$, whereas
    lines 500, 502, and 539 print $\frac{1 - e^{-h(2 + 3y)}}{2 + 3y}$ and $\frac{1 - e^{-2h}}{2}$,
    which have the opposite second $h$-derivative at $h = 0$ and are only first-order accurate (and
    the printed `sNSFD3` scheme is not exact).
* **Lean witnesses & repairs** (`LogisticModel.lean`):
  `Papers.arxiv_2105_15196.sNSFD1PrintedDenom_neg`,
  `Papers.arxiv_2105_15196.not_isPositivityPreserving_sNSFD1Printed`,
  `Papers.arxiv_2105_15196.not_isElementaryStableOn_sNSFD1Printed`,
  `Papers.arxiv_2105_15196.not_isOrderAccurateOn_two_sNSFD2Printed`,
  `Papers.arxiv_2105_15196.not_isOrderAccurateOn_two_sNSFD3Printed`, and
  `Papers.arxiv_2105_15196.sNSFD3Printed_not_exact`; repaired by
  `Papers.arxiv_2105_15196.expDenominator_sNSFD1`,
  `Papers.arxiv_2105_15196.expDenominator_sNSFD2`,
  `Papers.arxiv_2105_15196.expDenominator_sNSFD3`,
  `Papers.arxiv_2105_15196.sNSFD1Step_pos_elementaryStable_secondOrder`,
  `Papers.arxiv_2105_15196.sNSFD2Step_pos_elementaryStable_secondOrder`,
  `Papers.arxiv_2105_15196.sNSFD3Step_pos_elementaryStable_secondOrder`, and
  `Papers.arxiv_2105_15196.sNSFD3Step_iterate_eq_logisticEqFlow`.

### 4. Subsection 4.2 — Cubic Scheme Eqs. (19)–(20), Mickens' Scheme Eq. (21), and Proposition 2 (Eq. (24))

* **Source location**: `TuanHM_ver2.tex:581–598` (Eqs. (19)–(20)),
  `TuanHM_ver2.tex:608`, `618` (Eq. (21)), and `TuanHM_ver2.tex:622–631` (Proposition 2,
  Eq. (24); `arXiv:2105.15196v3`).
* **Discrepancy**:
  1. Solving line 585 ($\frac{y_{n+1} - y_n}{\varphi} = y_n + \frac{1}{2}y_n^3 - \frac{3}{2}y_n^2 y_{n+1}$)
     for $y_{n+1}$ gives $\frac{(2 + 2\varphi)y_n + \varphi y_n^3}{2 + 3\varphi y_n^2}$, whereas
     Eqs. (19) and (20) print $(2 + \varphi)y_n$ (shifting the positive fixed
     point to $1/\sqrt{2}$). Moreover, $f'(y) - 2\beta f^-(y) = 1$ gives $\varphi(h) = e^h - 1$
     rather than $1 - e^{-h}$ ($\varphi''(0) = -1$).
  2. On line 618, Mickens' symmetric cubic scheme Eq. (21) satisfies
     $f'(y) - 2\beta f^-(y) = 0$, so second-order accuracy holds iff $\varphi''(0) = 0$, whereas
     $\phi(h) = (1 - e^{-2h})/2$ has $\phi''(0) = -2$ and is first-order accurate.
  3. In Proposition 2 (Eq. (24)) for $y' = ay - by^m$ ($a, b > 0, m \ge 2$),
     $f'(y) - 2\beta f^-(y) = a > 0$ gives $\varphi(h) = (e^{ah} - 1)/a$, whereas the printed
     $(1 - e^{-ah})/a$ has $\varphi''(0) = -a$ and is first-order accurate.
* **Lean witnesses & repairs** (`CubicModel.lean`):
  `Papers.arxiv_2105_15196.not_isElementaryStableOn_cubicEqPrintedStep`,
  `Papers.arxiv_2105_15196.not_isOrderAccurateOn_one_cubicEqPrintedStep`,
  `Papers.arxiv_2105_15196.not_isOrderAccurateOn_two_cubicEqExpNeg`,
  `Papers.arxiv_2105_15196.not_isOrderAccurateOn_two_mickensCubicExp`, and
  `Papers.arxiv_2105_15196.not_isOrderAccurateOn_two_powerBernoulliStep_printed`; repaired by
  `Papers.arxiv_2105_15196.cubicEqNSFDStep_pos_elementaryStable_secondOrder`,
  `Papers.arxiv_2105_15196.mickensCubicRational_pos_elementaryStable_secondOrder` (using
  $\varphi(h) = h / (1 + 4h^2) < 1/2$), and
  `Papers.arxiv_2105_15196.powerBernoulliStep_expDenominator_pos_elementaryStable_secondOrder`.

### 5. Subsections 4.3 and 4.4 — Second-Order Denominators for the Modified Monod and Sine Equations

* **Source location**: `TuanHM_ver2.tex:643–652` (Subsection 4.3) and `TuanHM_ver2.tex:672–678`
  (Subsection 4.4; `arXiv:2105.15196v3`).
* **Discrepancy**:
  1. For the modified Monod discretization Eq. (26) ($\lambda > 1$, $\beta = 1$,
     $f^-(y) = -\frac{(\lambda + 1)y}{1 + y}$),
     $f'(y) - 2\beta f^-(y) = \frac{(\lambda - 1) + (\lambda + 1)y^2}{(1 + y)^2} > 0$, giving
     $\varphi(h, y) = \frac{e^{R(y)h} - 1}{R(y)}$ rather than line 651's decaying-exponential
     denominator, which is first-order accurate.
  2. For the sine discretization Eq. (29) ($\beta = 1$, $f^-(y) = -\pi$),
     $f'(y) - 2\beta f^-(y) = \pi\cos(\pi y) + 2\pi > 0$ rather than $\pi\cos(\pi y) - 2\pi$
     (lines 673 and 677), whose printed denominator yields
     $\frac{\partial^2\varphi}{\partial h^2}(0, y) = 2\pi - \pi\cos(\pi y) \ne \pi\cos(\pi y) + 2\pi$
     whenever $\cos(\pi y) \ne 0$.
* **Lean witnesses & repairs** (`RationalTrigModels.lean`):
  `Papers.arxiv_2105_15196.not_isOrderAccurateOn_two_monodPrintedStep` and
  `Papers.arxiv_2105_15196.not_isOrderAccurateOn_two_sineEqPrintedStep`; repaired by
  `Papers.arxiv_2105_15196.monodSecondOrderStep_pos_elementaryStable_secondOrder` and
  `Papers.arxiv_2105_15196.sineEqSecondOrderStep_pos_elementaryStable_secondOrder`.

### 6. Subsection 4.5 — Outer Vector-Field Factors in Theorem 3 and Coupled Step-Scale Threshold in Eq. (35)

* **Source location**: `TuanHM_ver2.tex:721–735` (Theorem 3, Eq. (34), and Eq. (35); `arXiv:2105.15196v3`).
* **Discrepancy**:
  1. Expanding Eq. (33) in powers of $h$ around $h = 0$ gives the quadratic coefficient
     $\frac{1}{2} f(x, y)[\frac{\partial^2\varphi_1}{\partial h^2}(x, y, 0) - 2\beta_1 f_-(x, y)]$
     (and analogously with $g(x, y)$ and $g_-(x, y)$). Eq. (34) omits the outer
     factors $f(x, y)$ and $g(x, y)$ (and uses $-2\beta_i$ on the right-hand side despite the
     opposite sign convention $f = x(f_+ - f_-)$). Moreover, at any non-equilibrium nullcline point
     with $f(x_0, y_0) = 0$ and $\frac{\partial f}{\partial y}(x_0, y_0) g(x_0, y_0) \ne 0$, the
     first coordinate of Eq. (33) equals $x_0$ for all $h > 0$, so no choice of $\varphi_1$
     achieves $\mathcal{O}(h^3)$ local truncation error there.
  2. In Eq. (35) (`TuanHM_ver2.tex:731–735`), independent componentwise upper bounds
     $0 < \varphi_1 < h_1^*$, $0 < \varphi_2 < h_2^*$ do not by themselves preserve local
     asymptotic stability for general Hurwitz planar systems Eq. (30) without controlling
     the ratio of effective step scales, because a Hurwitz matrix need not be $D$-stable.
* **Lean witnesses** (`Systems.lean`):
  * `Papers.arxiv_2105_15196.planarLinearDecoupled_theorem3_counterexample`: on
    $x' = x(2 - 1)$, $y' = y(2 - 1)$ ($\alpha_i = 0, \beta_i = 1$), smooth positive denominators
    satisfying Eq. (34) everywhere on $[0, \infty)^2$ fail second-order accuracy along
    $(2e^t, 2e^t)$.
  * `Papers.arxiv_2105_15196.planarLotkaVolterra_nullcline_obstruction`: on Lotka–Volterra
    $x' = x(1 - y)$, $y' = y(x - 1)$ at $(2, 1) \in [0, \infty)^2$, no denominators
    $\varphi_1, \varphi_2$ make Eq. (33) second-order accurate.
  * `Papers.arxiv_2105_15196.planarNonDStable_threshold_counterexample`: on
    $f_+(x, y) = 2 + 5x$, $f_-(x, y) = 1 + 6y$, $g_+(x, y) = 1 + 6x$, $g_-(x, y) = 1 + 6y$
    ($\alpha_i = 0, \beta_i = 1$), the interior equilibrium $(1, 1)$ is Hurwitz
    ($\mathrm{tr}(A) = -1 < 0, \det(A) = 6 > 0$), yet for all $h_1^*, h_2^* > 0$ there exist
    smooth nonstandard denominators $\varphi_i(z, h) = d_i h / (d_i + h)$ satisfying
    Eq. (6) ($\varphi_i(z, h) = h + \mathcal{O}(h^2)$ as $h \to 0^+$) and
    $0 < \varphi_1(z, h) < h_1^*$, $0 < \varphi_2(z, h) < h_2^*$ for all $h > 0$, together with a
    step size $h_0 > 0$ attaining $\psi_2 = \frac{1}{3}\psi_1$, for which $(1, 1)$ fails discrete
    local asymptotic stability.
* **Repaired statements** (`Systems.lean`):
  `Papers.arxiv_2105_15196.isSystemOrderAccurateOn_two_planarNSFDStep`,
  `Papers.arxiv_2105_15196.planarNSFDStep_order_two_eq_at`,
  `Papers.arxiv_2105_15196.planarPopulation_secondOrder_positive_witness`,
  `Papers.arxiv_2105_15196.discretePlanarIsLAS_of_hasFDerivAt_jury`,
  `Papers.arxiv_2105_15196.discretePlanarIsLAS_planarNSFDStep_threshold`, and
  `Papers.arxiv_2105_15196.planarCompetitiveLV_threshold_witness`.
