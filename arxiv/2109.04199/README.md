# On Functions Whose Mean Value Abscissas Are Stolarsky Means of Endpoints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the preprint `arXiv:2109.04199v2` by
Zarif O. Ibragimov and Farrukh Mukhammadiev.

## Formalization Notes

All main definitions, Lemma 1, Theorem 1, and Corollary 2 in `arXiv:2109.04199v2`
(*On functions whose mean value abscissas are Stolarsky means of endpoints* by Zarif O. Ibragimov
and Farrukh Mukhammadiev) are mathematically valid as stated without hypothesis modifications.

One proof-step discrepancy appears in Section 2 (*Proof of Theorem 1*) of
`main.tex` (`arXiv:2109.04199v2`, lines 329–378), in the
intermediate identity `\eqref{eqn.func.1}` and the accompanying expressions and `o(1)` asymptotics
for $S(r, t)$ and $T(r, t)$.

---

### Proof-step discrepancy in Section 2 (`\eqref{eqn.func.1}`, `S(r, t)`, and `T(r, t)`)

- **Source location**: `main.tex`, Section 2 (*Proof of Theorem 1*),
  lines 329–378 (`arXiv:2109.04199v2`).

#### Mathematical description

1. **Printed identity `\eqref{eqn.func.1}` and `o(1)` limits (lines 329–354, 365–367):**
   In the proof of Theorem 1 for $\alpha \notin \{0, 1\}$, the paper defines
   $$\phi(r, t) := \frac{(r + t)^\alpha - t^\alpha}{\alpha r} - t^{\alpha - 1}, \qquad
   \psi(r, t) := \frac{(r + t)^\alpha - t^\alpha}{\alpha r} - (r + t)^{\alpha - 1},$$
   along with $R(r, t)$, $S(r, t)$, and $T(r, t)$ (lines 338–345), and states `\eqref{eqn.func.1}`:
   $$\frac{1}{\alpha r}\bigl(f'(r + t) - f'(t)\bigr) =
   \frac{R(r, t)}{S(r, t)} + \bigl(f'(x_0) - f'(t)\bigr)\frac{T(r, t)}{S(r, t)},$$
   where $x_0 = \bigl(\frac{(t + r)^\alpha - t^\alpha}{\alpha r}\bigr)^{1/(\alpha - 1)}$.

   Due to sign and exponent discrepancies in $S(r, t)$ and $T(r, t)$, neither `\eqref{eqn.func.1}`
   nor the stated asymptotic formulas (lines 365–367) hold as written:
   - Evaluating at the genuine solution $f(x) = x^3$ with $\alpha = 3$, $t = 1$, and $r = 1$
     (so $x_0 = \sqrt{7/3}$) gives $\phi(1, 1) = 4/3$, $\psi(1, 1) = -5/3$, $R(1, 1) = 14/3$,
     $S(1, 1) = 22 \neq 0$, and $T(1, 1) = 17/3$. Here the left-hand side of `\eqref{eqn.func.1}`
     equals $\frac{1}{3}(f'(2) - f'(1)) = 3$, whereas the right-hand side equals
     $\frac{14/3}{22} + (7 - 3)\frac{17/3}{22} = \frac{41}{33} \neq 3$.
   - As $r \searrow 0$, $\phi(r, t) = \frac{\alpha - 1}{2} t^{\alpha - 2} r + O(r^2)$ and
     $\psi(r, t) = -\frac{\alpha - 1}{2} t^{\alpha - 2} r + O(r^2)$. Because of the minus sign in
     the second term $-\frac{\alpha(\alpha - 1)}{r^2} t^{\alpha - 2} \psi(r, t)$ of $S(r, t)$
     (line 341), the $1/r$ terms reinforce instead of canceling, so
     $S(r, t) = \alpha(\alpha - 1)^2 t^{2\alpha - 4} r^{-1} + O(1)$ diverges rather than converging
     to $\frac{\alpha(\alpha - 1)^2(\alpha - 2)}{12} t^{2\alpha - 5} + o(1)$ (line 365).
     Likewise, the second term $-\frac{1}{r^4}\bigl((r + t)^{\alpha - 1} - t^{\alpha - 1}\bigr)$
     of $T(r, t)$ (line 344) behaves as $-(\alpha - 1) t^{\alpha - 2} r^{-3} + O(r^{-2})$ rather
     than matching the $t^{2\alpha - 6}$ scaling of line 367.

2. **Vanishing of the sign-corrected denominator at $\alpha = 2$:**
   If the sign of the second term in $S(r, t)$ is changed to
   $+\frac{\alpha(\alpha - 1)}{r^2} t^{\alpha - 2} \psi(r, t)$, then the $1/r$ terms cancel and the
   expansion $S(r, t) = \frac{\alpha(\alpha - 1)^2(\alpha - 2)}{12} t^{2\alpha - 5} + o(1)$ in
   line 365 is recovered. However, at $\alpha = 2$ (which satisfies the standing regime assumption
   $\alpha \notin \{0, 1\}$), the leading coefficient vanishes and the sign-corrected expression
   for $S(r, t)$ is identically $0$ for every $r > 0$ and $t > 0$, so one cannot divide by
   $S(r, t)$ and pass to the limit $r \searrow 0$ when $\alpha = 2$.

#### Lean counterexamples and repaired derivation

- **Counterexample for `\eqref{eqn.func.1}`**:
  `Papers.arxiv_2109_04199.paper_eqn_func_1_counterexample` in
  `Papers/arxiv_2109_04199/DifferentialEquation.lean` (together with
  `Papers.arxiv_2109_04199.rpow_three_witness_stolarskyMean_mvt` in
  `Papers/arxiv_2109_04199/MainTheorem.lean`, which establishes
  `IsStolarskyFDESol 3 (fun x ↦ x ^ (3 : ℝ))`) proves that $f(x) = x^3$ satisfies all standing
  and local assumptions at $\alpha = 3$, $t = 1$, $r = 1$ with $S(1, 1) = 22 \neq 0$, while
  `\eqref{eqn.func.1}` evaluates to $3 \neq 41 / 33$.
- **Identical vanishing of sign-corrected $S(r, t)$ at $\alpha = 2$**:
  `Papers.arxiv_2109_04199.paper_repaired_S_eq_zero_at_two` in
  `Papers/arxiv_2109_04199/DifferentialEquation.lean` proves that for all $r > 0$ and $t > 0$,
  the sign-corrected $S(r, t)$ vanishes identically at $\alpha = 2$.
- **Amended derivation of `\eqref{simple.ODE}`**:
  `Papers.arxiv_2109_04199.isStolarskyODESol_of_mean_expansion` (in
  `Papers/arxiv_2109_04199/DifferentialEquation.lean`, applied in
  `Papers.arxiv_2109_04199.isStolarskyODESol_of_stolarskyMean_mvt` in
  `Papers/arxiv_2109_04199/MainTheorem.lean`) derives
  $f'''(t) - \frac{\alpha - 2}{t} f''(t) = 0$ uniformly for every $\alpha \in \mathbb{R}$
  (including $\alpha = 0, 1, 2$) without using `\eqref{eqn.func.1}` or dividing by $S(r, t)$,
  directly from the second-order Taylor expansion
  $S_\alpha(t, t + r) = t + \frac{r}{2} + \frac{\alpha - 2}{24 t} r^2 + o(r^2)$ as $r \to 0^+$
  (`tendsto_stolarskyMean_of_ne_zero_of_ne_one`, `tendsto_stolarskyMean_zero`, and
  `tendsto_stolarskyMean_one`).

## Source & Attribution

- **Title**: *On functions whose mean value abscissas are Stolarsky means of endpoints*
- **Author(s)**: Zarif O. Ibragimov, Farrukh Mukhammadiev
- **Copyright**: Copyright © 2021 Zarif O. Ibragimov, Farrukh Mukhammadiev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04199 (`arXiv:2109.04199v2`, 2021-09-08); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, and corollaries of
`arXiv:2109.04199v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero custom axioms or external megatheorems.

For $\alpha \in \mathbb{R}$ and $a, b > 0$, the Stolarsky mean $S_\alpha(a, b)$ is defined by
$S_\alpha(a, a) = a$ and, for $a \neq b$,
$$
S_\alpha(a, b) =
\begin{cases}
  \left(\dfrac{b^\alpha - a^\alpha}{\alpha(b - a)}\right)^{1/(\alpha - 1)} & \text{if } \alpha \notin \{0, 1\}, \\[6pt]
  \dfrac{b - a}{\log b - \log a} & \text{if } \alpha = 0, \\[6pt]
  \dfrac{1}{e}\exp\left(\dfrac{b \log b - a \log a}{b - a}\right) & \text{if } \alpha = 1.
\end{cases}
$$
The paper determines all differentiable functions $f \colon (0, \infty) \to \mathbb{R}$ solving the
functional-differential equation
$$
f(b) - f(a) = (b - a) f'(S_\alpha(a, b)), \qquad a, b > 0.
$$

- **Theorem 1** (`exists_eq_rpow_of_stolarskyMean_mvt`, `exists_eq_rpow_mul_log_of_stolarskyMean_mvt`,
  `stolarskyMean_mvt_classification`):
  - (i) If $\alpha \notin \{0, 1\}$, then $f(x) = c_1 x^\alpha + c_2 x + c_3$ for all $x > 0$.
  - (ii) If $\alpha \in \{0, 1\}$, then $f(x) = c_1 x^\alpha \log x + c_2 x + c_3$ for all $x > 0$.
- **Converse and full equivalences** (`stolarskyMean_mvt_iff_of_ne`, `stolarskyMean_mvt_iff_of_mem`,
  `eq_of_rpow_basis_eqOn`, `eq_of_rpow_mul_log_basis_eqOn`): every function of the above form
  satisfies the functional-differential equation, and the coefficients $(c_1, c_2, c_3)$ are
  uniquely determined on $(0, \infty)$.
- **Corollary 2** (`exists_eq_div_add_of_sqrt_mul_mvt`, `sqrt_mul_mvt_iff`): for the geometric mean
  $\sqrt{a b}$ ($\alpha = -1$), the differentiable solutions on $(0, \infty)$ are precisely
  $f(x) = c_1 / x + c_2 x + c_3$.
- **Parabola mean-value property** (`quadratic_parabola_mvt`, `haruki_aczel_parabola_iff`):
  quadratic polynomials satisfy $f(b) - f(a) = (b - a) f'((a + b) / 2)$ on $\mathbb{R}$, and are
  the unique differentiable functions on $\mathbb{R}$ with this property.
- **Lemma 1** (`contDiffOn_of_stolarskyMean_mvt`): every differentiable solution on $(0, \infty)$ is
  infinitely differentiable ($C^\infty$) on $(0, \infty)$ for all $\alpha \in \mathbb{R}$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §1 Stolarsky, logarithmic, and identric means | `PaperLib/Analysis/StolarskyMean/Basic.lean` (`PaperLib.Analysis.StolarskyMean`) | `Real.stolarskyMean`, `Real.identricMean`, `Real.stolarskyMean_two`, `Real.stolarskyMean_neg_one`, `Real.continuousOn_stolarskyMean` |
| §1 Theorem 1, Corollary 2, converse, and parabola property | `Papers/arxiv_2109_04199/MainTheorem.lean` | `Papers.arxiv_2109_04199.IsStolarskyFDESol`, `exists_eq_rpow_of_stolarskyMean_mvt`, `exists_eq_rpow_mul_log_of_stolarskyMean_mvt`, `stolarskyMean_mvt_iff_of_ne`, `stolarskyMean_mvt_iff_of_mem`, `exists_eq_div_add_of_sqrt_mul_mvt`, `quadratic_parabola_mvt`, `haruki_aczel_parabola_iff` |
| §2 Lemma 1 ($C^\infty$ bootstrap via implicit function theorem) | `Papers/arxiv_2109_04199/Smoothness.lean` | `Papers.arxiv_2109_04199.contDiffOn_Ioi_of_rpow_mean`, `contDiffOn_Ioi_of_log_mean`, `contDiffOn_Ioi_of_identric_mean`, `contDiffOn_Ioi_of_stolarsky_offdiag` |
| §2 Asymptotic reduction and 3rd-order Euler-type ODE | `Papers/arxiv_2109_04199/DifferentialEquation.lean` | `Papers.arxiv_2109_04199.IsStolarskyODESol`, `isStolarskyODESol_of_mean_expansion`, `exists_eq_rpow_of_isStolarskyODESol`, `exists_eq_rpow_mul_log_of_isStolarskyODESol`, `tendsto_stolarskyMean_of_ne_zero_of_ne_one`, `tendsto_stolarskyMean_zero`, `tendsto_stolarskyMean_one`, `paper_eqn_func_1_counterexample`, `paper_repaired_S_eq_zero_at_two` |
| Umbrella export | `Papers/arxiv_2109_04199.lean` | Re-exports all modules above |

## Proof Notes

All definitions, Lemma 1, Theorem 1, and Corollary 2 in `arXiv:2109.04199v2` hold verbatim as
stated. In the Section 2 proof of Theorem 1, the printed intermediate formula `\eqref{eqn.func.1}`
and its accompanying denominator `S(r, t)` have minor sign/exponent discrepancies (and `S(r, t)`
vanishes identically at $\alpha = 2$ even after the sign correction); the formalization bypasses this
intermediate step via direct second-order asymptotics (`isStolarskyODESol_of_mean_expansion`),
which works uniformly for all $\alpha \in \mathbb{R}$. See `## Formalization Notes` for the exact
citations and Lean witnesses.
