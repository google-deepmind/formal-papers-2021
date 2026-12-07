# Singular Backward Stochastic Nonlinear Volterra Integral Equations (`arXiv:2109.08950v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arzu Ahmadova and Nazim I. Mahmudov, *"Picard approximation of a
singular backward stochastic nonlinear Volterra integral equation"* (`arXiv:2109.08950v2`, submitted
2021-09-18; source in `main.tex`).

## Formalization Notes

This document records statement discrepancies found while formalizing Arzu Ahmadova and Nazim I.
Mahmudov, *"Picard approximation of a singular backward stochastic nonlinear Volterra integral
equation"* (`arXiv:2109.08950v2`, submitted 2021-09-18; source file `main.tex`).

All formal disproofs and non-vacuity theorems below are verified in Lean 4 strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), retaining every standing and local
hypothesis on genuine Hilbert-space carriers (`Papers.arxiv_2109_08950.exists_joint_nonvacuous_refutation_hypotheses`).

---

### 1. Statement Discrepancies and Counterexamples

### 1.1 Lemma 2.1 (Eq. `(2.2)`, `main.tex:192-204`)

Lemma 2.1 states that any mild solution $(x, y) \in M[0, T]$ of the linear singular BSVIE
`(2.1)` satisfies
$$\|(x, y)\|_t^2 \le 8\mathbf{E}\|\xi\|^2 + 16T\mathbf{E}\|\xi\|^2 + \frac{16(2T)^{2\alpha}}{2\alpha - 1}\mathbf{E}\int_t^T \|f(t, r)\|^2\,\mathrm{d}r + 2\mathbf{E}\int_t^T \int_s^T \|g(s, u)\|_{\mathcal{L}_2^0}^2\,\mathrm{d}u\,\mathrm{d}s.$$
This inequality fails under all standing assumptions for three independent structural reasons:

1. **Missing $T^{-1}$ scaling in the deterministic drift coefficient** (`main.tex:305-306`, `main.tex:331-333`):
   When $\xi = 0$, $g = 0$, and $f(t, s, \omega) \equiv v_0$ with $\|v_0\| = 1$, the true solution is
   $x(t) = \frac{(T - t)^\alpha}{\alpha} v_0$, $y = 0$, giving $\|(x, y)\|_0^2 = \frac{T^{2\alpha}}{\alpha^2}$,
   whereas the right-hand side of `(2.2)` equals $\frac{16(2T)^{2\alpha}}{2\alpha - 1} T = O(T^{2\alpha + 1})$.
   At $\alpha = 3/4$ and $T = 2^{-8}$, every mild solution satisfies
   `linearBSVIERHS < spaceMSqNorm` (`1 / 2304 ≤ spaceMSqNorm` vs. `linearBSVIERHS < 1 / 2304`).
   - **Formalization**: `Papers.arxiv_2109_08950.deterministicTScaling_admissible`,
     `Papers.arxiv_2109_08950.deterministicTScaling_mildSolution`,
     `Papers.arxiv_2109_08950.deterministicTScaling_gt_rhs_of_mildSolution`,
     `Papers.arxiv_2109_08950.not_lemma_2_1_of_basis`,
     `Papers.arxiv_2109_08950.not_lemma_2_1`,
     `Papers.arxiv_2109_08950.not_lemma_2_1_infiniteDimensional`.
2. **Fixed-$t$ evaluation of $f(t, r)$ on the right-hand side** (`main.tex:201`, `main.tex:293`, `main.tex:328`):
   Because the drift integral on the right-hand side of `(2.2)` evaluates $f$ only at the
   left endpoint $t$, taking $\xi = 0$, $g = 0$, and $f(t, s, \omega) = t v_0$ ($v_0 \ne 0$) makes
   the right-hand side vanish identically at $t = 0$ for every $T > 0$ and $\alpha \in (1/2, 1)$,
   while every mild solution satisfies `0 < spaceMSqNorm`.
   - **Formalization**: `Papers.arxiv_2109_08950.fixedTDefect_admissible`,
     `Papers.arxiv_2109_08950.fixedTDefect_mildSolution`,
     `Papers.arxiv_2109_08950.not_lemma_2_1_fixedT_of_basis`.
3. **Stochastic $y$-term scaling with $(s - t)^{1 - \alpha}$ when $f = 0, g = 0$** (`main.tex:200`, `main.tex:315-349`):
   Even when $f = 0$ and $g = 0$, choosing $\xi(\omega) = \beta_{k_0}(T, \omega) v_0$ for a mode
   $k_0$ with $\lambda_{k_0} > 0$ and $\|v_0\| = 1$ gives the explicit mild solution
   $x(t) = \beta_{k_0}(t) v_0$,
   $y(t, s) = -\frac{(s - t)^{1 - \alpha}}{\sqrt{\lambda_{k_0}}} (\langle e_{k_0}, \cdot \rangle_U \otimes v_0)$
   whose $y$-energy norm is uniquely determined among all mild solutions (`Papers.arxiv_2109_08950.stochasticYScaling_yEnergyNormSq_unique`)
   and equals $\frac{4}{15} T^{5/2}$ at $\alpha = 3/4$, exceeding
   `linearBSVIERHS = 8T + 16T²` once $T = 10000$ ($8 \cdot 10^9 / 3 > 1600080000$).
   - **Formalization**: `Papers.arxiv_2109_08950.stochasticYScaling_admissible`,
     `Papers.arxiv_2109_08950.stochasticYScaling_mildSolution`,
     `Papers.arxiv_2109_08950.stochasticYScaling_yEnergyNormSq`,
     `Papers.arxiv_2109_08950.stochasticYScaling_yEnergyNormSq_unique`,
     `Papers.arxiv_2109_08950.not_lemma_2_1_zero_f_g`,
     `Papers.arxiv_2109_08950.not_lemma_2_1_zero_f_g_infiniteDimensional`.

### 1.2 Lemma 3.1 (Eqs. `(3.3)`–`(3.4)`, `main.tex:419-428`)

Lemma 3.1 asserts that for all $t \in [0, T]$ and $j \ge 1$,
$\mathbf{E}\sup_{t \le s \le T}\|x_j(s)\|^2 \le C_1 \exp(C_2(T - t))$, where
$C_1$ (`main.tex:414`) omits the $\mathbf{E}\|\xi\|^2$ terms and contains an extra factor of $T^2$
from the Volterra double integral:

1. **$a = 0$ regime**: Taking $a = 0, b = c = 1, \rho = \mathrm{id}, f = 0, g = 0$, and constant
   $\xi = v_0 \ne 0$ gives $C_1 = 0$ identically while every Picard sequence satisfies
   `0 < xSupSqNorm P 0 T (xSeq 1)`.
   - **Formalization**: `Papers.arxiv_2109_08950.lemma_3_1_counterexample_a_zero`,
     `Papers.arxiv_2109_08950.not_lemma_3_1_a_zero`.
2. **Strictly positive $a, b, c$ regime**: Taking $a = b = c = 1, \rho = \mathrm{id}, \xi = 0,
   g = 0, f \equiv v_0$ ($\|v_0\| = 1$), $\alpha = 3/4$, and $T = 2^{-8}$, every Picard sequence
   satisfies $C_1(0) \exp(C_2 T) < 3 / 16384 < \mathbf{E}\sup_{0 \le s \le T} \|x_1(s)\|^2$
   because $C_1 = O(T^2)$ whereas $\|(x_1)\|^2 = O(T^{2\alpha}) = O(T^{3/2})$.
   - **Formalization**: `Papers.arxiv_2109_08950.lemma_3_1_counterexample_a_pos`,
     `Papers.arxiv_2109_08950.not_lemma_3_1`,
     `Papers.arxiv_2109_08950.not_lemma_3_1_infiniteDimensional`.
3. **Second inequality `(3.4)` ($y$-energy bound) on infinite-dimensional Hilbert spaces**:
   Choosing $U = H = \ell^2(\mathbb{N}, \mathbb{R})$ with $Q \ne 0$, $f = 0$,
   $g(x) = \lambda_0^{-1/2}(e_0^\ast \otimes x)$, $\xi = 10 e_0$, and $a = b = c = 1$ gives
   $y_j \equiv -g(10 e_0)$ with $y$-energy norm $100 T^2 / 2$ exceeding
   $\varpi^{-1} C_1(0)(1 + C_2(0) T \exp(C_2(0) T)) < 17 T^2$.
   - **Formalization**: `Papers.arxiv_2109_08950.not_lemma_3_1_y_bound` (see also
     `InfiniteDimRefutation.lean` for infinite-dimensional separable Hilbert space refutations
     across Lemmas 2.1, 3.1–3.4, and Theorem 3.1).

### 1.3 Lemma 3.2 (Eq. `(3.7)`, `main.tex:474-481`)

Lemma 3.2 asserts that for all $0 \le t \le T$ and $j, k \ge 1$,
$\tilde{\varphi}_{j,k}(t) \le C_3 \int_t^T \rho(\tilde{\varphi}_{j-1,k}(s))\,\mathrm{d}s$.
However, $C_3 = 16\frac{(2T)^{2\alpha}}{2\alpha - 1} + 2(T - t) = O(T)$ (`main.tex:416`). Taking
$\rho = \mathrm{id}$, $a = b = c = 1$, linear drift $f(t, s, \omega, x, y) = x$, $g = 0$, constant
$\xi = v_0 \ne 0$, $\alpha = 3/4$, and $T = 2^{-14}$ yields $\tilde{\varphi}_{0,1}(s) = \frac{16}{9}(T - s)^{3/2}\|v_0\|^2$, so the right-hand side at $j = k = 1, t = 0$ is strictly smaller
than $T^3 \|v_0\|^2$ while $\tilde{\varphi}_{1,1}(0) \ge (64/63)^2 T^3 \|v_0\|^2 > T^3 \|v_0\|^2$.

- **Formalization**: `Papers.arxiv_2109_08950.lemma_3_2_counterexample`,
  `Papers.arxiv_2109_08950.not_lemma_3_2`,
  `Papers.arxiv_2109_08950.not_lemma_3_2_infiniteDimensional`.

### 1.4 Lemma 3.3 (`main.tex:504-510`)

Lemma 3.3 claims $C_4 > 0$ and $\tilde{\varphi}_{j,k}(t) \le C_4 (T - t)$ for all $0 \le t \le T$
and $j, k \ge 1$:

1. **Positivity failure ($a = 0$)**: When $a = 0, b = c = 1, \rho = \mathrm{id}, f(x) = x, g = 0$,
   and $\xi = v_0 \ne 0$, we have $C_1 = 0$ and therefore $C_4 = C_3 \rho(0) = 0$.
   - **Formalization**: `Papers.arxiv_2109_08950.lemma_3_3_counterexample_a_zero`,
     `Papers.arxiv_2109_08950.not_lemma_3_3_constC4_pos`.
2. **Bound failure ($a, b, c > 0$)**: Because $C_4$ (`main.tex:417`) does not depend on
   $\mathbf{E}\|\xi\|^2$, taking $a = b = c = 1, \rho = \mathrm{id}, f(x) = x, g = 0, \alpha = 3/4,
   T = 2^{-8}$, and $\xi = 10 v_0$ ($\|v_0\| = 1$) gives
   $C_4(0) T < 2^{-22} < (64/63)^2 \cdot 100 \cdot 2^{-24} \le \tilde{\varphi}_{1,1}(0)$.
   - **Formalization**: `Papers.arxiv_2109_08950.lemma_3_3_counterexample_a_pos`,
     `Papers.arxiv_2109_08950.not_lemma_3_3`,
     `Papers.arxiv_2109_08950.not_lemma_3_3_infiniteDimensional`.

### 1.5 Lemma 3.4 (`main.tex:527-532`)

The literal statement writes `∃ 0 ≤ T₀ ≤ T` (`main.tex:528`). At the degenerate endpoint
$T_0 = T$, $[T_0, T] = \{T\}$ is a singleton and every $\tilde{\varphi}_{j,k}(T)$ and $\varphi_j(T)$
vanishes identically (`Papers.arxiv_2109_08950.lemma_3_4_literal`). However, the proof
(`main.tex:546, 569`) claims $T_0 > 0$ with $\varphi_2 \le \varphi_1$ on $[T_0, T]$, and the proof
of Theorem 3.1 (`main.tex:649`) uses intervals $[T - q(T - T_0), T]$, which requires $T_0 < T$.

This non-degenerate `∃ T₀ < T` version fails under `a = 0, b = c = 1, ρ = id, f(x) = x, g = 0,
\xi = v_0 \ne 0`: since $C_4 = 0$, we have $\varphi_1(t) = 0$ identically, whereas
$\tilde{\varphi}_{1,1}(T_0) > 0$ for every $T_0 < T$.

- **Formalization**: `Papers.arxiv_2109_08950.lemma_3_4_literal`,
  `Papers.arxiv_2109_08950.lemma_3_4_strict_counterexample`,
  `Papers.arxiv_2109_08950.not_lemma_3_4_strict`,
  `Papers.arxiv_2109_08950.not_lemma_3_4_strict_infiniteDimensional`.

### 1.6 Theorem 3.1 (`main.tex:586-588`)

Theorem 3.1 claims global existence and uniqueness of a mild solution $(x, y) \in M[0, T]$ under
Assumptions 3.1–3.3 and the Carathéodory conditions (`main.tex:77, 136, 142`).

With $T = 2^{-8}, \alpha = 3/4, \xi = 0, g = 0, \rho = \mathrm{id}, a = b = c = 1$, and the
piecewise-in-$t$ Carathéodory drift $f(t, s, \omega, x, y) = \mathbf{1}_{t \le T/2} v_0$
($v_0 \ne 0$), all hypotheses `IsCaratheodoryBSVIECoeffs`, `AssumptionH1`, `AssumptionH11`,
and `AssumptionH3` hold. For any mild solution $(x, y) \in M[0, T]$, dominated convergence using
the square-integrable running supremum of $x$ implies that $t \mapsto \mathbf{E}[x(t)]$ is
continuous on $[0, T]$. Taking expectations in the mild-solution equation gives
$$\mathbf{E}[x(t)] = \mathbf{1}_{t \le T/2} \frac{(T - t)^\alpha}{\alpha} v_0,$$
which has a jump discontinuity at $t = T/2$ of magnitude $\frac{(T/2)^\alpha}{\alpha} \|v_0\| > 0$,
so no mild solution exists in $M[0, T]$. In addition, the paper's proof (`main.tex:589-650`)
relies on the estimates in Lemma 2.1 and Lemmas 3.1–3.4.

- **Formalization**: `Papers.arxiv_2109_08950.theorem_3_1_counterexample`,
  `Papers.arxiv_2109_08950.not_theorem_3_1`,
  `Papers.arxiv_2109_08950.not_theorem_3_1_infiniteDimensional`.

---

### 2. Minor Internal Typographical and Formula Discrepancies

For precision in cross-referencing `main.tex`, we also note the
following internal formula mismatches in the source text:

1. **Argument count of $f$ in `(3.1)` (`main.tex:360`) and `(1.2)` description (`main.tex:136`)**:
   Equation `(1.2)` (`main.tex:133`) and `main.tex:646` write `f(t, s, x(s), y(t, s))`,
   whereas `main.tex:136` writes $f: [0,T]\times\mathcal{H}\times\mathcal{L}_2^0 \to \mathcal{H}$
   and `(3.1)` (`main.tex:360`) writes `f(s, x_{j-1}(s), y_j(t, s))`. The formalization uses
   the two-time-variable signature `f(t, s, ω, x, y)` matching `(1.2)` at `main.tex:133`.
2. **Forward reference to `(2.8)` (`main.tex:258`)**: `main.tex:258` cites `(2.8)`, which
   is introduced later at `main.tex:272`.
3. **Subscript typo `x(s)` vs. `x_j(s)` (`main.tex:433`)**: Lemma 3.1 proof writes `x(s)` instead
   of `x_j(s)` on the left-hand side of `(3.5)`.
4. **Factor mismatches in $\varpi$ (`main.tex:426, 454, 499, 596, 601-603`)**:
   - `(3.2)` / Assumption 3.2 defines $\varpi = 1 - 8\frac{(2T)^{2\alpha}}{2\alpha-1}c$
     (`main.tex:370`), whereas `main.tex:454` and `main.tex:499` obtain $1 - 32\frac{(2T)^{2\alpha}}{2\alpha-1}c$
     and `main.tex:426` divides by $\varpi^{-1}$.
   - In Theorem 3.1's uniqueness proof, `main.tex:596` has coefficient $16\frac{(2T)^{2\alpha}}{2\alpha-1}c$,
     which drops to $8\frac{(2T)^{2\alpha}}{2\alpha-1}c$ at `main.tex:601, 603`.
5. **Factor $4$ vs. $2$ in $C_4$ (`main.tex:417` vs. `main.tex:517, 553`)**:
   `(3.2)` (`main.tex:417`) defines $C_4 = C_3 \rho(4 C_1 \exp(C_2 T))$, while
   `main.tex:517` and `main.tex:553` write $C_3 \rho(2 C_1 \exp(C_2 T)) = C_4$.
6. **Division by $u = C_1 \exp(C_2 T)$ (`main.tex:566`)**:
   Lemma 3.4's proof writes $\frac{2}{C_3(a/u + 2b)}$, which divides by $0$ when $a = 0$,
   $f(\cdot,\cdot,0,0) = 0$, and $g(\cdot,\cdot,0) = 0$.
7. **Uniqueness step in Lemma 2.1 (`main.tex:213-215`)**:
   From $\mathbf{E}\{x_1(t) - x_2(t) \mid \mathscr{F}_t\} = 0$ and $\mathscr{F}_t$-measurability
   of $x_i(t)$ (`main.tex:213`), $x_1(t) = x_2(t)$ follows, but deducing $y_1(t, s) = y_2(t, s)$
   (`main.tex:215`) requires stochastic integral uniqueness with the singular kernel
   $(s - t)^{\alpha - 1}$ (`Papers.arxiv_2109_08950.stochasticYScaling_yEnergyNormSq_unique`
   establishes norm uniqueness for our stochastic counterexample).

## Source & Attribution

- **Title**: *Picard approximation of a singular backward stochastic nonlinear Volterra integral equation*
- **Author(s)**: Arzu Ahmadova, Nazim I. Mahmudov
- **Copyright**: Copyright © 2021 Arzu Ahmadova, Nazim I. Mahmudov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.08950 (`arXiv:2109.08950`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, joint non-vacuity theorems, and disproofs in `Papers.arxiv_2109_08950` are
verified in Lean 4 (`v4.36.0`) **strictly under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Because the paper's definitions and standing hypotheses are well-posed and jointly inhabited on
genuine infinite-dimensional separable Hilbert spaces (see
`Papers.arxiv_2109_08950.exists_joint_nonvacuous_bsvie_ell2` and
`Papers.arxiv_2109_08950.exists_joint_nonvacuous_refutation_hypotheses`), whereas its key a priori
estimates and main existence theorem do not hold as stated even under all standing assumptions, this
formalization proves all compiled definitions, non-vacuity checks, and the degenerate literal
endpoint $T_0 = T$ of Lemma 3.4, and provides a formal counterexample to Lemma 2.1, Lemmas 3.1–3.3, the strict
$T_0 < T$ form of Lemma 3.4, and Theorem 3.1 by explicit counterexamples.

## Module Structure

- `Papers/arxiv_2109_08950.lean` — Top-level module exporting all submodules below.
- `Papers/arxiv_2109_08950/Defs.lean` — Trace-class $\mathcal{Q}$-Wiener basis (`IsTraceClassWienerBasis`),
  $\mathcal{L}_2^0$ Hilbert–Schmidt norm (`l2ZeroNorm`), Banach space $M[t, T]$ (`IsInSpaceM`,
  `xSupSqNorm`, `yEnergyNormSq`, `spaceMSqNorm`), linear and nonlinear mild solutions
  (`IsLinearBSVIEAdmissible`, `IsLinearBSVIEMildSolution`, `IsNonlinearBSVIEMildSolution`),
  Carathéodory conditions (`IsCaratheodoryBSVIECoeffs`), Assumptions `3.1`–`3.3`
  (`AssumptionH1`, `varpi`, `AssumptionH11`, `AssumptionH3`), constants (`constC1`–`constC4`),
  Picard iteration (`IsPicardSequence`), and comparison sequences (`phiSeq`, `phiTilde`).
- `Papers/arxiv_2109_08950/NonVacuity.lean` — Joint non-vacuity theorems on $\ell^2(\mathbb{N}, \mathbb{R})$
  (`exists_joint_nonvacuous_bsvie_ell2`, `exists_joint_nonvacuous_refutation_hypotheses`),
  arbitrary nontrivial complete real Hilbert spaces (`exists_joint_nonvacuous_bsvie_of_nontrivial`),
  and $\mathbb{R}$ (`exists_joint_nonvacuous_bsvie_real`), plus negative boundary checks
  (`not_assumptionH11_of_large_c`, `not_isInSpaceM_discontinuous`,
  `not_isTraceClassWienerBasis_id_lp_nat`).
- `Papers/arxiv_2109_08950/LinearRefutation.lean` — Definition of `(2.2)` RHS
  (`linearBSVIERHS`) and three independent counterexamples/refutations of Lemma 2.1.
- `Papers/arxiv_2109_08950/PicardAndMainRefutation.lean` — Refutations of Lemmas 3.1–3.3, literal
  endpoint proof (`lemma_3_4_literal`) and strict refutation of Lemma 3.4, and direct refutation
  of Theorem 3.1.
- `Papers/arxiv_2109_08950/InfiniteDimRefutation.lean` — Infinite-dimensional separable Hilbert
  space (`lp (fun _ : ℕ ↦ ℝ) 2`, `Q ≠ 0`, `∃ k₀, 0 < eig k₀`, `0 < a, b, c`) refutations of
  Lemma 2.1, Lemma 3.1 (`(3.4)` `y`-bound and `(3.3)` `x`-bound), Lemmas 3.2–3.4, and
  Theorem 3.1.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2109_08950` | Status |
|:--- |:--- |:--- |
| Section 1 setup (`main.tex:124-129`) | `IsTraceClassWienerBasis`, `l2ZeroNorm`, `exists_traceClassWienerBasis_ell2` | Formalized |
| Definition 1.1 (`main.tex:148-157`) | `IsInSpaceM`, `xSupSqNorm`, `yEnergyNormSq`, `spaceMSqNorm`, `not_isInSpaceM_discontinuous` | Formalized |
| Definition 2.1 & Eq. `(1.2)` (`main.tex:132-135, 185-187`) | `IsNonlinearBSVIEMildSolution` | Formalized |
| Lemma 2.1 (`main.tex:192-204`) | `IsLinearBSVIEAdmissible`, `IsLinearBSVIEMildSolution`, `linearBSVIERHS`, `not_lemma_2_1`, `not_lemma_2_1_of_basis`, `not_lemma_2_1_fixedT_of_basis`, `not_lemma_2_1_zero_f_g`, `not_lemma_2_1_infiniteDimensional`, `not_lemma_2_1_zero_f_g_infiniteDimensional` | Refuted |
| Picard iteration `(3.1)` (`main.tex:355-363`) | `IsPicardSequence`, `exists_joint_nonvacuous_bsvie_ell2` | Formalized |
| Assumptions `3.1`–`3.3` & Carathéodory (`main.tex:77, 136, 142, 366-401`) | `IsCaratheodoryBSVIECoeffs`, `AssumptionH1`, `varpi`, `AssumptionH11`, `AssumptionH3`, `exists_joint_nonvacuous_refutation_hypotheses` | Formalized |
| Constants `(3.2)` (`main.tex:413-418`) | `constC1`, `constC2`, `constC3`, `constC4` | Formalized |
| Lemma 3.1 (`main.tex:419-428`) | `lemma_3_1_counterexample_a_zero`, `not_lemma_3_1_a_zero`, `lemma_3_1_counterexample_a_pos`, `not_lemma_3_1`, `not_lemma_3_1_y_bound`, `not_lemma_3_1_infiniteDimensional` | Refuted |
| Lemma 3.2 (`main.tex:474-481`) | `lemma_3_2_counterexample`, `not_lemma_3_2`, `not_lemma_3_2_infiniteDimensional` | Refuted |
| Lemma 3.3 (`main.tex:504-510`) | `lemma_3_3_counterexample_a_zero`, `not_lemma_3_3_constC4_pos`, `lemma_3_3_counterexample_a_pos`, `not_lemma_3_3`, `not_lemma_3_3_infiniteDimensional` | Refuted |
| Comparison sequences (`main.tex:522-525`) | `phiSeq`, `phiTilde` | Formalized |
| Lemma 3.4 (`main.tex:527-532`) | `lemma_3_4_literal` (literal `T₀ = T`), `lemma_3_4_strict_counterexample`, `not_lemma_3_4_strict` (`T₀ < T`), `not_lemma_3_4_strict_infiniteDimensional` | Literal endpoint proved; strict `T₀ < T` refuted |
| Theorem 3.1 (`main.tex:586-588`) | `theorem_3_1_counterexample`, `not_theorem_3_1`, `not_theorem_3_1_infiniteDimensional` | Refuted |
| Section 4 (`main.tex:654-657`) | Concluding remarks only | Prose only |
