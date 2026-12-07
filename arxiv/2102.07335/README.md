# Matrix Fejér and Levin-Stečkin Inequalities (`arXiv:2102.07335v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of:

* **Authors**: Mohammad Sababheh, Shiva Sheybani, and Hamid Reza Moradi
* **Title**: *Matrix Fejér and Levin-Stečkin Inequalities*
* **Preprint**: `arXiv:2102.07335v2` (https://arxiv.org/abs/2102.07335)

All declarations reside in `namespace Papers.arxiv_2102_07335` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Module Map

* [`Papers/arxiv_2102_07335/Defs.lean`](Papers/arxiv_2102_07335/Defs.lean): Section 1 foundational definitions and
  preliminaries: symmetric weight functions `IsSymmetricOnUnit`, the classical scalar Fejér double
  inequality (`scalar_fejer_lower_le`, `scalar_fejer_upper_le`, `scalar_fejer_bounds`,
  `scalar_fejer_const_one_bounds`), entrywise matrix interval integration `matrixIntervalIntegral`,
  decreasing eigenvalue ordering `EigenvalueLE` and matrix weak submajorization
  `MatrixWeaklySubmajorizedBy` ($A \le B \implies \lambda(A) \le \lambda(B) \implies A \prec_w B$),
  and the Mond–Pečarić operator Jensen inequality (`apply_re_inner_le_re_inner_cfc`).
* [`Papers/arxiv_2102_07335/FejerConvex.lean`](Papers/arxiv_2102_07335/FejerConvex.lean): Section 2 matrix Fejér weak
  submajorization inequalities for convex functions (**Theorem 2.1**,
  `matrix_fejer_weakMajorization`, and its Hermite–Hadamard specialization
  `matrix_hermiteHadamard_weakMajorization`), together with valid operator-convex versions
  (`operatorConvex_fejer_lower_le`, `operatorConvex_fejer_upper_le`,
  `operatorConvex_fejer_lower_eigenvalueLE`, `operatorConvex_fejer_upper_eigenvalueLE`) and
  explicit $2 \times 2$ counterexamples (`counterexample_section1_preview_lower_eigenvalueLE`,
  `counterexample_section1_preview_upper_eigenvalueLE`) to the unproved Section 1 introductory
  preview displays.
* [`Papers/arxiv_2102_07335/FejerLogConvex.lean`](Papers/arxiv_2102_07335/FejerLogConvex.lean): Section 3 matrix Fejér
  inequalities via logarithmically convex functions: vector log-convex Fejér inequalities,
  integral operator Jensen inequality for `cfc Real.log`
  (`matrixIntervalIntegral_p_smul_cfc_log_le`), **Theorem 3.1**
  (`matrix_fejer_logConvex_weakMajorization`), and **Corollary 3.1**
  (`prod_eigenvalues₀_fejer_logConvex_le`).
* [`Papers/arxiv_2102_07335/LevinSteckin.lean`](Papers/arxiv_2102_07335/LevinSteckin.lean): Section 1 classical scalar
  Levin–Stečkin inequality (`scalar_levinSteckin_le`) and Section 4 Levin–Stečkin matrix
  inequalities: **Theorem 4.1** (`levinSteckin_general_lower_le`, `levinSteckin_general_upper_le`,
  `levinSteckin_general_bounds`), **Corollary 4.1** (`levinSteckin_deriv_moment_le`),
  **Theorem 4.2** (`operator_levinSteckin_le`), and **Theorem 4.3**
  (`reverse_operator_levinSteckin_le`, `reverse_operator_levinSteckin_sSup_le`).
* [`Papers/arxiv_2102_07335/Synchronous.lean`](Papers/arxiv_2102_07335/Synchronous.lean): Section 5 further Levin–Stečkin
  and Chebyshev inequalities via synchronous functions (`IsSynchronousOn`, `IsAsynchronousOn`), the
  Korkine double-integral identity (`korkine_double_integral_eq`), **Theorem 5.3**
  (`synchronous_chebyshev_le_avg_variance`), **Theorem 5.1**
  (`synchronous_chebyshev_le_max_variance`, `asynchronous_chebyshev_le_max_variance`,
  `synchronous_min_variance_le_chebyshev_of_oscillation_le`,
  `asynchronous_min_variance_le_chebyshev_of_oscillation_le`,
  `witness_thm5_1_min_variance_le_chebyshev`,
  `counterexample_thm5_1_synchronous_min_bound`,
  `counterexample_thm5_1_asynchronous_min_bound`), and **Theorem 5.2**
  (`reverse_levinSteckin_half_le_max`, `reverse_levinSteckin_unit_le_max`,
  `reverse_levinSteckin_le_max`, `min_le_reverse_levinSteckin_half_of_oscillation_le`,
  `min_le_reverse_levinSteckin_of_oscillation_le`,
  `witness_thm5_2_min_le_reverse_levinSteckin`, `counterexample_thm5_2_min_bound`).
* [Formalization Notes](#formalization-notes): Formalization notes, adjusted formulations,
  non-vacuity witnesses, and explicit counterexamples for the Section 1 preview eigenvalue displays
  and the $\min$ lower bounds in Theorems 5.1 and 5.2.

---

## Mathematical Fidelity Table

| Source Claim | Kind | Location | Lean Declaration | Module | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Symmetry of weight $p(1 - t) = p(t)$ on $[0, 1]$ | Definition | Sec. 1, lines 55–61 | `Papers.arxiv_2102_07335.IsSymmetricOnUnit` | `Papers.arxiv_2102_07335.Defs` | Verified | Standard Lean axioms |
| Scalar Levin–Stečkin inequality (Eq. (1.1)) | Theorem | Sec. 1, lines 56–58; Sec. 4, line 228 | `Papers.arxiv_2102_07335.scalar_levinSteckin_le` | `Papers.arxiv_2102_07335.LevinSteckin` | Verified | Standard Lean axioms |
| Classical scalar Fejér double inequality | Theorem | Sec. 1, line 61; Sec. 2, line 104 | `Papers.arxiv_2102_07335.scalar_fejer_bounds` | `Papers.arxiv_2102_07335.Defs` | Verified | Also `scalar_fejer_lower_le` (Eq. (2.2)), `scalar_fejer_upper_le`, `scalar_fejer_const_one_bounds` |
| Eigenvalue order $\lambda(A) \le \lambda(B)$ and weak submajorization $A \prec_w B$ | Definition | Sec. 1, lines 67–70 | `Papers.arxiv_2102_07335.EigenvalueLE`, `Papers.arxiv_2102_07335.MatrixWeaklySubmajorizedBy` | `Papers.arxiv_2102_07335.Defs` | Verified | Canonical `Matrix.IsHermitian.eigenvalues₀` and `TauCeti.WeaklySubmajorizedBy` |
| Implication chain $A \le B \implies \lambda(A) \le \lambda(B) \implies A \prec_w B$ | Proposition | Sec. 1, line 72 | `Papers.arxiv_2102_07335.eigenvalueLE_of_le`, `Papers.arxiv_2102_07335.matrixWeaklySubmajorizedBy_of_eigenvalueLE`, `Papers.arxiv_2102_07335.matrixWeaklySubmajorizedBy_of_le` | `Papers.arxiv_2102_07335.Defs` | Verified | Standard Lean axioms |
| Intro preview eigenvalue Fejér displays (unproved remark; fails under convexity/monotonicity alone) | Remark | Sec. 1, lines 73–79 | `Papers.arxiv_2102_07335.operatorConvex_fejer_lower_eigenvalueLE`, `Papers.arxiv_2102_07335.operatorConvex_fejer_upper_eigenvalueLE` | `Papers.arxiv_2102_07335.FejerConvex` | Strengthened | Refuted under convexity/monotonicity alone by `counterexample_section1_preview_lower_eigenvalueLE`, `counterexample_section1_preview_upper_eigenvalueLE`; valid operator-convex versions proved via Loewner bounds `operatorConvex_fejer_lower_le`, `operatorConvex_fejer_upper_le` (Section 2 proves weak majorization $\prec_w$ in Theorem 2.1) |
| Midpoint convexity inequality (Eq. (2.1)) | Lemma | Sec. 2, lines 97–99 | `Papers.arxiv_2102_07335.convexOn_midpoint_le_avg_symm` | `Papers.arxiv_2102_07335.Defs` | Verified | Standard Lean axioms |
| Rayleigh quotient Fejér inequality (Eq. (2.3)) | Lemma | Sec. 2, line 108 | `Papers.arxiv_2102_07335.fejer_rayleigh_quotient_le` | `Papers.arxiv_2102_07335.FejerConvex` | Verified | Standard Lean axioms |
| Mond–Pečarić operator Jensen inequality (Mond–Pečarić, Theorem 1.2) | Lemma | Sec. 2, line 111 | `Papers.arxiv_2102_07335.apply_re_inner_le_re_inner_cfc` | `Papers.arxiv_2102_07335.Defs` | Verified | Proved via spectral expansion in `hA.eigenvectorBasis` |
| Integrated Mond–Pečarić inequality (Eq. (2.4)) and midpoint bound (Eq. (2.5)) | Lemma | Sec. 2, lines 116–120 | `Papers.arxiv_2102_07335.fejer_integrated_mond_pecaric_le`, `Papers.arxiv_2102_07335.fejer_midpoint_rayleigh_le_integrated_cfc` | `Papers.arxiv_2102_07335.FejerConvex` | Verified | Standard Lean axioms |
| Theorem 2.1: Matrix Fejér weak submajorization | Theorem | Sec. 2, lines 86–134 | `Papers.arxiv_2102_07335.matrix_fejer_weakMajorization` | `Papers.arxiv_2102_07335.FejerConvex` | Verified | Also Hermite–Hadamard case `matrix_hermiteHadamard_weakMajorization` |
| Vector log-convex Fejér inequalities | Lemma | Sec. 3, lines 145–152 | `Papers.arxiv_2102_07335.logConvex_fejer_rayleigh_le_integral_log`, `Papers.arxiv_2102_07335.logConvex_integral_log_le_log_integral`, `Papers.arxiv_2102_07335.logConvex_fejer_rayleigh_le_log_integral` | `Papers.arxiv_2102_07335.FejerLogConvex` | Verified | Standard Lean axioms |
| Integral operator Jensen inequality for `cfc Real.log` | Lemma | Sec. 3, lines 154–159 | `Papers.arxiv_2102_07335.matrixIntervalIntegral_p_smul_cfc_log_le` | `Papers.arxiv_2102_07335.FejerLogConvex` | Verified | Proved via Fréchet subgradient `re_inner_cfc_log_le_add_subgradient` |
| Theorem 3.1: Log-convex matrix Fejér weak submajorization | Theorem | Sec. 3, lines 139–161 | `Papers.arxiv_2102_07335.matrix_fejer_logConvex_weakMajorization` | `Papers.arxiv_2102_07335.FejerLogConvex` | Verified | Standard Lean axioms |
| Corollary 3.1: Partial-product eigenvalue Fejér inequality for log-convex $f$ | Corollary | Sec. 3, lines 164–178 | `Papers.arxiv_2102_07335.prod_eigenvalues₀_fejer_logConvex_le` | `Papers.arxiv_2102_07335.FejerLogConvex` | Verified | Uses `eigenvalues₀_cfc_log` |
| Supporting-line inequality (Eq. (4.1)) | Lemma | Sec. 4, line 197 | `Papers.arxiv_2102_07335.convexOn_add_deriv_mul_sub_le` | `Papers.arxiv_2102_07335.LevinSteckin` | Verified | Standard Lean axioms |
| Theorem 4.1: General Levin–Stečkin inequalities | Theorem | Sec. 4, lines 185–216 | `Papers.arxiv_2102_07335.levinSteckin_general_lower_le`, `Papers.arxiv_2102_07335.levinSteckin_general_upper_le`, `Papers.arxiv_2102_07335.levinSteckin_general_bounds` | `Papers.arxiv_2102_07335.LevinSteckin` | Verified | Also `levinSteckin_general_deriv_bounds` |
| Corollary 4.1: First-moment derivative Levin–Stečkin inequality | Corollary | Sec. 4, lines 220–229 | `Papers.arxiv_2102_07335.levinSteckin_deriv_moment_le` | `Papers.arxiv_2102_07335.LevinSteckin` | Verified | Also `levinSteckin_deriv_moment_le_of_differentiableOn` |
| Theorem 4.2: Operator Levin–Stečkin inequality | Theorem | Sec. 4, lines 234–247 | `Papers.arxiv_2102_07335.operator_levinSteckin_le` | `Papers.arxiv_2102_07335.LevinSteckin` | Verified | Uses `convexOn_re_inner_cfc_segment` (Dragomir, Theorem 1) |
| Theorem 4.3: Mond–Pečarić reverse operator Levin–Stečkin inequality | Theorem | Sec. 4, lines 250–282 | `Papers.arxiv_2102_07335.reverse_operator_levinSteckin_le`, `Papers.arxiv_2102_07335.reverse_operator_levinSteckin_sSup_le` | `Papers.arxiv_2102_07335.LevinSteckin` | Verified | Uses `Real.secantSlope` ($a_f$) and `Real.secantIntercept` ($b_f$) |
| Synchronous and opposite-monotonicity functions and Chebyshev inequality | Proposition | Sec. 5, lines 285–292 | `Papers.arxiv_2102_07335.IsSynchronousOn`, `Papers.arxiv_2102_07335.IsAsynchronousOn`, `Papers.arxiv_2102_07335.chebyshev_integral_le_of_isSynchronousOn`, `Papers.arxiv_2102_07335.chebyshev_integral_le_of_isAsynchronousOn` | `Papers.arxiv_2102_07335.Synchronous` | Verified | Standard Lean axioms |
| Theorem 5.1: Chebyshev variance bounds for synchronous/asynchronous $f, g$ | Theorem | Sec. 5, lines 294–344 | `Papers.arxiv_2102_07335.synchronous_chebyshev_le_max_variance`, `Papers.arxiv_2102_07335.asynchronous_chebyshev_le_max_variance`, `Papers.arxiv_2102_07335.synchronous_min_variance_le_chebyshev_of_oscillation_le`, `Papers.arxiv_2102_07335.asynchronous_min_variance_le_chebyshev_of_oscillation_le` | `Papers.arxiv_2102_07335.Synchronous` | Verified | $\max$ bounds unconditional; $\min$ bounds repaired (witness `witness_thm5_1_min_variance_le_chebyshev`) with counterexamples `counterexample_thm5_1_synchronous_min_bound`, `counterexample_thm5_1_asynchronous_min_bound` |
| Theorem 5.2: Reverse scalar Levin–Stečkin bounds | Theorem | Sec. 5, lines 348–383 | `Papers.arxiv_2102_07335.reverse_levinSteckin_half_le_max`, `Papers.arxiv_2102_07335.reverse_levinSteckin_unit_le_max`, `Papers.arxiv_2102_07335.reverse_levinSteckin_le_max`, `Papers.arxiv_2102_07335.min_le_reverse_levinSteckin_half_of_oscillation_le`, `Papers.arxiv_2102_07335.min_le_reverse_levinSteckin_of_oscillation_le` | `Papers.arxiv_2102_07335.Synchronous` | Verified | $\max$ bounds unconditional; $\min$ bounds repaired (witness `witness_thm5_2_min_le_reverse_levinSteckin`) with counterexample `counterexample_thm5_2_min_bound` |
| Theorem 5.3: Variance-average upper bound for Chebyshev functional | Theorem | Sec. 5, lines 386–409 | `Papers.arxiv_2102_07335.synchronous_chebyshev_le_avg_variance`, `Papers.arxiv_2102_07335.chebyshev_scaled_le_avg_variance` | `Papers.arxiv_2102_07335.Synchronous` | Verified | Standard Lean axioms |

---

## Formalization Notes

This document records mathematical issues and regularity/non-degeneracy guards identified during the Lean 4 formalization of:

* **Authors**: Mohammad Sababheh, Shiva Sheybani, and Hamid Reza Moradi
* **Title**: *Matrix Fejér and Levin-Stečkin Inequalities*
* **Version**: `arXiv:2102.07335v2` (`main.tex`)

All numbered theorems, propositions, lemmas, and corollaries proved in Sections 2–4 and Theorem 5.3
(together with the $\max$ upper bounds of Theorems 5.1 and 5.2) hold unconditionally as stated
(with explicit continuity, positivity, and non-degeneracy hypotheses `ContinuousOn p (Icc 0 1)`,
`ContinuousOn f J`, `0 < f` on $J$ in Theorem 3.1 / Corollary 3.1, `m < M` in Theorem 4.3, and
`a < b` in Theorem 5.1 to avoid Mathlib division-by-zero, `Real.log 0`, and `cfc` totalization
defaults).

---

### 1. Section 1 Introductory Preview Eigenvalue Displays (lines 73–79): Operator Convexity vs. Scalar Convexity

The unproved introductory preview displays in Section 1 (lines 73–79) state pointwise decreasing
eigenvalue bounds $\lambda(\cdot) \le \lambda(\cdot)$ for convex $f$ (lower bound, line 74) and
monotone convex $f$ (upper bound, line 78), whereas Section 2 proves the weaker weak-submajorization
statement $\prec_w$ in Theorem 2.1. Both pointwise eigenvalue preview displays fail under scalar
convexity (or monotone convexity) alone:

* `Papers.arxiv_2102_07335.counterexample_section1_preview_lower_eigenvalueLE`: on $J = \mathbb{R}$
  with convex $f(t) = |t|$, $p(t) = 1$, $A = \begin{pmatrix} -2 & -1 \\ -1 & -1 \end{pmatrix}$,
  and $B = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$, we have
  $\lambda_2\!\left(\left|\frac{A + B}{2}\right|\right) = \frac{1}{2} > \frac{31}{64} \ge
  \lambda_2\!\left(\int_0^1 |(1 - t)A + tB|\,dt\right)$.
* `Papers.arxiv_2102_07335.counterexample_section1_preview_upper_eigenvalueLE`: on $J = [0, \infty)$
  with convex monotone $f(t) = t^3$, $p(t) = 1$, $A = \begin{pmatrix} 2 & 3 \\ 3 & 9 \end{pmatrix}$,
  and $B = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, we have
  $\lambda_2\!\left(\int_0^1 ((1 - t)A + tB)^3\,dt\right) \ge \frac{4}{5} > \frac{657}{829} \ge
  \lambda_2\!\left(\frac{A^3 + B^3}{2}\right)$.

Assuming operator convexity (`ContinuousLinearMap.IsOperatorConvexOn`) makes both Loewner and
pointwise eigenvalue bounds hold (`operatorConvex_fejer_lower_le`, `operatorConvex_fejer_upper_le`,
`operatorConvex_fejer_lower_eigenvalueLE`, `operatorConvex_fejer_upper_eigenvalueLE` in
`Papers/arxiv_2102_07335/FejerConvex.lean`).

---

### 2. Theorem 5.1 (Section 5, lines 294–344): Exchange of $\int \min$ and $\min \int$ in the Lower Bound

#### Source claim and proof step

In Section 5, Theorem 5.1 (lines 294–307), for continuous functions
$f, g : [a, b] \to \mathbb{R}$ that are synchronous on $[a, b]$ (or of opposite monotonicity on
$[a, b]$), the paper states both a lower bound and an upper bound for the normalized Chebyshev
functional (lines 297–306)
$$\delta(f, g) := \left|\frac{1}{b - a}\int_a^b f(t)g(t)\,dt -
\left(\frac{1}{b - a}\int_a^b f(t)\,dt\right)\left(\frac{1}{b - a}\int_a^b g(t)\,dt\right)\right|$$
in terms of the normalized variances
$$v(f) := \frac{1}{b - a}\int_a^b f^2(t)\,dt - \left(\frac{1}{b - a}\int_a^b f(t)\,dt\right)^2,
\qquad
v(g) := \frac{1}{b - a}\int_a^b g^2(t)\,dt - \left(\frac{1}{b - a}\int_a^b g(t)\,dt\right)^2,$$
namely $\min\{v(f), v(g)\} \le \delta(f, g) \le \max\{v(f), v(g)\}$ (equivalently, after
multiplying by $(b - a)^2 > 0$ as in lines 330–331,
$\min\{V(f), V(g)\} \le \Delta(f, g) \le \max\{V(f), V(g)\}$ where
$\Delta(f, g) = (b - a)^2 \delta(f, g)$ and $V(h) = (b - a)^2 v(h)$).

In the proof (unnumbered displays on lines 310–322), the authors establish the pointwise inequality
$$\min\{(f(t) - f(s))^2, (g(t) - g(s))^2\} \le (f(t) - f(s))(g(t) - g(s)) \le
\max\{(f(t) - f(s))^2, (g(t) - g(s))^2\}$$
and integrate over $(s, t) \in [a, b]^2$. On lines 323–332, the two integration steps pull
$\int_a^b (\cdot)\,dt$ and $\int_a^b (\cdot)\,ds$ inside the pointwise $\min$, equating the double
integral of the pointwise minimum with the minimum of the two double integrals:
$$\int_a^b \int_a^b \min\{(f(t) - f(s))^2, (g(t) - g(s))^2\}\,ds\,dt
= \min\left\{\int_a^b \int_a^b (f(t) - f(s))^2\,ds\,dt,\,
\int_a^b \int_a^b (g(t) - g(s))^2\,ds\,dt\right\}.$$
Because the minimum of two functions is concave,
$\int_{[a, b]^2} \min(U, V) \le \min\left(\int_{[a, b]^2} U, \int_{[a, b]^2} V\right)$ holds in the
reverse direction whenever neither integrand dominates the other on $[a, b]^2$. (By contrast, the
$\max$ upper bound $\delta(f, g) \le \frac{1}{2}(v(f) + v(g)) \le \max\{v(f), v(g)\}$ holds
unconditionally for all continuous $f, g$ by Theorem 5.3.)

#### Counterexamples and repairs in `Papers/arxiv_2102_07335/Synchronous.lean`

* **Unconditional results formalized**:
  * `Papers.arxiv_2102_07335.synchronous_min_max_sq_sub_bounds` (pointwise bounds, unnumbered
    displays on lines 310–322 and 339–342).
  * `Papers.arxiv_2102_07335.synchronous_double_integral_min_max_bounds` (double-integral lower
    and upper bounds on $[a, b]^2$).
  * `Papers.arxiv_2102_07335.synchronous_chebyshev_le_max_variance` and
    `Papers.arxiv_2102_07335.asynchronous_chebyshev_le_max_variance` (unconditional $\max$ upper
    bounds of Theorem 5.1 in both the synchronous and opposite-monotonicity cases).
* **Polynomial counterexamples on $[a, b] = [0, 1]$**:
  * `Papers.arxiv_2102_07335.counterexample_thm5_1_synchronous_min_bound`: for $f(t) = t$ and
    $g(t) = t^3$ on $[0, 1]$ (both continuous and strictly increasing on $[0, 1]$, hence
    synchronous),
    $$v(f) = \frac{1}{12}, \qquad v(g) = \frac{9}{112}, \qquad
    \delta(f, g) = \frac{3}{40} = \frac{42}{560} < \frac{45}{560} = \frac{9}{112}
    = \min\{v(f), v(g)\}.$$
  * `Papers.arxiv_2102_07335.counterexample_thm5_1_asynchronous_min_bound`: for $f(t) = t$
    (continuous and strictly increasing) and $g(t) = -t^3$ (continuous and strictly decreasing) on
    $[0, 1]$, $\delta(f, g) = \frac{3}{40} < \frac{9}{112} = \min\{v(f), v(g)\}$.
* **Sharp repaired lower bounds**:
  * `Papers.arxiv_2102_07335.synchronous_min_variance_le_chebyshev_of_oscillation_le` and
    `Papers.arxiv_2102_07335.asynchronous_min_variance_le_chebyshev_of_oscillation_le`: prove
    $\min\{v(f), v(g)\} \le \delta(f, g)$ under comparative oscillation dominance on $[a, b]$:
    $$(\forall s \in [a, b], \forall t \in [a, b], |f(t) - f(s)| \le |g(t) - g(s)|) \;\lor\;
      (\forall s \in [a, b], \forall t \in [a, b], |g(t) - g(s)| \le |f(t) - f(s)|),$$
    with non-degenerate witness `Papers.arxiv_2102_07335.witness_thm5_1_min_variance_le_chebyshev`.

---

### 3. Theorem 5.2 (Section 5, lines 348–383): Inherited $\min$ Lower Bound in the Reverse Levin–Stečkin Inequality

#### Source claim and proof step

In Section 5, Theorem 5.2 (lines 348–355), for convex $f : [0, 1] \to \mathbb{R}$ and symmetric
$p : [0, 1] \to \mathbb{R}$ non-decreasing on $[0, \frac{1}{2}]$, the proof (lines 356–383)
applies the opposite-monotonicity case of Theorem 5.1 on $[0, \frac{1}{2}]$ to $p(t)$ and the
symmetrized convex profile $g(t) := \frac{f(t) + f(1 - t)}{2}$ (which is non-increasing on
$[0, \frac{1}{2}]$), yielding on line 352 (and lines 377, 379) the two variance terms
$$2\int_0^{1/2} p^2(t)\,dt - \left(\int_0^1 p(t)\,dt\right)^2
= \int_0^1 p^2(t)\,dt - \left(\int_0^1 p(t)\,dt\right)^2$$
and
$$\frac{1}{2}\int_0^{1/2} (f(t) + f(1 - t))^2\,dt -
\left(\frac{1}{2}\int_0^1 (f(t) + f(1 - t))\,dt\right)^2
= \frac{1}{4}\int_0^1 (f(t) + f(1 - t))^2\,dt - \left(\int_0^1 f(t)\,dt\right)^2.$$

The $\max$ upper bound of Theorem 5.2 holds unconditionally as printed on line 352 (and
equivalently over $[0, 1]$ via $t \mapsto 1 - t$). However, the $\min$ lower bound in Theorem 5.2
inherits the invalid exchange of $\int \min$ and $\min \int$ from Theorem 5.1 (lines 361–363 and
376–380).

#### Counterexample and repairs in `Papers/arxiv_2102_07335/Synchronous.lean`

* **Unconditional results formalized**:
  * `Papers.arxiv_2102_07335.reverse_levinSteckin_half_le_max` (unconditional $\max$ upper bound
    matching line 352 / lines 377–379 verbatim).
  * `Papers.arxiv_2102_07335.reverse_levinSteckin_unit_le_max` (equivalent $[0, 1]$ form with
    $\frac{1}{4}\int_0^1 (f(t) + f(1 - t))^2\,dt$ obtained via $t \mapsto 1 - t$).
  * `Papers.arxiv_2102_07335.reverse_levinSteckin_le_max` (a looser $[0, 1]$ upper bound with
    $\frac{1}{2}\int_0^1 (f(t) + f(1 - t))^2\,dt$).
* **Polynomial counterexample on $[0, 1]$**:
  * `Papers.arxiv_2102_07335.counterexample_thm5_2_min_bound`: for
    $p(t) = 16 t (1 - t)$ (continuous, nonnegative, symmetric about $t = \frac{1}{2}$, and
    non-decreasing on $[0, \frac{1}{2}]$) and $f(t) = 5 (2t - 1)^6$ (convex, continuous, and
    symmetric about $t = \frac{1}{2}$ on $[0, 1]$),
    $$2\int_0^{1/2} p^2(t)\,dt - \left(\int_0^1 p(t)\,dt\right)^2 = \frac{64}{45}, \qquad
    \frac{1}{2}\int_0^{1/2} (f(t) + f(1 - t))^2\,dt -
    \left(\frac{1}{2}\int_0^1 (f(t) + f(1 - t))\,dt\right)^2 = \frac{900}{637},$$
    whereas
    $$\int_0^1 p(t)\,dt \int_0^1 f(t)\,dt - \int_0^1 p(t)f(t)\,dt = \frac{80}{63} <
    \frac{900}{637} = \min\left\{\frac{64}{45}, \frac{900}{637}\right\}.$$
* **Sharp repaired lower bounds**:
  * `Papers.arxiv_2102_07335.min_le_reverse_levinSteckin_half_of_oscillation_le` (verbatim
    line-352 form) and `Papers.arxiv_2102_07335.min_le_reverse_levinSteckin_of_oscillation_le`
    (equivalent $[0, 1]$ form): establish the $\min$ lower bound under comparative oscillation
    dominance between $p$ and $g(t) = \frac{f(t) + f(1 - t)}{2}$ on $[0, \frac{1}{2}]$,
    with non-degenerate witness `Papers.arxiv_2102_07335.witness_thm5_2_min_le_reverse_levinSteckin`.

## Source & Attribution

* **Title**: *Matrix Fejér and Levin-Stečkin Inequalities*
* **Authors / Creators**: Mohammad Sababheh, Shiva Sheybani, and Hamid Reza Moradi
* **Source Preprint**: `arXiv:2102.07335v2` — https://arxiv.org/abs/2102.07335
* **Copyright Notice**: Copyright © 2021 Mohammad Sababheh, Shiva Sheybani, Hamid Reza Moradi
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  * Canonical summary: https://creativecommons.org/licenses/by/4.0/
  * Full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties**: The original work is licensed under `CC BY 4.0` without warranties
  of any kind, express or implied, as set forth in Section 5 of the `CC BY 4.0` legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Adaptation / Modification Notice**: This directory (`Papers/arxiv_2102_07335/`)
  constitutes an AI-generated Lean 4 formalization and mathematical documentation adapted from the
  preprint `arXiv:2102.07335v2` (the source archive). Modifications include
  translating the informal mathematical definitions, lemmas, theorems, corollaries, and proofs into
  machine-checked Lean 4 code on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and
  documenting comparative-oscillation repairs and polynomial counterexamples for the $\min$ lower
  bounds in Theorems 5.1 and 5.2 in [Formalization Notes](#formalization-notes).
* **Non-Endorsement Notice**: Nothing in this adaptation constitutes or implies permission to
  assert or imply that the original authors or attribution parties endorse this formalization or
  its use.
