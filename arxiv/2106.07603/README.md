# On the Adimensional Scale Invariant Steffensen (ASIS) Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vicente F. Candela, *"On the Adimensional Scale Invariant Steffensen
(ASIS) Method"*, `arXiv:2106.07603` (`arXiv:2106.07603v1`, submitted 2021-06-14), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and typographical discrepancies encountered while formalizing
Vicente F. Candela, *"On the Adimensional Scale Invariant Steffensen (ASIS) Method"*,
`arXiv:2106.07603` (`arXiv:2106.07603v1`, `dimitstefarx.tex`).
Each item below cites the exact compiled source location in `arXiv:2106.07603v1`, pairs a
compiling counterexample on genuine normed-space carriers satisfying the paper's standing
assumptions with the sharp amended statement proved in Lean, and omits routine formalization
conventions (such as regularity near a simple root).

---

### 1. Domain Containment in the Local Newton–Kantorovich Statement

- **Source location**: Section 3, Theorem 2 (`dimitstefarx.tex` lines 306–315)
  and scaling display (`dimitstefarx.tex` line 325) in `arXiv:2106.07603v1`.
- **Note**:
  1. Theorem 2 states semilocal convergence of Newton's method for $F : U \to V$ on an arbitrary
     neighborhood $U \subset E$ of $x_0$ assuming $\|F''(x)\| \le K_2$ only for $x \in U$, without
     requiring the closed Kantorovich ball $\overline{B}(x_0, s^* \eta)$ to be contained in $U$
     (compare Theorem 3 on line 389, where $U = E$). If $U$ does not contain
     $\overline{B}(x_0, s^* \eta)$, the first Newton iterate $x_1$ can leave $U$ and cycle without
     converging even for a polynomial $F : \mathbb{R} \to \mathbb{R}$.
  2. Line 325 writes $p(t) = (B / \eta) q(s)$ for $p(t) = (K_2 / 2) t^2 - t / B + \eta / B$ and
     $q(s) = (a / 2) s^2 - s + 1$ ($s = t / \eta$). Evaluating at $t = s = 0$ gives
     $p(0) = \eta / B$ and $q(0) = 1$, so the prefactor is $\eta / B$ rather than $B / \eta$.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_07603.exists_local_kantorovich_unbounded_domain_counterexample`
    (`BanachOperators.lean`): on $E = V = \mathbb{R}$ with $U = (-1 / 12, 1 / 12)$, $x_0 = 0 \in U$,
    $B = 1$, $\eta = 1$, and $K_2 = 1 / 4$ ($K_2 B \eta = 1 / 4 \le 1 / 2$), the cubic polynomial
    $F(x) = -1 + x - \frac{1}{2} x^3$ satisfies $|F''(x)| = 3|x| \le K_2$ on $U$, yet
    `banachNewtonIter F 0` alternates $0, 1, 0, 1, \dots$ and does not converge.
  - `Papers.arxiv_2106_07603.kantorovichQuad_ne_div_mul_adimQuad` (`MajorantSequences.lean`):
    verifies $p(0) \ne (B / \eta) q(0)$ whenever $B \ne \eta$ ($B, \eta > 0$).
- **Amended statements**:
  - `Papers.arxiv_2106_07603.newton_kantorovich_local` (`BanachOperators.lean`): proves local
    semilocal convergence on $U$ under the standard Kantorovich inclusion
    `Metric.closedBall x₀ (sStar (K₂ * B * η) * η) ⊆ U`.
  - `Papers.arxiv_2106_07603.kantorovichQuad_eq_mul_adimQuad` (`MajorantSequences.lean`): proves
    $p(t) = (\eta / B) q(t / \eta)$.

---

### 2. Boundary Case $a = 1 / 2$, Quadratic Invariant, and Uniqueness Ball in Section 4

- **Source location**: Section 4, positivity remark (`dimitstefarx.tex` line 367), Equations (13)
  (line 371) and (14) (line 375), and Theorem 3 (lines 406–409) in `arXiv:2106.07603v1`.
- **Note**:
  1. Line 367 states that the Newton sequence system (12) is positive ($a_n > 0$ for all $n \ge 0$)
     if and only if $0 < a < 1 / 2$, and that positivity and convergence of $\sum_{n \ge 0} d_n$
     are equivalent. At $a = 1 / 2$, $a_n = 2^n > 0$ for all $n \ge 0$ and
     $\sum_{n = 0}^\infty d_n = \sum_{n = 0}^\infty 2^{-n} = 2$ converges; thus positivity and
     summability hold for $0 < a \le 1 / 2$.
  2. Equation (13) writes $(1 / a_n)^2 - a (d_n / a_n) = 1 - 2a$, omitting a factor of $2$ on the
     second term: since $q'(s_n) = -1 / a_n$ and $q(s_n) = d_n / a_n$, the quadratic discriminant
     identity $q'(s)^2 - 2 a q(s) = 1 - 2a$ gives $(1 / a_n)^2 - 2 a (d_n / a_n) = 1 - 2a$.
     Equation (14) correspondingly substitutes $1 / a_n$ instead of
     $1 / a_{n + 1} = \sqrt{(a d_n)^2 + (1 - 2a)}$ in $d_{n + 1} = (a / 2) a_{n + 1} d_n^2$.
  3. Theorem 3 states that $x^*$ is the unique root of $F$ in $\mathcal{B}(x_0, s^{**} \eta)$.
     For $0 < a < 1 / 2$, uniqueness holds in the open ball $B(x_0, s^{**} \eta)$ (the closed ball
     $\overline{B}(0, s^{**})$ contains both roots $s^* < s^{**}$ of $q$), whereas at the
     double-root boundary $a = 1 / 2$ ($s^* = s^{**} = 2$), $x^* = 2$ lies on the boundary of
     $B(0, 2)$ for $q(s) = \frac{1}{4}(s - 2)^2$, and uniqueness holds on the closed ball
     $\overline{B}(x_0, 2\eta)$ (with every root in $B(x_0, s^{**} \eta)$ equal to $x^*$ across
     all $0 < a \le 1 / 2$).
- **Lean counterexamples**:
  - `Papers.arxiv_2106_07603.newtonSeqA_pos_at_half`,
    `Papers.arxiv_2106_07603.newtonSeq_literal_cons_ne`, and
    `Papers.arxiv_2106_07603.newtonSeqD_literal_dn_ne` (`MajorantSequences.lean`).
  - `Papers.arxiv_2106_07603.adimQuad_two_roots_in_closedBall_of_lt_half` and
    `Papers.arxiv_2106_07603.adimQuad_half_no_root_in_open_ball` (`BanachOperators.lean`).
- **Amended statements**:
  - `Papers.arxiv_2106_07603.newtonSeqA_pos_iff`,
    `Papers.arxiv_2106_07603.newtonSeqA_pos_iff_summable`,
    `Papers.arxiv_2106_07603.newtonSeq_invariant`, and
    `Papers.arxiv_2106_07603.newtonSeqD_succ_eq_div_sqrt` (`MajorantSequences.lean`).
  - `Papers.arxiv_2106_07603.newton_kantorovich_unique_ball`,
    `Papers.arxiv_2106_07603.newton_kantorovich_existsUnique_ball_of_lt_half`, and
    `Papers.arxiv_2106_07603.newton_kantorovich_unique_closedBall_of_eq_half`
    (`BanachOperators.lean`).

---

### 3. Rescaling Example, Alternative Form of $c_{n + 1}$, and Scalar Rate Formula in Section 5.1

- **Source location**: Section 5.1, rescaled quadratic paragraph (`dimitstefarx.tex` lines
  535–537), item `(iv)` (`dimitstefarx.tex` line 545), Theorem 5 (line 552), and
  scalar rate-of-convergence display (`dimitstefarx.tex` lines 605–611) in `arXiv:2106.07603v1`.
- **Note**:
  1. Lines 535–537 consider $p(t) = (K_2 / 2) t^2 - t + \eta$ with $K_2 = a / \eta$ ($B = 1$);
     because input and output are scaled by the same factor $\eta$, $p[0, p(0)] = a / 2 - 1 < 0$
     remains independent of $\eta$. The intended rescaling breakdown occurs on the general
     Kantorovich quadratic $p(t) = (K_2 / 2) t^2 - t / B + \eta / B$ ($K_2 B \eta = a$) when
     $1 / B = 2 / a$ ($p[0, p(0)] = 0$) or $1 / B > 2 / a$ ($p[0, p(0)] > 0$, $t_1 < 0$).
  2. In item `(iv)` (line 545), the primary recurrence
     $c_{n + 1} = \frac{a^2}{2} d_n^2 (r_n + \frac{1}{2} c_n)$ is exact, whereas the rewritten
     parenthetical form $\{(1 / a_n + 1) + (a / 2) c_n\} (a / 2) d_n^2$ has $+1 / a_n$ in place of
     $-1 / a_n$ (since $a r_n = 1 + q'(s_n) = 1 - 1 / a_n$).
  3. Line 552 omits $^{-1} q(s_n)$ in the Steffensen display
     $s_{n + 1} = s_n - q[s_n, s_n + q(s_n)]^{-1} q(s_n)$ from Theorem 4 (line 478): at $n = 0$
     ($s_0 = 0$), the un-inverted step gives $|s_1 - s_0| = 1 - a / 2 \ne (1 - a / 2)^{-1} = d_0$
     for $0 < a \le 1 / 2$.
  4. Line 606 writes the one-step scalar rate recurrence for $d_{n + 1} = b_{n + 1} c_{n + 1}$ in
     terms of $d_n$ and $\alpha_n = 1 / a_n$ using $(1 + \alpha_n)$ in the numerator (carried over
     from item `(iv)`) and dividing by $1 / b_n = \alpha_n (1 - \frac{a}{2} \frac{d_n}{1 + (a / 2) d_n})$
     rather than $1 / b_{n + 1} = (\alpha_n - a d_n) - \frac{a}{2} c_{n + 1}$, where
     $c_{n + 1} = \frac{a}{2} ((1 - \alpha_n) + \frac{a}{2} \frac{\alpha_n d_n}{1 + (a / 2) d_n}) d_n^2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_07603.rescaledAdimQuad_divDiff_zero`,
    `Papers.arxiv_2106_07603.steffSeqC_literal_iv_ne`,
    `Papers.arxiv_2106_07603.quadSteff_literal_step_zero_ne`, and
    `Papers.arxiv_2106_07603.steffSeqD_literal_rate_ne` (`MajorantSequences.lean`).
- **Amended statements**:
  - `Papers.arxiv_2106_07603.kantorovichQuad_divDiff_zero_eq_zero`,
    `Papers.arxiv_2106_07603.kantorovichQuad_divDiff_zero_pos`,
    `Papers.arxiv_2106_07603.kantorovichQuad_steffStep_zero_neg`,
    `Papers.arxiv_2106_07603.steffSeqC_succ_eq_mul_sq`,
    `Papers.arxiv_2106_07603.steffSeqD_succ_eq_rate`, and Theorem 5 identities
    `Papers.arxiv_2106_07603.abs_inv_deriv_adimQuad_quadSteffIter` through
    `Papers.arxiv_2106_07603.quadSteffIter_eq_steffSeqR` (`MajorantSequences.lean`).

---

### 4. Banach Divided Differences, Dual Displacement Bound, and Primal ASIS Reconstruction

- **Source location**: Section 5.2, Definition 5 and derivative bound (`dimitstefarx.tex` lines
  619–629); Section 5.3, primal formula (`dimitstefarx.tex` line 672), Theorem 6(e)
  (line 681), and Theorem 7 (line 742) in `arXiv:2106.07603v1`.
- **Note**:
  1. **Divided difference operator in Banach spaces**: In dimension $\ge 2$, a continuous linear
     operator $H : E \to_L V$ satisfying solely the single-secant identity $H(x - y) = F(x) - F(y)$
     of Definition 5 is unconstrained on complements of $\mathbb{R}(x - y)$, so it need not satisfy
     $\|F[x, y] - F'(x)\| \le K_2 \|x - y\|$ (line 624),
     $\|G[y_n, y_n + G(y_n)] - G'(y_n)\| \le \frac{a}{2} \|G(y_n)\|$ (line 691), or invertibility.
     Using the canonical Potra–Pták / Genocchi–Hermite integral divided difference
     $F[x, y] = \int_0^1 F'(x + \theta (y - x))\,\mathrm{d}\theta$ introduced on line 628, both
     interpolation and the sharp $\frac{K_2}{2}$-Lipschitz bound hold in arbitrary Banach spaces.
  2. **Index in Theorem 6(e)**: Line 681 writes $\|y_{n + 1} - y_0\| \le r_n$ rather than
     $\|y_n - y_0\| \le r_n$ (equivalently $\|y_{n + 1} - y_0\| \le r_{n + 1}$, matching
     Theorem 5(V) $s_n = r_n$ and line 732 of the proof). At $n = 0$, $r_0 = 0$ while
     $\|y_1 - y_0\| = (1 - a / 2)^{-1} \ge 1$ on $q$.
  3. **Sign and norm factor in the primal ASIS back-transformation**: Equation (21) (line 636)
     defines $y = -(F'(x_0) / \|F(x_0)\|) x$, whose inverse is
     $x = -\|F(x_0)\| F'(x_0)^{-1} y$. Line 672 omits the minus sign
     ($\|F(x_0)\| F'(x_0)^{-1} y_n$), and Theorem 7 (line 742) also replaces $\|F(x_0)\|$ by
     $\eta / B$ ($(\eta / B) F'(x_0)^{-1} y_n$). When $\|F(x_0)\| < \eta / B$ or when recovering a
     nonzero root, only the exact inverse $x_n = -\|F(x_0)\| F'(x_0)^{-1} y_n$ satisfies
     $F(x_n) = \|F(x_0)\| G(y_n)$ and converges to a root $x^*$ of $F$ while preserving all step,
     error, and inverse-derivative bounds of Theorem 7.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_07603.exists_isDividedDiff_norm_sub_gt_and_not_invertible`
    (`BanachOperators.lean`) on `EuclideanSpace ℝ (Fin 2)`.
  - `Papers.arxiv_2106_07603.steffensen_adim_literal_e_counterexample` (`BanachASIS.lean`).
  - `Papers.arxiv_2106_07603.asis_primal_formula_counterexample` (`BanachASIS.lean`) on
    $F(x) = x + 1$, $x_0 = 0$, $B = 1$, $\eta = 2$, $K_2 = 1 / 8$.
- **Amended statements**:
  - `Papers.arxiv_2106_07603.isDividedDiff_integralDividedDiff`,
    `Papers.arxiv_2106_07603.norm_integralDividedDiff_sub_le`, and
    `Papers.arxiv_2106_07603.norm_integralDividedDiff_sub_fderiv_le` (`BanachOperators.lean`).
  - `Papers.arxiv_2106_07603.steffensen_adim_bounds`,
    `Papers.arxiv_2106_07603.steffensen_adim_convergence`, and
    `Papers.arxiv_2106_07603.asis_convergence` (`BanachASIS.lean`).

---

### 5. Typographical Expressions in Section 6, Example 3

- **Source location**: Section 6, Example 3 (`dimitstefarx.tex` lines 808–814 and 820–828) in
  `arXiv:2106.07603v1`.
- **Note**:
  1. Lines 808–809 study the planar system
     $F(x, y) = (-4x(y - x^2 + 2) - 2(1 - x),\; 2(y - x^2 + 2))$, which is the exact gradient of
     $(y - x^2 + 2)^2 + (1 - x)^2$; line 813 prints $(1 - x^2)^2$ in the second term.
  2. Lines 821–828 mix componentwise scalar normalization on $F_1$ with Euclidean-norm
     normalization on $F_2$ and flip the coordinate signs, giving norm $3 / \sqrt{5} \ne 1$ at
     $(0, 0)$, whereas Definition 6 under the Euclidean norm $\|F(0, 0)\|_2 = 2\sqrt{5}$ and
     $DF(0, 0) = \mathrm{diag}(-6, 2)$ yields $s = (3 / \sqrt{5}) x$, $t = -(1 / \sqrt{5}) y$ with
     $\|G(0, 0)\|_2 = 1$ and $DG(0, 0) = -I_2$ (and still exhibits the loss of Jacobian symmetry
     noted on line 829).
- **Lean counterexamples and amended statements**:
  - `Papers.arxiv_2106_07603.example3_quartic_obj_grad_zero_ne` and
    `Papers.arxiv_2106_07603.example3_printed_adim_norm_ne_one` (`PlanarBenchmarks.lean`).
  - `Papers.arxiv_2106_07603.hasGradientAt_example3Obj`,
    `Papers.arxiv_2106_07603.adimCoord_example3Sys_zero`,
    `Papers.arxiv_2106_07603.norm_adimForm_example3Sys_zero_zero`,
    `Papers.arxiv_2106_07603.fderiv_adimForm_example3Sys_zero_zero`, and
    `Papers.arxiv_2106_07603.exists_fderiv_adimForm_example3Sys_not_symm`
    (`PlanarBenchmarks.lean`).

## Source & Attribution

- **Title**: *On the Adimensional Scale Invariant Steffensen (ASIS) Method*
- **Author(s)**: Vicente F. Candela
- **Copyright**: Copyright © 2021 Vicente F. Candela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07603 (`arXiv:2106.07603` / `arXiv:2106.07603v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, corollaries, and analytic
benchmark properties of `arXiv:2106.07603v1` under standard Lean axioms, with all declarations
organized inside `namespace Papers.arxiv_2106_07603` and re-exported by
`Papers/arxiv_2106_07603.lean`. Empirical floating-point computations reported as numerical
illustrations in `§6` (specifically Example 2's 3,705/3,716 double-precision Steffensen iteration
counts and Example 3's empirical finite-difference Steffensen/ASIS error plots in Figure 1 right)
lie outside the analytic theorems; their underlying rescaling laws, Kantorovich thresholds,
Example 1/2 all-step error inequalities, Example 2 Step-1 Steffensen breakdown, and Example 3
Newton convergence from the origin are proved analytically:

1. **Convergence orders, scale equivariance, and logarithmic convexity** (`§§1–3`, `§4`
   Definition 4): Q-order, R-order, Banach-space majorizing sequences and functions, adimensional
   Q-order (AQ-order) and adimensional R-order (AR-order) with the full implication chain
   $\text{Q-order} \implies \text{AQ-order} \implies \text{AR-order} \iff \text{R-order}$ and a
   strict separation witness between Q-order and AQ-order; scale equivariance of Newton, secant,
   and damped Steffensen iterations versus scale dependence of classic Steffensen; scale-invariant
   Newton-factor representation $\Delta_k = -h(x_k) f(x_k) / f'(x_k)$ and Gander's second- and
   third-order characterizations ($h(0) = 1$, $h'(0) = 1 / 2$) in terms of the degree of
   logarithmic convexity $L_f(x) = f''(x) f(x) / f'(x)^2$; and scalar adimensional forms of
   polynomials and differentiable functions.
2. **Majorant recurrence systems for Newton and Steffensen** (`§3` quadratic majorant, `§4`
   scalar system, `§5.1`): the adimensional quadratic $q(s) = (a / 2) s^2 - s + 1$ with roots
   $s^* \le s^{**}$, Newton's two-sequence system $(a_n, d_n)$ with exact quadratic discriminant
   invariant, bidirectional positivity/summability equivalence, characterization $0 < a \le 1 / 2$,
   and series sum $s^*$; monotone faster-than-Newton convergence $0 \le t_n \le s_n \le s^*$ of
   Steffensen's method on $q$ for $0 \le a \le 1 / 2$; rescaling breakdown of classic Steffensen
   on the Kantorovich quadratic when $1 / B \ge 2 / a$; and Steffensen's five-sequence system
   $(a_n, b_n, c_n, d_n, r_n)$ with exact identities, exact scalar rate-of-convergence recurrence,
   and quadratic ($0 < a < 1 / 2$) vs linear ($a = 1 / 2$) convergence rates.
3. **Banach-space Newton–Kantorovich and ASIS semilocal convergence** (`§§3–4`, `§§5.2–5.3`):
   continuous linear operator inversion via Neumann series on general real Banach spaces $E$ and
   $V$, local and global Newton–Kantorovich convergence theorems with open/closed-ball root
   uniqueness, the Genocchi–Hermite / Potra–Pták integral divided difference operator
   $F[x, y] = \int_0^1 F'(x + \theta (y - x))\,\mathrm{d}\theta$ and its sharp
   $(K_2 / 2)$-Lipschitz bound, the Banach-space adimensional form
   $G(y) = \|F(x_0)\|^{-1} F(-\|F(x_0)\| F'(x_0)^{-1} y)$ satisfying $\|G(y_0)\| = 1$,
   $G'(y_0) = -I_V$, and $\|G''(\xi)\| \le K_2 B \eta$, optimal Banach Steffensen bounds attained
   with equality on $q$, domain-isomorphism and codomain-scale equivariance of ASIS, and semilocal
   convergence of ASIS to the unique Kantorovich root $x^*$ under the sharp Newton–Kantorovich
   threshold $a = K_2 B \eta \le 1 / 2$.
4. **Scalar, planar, and heterogeneous Banach benchmarks** (`§5.2` remark, `§6` Examples 1–3):
   Strang's planar quadratic steepest-descent zigzag contraction rate $((1 - b)/(1 + b))^2$ versus
   exact one-step adimensional convergence; Example 1 ($f_1(x) = e^{x - 1} - 1$, exact Kantorovich
   threshold $1 - \log((1 + \sqrt{3}) / 2)$, global convergence from $x_0 = 0$, and strict error
   ordering $|x_n^{\mathrm{ASIS}} - 1| < |x_n^{\mathrm{Newton}} - 1| < |x_n^{\mathrm{Steff}} - 1|$
   for all $n \ge 1$); Example 2 ($f_2(x) = e^{2x - 1} - 1 = f_1(2x)$, invariance of the
   adimensional form and error halving for Newton and ASIS versus breakdown of classic Steffensen);
   Example 3 (planar nonlinear optimization system on `EuclideanSpace ℝ (Fin 2)`, global
   convergence of Newton's method from $(0, 0)$ to $(1, -1)$, and loss of Jacobian symmetry under
   adimensionalization); and a non-degenerate nonlinear operator
   `heteroBanachOp : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)` between distinct Banach norms jointly
   instantiating the Banach Newton–Kantorovich and ASIS convergence theorems.

Minor statement and typographical discrepancies in `arXiv:2106.07603v1` (accompanied by compiling
counterexamples and amended statements) are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §§1–3, §4 Def. 4, §5 intro | `Papers/arxiv_2106_07603/ScaleInvariance.lean` | `HasQOrderAtLeast`, `HasROrderAtLeast`, `IsMajorizingSeq`, `IsMajorizingFun`, `HasAQOrderAtLeast`, `HasAROrderAtLeast`, `scalarDividedDiff`, `IsScaleEquivariantDelta.isScaleInvariantFactor_newtonFactor`, `logConvexityDeg`, `exists_hasQOrderAtLeast_two_logConvexityStep`, `exists_hasQOrderAtLeast_three_logConvexityStep`, `scalarAdimForm` |
| §3 quadratic, §4 `(12)`–`(15)`, §5.1 | `Papers/arxiv_2106_07603/MajorantSequences.lean` | `adimQuad`, `kantorovichQuad`, `sStar`, `sStarStar`, `newtonSeqA`, `newtonSeqD`, `newtonSeqA_pos_iff_summable`, `newtonSeqA_pos_iff`, `newtonSeq_invariant`, `hasSum_newtonSeqD`, `quadNewtonIter_le_quadSteffIter_le_sStar`, `tendsto_quadSteffIter`, `steffSeqA`–`steffSeqR`, `quadSteffIter_eq_steffSeqR`, `steffSeqD_succ_eq_rate` |
| §3 Thm. 2, §4 Thm. 3, §5.2 Def. 5 | `Papers/arxiv_2106_07603/BanachOperators.lean` | `IsInvertibleCLM`, `clmInv`, `isInvertibleCLM_of_norm_sub_lt`, `banachNewtonIter`, `newton_kantorovich_global`, `newton_kantorovich_local`, `newton_kantorovich_unique_ball`, `IsDividedDiff`, `integralDividedDiff`, `norm_integralDividedDiff_sub_le` |
| §5.2 Def. 6, §5.3 Thms. 6–7 | `Papers/arxiv_2106_07603/BanachASIS.lean` | `adimCoord`, `adimUncoord`, `adimInit`, `adimForm`, `norm_adimForm_adimInit`, `fderiv_adimForm_adimInit`, `norm_fderiv_fderiv_adimForm_le`, `banachSteffensenIter`, `steffensen_adim_bounds`, `steffensen_adim_bounds_optimal`, `asisIter`, `asisIter_equiv`, `asis_convergence`, `asis_unique_root_and_eq_newton_limit` |
| §6 Examples 1–2 | `Papers/arxiv_2106_07603/ScalarExamples.lean` | `example1Fun`, `example1KantThreshold`, `example1_kantorovich_le_half_iff`, `scalarAdimForm_example1Fun_zero`, `abs_scalarAsisIter_example1Fun_lt_newton`, `abs_scalarNewtonIter_example1Fun_lt_steffensen`, `example2Fun`, `scalarAsisIter_example2Fun_zero`, `one_half_lt_abs_scalarSteffensenIter_example2Fun_one_sub` |
| §5.2 remark, §6 Examples 1–3 & Banach witness | `Papers/arxiv_2106_07603/PlanarBenchmarks.lean` | `zigzagObj_zigzagSteepestIter_succ`, `adimForm_zigzagSys`, `asisIter_zigzagSys_one`, `example3Obj`, `example3Sys`, `tendsto_banachNewtonIter_example3Sys_zero`, `exists_fderiv_adimForm_example3Sys_not_symm`, `heteroBanachOp`, `heteroBanachOp_joint_asis_and_newton_witness` |
| Umbrella | `Papers/arxiv_2106_07603.lean` | Re-exports all six modules above |
