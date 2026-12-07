# Construction and Comparative Study of Euler Method with Adaptive IQ and IMQ-RBFs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Samala Rathan and Deepit Shah,
*Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, staged source `Adaptive-Euler.tex`;
no cached arXiv version metadata is recorded in the offline staged bundle).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero extra axioms. All declarations live strictly inside
`namespace Papers.arxiv_2105_05446`.

## Formalization Notes

The notes below record mathematical statement and formula discrepancies observed in the compiled TeX
source `Adaptive-Euler.tex` (`arXiv:2105.05446`; no cached
version tag is present in the staged source directory) during formalization. Each entry below
cites the exact compiled line/label, summarizes the discrepancy and amended formulation, and
points to a compiling Lean counterexample in
[ErrataCounterexamples.lean](Papers/arxiv_2105_05446/ErrataCounterexamples.lean) (inside `namespace Papers.arxiv_2105_05446`)
satisfying all standing assumptions of Section 3 ($u \in C^\infty[a, b]$, $f \in C^\infty$, exact
IVP solution, valid step size and Lipschitz constant).

---

### 1. IMQ-RBF Euler local truncation error expansion (Eq. (3.5), line 242) and propagated $O(h^3)$ / $O(h^4)$ formulas (lines 254–289)

- **Source location**: Section 3.1, Eq. (3.5) (line 242) and
  downstream displays on lines 254, 256–257, 262, 269, 272, 276, 279, 284, and 289.
- **Note**:
  1. Line 242 prints the $h^2$ term as $h^2 (u_n''' / 6 + u_n' \varepsilon_n^2 / 2)$ and the
     $h^4$ term as $h^4 (u_n^{(5)} / 120 - 3 u_n' \varepsilon_n^4 / 8)$. Expanding
     $\tau_n = (u(t_n + h) - (\sqrt{1 + \varepsilon_n^2 h^2}\,h u_n' + u_n / \sqrt{1 + \varepsilon_n^2 h^2})) / h$
     gives $-u_n' \varepsilon_n^2 / 2$ in the $h^2$ coefficient and $+u_n' \varepsilon_n^4 / 8$
     in the $h^4$ coefficient.
  2. Carrying $+u_n' \varepsilon_n^2 / 2$ forward turns $u_n - h u_n'$ into $u_n + h u_n'$ in the
     $O(h^3)$ parameter (lines 256–257, 262) and in the $O(h^4)$ quadratic roots (lines 272, 276,
     279, 284).
  3. Line 289 retains an uncancelled factor of $h^2$ in the denominator (`9 h^2 u_n` instead of
     `9 u_n`) inside the limit expression for $\lim_{h \to 0} h^2 \varepsilon_n^{2-}$.
- **Counterexamples** ([ErrataCounterexamples.lean](Papers/arxiv_2105_05446/ErrataCounterexamples.lean), on $u' = u$ over $[0, 1]$, $u(0) = 1$,
  $u(t) = e^t$):
  - `Papers.arxiv_2105_05446.erratum_imq_trunc_taylor_line242`: $(\tau_{\mathrm{IMQ}} -
    \mathrm{imqPaperTruncTaylorMain}) / h^2 \to -1 \ne 0$, giving a counterexample to $O(h^3)$ remainder.
  - `Papers.arxiv_2105_05446.erratum_imq_optParam3_line256`: substituting `imqPaperOptParam3` yields
    $\tau_{\mathrm{IMQ}} / h^2 \to 1 \ne 0$, failing $O(h^3)$.
  - `Papers.arxiv_2105_05446.erratum_imq_epsSqPlus_line276`: substituting `imqPaperEpsSqPlus` yields
    $\tau_{\mathrm{IMQ}} / h^2 \to 1 \ne 0$, failing $O(h^3)$ and $O(h^4)$.
  - `Papers.arxiv_2105_05446.erratum_imq_epsSqMinus_denom_line289`: the line 289 RHS diverges to
    $+\infty$ as $h \to 0^+$ instead of converging to $4 / 3$.
- **Amended statements** ([ImqConsistency.lean](Papers/arxiv_2105_05446/ImqConsistency.lean),
  [ImqOptimalConsistency.lean](Papers/arxiv_2105_05446/ImqOptimalConsistency.lean)):
  `Papers.arxiv_2105_05446.imqTruncTaylorMain`,
  `Papers.arxiv_2105_05446.abs_imqLocalTruncError_sub_taylorMain_le`,
  `Papers.arxiv_2105_05446.imqOptParam3`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_opt3_isBigO`,
  `Papers.arxiv_2105_05446.imqEpsSqPlus`, `Papers.arxiv_2105_05446.imqEpsSqMinus`, and
  `Papers.arxiv_2105_05446.imqLocalTruncError_opt4_pos_isBigO` / `_neg_isBigO`.

---

### 2. Modified IMQ-RBF Euler local truncation error (line 316)

- **Source location**: Section 3.1, unnumbered display after
  Eq. (3.16) (line 316).
- **Note**: The source prints the $h^2$ term as $(u_n'' \varepsilon_n^2 / 2 + u_n''' / 6) h^2$,
  whereas expanding $(1 - \varepsilon_n^2 h^2 / 2)((1 + \varepsilon_n^2 h^2) h u_n' + u_n)$ yields
  $(u_n''' / 6 - u_n' \varepsilon_n^2 / 2) h^2$.
- **Counterexample** ([ErrataCounterexamples.lean](Papers/arxiv_2105_05446/ErrataCounterexamples.lean)):
  `Papers.arxiv_2105_05446.erratum_modImq_trunc_line316`
  on $u' = 1$ over $[0, 1]$, $u(0) = 1$ ($u(t) = t + 1$), where the printed $h^2$ coefficient is
  $0$ at $\varepsilon^2 = 1$ while $(\tau_{\mathrm{modIMQ}} - \mathrm{modImqPaperTruncTaylorMain}) / h^2 \to -1 / 2 \ne 0$.
- **Amended statement** ([TableOneAndModifiedConsistency.lean](Papers/arxiv_2105_05446/TableOneAndModifiedConsistency.lean)):
  `Papers.arxiv_2105_05446.modImqTruncTaylorMain` and
  `Papers.arxiv_2105_05446.abs_modImqLocalTruncError_sub_taylorMain_le`.

---

### 3. Modified IMQ-RBF backward-difference update (line 329)

- **Source location**: Section 3.1, line 329.
- **Note**: Substituting $\varepsilon_n^2 = -(f_n - f_{n-1}) / (h u_n)$ (line 325) into
  Eq. (3.16) (line 310) yields
  $(1 + h(f_n - f_{n-1}) / (2 u_n))((1 - h(f_n - f_{n-1}) / u_n) h f_n + u_n)$. Line 329 instead
  prints $((1 - h^2 (f_n - f_{n-1}) / u_n) f_n + u_n)$, omitting the step-size factor $h$
  multiplying $f_n$ and inserting an extra $h$ inside the inner parenthesis.
- **Counterexample** ([ErrataCounterexamples.lean](Papers/arxiv_2105_05446/ErrataCounterexamples.lean)):
  `Papers.arxiv_2105_05446.erratum_modImq_fd_step_line329`
  on $u' = 1$ over $[0, 1]$, $u(0) = 1$ ($u(t) = t + 1$), where the printed step evaluates to
  $2$ for every $h$ and $\lvert u(h) - 2 \rvert \to 1 \ne 0$ as $h \to 0$.
- **Amended statement** ([AdaptiveParametersAndRollouts.lean](Papers/arxiv_2105_05446/AdaptiveParametersAndRollouts.lean),
  [TableOneAndModifiedConsistency.lean](Papers/arxiv_2105_05446/TableOneAndModifiedConsistency.lean)):
  `Papers.arxiv_2105_05446.modImqFdStep`, `Papers.arxiv_2105_05446.modImqFdStep_eq`, and
  `Papers.arxiv_2105_05446.modImqFdStep_localTruncError_isBigO`.

---

### 4. IQ-RBF Euler local truncation error, $O(h^3)$ parameter, limit, and C1 reference (lines 365, 376, 380, 431)

- **Source location**: Section 3.2, lines 365, 376, 380, and 431.
- **Discrepancies**:
  1. **Line 365**: Prints $h^4 (u_n^{(5)} / 120 - 3 u_n' \varepsilon_n^4 / 2)$. Because
     $(1 + \varepsilon_n^2 h^2)$ cancels from the $f_n$ term in Eq. (3.25), the true $h^4$
     coefficient is $u_n^{(5)} / 120$ with no $\varepsilon_n^4$ term.
  2. **Line 376**: Prints the $O(h^3)$ denominator as $u_n - h u_n'' / 2$ instead of
     $u_n - h u_n' / 2$.
  3. **Line 380**: Evaluates $\lim_{h \to 0} \varepsilon_n^2 = -u_n'' / (2 u_n)$ via the
     copy-pasted IMQ expression $-(3 u_n'' + h u_n''') / (3(u_n + h u_n'))$ (whose limit is
     $-u_n'' / u_n$ rather than $-u_n'' / (2 u_n)$).
  4. **Line 431**: States that condition C1 in Eq. (3.20) is the same for IQ-RBF, whereas
     Eq. (3.20) uses $-u_n'' / u_n$ rather than the IQ $O(h^2)$ value $-u_n'' / (2 u_n)$
     (compare lines 372, 421, and Eq. (3.41)).
- **Counterexamples** ([ErrataCounterexamples.lean](Papers/arxiv_2105_05446/ErrataCounterexamples.lean)):
  - `Papers.arxiv_2105_05446.erratum_iq_trunc_line365` (on $u' = 1, u(0) = 1$): true $O(h^5)$ remainder
    quotient tends to $0$, whereas subtracting the printed line 365 formula leaves quotient
    $\to 3 / 2 \ne 0$.
  - `Papers.arxiv_2105_05446.erratum_iq_optParam3_line376` (on $u' = u - t + 1, u(0) = 1$,
    $u(t) = e^t + t$): substituting line 376's formula gives $\tau_{\mathrm{IQ}} / h^2 \to 1 / 4 \ne 0$.
  - `Papers.arxiv_2105_05446.erratum_iq_optParam3_limit_line380` (on $u' = u, u(0) = 1$): line 380's
    quotient tends to $-1 \ne -1 / 2$.
  - `Papers.arxiv_2105_05446.erratum_iq_C1_ref_line431` (on $u' = u, u(0) = 1$): using
    `imqParamC1 1 1 = -1` in `iqEulerStep` gives $\tau_{\mathrm{IQ}} / h \to -1 / 2 \ne 0$.
- **Amended statements** ([AdaptiveParametersAndRollouts.lean](Papers/arxiv_2105_05446/AdaptiveParametersAndRollouts.lean),
  [IqConsistency.lean](Papers/arxiv_2105_05446/IqConsistency.lean), [IqOptimalConsistency.lean](Papers/arxiv_2105_05446/IqOptimalConsistency.lean)):
  `Papers.arxiv_2105_05446.iqTruncTaylorMain`,
  `Papers.arxiv_2105_05446.abs_iqLocalTruncError_sub_taylorMain_le`,
  `Papers.arxiv_2105_05446.iqOptParam3`,
  `Papers.arxiv_2105_05446.tendsto_iqOptParam3_zero`,
  `Papers.arxiv_2105_05446.iqLocalTruncError_opt3_isBigO`,
  and `Papers.arxiv_2105_05446.iqParamC1`.

---

### 5. Section 4 inductive global error bounds and unshifted exponential bound (lines 485, 494, 533–534, 539)

- **Source location**: Sections 4.1 (lines 485, 494) and 4.2 (lines 533–534, 539).
- **Discrepancies**:
  1. **Lines 485 and 534 (`^{n-j}` on numerator factors)**: The sum term prints an extraneous
     exponent `^{n-j}` on the numerator factors $(1 + h (1 + \varepsilon_m^2 h^2) L_f)^{n-j}$
     (line 485) and $(2 + h (1 + \varepsilon_m^2 h^2)(2 + \varepsilon_m^2 h^2) L_f)^{n-j}$
     (line 534) inside $\prod_{m=j}^{n-1}$ (and writes $+ h \lvert \tau_{n-1} \rvert$,
     implicitly assuming $n \ge 1$). Because those numerator factors satisfy $\ge 1$ when
     $h \ge 0$, $L_f \ge 0$, and $1 + \varepsilon_m^2 h^2 > 0$, the literal unparenthesized
     inductive inequalities on lines 485 and 534 (with line 533's index fixed) remain true as
     looser upper bounds for $n \ge 1$, **but** their $j = 1$ summand grows super-exponentially as
     $N \to \infty$ and strictly exceeds $e^{L_f T} T \|\tau\|_\infty$, breaking the Section 4
     deduction to lines 494 and 539 unless `^{n-j}` is omitted.
  2. **Line 533 ($\varepsilon_n^2$ vs. $\varepsilon_j^2$)**: The first product prints
     $\varepsilon_n^2$ instead of the summation/product index $\varepsilon_j^2$ inside
     $\prod_{j=0}^{n-1}$.
  3. **Lines 494 and 539 (unshifted exponential bound)**: The literal bound
     $E_n \le e^{L_f T} T \|\tau\|_\infty$ holds when $\varepsilon_j^2 \ge 0$ and
     $h L_f (1 + \varepsilon_j^2 h^2) \le 1$ (IMQ) or $\le 2$ (IQ). For negative
     $\varepsilon_j^2$ (as produced by C1/C2 on $u' = -u^2$ or $u' = u + 2$), amplification
     factors exceed $1 + h L_f$ by $O(M h^2)$, so $E_N$ strictly exceeds
     $e^{L_f T} T \|\tau\|_\infty$ both at fixed $h > 0$ and along $h = 1 / N \to 0^+$ for
     every $N \ge 2$, while holding with the $O(M h)$-shifted rate $\Lambda = L_f + O(h) \to L_f$
     (asymptotically up to $1 + O(M h)$ as $h \to 0^+$).
- **Counterexamples** ([ErrataCounterexamples.lean](Papers/arxiv_2105_05446/ErrataCounterexamples.lean)):
  - `Papers.arxiv_2105_05446.erratum_imq_prod_pow_exceeds_exp_line485`: on $u' = u$ ($L_f = 1$,
    $T = 1$, $\varepsilon^2 = 0$, $\tau \equiv 1$), literal `imqPaperProdBound` exceeds
    $e^{1 \cdot 1} \cdot 1 \cdot 1$ already at $N = 5$ ($h = 1 / 5$) and diverges to $+\infty$ as
    $N \to \infty$.
  - `Papers.arxiv_2105_05446.erratum_iq_prod_pow_exceeds_exp_line534`: on $u' = 0$ ($L_f = 0$,
    $T = 1$, $\varepsilon^2 = 0$, $\tau \equiv 1$), literal `iqPaperProdBound = 2 > 1` already at
    $N = 3$ ($h = 1 / 3$) and diverges to $+\infty$ as $N \to \infty$.
  - `Papers.arxiv_2105_05446.erratum_iq_index_line533`: on $u' = 0$ ($L_f = 0$, $h = 1$,
    $n = 2$, $E_0 = 1$, $\varepsilon_j^2 = j^2$, $\tau \equiv 0$), literal
    `iqPaperProdBound = 1 / 25 < 1 / 2 = |0 - u 2|`.
  - `Papers.arxiv_2105_05446.erratum_fixed_step_neg_eps_bound_lines494_539` ($h = 1 / 2$,
    $n = 2$) and `Papers.arxiv_2105_05446.erratum_neg_eps_exp_bound_all_steps_lines494_539`
    (on $u' = 0$, $u \equiv 1$, $T = 1$, $\varepsilon^2 = -1$): genuine `paramEulerSeq` rollouts
    strictly exceed $e^{0 \cdot 1} \cdot 1 \cdot \|\tau\|_\infty$ for both IMQ and IQ at every
    $N \ge 2$ ($h = 1 / N \to 0^+$).
- **Amended statements** ([DiscreteGronwall.lean](Papers/arxiv_2105_05446/DiscreteGronwall.lean),
  [RbfConvergence.lean](Papers/arxiv_2105_05446/RbfConvergence.lean)):
  `Papers.arxiv_2105_05446.discreteGronwall_prod_le`,
  `Papers.arxiv_2105_05446.imq_global_error_prod_le`,
  `Papers.arxiv_2105_05446.iq_global_error_prod_le`,
  `Papers.arxiv_2105_05446.imq_global_error_le_exp_of_nonneg`,
  `Papers.arxiv_2105_05446.iq_global_error_le_exp_of_nonneg`,
  `Papers.arxiv_2105_05446.imq_global_error_le_exp_of_bound`,
  `Papers.arxiv_2105_05446.iq_global_error_le_exp_of_bound`,
  `Papers.arxiv_2105_05446.tendsto_imq_global_error_zero`, and
  `Papers.arxiv_2105_05446.tendsto_iq_global_error_zero`.

---

### 6. Figure 1 linear stability regions vs. un-truncated / modified Dahlquist amplification factors (lines 543–549)

- **Source location**: Section 4 (lines 543–549, Figure 1 `Stability.eps`).
- **Note**: `Adaptive-Euler.tex` omits explicit amplification formulas for Figure 1 (`Stability.eps`). The plotted curves match the degree-$3$ Taylor-truncated polynomials `imqStabilityPoly` ($1 + z + z^2 / 2 - z^3 / 2$) and `iqStabilityPoly` ($1 + z + z^2 / 2 - z^3 / 4$) restricted to $\mathrm{Re}\,z \le 0$ (matching real crossings at $-1$ and $1 - \sqrt{5} \approx -1.236$ and imaginary reaches $\approx 1.06$ and $\approx 1.23$, while omitting detached positive-real stability lobes witnessed at $z = 2$ and $z = 7/2$). In contrast, applying the un-truncated schemes (`imqEulerStep`, `iqEulerStep`) and degree-$5$/$7$ modified schemes (`modImqEulerStep`, `modIqEulerStep`) to $u' = \lambda u$ with C1 parameters $\varepsilon^2 = -\lambda^2$ and $\varepsilon^2 = -\lambda^2 / 2$ retains $O(z^4)$ / $O(z^5)$ terms, yielding strictly smaller nonpositive real stability sets in the nonsingular RBF regime ($1 + \varepsilon^2 h^2 > 0$, and $[-2, 0]$ for `modIqDahlquistPoly`)—for example $-3/4$ and $-1$ already lie outside the un-truncated IMQ and IQ stability sets, respectively.
- **Formalized results** ([LinearStability.lean](Papers/arxiv_2105_05446/LinearStability.lean)):
  `Papers.arxiv_2105_05446.imqDahlquistAmpReal`,
  `Papers.arxiv_2105_05446.modImqDahlquistPoly`,
  `Papers.arxiv_2105_05446.iqDahlquistAmp`,
  `Papers.arxiv_2105_05446.modIqDahlquistPoly`,
  `Papers.arxiv_2105_05446.imqDahlquistAmpReal_nonpos_stability_ssubset`,
  `Papers.arxiv_2105_05446.modImqDahlquistPoly_nonpos_stability_ssubset`,
  `Papers.arxiv_2105_05446.iqDahlquistAmp_nonpos_stability_ssubset`,
  `Papers.arxiv_2105_05446.modIqDahlquistPoly_nonpos_stability_ssubset`,
  `Papers.arxiv_2105_05446.pos_mem_stabilityRegion_imq`, and
  `Papers.arxiv_2105_05446.pos_mem_stabilityRegion_iq`.

---

### 7. Self-adaptive finite-difference $O(h^2)$ convergence (Sections 4–5) and Example 4 convergence order (line 878, Tables 5–7)

- **Source location**: Section 4, Section 5, line 878, and Tables 1–7.
- **Note**:
  1. For smooth non-vanishing IVPs ($\lvert u(t) \rvert \ge \delta > 0$, Examples 1–3), both the exact-solution C1-schedule rollouts (`paramEulerSeq`) and the closed-loop self-adaptive finite-difference rollouts (`adaptiveRbfSeq` with `imqFdParam` / `iqFdParam`) converge globally at rate $O(h^2)$ for any initial shape parameter $\varepsilon_0$.
  2. For Example 4 (Eq. (5.4), $u' = u + 2$ on $[0, 1]$, $u(0) = -1$, sign change $u(\ln 2) = 0$), line 878 (discussing Figure 4) informally remarks that C1 ($L = 0$), C2 ($L = 1/h$), and C3 ($L = 1/\sqrt{h}$) with $p = 1$ yield "overall second order convergence", whereas Section 1 (line 88) states that C2 regularization guarantees "at least first-order" convergence and Tables 5–7 report empirical orders around $0.85$–$1.8$ ($\approx 1.5$ in Table 7). Under $\lvert L(h) \rvert h \le C_L$, $\lvert \varepsilon^2 h^2 \rvert = O(h)$ near $u(\ln 2) = 0$, so the rigorous global bound proved is $O(h)$, yielding convergence to $0$ as $N \to \infty$ for all three cases.
- **Formalized results** ([GlobalConvergence.lean](Papers/arxiv_2105_05446/GlobalConvergence.lean),
  [NumericalExamples1To3.lean](Papers/arxiv_2105_05446/NumericalExamples1To3.lean),
  [Example4Convergence.lean](Papers/arxiv_2105_05446/Example4Convergence.lean)):
  `Papers.arxiv_2105_05446.imq_fd_local_lipschitz_global_error_le`,
  `Papers.arxiv_2105_05446.iq_fd_local_lipschitz_global_error_le`,
  `Papers.arxiv_2105_05446.imq_fd_tendsto_zero`,
  `Papers.arxiv_2105_05446.iq_fd_tendsto_zero`,
  `Papers.arxiv_2105_05446.ex1_imq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex1_iq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex2_imq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex2_iq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex3_imq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex3_iq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.ex4_imq_global_error_le_of_C2`,
  `Papers.arxiv_2105_05446.ex4_iq_global_error_le_of_C2`, and
  `Papers.arxiv_2105_05446.ex4_C2_cases_global_error_tendsto_zero`.

## Source & Attribution

- **Title**: *Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
- **Author(s)**: Samala Rathan, Deepit Shah
- **Copyright**: Copyright © 2021 Samala Rathan, Deepit Shah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05446 (`arXiv:2105.05446v1`); DOI: https://doi.org/10.1007/s40819-022-01423-0; Springer *International Journal of Applied and Computational Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered in full**:
  - Section 2: general $(N + 1)$-point 1D RBF collocation system, symmetric
    $2 \times 2$ unique solvability, closed-form two-point Inverse Multi-Quadratic (IMQ) and
    Inverse Quadratic (IQ) interpolants, nodal derivatives, and $\varepsilon \to 0$
    forward-difference limits.
  - Section 3: IVP and uniform-grid setup, IMQ-RBF and IQ-RBF Euler
    schemes bridged directly to the Section 2 interpolant derivatives, Taylor-approximated
    modified schemes, Table 1 schemes and consistency orders (classical Euler $O(h)$, MQ/Gaussian/
    IMQ/IQ and backward-difference $O(h^2)$), regularization conditions C1/C2, exact $O(h^5)$ /
    $O(h^3)$ local truncation error expansions, and optimal shape parameters for $O(h^2)$,
    $O(h^3)$, and $O(h^4)$ consistency (including the $u > 0$ vs. $u < 0$
    consistency/inconsistency dichotomy).
  - Section 4: discrete Grönwall and inductive error recursions for
    IMQ-RBF and IQ-RBF Euler, exponential convergence bounds (both the literal $e^{L_f T}$
    case for $\varepsilon_j^2 \ge 0$ and the general bounded-$\varepsilon_j^2$ asymptotic bound),
    and linear stability regions (Euler unit disk, IMQ and IQ cubic amplification polynomials,
    non-$A$-stability, boundedness, exact nonpositive real stability intervals
    $[-1, 0] \subset [1 - \sqrt{5}, 0] \subset [-2, 0]$, strict separation from un-truncated /
    modified Dahlquist amplification sets, positive-real lobes, and imaginary-reach witnesses).
  - Section 5: end-to-end $O(h^2)$ global convergence theorems (for both exact C1
    schedules and self-adaptive finite-difference `adaptiveRbfSeq` rollouts, including tubular
    local-Lipschitz convergence for nonlinear ODEs), exact IVP verifications and convergence proofs
    for Examples 1–4, stiffness witnesses for Example 3, and sign-change blow-up plus C2 convergence
    ($p = 1$, $L \in \{0, 1/h, 1/\sqrt{h}\}$) for Example 4.
- **Not reproduced**: Raw floating-point numerical tables (Tables 1–7) and rendered plots
  (Figures 2–4) are analyzed mathematically rather than recomputed in IEEE-754 floating point;
  Figure 1 is formalized analytically via stability polynomials, un-truncated / modified
  Dahlquist amplification factors, and region witnesses.

## Module Map

| Source section | Lean module | Key contents |
|:--- |:--- |:--- |
| Section 2 | [RBFInterpolation.lean](Papers/arxiv_2105_05446/RBFInterpolation.lean) | `rbfMatrix`, `rbfInterpolant`, `isInterpolant_iff_mulVec`, symmetric $2 \times 2$ solvability & nodal derivative |
| Section 2.1 | [ImqRbfInterpolation.lean](Papers/arxiv_2105_05446/ImqRbfInterpolation.lean) | `imqPhi`, `imqTwoPointLambda0`, `imqTwoPointLambda1`, `imqTwoPointDeriv`, $\varepsilon \to 0$ limit |
| Section 2.2 | [IqRbfInterpolation.lean](Papers/arxiv_2105_05446/IqRbfInterpolation.lean) | `iqPhi`, `iqTwoPointLambda0`, `iqTwoPointLambda1`, `iqTwoPointDeriv`, $\varepsilon \to 0$ limit |
| Section 3 (Eqs. (3.1)–(3.16), (3.24)–(3.35)) | [AdaptiveEulerSchemes.lean](Papers/arxiv_2105_05446/AdaptiveEulerSchemes.lean) | `uniformGrid`, `IsIvpSolutionOn`, `eulerNonautoStep`, `imqEulerStep`, `modImqEulerStep`, `iqEulerStep`, `modIqEulerStep`, `mqEulerStep`, `gaussianEulerStep`, Section 2-to-3 bridges |
| Section 3 (Eqs. (3.20)–(3.22), (3.41), Table 1) | [AdaptiveParametersAndRollouts.lean](Papers/arxiv_2105_05446/AdaptiveParametersAndRollouts.lean) | `imqParamC1`, `iqParamC1`, `imqFdParam`, `iqFdParam`, `imqParamC2`, `iqParamC2`, `modImqFdStep`, `modIqFdStep`, `paramEulerSeq`, `adaptiveRbfSeq` |
| Section 3 | [LocalTruncationErrors.lean](Papers/arxiv_2105_05446/LocalTruncationErrors.lean) | `eulerLocalTruncError`, `imqLocalTruncError`, `modImqLocalTruncError`, `iqLocalTruncError`, `modIqLocalTruncError`, `mqLocalTruncError`, `gaussianLocalTruncError`, `localTruncationDefect` bridges |
| Section 3.1 (Eqs. (3.3)–(3.5)) | [ImqConsistency.lean](Papers/arxiv_2105_05446/ImqConsistency.lean) | `imqTruncTaylorMain`, uniform $O(h^5)$ remainder, IMQ $O(h)$ consistency |
| Section 3.1 & Table 1 | [TableOneAndModifiedConsistency.lean](Papers/arxiv_2105_05446/TableOneAndModifiedConsistency.lean) | Classical Euler $O(h)$, `modImqTruncTaylorMain` $O(h^3)$/$O(h^2)$, MQ & Gaussian $O(h^2)$, IMQ/MQ/Gaussian FD $O(h^2)$ consistency |
| Section 3.1 (Eqs. (3.6)–(3.9)) | [ImqOptimalConsistency.lean](Papers/arxiv_2105_05446/ImqOptimalConsistency.lean) | IMQ $O(h^2)$/`imqParamC1`, `imqOptParam3` $O(h^3)$, `imqEpsSqPlus`/`imqEpsSqMinus` $O(h^4)$ dichotomy |
| Section 3.2 (Eqs. (3.24)–(3.25)) | [IqConsistency.lean](Papers/arxiv_2105_05446/IqConsistency.lean) | `iqTruncTaylorMain`, $O(h^5)$ remainder, IQ $O(h)$ consistency, `modIqTruncTaylorMain` $O(h^3)$ remainder |
| Section 3.2 & Table 1 | [IqOptimalConsistency.lean](Papers/arxiv_2105_05446/IqOptimalConsistency.lean) | IQ/modified IQ $O(h^2)$, `iqOptParam3` $O(h^3)$, `iqEpsSqPlus`/`iqEpsSqMinus` $O(h^4)$ dichotomy, IQ/modified IQ FD $O(h^2)$ consistency |
| Section 4 | [DiscreteGronwall.lean](Papers/arxiv_2105_05446/DiscreteGronwall.lean) | `discreteGronwall_prod_le`, `gronwallEnvelope` bounds, `discreteGronwall_le_exp` |
| Section 4.1–4.2 | [RbfConvergence.lean](Papers/arxiv_2105_05446/RbfConvergence.lean) | `imqAmpFactor`, `iqAmpFactor`, inductive & exponential global error bounds, $h \to 0^+$ convergence |
| Figure 1 & Table 1 | [LinearStability.lean](Papers/arxiv_2105_05446/LinearStability.lean) | `eulerStabilityPoly`, `imqStabilityPoly`, `iqStabilityPoly`, `imqDahlquistAmpReal`, `modImqDahlquistPoly`, `iqDahlquistAmp`, `modIqDahlquistPoly`, Dahlquist derivations, stability intervals & imaginary reach |
| Sections 3–5 bridge | [GlobalConvergence.lean](Papers/arxiv_2105_05446/GlobalConvergence.lean) | `imq_opt2_global_error_le`, `iq_opt2_global_error_le`, `imq_fd_local_lipschitz_global_error_le`, `iq_fd_local_lipschitz_global_error_le`, tubular local-Lipschitz $O(h^2)$ convergence |
| Section 5 (Eqs. (5.1)–(5.3)) | [NumericalExamples1To3.lean](Papers/arxiv_2105_05446/NumericalExamples1To3.lean) | `ex1Sol`, `ex2Rhs`, `ex2Sol`, `ex3Sol`, IVP proofs, stiffness witnesses, C1 & FD $O(h^2)$ convergence |
| Section 5 (Eq. (5.4)) | [Example4SignChange.lean](Papers/arxiv_2105_05446/Example4SignChange.lean) | `ex4Sol`, sign change at $\ln 2$, C1 blow-up, C2 parameter $O(h)$ bounds |
| Section 5 (Eq. (5.4), Tables 5–7) | [Example4Convergence.lean](Papers/arxiv_2105_05446/Example4Convergence.lean) | Example 4 C2 rollout & convergence (`p = 1`, $L \in \{0, 1/h, 1/\sqrt{h}\}$) |
| Sections 3–4 statement notes | [ErrataCounterexamples.lean](Papers/arxiv_2105_05446/ErrataCounterexamples.lean) | Compiling $C^\infty$-IVP counterexamples for the compiled-TeX discrepancies in `## Formalization Notes` |

## Verification

- Package directory: [Papers/arxiv_2105_05446/](Papers/arxiv_2105_05446/) (19 standalone modules built via `lake build`).
- Every declaration across all 19 modules depends exclusively on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- Statement and formula discrepancies encountered during formalization are cataloged with
  amended theorems and compiling counterexamples in `## Formalization Notes`.
