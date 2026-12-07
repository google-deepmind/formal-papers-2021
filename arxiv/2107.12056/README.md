# Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions (`arxiv-2107.12056`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> **Yan Guo, Mahir Hadžić, Juhi Jang, and Matthew Schrecker**,  
> *Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions*,  
> `arXiv:2107.12056v1` (published in *Archive for Rational Mechanics and Analysis*, 2022, DOI: [`10.1007/s00205-022-01827-8`](https://doi.org/10.1007/s00205-022-01827-8)).

---

## Overview & Main Result

For every polytropic adiabatic index $\gamma \in (1, \frac{4}{3})$, the radially symmetric
three-dimensional compressible Euler–Poisson system admits self-similar gravitational collapse
profiles $(\rho(y), \omega(y))$ solving the non-autonomous singular ODE system (1.13):
$$
\rho' = \frac{y\rho\,h(\rho, \omega)}{\gamma \rho^{\gamma - 1} - y^2\omega^2}, \qquad
\omega' = \frac{4 - 3\gamma - 3\omega}{y} - \frac{y\omega\,h(\rho, \omega)}{\gamma \rho^{\gamma - 1} - y^2\omega^2},
$$
where $h(\rho, \omega) = 2\omega^2 + (\gamma - 1)\omega - \frac{4\pi}{4 - 3\gamma}\rho\omega +
(\gamma - 1)(2 - \gamma)$ and the physical rescaled radial velocity is $u(y) = y(\omega(y) - (2 - \gamma))$.

The main theorem is formalized in [`Papers.arxiv_2107_12056.main_theorem_yahil_existence`](Papers/arxiv_2107_12056/MainTheorem.lean)
(Theorem 1.3 in `arXiv:2107.12056v1`), constructing explicit global profiles
[`yahilRho`](Papers/arxiv_2107_12056/MainTheorem.lean) and [`yahilOmega`](Papers/arxiv_2107_12056/MainTheorem.lean) on $[0, \infty)$ that are:
1. **Globally smooth and real-analytic**: $C^\infty$ on $[0, \infty)$, real-analytic on $(0, \infty)$
   including across the unique sonic point $\bar y_*(\gamma) \in (y_f(\gamma), y_F(\gamma))$, and
   even real-analytic across the scaling origin $y = 0$.
2. **Yahil-type solutions (Definition 1.2)**: solve the cleared-denominator system on $[0, \infty)$
   and the non-sonic ODE system on $(0, \infty) \setminus \{\bar y_*(\gamma)\}$, with unique sonic
   point $\bar y_*(\gamma) > 0$, strictly positive density $\rho(y) > 0$ on $[0, \infty)$, and
   strictly negative infall velocity $u(y) < 0$ on $(0, \infty)$.
3. **Boundary and asymptotic conditions (1.14)–(1.15)**: satisfy $\rho(0) >
   \frac{1}{6\pi} > 0$, $\omega(0) = \frac{4 - 3\gamma}{3}$, and far-field power-law decay
   $\lim_{y \to \infty} y^{2/(2-\gamma)}\rho(y) = k_2 > 0$ and $\lim_{y \to \infty} \omega(y) = 2 - \gamma$.
4. **Physical bounds and strict global monotonicity (1.16)–(1.17)**:
   satisfy $-\frac{2}{3} y < u(y) < 0$, $\rho'(y) < 0$, and $\omega'(y) > 0$ for all $y \in (0, \infty)$.

A concrete non-vacuity witness at $\gamma = \frac{7}{6}$ is verified in
[`Papers.arxiv_2107_12056.witness_mainTheorem`](Papers/arxiv_2107_12056/MainTheorem.lean).

---

## Formalization Notes

Nine minor, local algebraic or analytic discrepancies in `arXiv:2107.12056v1` were identified
during formalization. Each is local and repairable: the literal printed statement or formula is
refuted by a machine-checked counterexample under standard Lean axioms retaining the paper's
standing hypotheses, and the sharp repaired statement is proved and used throughout the
formalization.

1. **Sign slip in higher-order sonic recursion terms $\mathcal{F}_N^I, \mathcal{G}_N^I$
   (Lemma 2.6, `arXiv:2107.12056v1`)**: When
   factoring $-\rho_1$ (resp. $-\omega_1$) in the expansion of $\mathcal{F}_N^I$ (and
   $\mathcal{G}_N^I$), the printed formulas write $-(\omega^2)_{N-2}$ instead of $+(\omega^2)_{N-2}$,
   introducing a residual discrepancy $2\rho_1(\omega^2)_{N-2}$ (nonzero at $N = 2$ for
   $\gamma = 7/6$, $y_* = y_F(7/6)$) and breaking equivalence with Lemma 2.3.
   - Counterexample: `Papers.arxiv_2107_12056.lemN_printed_sign_counterexample`
     ([`SonicRecursion.lean`](Papers/arxiv_2107_12056/SonicRecursion.lean)).
   - Sharp repair: `Papers.arxiv_2107_12056.sonicRecFI`, `sonicRecF`, `sonicRecG`, and
     `epCoeffEq_iff_sonicMatrixA_mulVec` ([`SonicRecursion.lean`](Papers/arxiv_2107_12056/SonicRecursion.lean)).

2. **Missing $y_*^2$ factor and printed coefficient errors in $\det \mathcal{A}_N$
   (Lemma 2.7, Proposition 2.10(i), `arXiv:2107.12056v1`)**: The exact determinant satisfies $\det \mathcal{A}_N =
   y_*^2 (T_2 N^2 + T_1 N)$ with identically vanishing constant term, whereas the printed formulas
   for $A_2, A_1, A_0$ omit the $y_*^2$ scaling and contain algebraic errors in $A_2, A_1, A_0$
   (at $\gamma = 7/6$, $y_* = y_f(7/6)$, $(R_1, W_1) = (-12/5, 0)$, the printed constant term is
   $-5975/648 \ne 0$, and both $\sum_{j=0}^2 A_j N^j$ and $y_*^2 \sum_{j=0}^2 A_j N^j$ disagree
   with $\det \mathcal{A}_N$ at $N \in \{0, 2\}$).
   - Counterexample: `Papers.arxiv_2107_12056.counterexample_printedDetAN`
     ([`ErrataCounterexamples.lean`](Papers/arxiv_2107_12056/ErrataCounterexamples.lean)).
   - Sharp repair: `Papers.arxiv_2107_12056.sonicDetT2`, `sonicDetT1`, `det_sonicMatrixA`,
     `sonicDet_branch1_pos`, and `det_sonicMatrixA_lph_pos`
     ([`BranchBounds.lean`](Papers/arxiv_2107_12056/BranchBounds.lean)).

3. **Misprinted linear $\omega_0$ coefficient in branch discriminant $s(\omega_0)$
   (Lemma 2.8, Section 2.3 vs. Appendix C.1, `arXiv:2107.12056v1`)**: Section 2.3 writes
   the linear $\omega_0$ coefficient of $s(\omega_0)$ as $(\gamma - 1)(\gamma^2 - 5\gamma + 5) +
   \gamma^2 + 6\gamma - 3 = \gamma^3 - 5\gamma^2 + 16\gamma - 8$ rather than the exact discriminant
   coefficient $57 - 114\gamma + 73\gamma^2 - 12\gamma^3$ used in Appendix C.1. At
   $\gamma = 7/6$ and $y_* = y_F(7/6)$ ($\omega_0 = 1/6$), the Section 2.3 polynomial evaluates to
   $301/1296 > 0$ rather than the true discriminant $1/24$, so the resulting branch pair fails to
   annul the first-order quadratics `sonicRQuad` and `sonicRho1Quad`.
   - Counterexample: `Papers.arxiv_2107_12056.counterexample_printedSonicBranchDisc`
     ([`ErrataCounterexamples.lean`](Papers/arxiv_2107_12056/ErrataCounterexamples.lean)).
   - Sharp repair: `Papers.arxiv_2107_12056.sonicBranchDisc`, `sonicBranchDisc_pos`,
     `sonicBranchR1`, and `sonicBranchW1` ([`BranchBounds.lean`](Papers/arxiv_2107_12056/BranchBounds.lean)).

4. **Left-endpoint sign of $Q_m^-(\omega)$ for $\gamma \in (1, \frac{10}{9}]$
   (Lemma 3.4, `arXiv:2107.12056v1`)**: Lemma 3.4 asserts that for every $\gamma \in (1, \frac{4}{3})$
   there exists $\delta_0 > 0$ such that $Q_m^\pm(\omega) < 0$ for all $\omega \in
   [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ and $m \in [1, \frac{2\gamma}{\gamma + 1} + \delta_0]$.
   While $Q_m^+(\omega) < 0$ holds for all $\gamma \in (1, \frac{4}{3})$, for $\gamma \in
   (1, \frac{10}{9}]$ one has $Q_m^-(\frac{4 - 3\gamma}{3}) \ge 0$ at $m = \frac{2\gamma}{\gamma + 1}$
   (e.g., at $\gamma = \frac{21}{20}$, $\omega = \frac{17}{60}$, $m = \frac{42}{41}$,
   $Q_m^-(\omega) = \frac{22253}{26641800} > 0$).
   - Counterexample: `Papers.arxiv_2107_12056.not_rightAuxQMinus_neg_all`
     ([`RightPolynomials.lean`](Papers/arxiv_2107_12056/RightPolynomials.lean)).
   - Sharp repairs: `Papers.arxiv_2107_12056.rightAuxQPlus_neg`,
     `rightAuxQMinus_neg_of_gt_ten_ninths`, `qm_pm_neg` (on $\gamma \in (\frac{10}{9}, \frac{4}{3})$),
     and `rightAuxQMinus_neg_of_lt_crit`, `rightAuxQMinus_neg_of_le_at_left`
     ([`RightPolynomials.lean`](Papers/arxiv_2107_12056/RightPolynomials.lean)), together with
     `rightAuxQMinus_sonicOmega0_neg` ([`SupersonicAsymptotics.lean`](Papers/arxiv_2107_12056/SupersonicAsymptotics.lean)),
     which supply the exact sign bounds needed downstream for all $\gamma \in (1, \frac{4}{3})$.

5. **Far-field boundary $y_* = y_f(\gamma)$ in right continuation and asymptotics
   (Proposition 3.5, Lemma 3.9 vs. Section 3 intro, `arXiv:2107.12056v1`)**: While Section 3
   introduces $y_* \in (y_f, y_F]$, Proposition 3.5 and Lemma 3.9 write
   $y_* \in [y_f, y_F]$. At $y_* = y_f(\gamma)$, the unique LPH solution is the explicit far-field
   profile $(\rho_f, 2 - \gamma)$, which satisfies $\omega \equiv 2 - \gamma$ and $u \equiv 0$,
   failing the strict bound $\omega < 2 - \gamma$, strict far-field comparison $> 0$,
   `IsYahilSol`, and $k_1 > 0$.
   - Counterexample: `Papers.arxiv_2107_12056.counterexample_lphRight_at_farField`
     ([`RightExtension.lean`](Papers/arxiv_2107_12056/RightExtension.lean)).
   - Sharp repairs: `Papers.arxiv_2107_12056.lphRight_continuation_bounds` and
     `lphRight_yahil_and_asymptotics` on $y_* \in (y_f(\gamma), y_F(\gamma)]$, paired with
     `lphRight_continuation_bounds_closed`, `exists_lphRight_rho_deriv_improved`,
     `lphRight_supersonic_global`, and `lphRight_monotonicity` on $y_* \in [y_f(\gamma),
     y_F(\gamma)]$ ([`RightExtension.lean`](Papers/arxiv_2107_12056/RightExtension.lean)).

6. **Reversed inequality from $h(\rho, \omega) > 0$ in the right-monotonicity proof
   (Lemma 3.10 proof, `arXiv:2107.12056v1`)**: The proof of Lemma 3.10
   deduces from $h(\rho, \omega) > 0$ the reversed strict inequality
   $\frac{4\pi}{4 - 3\gamma}\rho\omega > 2\omega^2 + (\gamma - 1)\omega + (\gamma - 1)(2 - \gamma)$
   (as if $+h$ rather than $-h$ appeared); since $h(\rho, \omega) = 2\omega^2 + (\gamma - 1)\omega
   - \frac{4\pi}{4 - 3\gamma}\rho\omega + (\gamma - 1)(2 - \gamma)$, $h > 0$ implies the reverse
   inequality $<$.
   - Counterexample: `Papers.arxiv_2107_12056.counterexample_line1764_epH_sign`
     ([`ErrataCounterexamples.lean`](Papers/arxiv_2107_12056/ErrataCounterexamples.lean)).
   - Sharp repair: `Papers.arxiv_2107_12056.epH_def` ([`Defs.lean`](Papers/arxiv_2107_12056/Defs.lean)) and
     `Papers.arxiv_2107_12056.lphRight_monotonicity` ([`RightExtension.lean`](Papers/arxiv_2107_12056/RightExtension.lean)).

7. **Step-size bound $\delta < y_0$ and trajectory bounds in local non-sonic well-posedness
   (Proposition A.1, `arXiv:2107.12056v1`)**: Without $\delta < y_0$,
   $[y_0 - \delta, y_0 + \delta]$ can reach the singular origin $y = 0$ (where no non-sonic
   solution exists and subsonic profiles such as $\rho_f$ blow up as $y \to 0^+$); moreover, Proposition A.1
   states the relaxed inequalities at the initial datum $(\bar\rho, \bar\omega)$ rather than
   uniformly along the trajectory $(\rho(y), \omega(y))$ on $[y_0 - \delta, y_0 + \delta]$, where
   preventing a sonic-point collision requires a step size $\delta \in (0, y_0)$ depending on
   $(\gamma, y_0, M, \eta)$.
   - Counterexamples: `Papers.arxiv_2107_12056.counterexample_picard_delta_ge_y0`,
     `counterexample_picard_subsonic_blowup_at_zero`, and
     `counterexample_picard_initial_vs_trajectory_bound`
     ([`ErrataCounterexamples.lean`](Papers/arxiv_2107_12056/ErrataCounterexamples.lean)).
   - Sharp repair: `Papers.arxiv_2107_12056.exists_picard_step_nonSonic`
     ([`NonSonicODE.lean`](Papers/arxiv_2107_12056/NonSonicODE.lean)), proving uniform local existence, uniqueness,
     real-analyticity, and trajectory bounds $\rho(y) \ge 1/(2M)$, $|\rho(y)| + |\omega(y)| \le 2M$,
     and $|G(y, \rho(y), \omega(y))| \ge \eta / 4$ (with sign preservation of $G$) for some
     $\delta \in (0, y_0)$ depending only on $(\gamma, y_0, M, \eta)$.

8. **Scaling of $C$ by $\max(1, |\rho_1|)$ in Faà di Bruno tail bounds (Lemma B.5,
   `arXiv:2107.12056v1`)**:
   Under $|\rho_0|, |\rho_1| \le M$, the proof of Lemma B.5 bounds $|\rho_1|^{\lambda_1} \le 1$ and chooses
   $C > L_0(3/2) / (c_1 \rho_0)$ independently of $|\rho_1|$; when $1 < |\rho_1| \le M$ and
   $C \in (L_0(3/2)/(c_1 \rho_0), M)$, taking $\rho_0 = 1$, $\rho_1 = M$, $\rho_k = 0$ ($k \ge 2$)
   violates the tail bound for large $l$.
   - Counterexample: `Papers.arxiv_2107_12056.faaDiBrunoPTail_counterexample_rho1_gt_one`
     ([`BootstrapBounds.lean`](Papers/arxiv_2107_12056/BootstrapBounds.lean)).
   - Sharp repair: `Papers.arxiv_2107_12056.abs_faaDiBrunoPTail_le_repaired`,
     `abs_faaDiBrunoPTail_le_of_rho1_le_one`, and `exists_faaDiBrunoP_bound_repaired`
     ([`BootstrapBounds.lean`](Papers/arxiv_2107_12056/BootstrapBounds.lean)), scaling the threshold to
     $C \ge L_0(3/2) \max(1, |\rho_1|) / (c_1 \rho_0)$.

9. **Local non-degeneracy guard in first-order sonic Taylor relations (Lemma 2.4,
   `arXiv:2107.12056v1`)**: When deducing the linear conservation constraint
   $R\omega_0 + W = 4 - 3\gamma - 3\omega_0$ solely from the order-1 cleared-denominator
   power-series equations `epCoeffEq1 ... 1` and `epCoeffEq2 ... 1`, the quadratic system admits
   a spurious degenerate branch on which $G'(y_*) = 0$ (`sonicGCoeff gamma y_star rho omega 1 = 0`)
   while the linear relation fails (e.g., at $\gamma = 7/6$, $\omega_0 = 5/6$, $R = -4/5$, $W = -8/9$).
   In the source paper, Lemma 2.4 is stated for genuine solutions of the non-sonic Euler–Poisson
   ODE around $y_*$, for which momentum conservation holds directly.
   - Formalization: `Papers.arxiv_2107_12056.lemma_rho1_om1` and
     `sonicFirstOrder_of_sonicGCoeff_one_ne_zero`
     ([`FormalSeries.lean`](Papers/arxiv_2107_12056/FormalSeries.lean)) add the explicit disjunction
     `sonicGCoeff γ y_star ρ ω 1 ≠ 0` or that $(\rho, \omega)$ is the Taylor expansion of a
     non-sonic Euler–Poisson solution near $y_*$.

Illustrative phase-portrait and level-set plots (Figures 1–3, `arXiv:2107.12056v1`) are
non-normative visualizations; every mathematical property they illustrate (Lemma 2.1, Lemma 2.2,
Lemma 2.8) is defined and proved analytically in Lean.

---

## Module Architecture

All declarations reside strictly inside `namespace Papers.arxiv_2107_12056`:

| Module | Source Section (`arXiv:2107.12056v1`) | Content |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2107_12056/Defs.lean) | §1, §2.1 | Self-similar Euler–Poisson system (`epG`, `epH`, `selfSimilarVelocity`), cleared & non-sonic ODE predicates, `IsYahilSol`, Friedman & far-field solutions, sonic curve $f_1$ (Lemma 2.1), unique sonic pair $(\rho_0, \omega_0)$ (Lemma 2.2). |
| [`RightPolynomials.lean`](Papers/arxiv_2107_12056/RightPolynomials.lean) | §3, App. C.3 | Invariant polynomials $P_m, Q_m, Q_m^\pm$ (Lemma 3.3) and certified Bernstein interval-arithmetic bounds (Lemma 3.4). |
| [`BranchBounds.lean`](Papers/arxiv_2107_12056/BranchBounds.lean) | §2.2–2.3, App. C.1–C.2 | Quadratic sonic branch selection (Lemma 2.8), $s(\omega_0) > 0$, Proposition 2.9, $\det \mathcal{A}_N$ quadratic formula (Lemma 2.7), and coercivity/inverse bounds (Proposition 2.10). |
| [`CombinatorialLemmas.lean`](Papers/arxiv_2107_12056/CombinatorialLemmas.lean) | App. B | Cauchy products, `HasFPowerSeriesAt` coefficient bridges, composition partitions $\pi(l, m)$, and Faà di Bruno polynomial `faaDiBrunoP`. |
| [`CombinatorialBounds.lean`](Papers/arxiv_2107_12056/CombinatorialBounds.lean) | App. B | Discrete convolution estimates (Lemma B.1), Lemma B.2, and combinatorial partition bounds (Lemma B.3). |
| [`BootstrapBounds.lean`](Papers/arxiv_2107_12056/BootstrapBounds.lean) | App. B | Quadratic & cubic Cauchy-product bootstrap bounds (Lemma B.4), repaired Faà di Bruno tail bound (Lemma B.5), and counterexample. |
| [`FormalSeries.lean`](Papers/arxiv_2107_12056/FormalSeries.lean) | §2.1 | Formal power-series coefficient equations (Lemma 2.3) and first-order sonic relations (Lemma 2.4). |
| [`SonicRecursion.lean`](Papers/arxiv_2107_12056/SonicRecursion.lean) | §2.2, §2.4 | Higher-order sonic linear recursion (Lemma 2.6), LPH sequences (Definition 2.12), existence, uniqueness, formal ODE satisfaction, and continuity on $[y_f, y_F]$. |
| [`NonSonicODE.lean`](Papers/arxiv_2107_12056/NonSonicODE.lean) | §3, §4, App. A | Autonomous real-analytic ODE theory, global uniqueness, repaired local well-posedness (Proposition A.1), flow/weighted invariants, far-field comparison (Lemma 4.19), and critical-point signs (Lemma 4.13). |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2107_12056/ErrataCounterexamples.lean) | §2.2–2.3, §3, App. A | Machine-checked counterexamples for Lemma 2.8, Lemma 2.7/Proposition 2.10, Lemma 3.10 proof, and Proposition A.1. |
| [`SourceBounds.lean`](Papers/arxiv_2107_12056/SourceBounds.lean) | §2.5, App. B | Recursive source-term bounds (Lemma B.6) and inductive Gevrey/analytic coefficient bounds (Lemma 2.14). |
| [`SubsonicEstimates.lean`](Papers/arxiv_2107_12056/SubsonicEstimates.lean) | §4.1 | Subsonic density positivity (Lemma 4.3), negative-$\omega$ invariance (Lemma 4.4), uniform subsonic a priori bounds (Lemma 4.5), and left extension (Lemma 4.6). |
| [`RescaledGronwall.lean`](Papers/arxiv_2107_12056/RescaledGronwall.lean) | App. D | Rescaled Gronwall stability along subsonic Euler–Poisson trajectories (Appendix D). |
| [`SupersonicAsymptotics.lean`](Papers/arxiv_2107_12056/SupersonicAsymptotics.lean) | §3 | Supersonic right invariant propagation (Lemma 3.1, Proposition 3.5), improved $\rho'$ bound (Lemma 3.6), far-field asymptotics (Lemma 3.9), and right monotonicity (Lemma 3.10). |
| [`SupersonicBlowup.lean`](Papers/arxiv_2107_12056/SupersonicBlowup.lean) | §3 | Supersonic energy/entropy barrier $S(y)$ preventing finite-time sonic blowup (Lemma 3.8). |
| [`LocalAnalytic.lean`](Papers/arxiv_2107_12056/LocalAnalytic.lean) | §2.5 | Convergent local real-analytic LPH solutions around $y_* \in [y_f, y_F]$ (Theorem 2.15) and far-field specialization (Proposition 2.16). |
| [`RightExtension.lean`](Papers/arxiv_2107_12056/RightExtension.lean) | §3 | Global supersonic right extension (`rightMaxTime = ⊤`, `lphRightRho`, `lphRightOmega`), Lemma 3.8, Lemma 3.9, and Lemma 3.10. |
| [`OriginAnalyticity.lean`](Papers/arxiv_2107_12056/OriginAnalyticity.lean) | §4.4 | Uniqueness from $y = 0$ and even real-analyticity at the scaling origin $y = 0$. |
| [`LeftExtension.lean`](Papers/arxiv_2107_12056/LeftExtension.lean) | §4 | Maximal subsonic left extension (`sonicTime`, `lphLeftRho`, `lphLeftOmega`), partition sets $\mathcal{X}, \mathcal{Y}, \mathcal{Z}$, fundamental set $Y$, and critical sonic point $\bar y_* = \inf Y$ (Definition 4.1). |
| [`SonicContinuity.lean`](Papers/arxiv_2107_12056/SonicContinuity.lean) | §4.1, App. D | Continuity of the sonic time $s(y_*)$ and uniform $C^1$ continuity of $(\rho(\cdot; y_*), \omega(\cdot; y_*))$ (Proposition 4.7). |
| [`LeftInvariants.lean`](Papers/arxiv_2107_12056/LeftInvariants.lean) | §4.2–4.3 | Critical time $y_c(y_*)$, left invariant regions (Lemma 4.9), openness of $\mathcal{Y}$, and $Y = (\bar y_*, y_F)$ (Lemma 4.11). |
| [`LeftShooting.lean`](Papers/arxiv_2107_12056/LeftShooting.lean) | §4.3 | Monotonicity shooting set $S = Y$ (Proposition 4.14), uniform subsonic gap (Corollary 4.15), and global left existence $s(\bar y_*) = y_c(\bar y_*) = 0$ (Proposition 4.17). |
| [`CriticalSonicNotFarField.lean`](Papers/arxiv_2107_12056/CriticalSonicNotFarField.lean) | §4.4 | Proof that $\bar y_* \ne y_f$ ($y_f < \bar y_*$, Lemma 4.18) via far-field comparison (Lemma 4.19). |
| [`OriginAsymptotics.lean`](Papers/arxiv_2107_12056/OriginAsymptotics.lean) | §4.4 | Strict monotonicity (Lemma 4.21, Lemma 4.23), origin limits $\omega(0) = \frac{4-3\gamma}{3}$ (Proposition 4.22) and $\rho(0) > \frac{1}{6\pi}$, and $C^2$/even real-analytic regularity at $y = 0$ (Lemma 4.24). |
| [`MainTheorem.lean`](Papers/arxiv_2107_12056/MainTheorem.lean) | §1, §5 | Global glued solution `(yahilRho, yahilOmega)` on $[0, \infty)$, Definition 1.2, Theorem 1.3, and concrete witness at $\gamma = 7/6$. |

---

## Source & Attribution

- **Title**: *Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions*
- **Author(s)**: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew Schrecker
- **Copyright**: Copyright © 2022 Yan Guo, Mahir Hadžić, Juhi Jang, Matthew Schrecker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.12056v1 (`arXiv:2107.12056v1`); DOI: https://doi.org/10.1007/s00205-022-01827-8; *Archive for Rational Mechanics and Analysis* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.
