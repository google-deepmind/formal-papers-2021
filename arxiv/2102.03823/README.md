# Evolution of populations with strategy-dependent time delays

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical model, propositions,
theorems, corollaries, concrete examples, figures, and appendix calculations of Jacek Miȩkisz and
Marek Bodnar, *"Evolution of populations with strategy-dependent time delays"*
(`arXiv:2102.03823v1`, published in *Phys. Rev. E* **103**, 012414 (2021),
DOI `10.1103/PhysRevE.103.012414`), proved under standard Lean axioms.

## Formalization Notes

The notes below record typographical, sign, parameter, and inequality discrepancies identified in
`arXiv:2102.03823v1` (`predelays1812.tex`, Jacek Miȩkisz and Marek
Bodnar, *"Evolution of populations with strategy-dependent time delays"*) during formalization in
`Papers.arxiv_2102_03823`, together with machine-checked Lean 4 counterexamples, disproof
theorems, and amended statements.

---

### 1. Initial-history interval and step size in Proposition 1 (`predelays1812.tex:211–220`, `arXiv:2102.03823v1`)

- **Source location**: `predelays1812.tex:211–220`
  (Proposition 1, Section II.A).
- **Note**: Line 212 writes the continuity domain of $\varphi_x, \varphi_p$ as $[-\tau_M, 0)$
  rather than the closed history interval $[-\tau_M, 0]$ of Equation (8) (``, line 206).
  In the proof (lines 217–219), the step-method reduction to linear non-autonomous ODEs holds on
  intervals of length $\min\{\tau_C, \tau_D\}$ rather than $\tau_M = \max\{\tau_C, \tau_D\}$ when
  $\tau_C \neq \tau_D$.
- **Amended Lean formalization**:
  - `Papers.arxiv_2102_03823.exists_unique_isDelayedReplicatorSol`
    (`Papers/arxiv_2102_03823/GlobalExistence.lean`): proves global existence, $x(t) \in [0, 1]$,
    $p(t) > 0$, and unconditional uniqueness on $[0, \infty)$ under the closed history interval
    $[-\tau_M, 0]$ and standing domain preconditions of Equations (1)–(8) via induction on steps
    of length `minDelay`.

---

### 2. Stag-hunt inline $F(1)$ formulas and equivalences, Figure 1 parameter $a$, and Appendix B algebra (`predelays1812.tex:308–317, 358, 843–855`, `arXiv:2102.03823v1`)

- **Source location**: `predelays1812.tex:308–309, 316–317`
  (Section III.A following Equation (15), ``), Figure 1 caption (line 358), and
  Appendix B (``, lines 843, 847, 851).
- **Discrepancies**:
  1. Evaluating the Stag-hunt stationary function $F(x) = 1 + \frac{1}{\tau_C - \tau_D} \ln(x /
     \beta) - a \beta^{\alpha} x^{1 - \alpha}$ from Equation (14) (``) at $x = 1$,
     line 308 writes $F(1) = 1 - a \beta^{\alpha}$ and line 316 writes $F(1) = 1 - a
     \beta^{-|\alpha|}$, omitting the logarithmic term $-\frac{\ln \beta}{\tau_C - \tau_D}$. This
     omission reverses the sign of $F(1)$ in both delay regimes ($\tau_C > \tau_D$ and
     $\tau_C < \tau_D$) and alters the inline equivalences
     $F(1) > 0 \iff \beta < a^{-1/\alpha}$ (line 309) and $F(1) < 0 \iff \beta < a^{1/|\alpha|}$
     (line 317). Line 340 and Appendix B use the complete value of $F(1)$ when solving for Equation
     (18) / (A.6) (``).
  2. The caption of Figure 1 (line 358) states "classical Stug-hunt game, that is for $a = 3$ and
     $\beta = 3/5$", whereas line 327 and all plotted curves in Figure 1 (Panels A–D, e.g. Panel C
     crossing $x = 1$ near $\tau \approx 0.6385$) correspond to $a = 5$ (`classicalStagHuntMatrix`);
     for $a = 3, \beta = 3/5$ (`figureStagHuntMatrix`), the Panel C critical delay exceeds $6$.
  3. In Appendix B (lines 843, 847, 851), intermediate algebraic lines print
     $e^{\tau_{A,0}^*} = \beta^{1 - a\beta}$ instead of $\beta^{-1 / (a\beta - 1)}$, omit the
     factor $a$ in $y'(\tau_{A,0}^*)$, and write $\beta - 1 - \ln \beta$ instead of
     $a\beta - 1 - \ln \beta$. These intermediate slips cancel, leaving the final derivative formula
     Equation (A.11) on line 855 verbatim true.
- **Lean 4 disproofs and amended statements**:
  - `Papers.arxiv_2102_03823.stagHuntFun_one`,
    `Papers.arxiv_2102_03823.stagHuntFun_one_ne_one_sub_mul_rpow`,
    `Papers.arxiv_2102_03823.not_stagHuntFun_one_pos_iff_beta_lt`,
    `Papers.arxiv_2102_03823.not_stagHuntFun_one_neg_iff_beta_lt`,
    `Papers.arxiv_2102_03823.counterexample_stagHuntFun_one_lt_sign_reversal`, and
    `Papers.arxiv_2102_03823.counterexample_stagHuntFun_one_gt_sign_reversal`
    (`Papers/arxiv_2102_03823/StagHunt.lean`).
  - `Papers.arxiv_2102_03823.classicalStagHunt_panelCCritTau_bounds` ($\in (0.63, 0.65)$) vs.
    `Papers.arxiv_2102_03823.figureStagHunt_six_lt_panelCCritTau` ($> 6$)
    (`Papers/arxiv_2102_03823/StagHuntBoundary.lean`).
  - `Papers.arxiv_2102_03823.hasDerivAt_stagHuntBoundaryCurve_stagHuntCritTauC0`,
    `Papers.arxiv_2102_03823.stagHuntAuxY_deriv_ne_printed`, and
    `Papers.arxiv_2102_03823.mul_sub_sub_log_ne_printed`
    (`Papers/arxiv_2102_03823/StagHuntBoundary.lean`).

---

### 3. Stability wording in Section III.B Example 1 and Figure 2A caption (`predelays1812.tex:386, 404`, `arXiv:2102.03823v1`)

- **Source location**: `predelays1812.tex:386, 404`
  (Section III.B, Example 1 and Figure 2A caption).
- **Note**: Line 386 and the Figure 2A caption (line 404) refer to $x^* = 0.75$ as an
  "unstable interior stationary state" (in contrast to lines 252 and 377 and the solid green curve
  plotted in Fig. 2A). For `snowdriftMatrix1` ($U_2$), `strategyProfile (3 / 4)` is the unique ESS,
  symmetric Nash/replicator equilibrium, globally asymptotically stable on $(0, 1)$, and Lyapunov
  stable, while $0$ and $1$ are unstable.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2102_03823.snowdriftMatrix1_mixedNashFreq_stable_erratum`
    (`Papers/arxiv_2102_03823/SnowdriftExample1.lean`).

---

### 4. Prisoner's Dilemma $F(1)$ large-$\tau_D$ sign and boundary-curve sign slip (`predelays1812.tex:465, 468–476`, `arXiv:2102.03823v1`)

- **Source location**: `predelays1812.tex:465` and Equations
  (21) (``, line 469) and (22) (``, line 475), Section III.C.
- **Discrepancies**:
  1. Line 465 asserts that "$F(1) > 0$ if $\tau_D$ is sufficiently large, thus then there exists
     an interior stationary frequency". In fact, for every fixed $\tau_C \in \mathbb{R}$,
     $\lim_{\tau_D \to +\infty} F(1) = -2 < 0$, so $F(1) < 0$ for all sufficiently large $\tau_D$.
     Interior roots instead exist for large $\tau_D > \tau_C$ by the Intermediate Value Theorem from
     $\lim_{x \to 0^+} F(x) = +\infty$ and $F(1) < 0$.
  2. Solving $F(1) = 1 - \frac{1}{\tau_C - \tau_D} \ln(5/3) - 3 (5/3)^{\tau_C / (\tau_C - \tau_D)}
     = 0$ for $0 < \tau_C < \tau_D$ gives

     $$\tau_D^* = \tau_C^* \left(1 + \frac{\ln(3/5)}{\ln\bigl(W_0(3\tau_C^* e^{\tau_C^*}) / (3\tau_C^*)\bigr)}\right) > \tau_C^*,$$

     since $\ln(3/5) < 0$ and $\ln(W_0(3\tau_C^* e^{\tau_C^*}) / (3\tau_C^*)) = \tau_C^* - W_0(3\tau_C^* e^{\tau_C^*}) < 0$.
     Equations (21) and (22) print a minus sign in place of $+$, which yields $\tau_D^{*,\mathrm{printed}}(\tau_C^*) < \tau_C^*$ and $\tau_D^{*,\mathrm{printed}} / \tau_C^* \to 2 - \frac{\ln 5}{\ln 3}$ instead of $\frac{\ln 5}{\ln 3}$.
- **Lean 4 disproofs and amended statements** (`Papers/arxiv_2102_03823/PrisonersDilemma.lean`):
  - `Papers.arxiv_2102_03823.tendsto_prisonersDilemmaFun_one_atTop_tauD`,
    `Papers.arxiv_2102_03823.eventually_prisonersDilemmaFun_one_lt_zero`,
    `Papers.arxiv_2102_03823.prisonersDilemmaFun_zero_one_lt_zero`, and
    `Papers.arxiv_2102_03823.prisonersDilemmaFun_one_one_lt_zero`.
  - `Papers.arxiv_2102_03823.pdBoundaryCurvePrinted`,
    `Papers.arxiv_2102_03823.counterexample_pdBoundaryCurvePrinted`,
    `Papers.arxiv_2102_03823.tendsto_pdBoundaryCurvePrinted_div_atTop`,
    `Papers.arxiv_2102_03823.pdBoundaryCurve`,
    `Papers.arxiv_2102_03823.prisonersDilemmaFun_one_eq_zero_iff`, and
    `Papers.arxiv_2102_03823.tendsto_pdBoundaryCurve_div_atTop`.

---

### 5. Omitted $-1$ shift in Remark A.1 (`predelays1812.tex:575–585`, `arXiv:2102.03823v1`)

- **Source location**: `predelays1812.tex:577–583`
  (Appendix A, Remark A.1 ``, Equations (A.1) `` and (A.2)
  ``).
- **Note**: Solving $\lambda + 1 = d e^{-\lambda \tau_D}$ yields
  $\lambda = W_0(d \tau_D e^{\tau_D}) / \tau_D - 1$ (and $\lambda = W_0(a \tau_C e^{\tau_C}) /
  \tau_C - 1$ at $\bar x = 1$). Equations (A.1) and (A.2) omit the $-1$ term on the right-hand side.
- **Lean 4 disproofs and amended statements** (`Papers/arxiv_2102_03823/SnowdriftAppendix.lean`):
  - `Papers.arxiv_2102_03823.not_isStationaryPopEigenvalue_zero_unshifted` and
    `Papers.arxiv_2102_03823.not_isStationaryPopEigenvalue_one_unshifted`.
  - `Papers.arxiv_2102_03823.isStationaryPopEigenvalue_zero_iff` and
    `Papers.arxiv_2102_03823.isStationaryPopEigenvalue_one_iff`.

---

### 6. Thresholds $c^*(a)$, $d^*(b)$, proof typo, and Corollary A.4(B) header in Appendix A (`predelays1812.tex:621–695`, `arXiv:2102.03823v1`)

- **Source location**: `predelays1812.tex:621–695`
  (Equation (A.3) ``, Theorem A.3 ``, Corollary A.4 ``).
- **Discrepancies**:
  1. Solving $\frac{a}{c^*} = (u^*)^{1 - \tau_D / \tau_C}$ with
     $u^* = \frac{a \tau_C}{W_0(a \tau_C e^{\tau_C})}$ and
     $\frac{b}{d^*} = (v^*)^{1 - \tau_D / \tau_C}$ with
     $v^* = \frac{b \tau_C}{W_0(b \tau_C e^{\tau_C})}$ yields positive prefactor exponents
     $a^{+\tau_D / \tau_C}$ and $b^{+\tau_D / \tau_C}$:

     $$c^*(a) = a^{\tau_D/\tau_C}\left(\frac{W_0(a\tau_C e^{\tau_C})}{\tau_C}\right)^{1-\tau_D/\tau_C}, \qquad d^*(b) = b^{\tau_D/\tau_C}\left(\frac{W_0(b\tau_C e^{\tau_C})}{\tau_C}\right)^{1-\tau_D/\tau_C},$$

     whereas Equation (A.3) prints $a^{-\tau_D / \tau_C}$ and $b^{-\tau_D / \tau_C}$. (Both
     $c^*(a)$ and $d^*(b)$ depend on $\tau_C$ because $F(0) = \frac{1}{\tau_C - \tau_D} \ln(b/d) +
     1 - d^{\tau_C/(\tau_C-\tau_D)} / b^{\tau_D/(\tau_C-\tau_D)}$.)
  2. In the proof of Theorem A.3(A) (line 672), the text writes "if $a > 1$ and $c < c^*(a)$" in
     place of $a < 1$ (in fact $1 < a \land c < c^*(a)$ is impossible when $\tau_D < \tau_C$ and
     $a < c$). The theorem and corollary statements themselves (`predelays1812.tex:628–637,
     685–694`) already state the exact $a < 1$ / $a \ge 1$ and $b < 1$ / $b \ge 1$ inequalities.
  3. Line 678 in the proof of Theorem A.3(B) inverts the ratios in $F(0)$, printing $\ln(d/b)$
     and $(b/d)^{\tau_C / (\tau_C - \tau_D)}$ instead of $\ln(b/d)$ and
     $(d/b)^{\tau_C / (\tau_C - \tau_D)}$.
  4. Theorem A.3(B) and Corollary A.4(B) write $b^*(b)$ for $d^*(b)$, and Corollary A.4(B)
     (line 690) writes $F(0) > 0$ in its header instead of $F(0) < 0$.
- **Lean 4 disproofs and amended statements** (`Papers/arxiv_2102_03823/SnowdriftAppendix.lean`):
  - `Papers.arxiv_2102_03823.counterexample_thm_brzeg_A_printed`,
    `Papers.arxiv_2102_03823.counterexample_thm_brzeg_B_printed`,
    `Papers.arxiv_2102_03823.not_one_lt_and_lt_cStar`,
    `Papers.arxiv_2102_03823.stationaryFun_zero_ne_inverted_printed`, and
    `Papers.arxiv_2102_03823.counterexample_cor_brzeg_B_printed_header`.
  - `Papers.arxiv_2102_03823.cStar`, `Papers.arxiv_2102_03823.dStar`,
    `Papers.arxiv_2102_03823.stationaryFun_one_pos_iff`,
    `Papers.arxiv_2102_03823.stationaryFun_one_neg_iff`,
    `Papers.arxiv_2102_03823.stationaryFun_zero_pos_iff`, and
    `Papers.arxiv_2102_03823.stationaryFun_zero_neg_iff`.

---

### 7. Small-$\tau_C$ analysis ($d = 0$): Proposition A.9(b), Remark A.10, and Equation (A.5) (`predelays1812.tex:730–801`, `arXiv:2102.03823v1`)

- **Source location**: `predelays1812.tex:730–801`
  (Proposition A.9 ``, Remark A.10 ``, Equation (A.5)
  ``).
- **Discrepancies**:
  1. **Proposition A.9(b) (lines 735–788)**: On line 768 the proof defines $\tilde c = c / (a - b)$,
     but on line 770 writes $\ln c$ instead of $\ln \tilde c$ in the unnumbered display for $h(z)$,
     and concludes from $\lim_{z \to 0^+} h(z) = 1 - b < 0$ (as $\tau_D \to \infty$) that
     $F_0(x_{\max}) < 0$ for *every* fixed $\tau_D > b / (a(a - b))$ with $b > 1$, omitting the
     condition that $c$ is not too large. Taking $c = 100$ with $a = 3, b = 2, d = 0, \tau_D = 1$
     gives $F_0(x_{\max}) > 0$ and an interior root $\bar x \in (0, 1)$ for all sufficiently small
     $\tau_C \ge 0$. The amended theorem imposes $F_0(x_{\max}) < 0$.
  2. **Remark A.10 (line 793)**: States that when $\tau_D > b / (a(a - b))$ and $b < 1$, "if
     $a < 1$ for a sufficiently large $\tau_D$, then there exist two stationary states $\bar x \in
     (0, 1)$." In reality $a \le 1$ yields $F_0(1) > 0$ and a *unique* interior root for every
     $\tau_D > 0$ and small $\tau_C \ge 0$, whereas two interior roots occur when $a > 1$ and
     $\tau_D$ is sufficiently large.
  3. **Equation (A.5) (line 798) and line 800**: Equation (A.5) hardcodes the entry $a = 4$ of
     $U_2$ in the denominator $4(\tau_D^* - \tau_C^*)$ instead of general $a(\tau_D^* - \tau_C^*)$.
     Moreover, line 800 states that for $\tau_C < \tau_C^*(\tau_D)$ there exists no interior
     stationary state, whereas `snowdriftMatrix2` at $\tau_D = 2$ has $\tau_C^*(2) \in (0, 3/2)$
     while at $\tau_C = 0 < \tau_C^*(2)$ two distinct interior stationary roots exist in $(0, 1)$.
- **Lean 4 disproofs and amended statements** (`Papers/arxiv_2102_03823/SnowdriftSmallTauC.lean`):
  - `Papers.arxiv_2102_03823.counterexample_prop_smalltauA_b`,
    `Papers.arxiv_2102_03823.exists_no_interior_root_stationaryFun_of_prop_smalltauA_a`, and
    `Papers.arxiv_2102_03823.exists_no_interior_root_stationaryFun_of_maximizer_neg`.
  - `Papers.arxiv_2102_03823.counterexample_rem_d0_a_lt_one`,
    `Papers.arxiv_2102_03823.existsUnique_interior_root_stationaryFun_of_le_one`, and
    `Papers.arxiv_2102_03823.exists_two_interior_roots_stationaryFun_of_gt_one`.
  - `Papers.arxiv_2102_03823.stationaryFun_one_eq_zero_iff_tauC`,
    `Papers.arxiv_2102_03823.counterexample_tauAstar_hardcoded_four`, and
    `Papers.arxiv_2102_03823.counterexample_below_tauAstar_two_roots`.

## Source & Attribution

- **Title**: *Evolution of populations with strategy-dependent time delays*
- **Author(s)**: Jacek Miȩkisz, Marek Bodnar
- **Copyright**: Copyright © 2021 Jacek Miȩkisz, Marek Bodnar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03823 (`arXiv:2102.03823v1`); DOI: https://doi.org/10.1103/PhysRevE.103.012414; Phys. Rev. E 103, 012414 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Shared Carriers

The paper investigates social-type evolutionary replicator dynamics for symmetric two-player,
two-strategy games with payoff matrix

$$U = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$$

having non-negative entries $a, b, c, d \ge 0$, where cooperation ($C$, index `0`) and defection
($D$, index `1`) experience strategy-dependent time delays $\tau_C \ge 0$ and $\tau_D \ge 0$ between
payoff acquisition and offspring production. Writing $x(t) \in [0, 1]$ for the fraction of
$C$-players, $p(t) > 0$ for total population size, $U_C(x) = a x + b(1 - x)$, and
$U_D(x) = c x + d(1 - x)$, the continuous-time delayed replicator dynamics form the coupled delay
differential equation (DDE) system

$$\frac{\mathrm{d}x}{\mathrm{d}t} = \frac{(1 - x(t))\, x(t - \tau_C)\, p(t - \tau_C)\, U_C(x(t - \tau_C)) - x(t)\, (1 - x(t - \tau_D))\, p(t - \tau_D)\, U_D(x(t - \tau_D))}{p(t)},$$

$$\frac{\mathrm{d}p}{\mathrm{d}t} = -p(t) + x(t - \tau_C)\, p(t - \tau_C)\, U_C(x(t - \tau_C)) + (1 - x(t - \tau_D))\, p(t - \tau_D)\, U_D(x(t - \tau_D)).$$

Stationary frequency states $x(t) = \bar x \in (0, 1)$ correspond to exponential population profiles
$p(t) = p_0 e^{\bar\lambda t}$ whose growth rate $\bar\lambda$ and frequency $\bar x$ satisfy

$$\bar\lambda = \frac{1}{\tau_C - \tau_D} \ln\left(\frac{U_C(\bar x)}{U_D(\bar x)}\right), \qquad F(\bar x) = \frac{1}{\tau_C - \tau_D} \ln\left(\frac{U_C(\bar x)}{U_D(\bar x)}\right) + 1 - \frac{U_D(\bar x)^{\tau_C / (\tau_C - \tau_D)}}{U_C(\bar x)^{\tau_D / (\tau_C - \tau_D)}} = 0.$$

All definitions, theorems, and proofs are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems inside `namespace Papers.arxiv_2102_03823`, built directly on canonical `Mathlib` and `PaperLib` carriers:
- `Matrix (Fin 2) (Fin 2) ℝ` (`Mathlib.Data.Matrix.Basic`) for symmetric $2 \times 2$ payoff matrices;
- `ODE.IsDelayDiffSolOn` (`PaperLib.Analysis.DelayDifferential.MethodOfSteps`) for the equal-delay component DDE equivalence;
- `GameTheory.simplexSet`, `GameTheory.IsEvolutionarilyStableOn`, `GameTheory.IsNashEquilibriumOn`, `GameTheory.IsReplicatorEquilibrium`, and `GameTheory.replicatorVecField` (`PaperLib.Optimization.GameTheory.EvolutionaryStability`) for non-delayed / equal-delay evolutionary stability and replicator ODE dynamics;
- `Real.lambertW` (`PaperLib.Analysis.SpecialFunctions.LambertW`) for principal-branch Lambert $W$ stationary frequency and critical-delay boundary curves.

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section II.A–B — Payoff matrices $U, U_1, U_2, U_3, U_4$, discrete-time Eqs. (1)–(3), continuum limit Eqs. (4)–(5), coupled/component DDEs Eqs. (6)–(8), and Proposition 2 Eqs. (9)–(13) | `Papers/arxiv_2102_03823/Defs.lean` | `twoPlayerMatrix`, `IsNonnegPayoffMatrix`, `stagHuntMatrix`, `classicalStagHuntMatrix`, `figureStagHuntMatrix`, `snowdriftMatrix1`, `snowdriftMatrix2`, `prisonersDilemmaMatrix`, `payoffC`, `payoffD`, `discreteStepFreqC`, `hasDerivAt_discreteStepFreqC_zero`, `tendsto_discreteStepFreqC_sub_div`, `IsDelayedReplicatorSol`, `IsComponentPopSol`, `IsStationaryPopEigenvalue`, `IsInteriorStationaryPair`, `mixedNashFreq`, `stationaryEigenvalue`, `stationaryFun`, `isDelayedReplicatorSol_stationary` |
| Section II.A, Proposition 1 — Constructive global existence, uniqueness, forward invariance ($x(t) \in [0, 1]$, $p(t) > 0$), and equal-delay bridge to `ODE.IsDelayDiffSolOn` | `Papers/arxiv_2102_03823/GlobalExistence.lean` | `minDelay`, `stepPopC`, `stepPopD`, `stepPop`, `stepFreq`, `iterStepPair`, `globalFreq`, `globalPop`, `isDelayedReplicatorSol_globalFreq_globalPop`, `IsDelayedReplicatorSol.eq_globalFreq_globalPop`, `IsDelayedReplicatorSol.mem_Icc_and_pos`, `IsDelayedReplicatorSol.unique_on_Ici`, `exists_unique_isDelayedReplicatorSol`, `isComponentPopSol_iff_isDelayDiffSolOn` |
| Section II.B & Section III.A — Non-delayed / equal-delay ESS, Nash, replicator equilibrium, global/local asymptotic stability, and boundary instability | `Papers/arxiv_2102_03823/NonDelayed.lean` | `strategyProfile`, `isEvolutionarilyStableOn_snowdrift_iff_eq`, `isEvolutionarilyStableOn_stagHunt_single_zero`, `isEvolutionarilyStableOn_stagHunt_single_one`, `IsNonDelayedReplicatorSol`, `IsNonDelayedReplicatorSol.tendsto_mixedNashFreq_of_snowdrift`, `lyapunovStable_mixedNashFreq_of_snowdrift`, `IsNonDelayedReplicatorSol.stagHunt_tendsto_zero_of_lt`, `IsNonDelayedReplicatorSol.stagHunt_tendsto_one_of_gt` |
| Section III.A — Stag-hunt $U_1$: Eqs. (14)–(17), condition $a > 1$ (Eq. (16)), Lambert $W$ formula, Panel A/C asymptotics & threshold, and false inline $F(1)$ disproofs | `Papers/arxiv_2102_03823/StagHunt.lean` | `stagHuntAlpha`, `stagHuntFun`, `stagHuntEigenvalue`, `stagHuntEigenvalue_pos_iff`, `one_lt_a_of_inv_lt_beta_lt_rpow`, `stagHuntStationaryFreq`, `tendsto_stagHuntStationaryFreq_two_mul_atTop`, `tendsto_stagHuntStationaryFreq_atTop`, `stagHuntPanelCCritTau`, `not_stagHuntFun_one_pos_iff_beta_lt`, `not_stagHuntFun_one_neg_iff_beta_lt` |
| Section III.A, Figure 1 & Appendix B — Boundary curve Eq. (18) / (A.6), Appendix B slopes Eqs. (A.7)–(A.11), delay-monotonicity, Panel B ($\tau_D = 4$) regimes, and Figure 1 caption discrepancy ($a = 5$ vs. $a = 3$) | `Papers/arxiv_2102_03823/StagHuntBoundary.lean` | `stagHuntCritTauC0`, `stagHuntBoundaryCurve`, `existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_fullPlane_iff`, `hasDerivAt_stagHuntBoundaryCurve_stagHuntCritTauC0`, `tendsto_stagHuntBoundaryCurve_div_atTop`, `stagHunt_interiorRoot_strictMono_in_tauC`, `stagHunt_interiorRoot_strictAnti_in_tauD`, `stagHuntCritTauCOfTauD`, `classicalStagHunt_critTauC0_bounds`, `classicalStagHunt_panelCCritTau_bounds`, `classicalStagHunt_panelB_regimes`, `figureStagHunt_six_lt_panelCCritTau` |
| Appendix A (Sections 1–4) — Remark A.1 Eqs. (A.1)–(A.2), column-shift/scaling invariance vs. unequal-delay non-invariance, Proposition A.2, Eq. (A.3), Theorem A.3, Eq. (A.4), Corollaries A.4–A.5, Theorem A.6, Corollary A.7, Remark A.8 | `Papers/arxiv_2102_03823/SnowdriftAppendix.lean` | `isStationaryPopEigenvalue_zero_iff`, `isStationaryPopEigenvalue_one_iff`, `col0ShiftMatrix`, `col1ShiftMatrix`, `mixedNashFreq_col0ShiftMatrix`, `mixedNashFreq_col1ShiftMatrix`, `mixedNashFreq_smul`, `exists_snowdrift_scaling_changes_rootCount_and_freq`, `exists_snowdrift_colShift_changes_rootCount_and_freq`, `lt_mixedNashFreq_of_stationaryEigenvalue_pos`, `mixedNashFreq_lt_of_stationaryEigenvalue_pos`, `cStar`, `dStar`, `stationaryFun_one_pos_iff`, `stationaryFun_one_neg_iff`, `stationaryFun_zero_pos_iff`, `stationaryFun_zero_neg_iff`, `exists_interior_root_stationaryFun`, `hasDerivAt_stationaryFun`, `strictAntiOn_stationaryFun_of_gt`, `strictMonoOn_stationaryFun_of_lt`, `existsUnique_interior_root_stationaryFun_iff` |
| Appendix A (Section 5) — Small-$\tau_C$ analysis for $d = 0$: Proposition A.9, Remark A.10 upgraded to $\tau_C \in [0, \delta)$, and Equation (A.5) | `Papers/arxiv_2102_03823/SnowdriftSmallTauC.lean` | `stationaryFunZeroTauC`, `hasDerivAt_stationaryFunZeroTauC`, `snowdriftZeroTauCMaximizer`, `exists_no_interior_root_stationaryFun_of_prop_smalltauA_a`, `exists_no_interior_root_stationaryFun_of_maximizer_neg`, `strictMonoOn_stationaryFun_of_le_smallTauC`, `existsUnique_interior_root_stationaryFun_of_le_smallTauC`, `exists_two_interior_roots_stationaryFun_of_gt_one`, `existsUnique_interior_root_stationaryFun_of_le_one`, `stationaryFun_one_eq_zero_iff_tauC` |
| Section III.B, Example 1 ($U_2$, Figure 2) — Panels A–C, critical delays, general $\tau_D \ge 0$ monotonicity and $\tau_C^*(\tau_D)$ existence, $\tau_C \to \infty$ and $\tau_D = 0$ limits | `Papers/arxiv_2102_03823/SnowdriftExample1.lean` | `snowdrift1AsympFreq`, `existsUnique_root_stationaryFun_snowdriftMatrix1_two_mul_self`, `tendsto_root_stationaryFun_snowdriftMatrix1_two_mul_self`, `snowdrift1TwoMulRightCritTau`, `existsUnique_root_stationaryFun_snowdriftMatrix1_self_two_mul_iff`, `snowdrift1CritTauCAtTwo`, `snowdrift1CritTauD0`, `snowdrift1CritTauC`, `existsUnique_interior_root_stationaryFun_snowdriftMatrix1_of_lt_crit_iff`, `interiorStationary_snowdriftMatrix1_strictAnti_in_tauC`, `interiorStationary_snowdriftMatrix1_strictMono_in_tauD`, `tendsto_root_stationaryFun_snowdriftMatrix1_atTop_tauC`, `snowdriftMatrix1_mixedNashFreq_stable_erratum` |
| Section III.B, Example 2 ($U_3$, Figure 3) — Non-delayed stability, Panel B asymptotic frequency & bounds, Panel A fold bifurcation trichotomy | `Papers/arxiv_2102_03823/SnowdriftExample2.lean` | `snowdriftMatrix2_mixedNashFreq_stable`, `snowdrift2AsympFreq`, `existsUnique_root_stationaryFun_snowdriftMatrix2_two_mul_self`, `root_stationaryFun_snowdriftMatrix2_two_mul_self_mem_Ioo_panelB`, `root_stationaryFun_snowdriftMatrix2_strictAnti`, `tendsto_root_stationaryFun_snowdriftMatrix2_two_mul_self`, `snowdrift2SolveTau`, `snowdrift2CritTauStar`, `snowdrift2FoldTauStarStar`, `snowdrift2FoldTauStarStar_lt`, `stationaryFun_snowdriftMatrix2_self_two_mul_unimodal`, `existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_of_lt`, `existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_at_crit`, `existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_at_fold`, `exists_exact_two_roots_stationaryFun_snowdriftMatrix2_self_two_mul`, `stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_gt_fold` |
| Section III.C — Prisoner's Dilemma $U_4$, Figure 4: stationary function Eqs. (19)–(20), boundary curve Eqs. (21)–(22), global strict anti-monotonicity, and $\tau_C = 0$ reduction Eqs. (23)–(24) | `Papers/arxiv_2102_03823/PrisonersDilemma.lean` | `prisonersDilemmaFun`, `prisonersDilemmaFun_one`, `prisonersDilemmaFun_lt_zero_of_lt`, `eventually_prisonersDilemmaFun_one_lt_zero`, `pdBoundaryCurve`, `prisonersDilemmaFun_one_eq_zero_iff`, `tendsto_pdBoundaryCurve_div_atTop`, `tendsto_pdBoundaryCurve_nhdsWithin_zero`, `strictAntiOn_prisonersDilemmaFun_of_lt`, `existsUnique_interior_root_prisonersDilemmaFun_iff`, `existsUnique_root_prisonersDilemmaFun_zero_tauC_Ioo_iff`, `pdCritTauCAtOne` |
| Umbrella Module | `Papers/arxiv_2102_03823.lean` | Re-exports all ten modules above |

## Verification Scope

Every analytical proposition, theorem, corollary, limit, bifurcation trichotomy, and figure boundary
calculation in `arXiv:2102.03823v1` (`predelays1812.tex` and Figures
1–4) is formalized in Lean 4 with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Remarks in the source text that explicitly report nonlinear
simulation observations for $\tau_C \neq \tau_D$ (stability of curved interior trajectories in
Figs. 1–4 when $\tau_C \neq \tau_D$) are empirical observations rather than proved theorems in the
source paper; non-delayed stability, equal-delay stability, population growth-rate eigenvalues, and
exact delayed stationary-state equations and counts are all formally proved. Discrepancies
identified in `arXiv:2102.03823v1`, together with machine-checked disproof theorems and repaired
statements, are documented in `## Formalization Notes`.
