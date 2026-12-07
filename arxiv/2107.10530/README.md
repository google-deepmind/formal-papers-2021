# Formalization of *Diffusion-convection reaction equations with sign-changing diffusivity and bistable reaction term* (`arXiv:2107.10530`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, lemma, proposition, theorem, corollary, remark, and
explicit example of Diego Berti, Andrea Corli, and Luisa Malaguti, *"Diffusion-convection reaction
equations with sign-changing diffusivity and bistable reaction term"* (`arXiv:2107.10530v1`),
verified from first principles under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

These notes record four local mathematical statement and formula discrepancies identified in Diego
Berti, Andrea Corli, and Luisa Malaguti, *"Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term"* (`arXiv:2107.10530v1`, TeX source
`BCM3_21_07_21.tex`), together with the corresponding machine-checked counterexamples and repaired
theorems in `namespace Papers.arxiv_2107_10530` (all verified under standard Lean axioms), as
well as two standard PDE/real-analysis formalization conventions.

---

### 1. Proposition 4.2 (``, `BCM3_21_07_21.tex` lines 1218–1221): Finiteness of $c_{3.2}^*$ When $\alpha = \gamma$

- **Printed statement**: Under the standing hypotheses `(f)`, `(D)`, and `(g)`, when $\alpha = \gamma$, Proposition 4.2 asserts unconditionally that $c_{1.1}^*, c_{3.2}^* \in \mathbb{R}$, justifying $c_{3.2}^* < \infty$ in the proof (line 1224) as if $\tilde{q}(0) = -D(1)g(1) = 0$ were caused by differentiability of $D$ at $\alpha$.
- **Mathematical issue**: While $c_{1.1}^* \in \mathbb{R}$ always holds when $\alpha \le \gamma$ because $D \in C^1([0, 1])$ vanishes at $\alpha$, the threshold $c_{3.2}^* = c^*(\tilde{q}; \bar{h}; 0, 1 - \gamma)$ is governed at its left endpoint $\psi = 0$ by the behavior of $D(\varphi) g(\varphi)$ as $\varphi \to 1^-$. Standing hypothesis `(g)` requires only $g \in C^0([0, 1])$ with $g(1) = 0$. When $g$ has infinite left derivative at $1$ (e.g. $g(\varphi) = \varphi(\varphi - 1/2)\sqrt{1 - \varphi}$ with $D(\varphi) = 1/2 - \varphi$ and $f \equiv 0$ at $\alpha = \gamma = 1/2$), the lower right Dini derivative $D_+ \tilde{q}(0)$ equals $+\infty$, forcing $c_{3.2}^* = +\infty$ by Corollary 4.1 (`(4.3)`).
- **Counterexample theorem**: `Papers.arxiv_2107_10530.prop2_c32_eq_top_counterexample` (`Papers/arxiv_2107_10530/FirstOrderThresholds.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2107_10530.prop2_c11_finite`: $c_{1.1}^* \in \mathbb{R}$ holds unconditionally when $\alpha = \gamma$.
  - `Papers.arxiv_2107_10530.prop2_iff` and `Papers.arxiv_2107_10530.prop2_iff_of_speed`: problem `(3.4)` is solvable if and only if $c_{3.2}^* \le c_{1.1}^*$ in $[-\infty, +\infty]$ (with solutions at every $c \in \mathbb{R}$ satisfying $c_{3.2}^* \le c \le c_{1.1}^*$).
  - `Papers.arxiv_2107_10530.prop2_c32_finite_of_hasDerivWithinAt` and `Papers.arxiv_2107_10530.prop2_c32_finite_of_bddAbove`: $c_{3.2}^* \in \mathbb{R}$ whenever $D g$ has a finite left derivative or bounded difference quotients at $\varphi = 1$.

---

### 2. Example 6.1, Part 2 (``, `BCM3_21_07_21.tex` lines 1781 & 1792): Sign of $h$ on $(1/3, 2/3]$ and Plateau Level

- **Printed statement**: For $\alpha = 1/3 < \gamma = 2/3$, line 1781 extends $h$ from $[0, 1/3]$ to $(1/3, 2/3]$ by $h(\varphi) := -h(2/3 - \varphi)$ and to $(2/3, 1]$ by $h(\varphi) := -h(\varphi - 2/3)$, claiming that $z$ in `(6.4)` solves `(3.5)` at $c = 0$ with $c_{1.1}^* = c_{3.1}^* = -c_{3.2}^* = 0$ (`(6.3)`), and concluding on line 1792 that the wavefront is "unique up to shifts and stretchings at level $1/3$".
- **Mathematical issues**:
  1. On $(1/3, 2/3)$, `(6.4)` sets $z(\varphi) = -z(2/3 - \varphi)$, whose derivative is $+\dot{z}(2/3 - \varphi)$, while $(Dg/z)(\varphi) = +(Dg/z)(2/3 - \varphi)$ because both $D g$ and $z$ flip sign across $\alpha = 1/3$. Consequently $z'(\varphi) + D(\varphi)g(\varphi)/z(\varphi) = +h(2/3 - \varphi)$, not $-h(2/3 - \varphi)$. Under the printed sign $-h(2/3 - \varphi)$, `(3.5)` fails at $c = 0$.
  2. At $\varphi = 1/3 = \alpha < \gamma$, $g(1/3) < 0$, so no non-trivial constant plateau can satisfy the weak traveling-wave equation at level $1/3$; the stretching ambiguity occurs at level $\gamma = 2/3$ where $g(2/3) = 0$ and $z(2/3) = 0$.
- **Counterexample theorem**: `Papers.arxiv_2107_10530.ex2Third_printed_erratum` (`Papers/arxiv_2107_10530/ExamplesPart2.lean`).
- **Amended theorems**: `Papers.arxiv_2107_10530.ex2Third_isFirstOrderRedSolPrime`, `Papers.arxiv_2107_10530.ex2Third_thresholds_eq_zero`, `Papers.arxiv_2107_10530.ex2Third_exists_wavefront`, and `Papers.arxiv_2107_10530.ex2Third_admissibleSpeedSet_eq_singleton_zero` (`Papers/arxiv_2107_10530/ExamplesPart2.lean`), using $h(\varphi) = +h(2/3 - \varphi)$ on $(1/3, 2/3]$ and plateau stretchings at level $\gamma = 2/3$.

---

### 3. Appendix A, Characteristic Roots $s_\pm(c)$ (`BCM3_21_07_21.tex` line 1885): Misplaced $\pm$ Sign

- **Printed formula**: Line 1885 defines
  $$2 s_\pm(c) := h(\alpha) \pm c - \sqrt{(h(\alpha) - c)^2 - 4 \dot{D}(\alpha) g(\alpha)}.$$
- **Mathematical issue**: The asymptotic slope $s = \lim_{\rho \to \alpha} z(\rho)/(\rho - \alpha)$ of $z' = h - c - Dg/z$ satisfies the quadratic equation $s^2 - (h(\alpha) - c) s + \dot{D}(\alpha) g(\alpha) = 0$, whose roots ordered by $s_-(c) \le s_+(c)$ are
  $$s_\pm(c) = \frac{(h(\alpha) - c) \pm \sqrt{(h(\alpha) - c)^2 - 4 \dot{D}(\alpha) g(\alpha)}}{2}.$$
  Placing $\pm$ on $c$ rather than on the radical breaks Vieta's relations and fails the characteristic quadratic whenever $c \ne 0$.
- **Counterexample theorem**: `Papers.arxiv_2107_10530.printedCharRootAlpha_erratum` (`Papers/arxiv_2107_10530/AppendixAlphaLt.lean`).
- **Amended definitions and identities**: `Papers.arxiv_2107_10530.charRootAlphaPlus`, `Papers.arxiv_2107_10530.charRootAlphaMinus`, `Papers.arxiv_2107_10530.charRootAlphaPlus_add_charRootAlphaMinus`, and `Papers.arxiv_2107_10530.charRootAlphaPlus_mul_charRootAlphaMinus` (`Papers/arxiv_2107_10530/AppendixSlopes.lean`).

---

### 4. Appendix A, Proposition A.1 `(c)` (``, `BCM3_21_07_21.tex` lines 1933, 1939–1948) and Remark A.1 (line 2145)

- **Printed statements**:
  1. In Proposition A.1 `(c)` ($\alpha < \gamma$), subcase `(iii)` ($c = c_{1.1}^* < c_{3.1}^*$) asserts $\varphi'(\xi_\alpha^+) = g(\alpha)/s_+(c) > \varphi'(\xi_\alpha^-) = [g(\alpha)/s_-(c)]_{-\infty}$, while subcase `(iv)` ($c = c_{3.1}^* < c_{1.1}^*$) asserts $\varphi'(\xi_\alpha^-) = g(\alpha)/s_+(c) > \varphi'(\xi_\alpha^+) = [g(\alpha)/s_-(c)]_{-\infty}$.
  2. Subcases `(i)` ($c < \min\{c_{1.1}^*, c_{3.1}^*\}$) and `(iii)` ($c = c_{1.1}^* < c_{3.1}^*$) state a single value $g(\alpha)/s_+(c)$ on the $(\alpha, \gamma)$ side without distinguishing $z(\gamma) < \beta_1(c)$ from $z(\gamma) = \beta_1(c)$, and Remark A.1 (line 2145) applies Proposition A.1 `(c)` to Example `\ref{other2}` at $c = 0$ to conclude from $\varphi'(\xi_\alpha^\pm) = -\infty$ that $c_{1.1}^* = c_{3.1}^* = 0$.
- **Mathematical issues**:
  1. **Right/left orientation swap**: Because a wavefront $\varphi$ decreases from $1$ to $0$, $\xi > \xi_\alpha$ ($\xi \to \xi_\alpha^+$) corresponds to $\varphi(\xi) \in (0, \alpha)$ ($\rho \to \alpha^-$), which is governed by $c_{1.1}^*$; conversely, $\xi < \xi_\alpha$ ($\xi \to \xi_\alpha^-$) corresponds to $\varphi(\xi) \in (\alpha, \gamma)$ ($\rho \to \alpha^+$), which is governed by $c_{3.1}^*$. Thus subcases `(iii)` and `(iv)` swap $\varphi'(\xi_\alpha^+)$ and $\varphi'(\xi_\alpha^-)$ (as already visible in the paper's own proof on lines 2112–2114).
  2. **Extremal branch $z(\gamma) = \beta_1(c)$**: When $c < c_{3.1}^*$, solutions on $(\alpha, \gamma)$ exist for every $z(\gamma) \in [0, \beta_1(c)]$ (achieved globally whenever $\beta_1(c) \le \beta_2(c)$). While non-extremal trajectories with $z(\gamma) < \beta_1(c)$ (including $z(\gamma) = 0$) satisfy $z(\rho)/(\rho - \alpha) \to s_-(c)$ as $\rho \to \alpha^+$ and hence $\varphi'(\xi_\alpha^-) = g(\alpha)/s_+(c)$, the extremal trajectory with $z(\gamma) = \beta_1(c)$ satisfies $z(\rho)/(\rho - \alpha) \to s_+(c)$ as $\rho \to \alpha^+$ (cf. `ODE.tendsto_rightNegSol_div_sub_at_lowerRightNegThreshold` in `PaperLib/Analysis/ODE/SingularFirstOrder/Estimates.lean`), giving $\varphi'(\xi_\alpha^-) = [g(\alpha)/s_-(c)]_{-\infty} < g(\alpha)/s_+(c)$. In particular, in Example `\ref{other2}` (`exOther2Global*` with $\dot{D}(\alpha) = 0$ and $z(\gamma) > 0$), $\varphi'(\xi_\alpha^\pm) = -\infty$ holds at $c = 0$ with $c_{1.1}^* = 0 < c_{3.1}^*$ and $z(\gamma) = \beta_1(0)$, whereas in the zero-slope plateau system `exOtherGlobal*` (`z(\gamma) = 0 < \beta_1(0)`), $\varphi'(\xi_\alpha^\pm) = -\infty$ does imply $c_{1.1}^* = c_{3.1}^* = 0$.
- **Counterexample theorems**:
  - `Papers.arxiv_2107_10530.prop_reg_alpha_lt_printed_swap_counterexample` (`Papers/arxiv_2107_10530/Appendix.lean`): explicit polynomial-reaction witness at $\alpha = 1/3 < \gamma = 2/3$, $c = 0 = c_{1.1}^* < c_{3.1}^*$, with $\varphi'(\xi_\alpha^+) = -1/3 < -2/9 = \varphi'(\xi_\alpha^-)$.
  - `Papers.arxiv_2107_10530.prop_reg_alpha_lt_extremal_beta_counterexample` (`Papers/arxiv_2107_10530/Appendix.lean`): explicit Example 6.3 witness at $\alpha = 7/16 < \gamma = 1/2$, $\sigma = 1/2$, $c = 0$, satisfying $\varphi'(\xi_\alpha^\pm) = -\infty$, $c_{1.1}^* = 0 < 1/8 \le c_{3.1}^*$, and $z(\gamma) = \beta_1(0)$.
- **Amended theorems**: `Papers.arxiv_2107_10530.wavefront_right_slope_alpha_lt`, `Papers.arxiv_2107_10530.wavefront_left_slope_alpha_lt`, `Papers.arxiv_2107_10530.prop_reg_alpha_lt` (`Papers/arxiv_2107_10530/AppendixAlphaLt.lean`), `Papers.arxiv_2107_10530.rem_appendix_thresholds_of_infinite_slopes`, and `Papers.arxiv_2107_10530.rem_appendix_exOtherGlobal_thresholds_eq_zero` (`Papers/arxiv_2107_10530/Appendix.lean`).

---

### 5. Standard Formalization Conventions (Faithful Domain & Operator Choices)

- **Gilding–Kersner FTC / absolute-continuity clause in `IsTravelingWave` (`Papers/arxiv_2107_10530/Defs.lean:L325–333`)**: Definition 2.1 (``, `(2.1)`) in `BCM3_21_07_21.tex` (following Gilding–Kersner) specifies $\varphi \in C^0(I)$ valued in $[0, 1]$, a.e. differentiability, $D(\varphi)\varphi' \in L^1_{\mathrm{loc}}(I)$, and the weak identity `(2.1)`. To faithfully represent the weak divergence term $\bigl(D(\varphi)\varphi'\bigr)' = \bigl(A(\varphi)\bigr)''$ for $A(\rho) = \int_0^\rho D(s)\,ds$ and exclude pathological singular continuous functions (such as Cantor-staircase functions whose a.e. derivative vanishes while $A(\varphi)$ varies), `IsTravelingWave` explicitly includes the local FTC/AC clause `diffusivityPrimitive D (φ b) - diffusivityPrimitive D (φ a) = ∫ ξ in a..b, D (φ ξ) * deriv φ ξ` on every compact subinterval $[a, b] \subseteq I$.
- **Benign `BddAbove` real-`sSup` guards in Theorems 2.2–2.3 and Corollary A.1 (`ConvexitySufficiency.lean`, `Appendix.lean`)**: Because Mathlib's `sSup : Set ℝ → ℝ` returns the junk value `0` on sets that are not bounded above, statements involving real-valued suprema of difference quotients $\delta(Dg, 1)$ (`thm_f_convex_suff`, `thm_f_convex`, `th_sufficient_conditions_gt`, `th_sufficient_conditions_eq`, `th_sufficient_conditions_lt`, `th_sufficient_conditions`, `cor_slope_alpha`, `cor_slope_alpha_of_differentiableAt`) and $\delta(Dg, \gamma)$ (`cor_slope_alpha`, where $g$ is only assumed $C^0([0,1])$) include explicit `BddAbove` hypotheses corresponding to the implicit finiteness of those suprema in the paper's real inequalities `(2.7)` (``), `(2.8)` (``), `(2.9)` (``), and `(A.3)` (``). Whenever $g$ is differentiable at $\gamma$, $\alpha = \gamma$, or $\alpha \le \gamma$, boundedness of the interior difference quotients at $\gamma$ and $\alpha$ is discharged unconditionally (`bddAbove_diffQuotient_Dg_gamma_of_differentiableAt`, `bddAbove_diffQuotient_Dg_gamma_of_alpha_eq_gamma`, `bddAbove_diffQuotient_Dg_alpha`).

## Source & Attribution

- **Title**: *Diffusion-convection reaction equations with sign-changing diffusivity and bistable reaction term*
- **Author(s)**: Diego Berti, Andrea Corli, Luisa Malaguti
- **Copyright**: Copyright © 2021 Diego Berti, Andrea Corli, Luisa Malaguti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10530 (`arXiv:2107.10530v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper studies monotone traveling-wave profiles $\varphi(\xi) = u(x - c t)$ connecting $1$ at
$-\infty$ to $0$ at $+\infty$ for the degenerate forward-backward reaction-diffusion-convection PDE
$$u_t + f(u)_x = \bigl(D(u) u_x\bigr)_x + g(u), \qquad u \in [0, 1],$$
where:
- **(f)** $f \in C^1([0, 1])$ with $f(0) = 0$ and derivative $h := \dot{f}$;
- **(D)** $D \in C^1([0, 1])$ changes sign at an interior point $\alpha \in (0, 1)$, with $D > 0$ on $(0, \alpha)$ and $D < 0$ on $(\alpha, 1)$;
- **(g)** $g \in C^0([0, 1])$ is bistable around $\gamma \in (0, 1)$, with $g(0) = g(\gamma) = g(1) = 0$, $g < 0$ on $(0, \gamma)$, and $g > 0$ on $(\gamma, 1)$.

Depending on the mutual order of $\alpha$ and $\gamma$ ($\gamma < \alpha$, $\alpha = \gamma$, or
$\alpha < \gamma$) and the regularity/steepness of $g$ near $\gamma$, the admissible speed set
$\mathcal{J}$ transitions from an at-most-singleton set ($\gamma < \alpha$) to a bounded interval
($\alpha \le \gamma$), with uniqueness up to spatial shifts, plateau stretchings at level $\gamma$,
or genuine one-parameter slope families parametrized by $\varphi'(\xi_\gamma) < 0$.

## Architecture & Source Correspondence

Reusable general theory for singular first-order ODEs $z'(\varphi) = h(\varphi) - c - q(\varphi)/z(\varphi)$
on $(\sigma_1, \sigma_2)$ with $q > 0$ on $(\sigma_1, \sigma_2)$ is developed in
`PaperLib/Analysis/ODE/SingularFirstOrder/` (`Basic.lean`, `Shooting.lean`, `Threshold.lean`,
`Estimates.lean`). Paper-specific definitions, reductions, main theorems, examples, and appendix
regularity classifications reside in `Papers/arxiv_2107_10530/` under
`namespace Papers.arxiv_2107_10530`, re-exported by the umbrella module
`Papers/arxiv_2107_10530.lean`.

| Paper Item (`BCM3_21_07_21.tex`) | Module | Main Lean Declarations (`Papers.arxiv_2107_10530.*`) |
|:--- |:--- |:--- |
| Standing hypotheses `(f)`, `(D)`, `(g)` & `(1.1)` | `Defs.lean` | `IsConvectionFlux`, `IsSignChangingDiffusivity`, `IsBistableReaction`, `IsSignChangingBistableSystem` |
| Definition 2.1 (``), wavefronts, semi-wavefronts, `(2.1)`–`(2.3)`, `(2.5)` | `Defs.lean` | `IsTravelingWave`, `IsGlobalTW`, `IsWavefront`, `IsClassicalTWOn`, `IsSharpTWAt`, `IsSemiWavefrontToOne`, `IsSemiWavefrontToZero`, `IsSemiWavefrontFromOne`, `IsSemiWavefrontFromZero`, `IsSublinearAtGamma`, `IsIntegrableSteepAtGamma`, `stretchProfile`, `IsUniqueUpToShift`, `IsUniqueUpToShiftAndStretch` |
| Example 2.1 (``) | `Examples.lean` | `example1_isSignChangingBistableSystem`, `example1_isWavefront`, `example1_zero_mem_admissibleSpeedSet` |
| Theorem 2.1 (``) & equilibrium regularity (`L544`) | `Multiplicity.lean` | `th_multiplicity_gt`, `th_multiplicity_eq`, `minSlopeAtGamma`, `th_multiplicity_lt`, `th_multiplicity_deriv_neg`, `th_multiplicity`, `wavefront_strict_crossing_at_alpha`, `wavefront_isClassicalTWAt_zero_of_pos`, `wavefront_isClassicalTWAt_one_of_neg` |
| Theorem 2.2 (``) | `ConvexitySufficiency.lean` | `convexSigma`, `reactionDiffMax`, `thm_f_convex_nec`, `thm_f_convex_suff`, `thm_f_convex`, `thm_f_convex_suff_witness` |
| Theorem 2.3 (``) & Remark 5.3 | `ConvexitySufficiency.lean` | `th_sufficient_conditions_gt`, `th_sufficient_conditions_eq`, `th_sufficient_conditions_lt`, `th_sufficient_conditions`, `th_sufficient_conditions_gt_witness`, `th_sufficient_conditions_eq_witness`, `th_sufficient_conditions_lt_witness` |
| Lemma 3.1 (``) & piecewise flux gluing | `Regularity.lean`, `Gluing.lean` | `contDiffOn_two_of_isTravelingWave_ne_zero`, `wavefront_flux_continuousExtension`, `wavefront_flux_tendsto_zero`, `isGlobalTW_of_piecewise_classical`, `isWavefront_stretchProfile` |
| Proposition 3.1 (``) | `Reduction.lean` | `wavefront_strictAnti_off_zeros`, `exists_firstOrderRedSol_of_wavefront_ge`, `exists_firstOrderRedSolPrime_of_wavefront_lt`, `exists_firstOrderRedSol_of_wavefront_lt_of_sublinear`, `existsUnique_eq_gamma_and_deriv_neg_of_wavefront` |
| Proposition 3.2 (``) | `InverseProfile.lean`, `Sufficiency.lean` | `wavefront_of_firstOrderRedSol_ne`, `wavefront_of_firstOrderRedSol_eq`, `wavefront_of_firstOrderRedSolPrime_zero`, `prop_suff`, `isZeroSlopeAtGamma_iff_redSol_apply_gamma_eq_zero` |
| Corollary 3.1 (``) & Remark 5.1 (``) | `Equivalence.lean` | `cor_equivalence_gt`, `cor_equivalence_eq`, `cor_equivalence_lt_sublinear`, `cor_equivalence_lt_steep`, `isWavefront_mem_Icc_of_alpha_eq_gamma` |
| Lemma 4.1 (``), Corollary 4.1 (``), Remark 4.1 (``) | `FirstOrderThresholds.lean` (+ `PaperLib/.../Threshold.lean`, `Estimates.lean`) | `lem_0101`, `cor_estimates`, `rem_marcelli_papalini` |
| Thresholds `(4.8)`, Lemma 4.2 (``), Remark 4.2, Proposition 4.1 (``) | `FirstOrderThresholds.lean` | `critSpeedC11`, `critSpeedC12`, `critSpeedC31`, `critSpeedC32`, `critSpeedC1`, `lem_problem1`, `critSpeedC1_bounds_remark`, `prop1_iff_of_speed`, `prop1_iff`, `prop1_unique` |
| Proposition 4.2 (``) + formalization note witness | `FirstOrderThresholds.lean` | `prop2_c11_finite`, `prop2_c32_finite_of_hasDerivWithinAt`, `prop2_c32_finite_of_bddAbove`, `prop2_iff_of_speed`, `prop2_iff`, `prop2_c32_eq_top_counterexample` |
| Lemmas 4.3–4.4 (``, ``), Proposition 4.3 (``), Remarks 4.3–4.4, Remark 5.2 (``) | `FirstOrderSolvability.lean` | `betaLeft`, `betaRight`, `betaThreshold`, `lem_c6`, `lem_c6final`, `prop3`, `rem_bounded_interval`, `rem_problem0prime`, `nec_bounds` |
| Example 6.1 (``), part 1 ($\alpha = \gamma = 1/2$) & part 2 ($\alpha = 1/3 < \gamma = 2/3$) | `Examples.lean`, `ExamplesPart2.lean` | `ex2Half_exists_wavefront`, `ex2Half_admissibleSpeedSet_eq_singleton_zero`, `ex2Third_printed_erratum`, `ex2Third_exists_wavefront`, `ex2Third_admissibleSpeedSet_eq_singleton_zero` |
| Example 6.2 (``) & Example 6.3 (``) | `ExamplesPlateaus.lean`, `ExamplesOtherGlobal.lean` | `exOtherNeg_exists_semiWavefrontFromOne`, `exOtherPos_exists_semiWavefrontToZero`, `exOtherGlobal_exists_plateau_wavefront`, `exOther2Neg_isSemiWavefrontFromOne`, `exOther2Global_exists_no_plateau_wavefront` |
| Proposition A.1 `(a)`–`(b)` (``, $\alpha \ge \gamma$) | `AppendixSlopes.lean` | `charRootAlphaPlus`, `charRootAlphaMinus`, `degenSlopeVal`, `prop_reg_alpha_gt`, `prop_reg_alpha_eq` |
| Characteristic-root formalization note (`L1885`) & Proposition A.1 `(c)` ($\alpha < \gamma$) | `AppendixAlphaLt.lean` | `printedCharRootAlpha_erratum`, `wavefront_right_slope_alpha_lt`, `wavefront_left_slope_alpha_lt`, `prop_reg_alpha_lt` |
| Proposition A.1 `(c)` counterexamples, Corollary A.1 (``), Remark A.1 | `Appendix.lean` | `prop_reg_alpha_lt_printed_swap_counterexample`, `prop_reg_alpha_lt_extremal_beta_counterexample`, `cor_slope_alpha`, `cor_slope_alpha_of_differentiableAt`, `cor_slope_alpha_witness`, `rem_appendix_thresholds_of_infinite_slopes`, `rem_appendix_exOtherGlobal_thresholds_eq_zero`, `rem_appendix_example1_critSpeedC11_eq_zero` |

## Verification Scope

- **Axiom hygiene**: Every declaration in `Papers/arxiv_2107_10530/` and
  `PaperLib/Analysis/ODE/SingularFirstOrder/` depends only on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero unproved external
  literature assumptions; the previously external inputs cited by the paper (including Picard–Lindelöf
  shooting, barrier comparisons, Dini-derivative and Marcelli–Papalini integral-slope bounds, and
  endpoint characteristic-root asymptotics from earlier works of Berti–Corli–Malaguti and
  Marcelli–Papalini) are proved directly in `PaperLib/Analysis/ODE/SingularFirstOrder/`.
- **Verified source discrepancies**: Four local discrepancies in `arXiv:2107.10530v1` (the
  unconditional $c_{3.2}^* \in \mathbb{R}$ claim in Proposition 4.2, a sign/level typo in Example
  6.1 part 2, a misplaced $\pm$ sign in `L1885`, and a swapped orientation plus omitted
  $z(\gamma) = \beta_1(c)$ extremal branch in Proposition A.1 `(c)` / Remark A.1) are documented in
  detail in [Formalization Notes](#formalization-notes), each paired with both a formal counterexample and the sharp
  amended theorem.
