# Formalization of `arXiv:2106.08866v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Liouville comparison principle for solutions of semilinear elliptic second-order partial differential inequalities*
- **Author(s)**: Vasilii V. Kurta
- **Copyright**: Copyright © 2021 Vasilii V. Kurta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.08866 (`arXiv:2106.08866v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization (`Papers.arxiv_2106_08866`) covers all compiled definitions, propositions, theorems, remarks, and sharpness examples of `main.tex` (`arXiv:2106.08866v1`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

- **Exact scope & generalizations**:
  - Definitions 1–6, Propositions 1–8, Theorems 1–8, Remarks 1–2, and Examples 1–7 are formalized faithfully on Mathlib `EuclideanSpace ℝ (Fin n)`, `Lp`, `MeasureTheory`, `ContDiff`, and `Opens` carriers. `IsCondenser` (`Capacity.lean`) formalizes the `\mathcal{E} = \mathbb{R}^n` condenser specialization introduced at `main.tex:166–170`.
  - `theorem_1`, `theorem_3`, `theorem_5`, and `theorem_7` generalize cleanly to arbitrary dimension `n : ℕ` without invoking `n ≥ 2`, and `proposition_2` establishes that the constant `\hat{C} > 0` depends only on `n, p, A, \sigma`.
  - Five source discrepancies—Theorem 7 under nonstrict `u ≥ v` a.e. vs. strict `u > v` a.e., the typographical `(w + ε)^{-2}` exponent in displays `(28)`, `(30)`, `(36)` and adjacent unnumbered displays in the proof of Theorem 1, the `"depends only on μ"` uniform-`α` claims in Examples 4 and 5, and the `R ≥ 1` restriction in Inequality `(10)`—are documented with compiling Lean counterexamples/repairs in [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2106_08866` | Root export module re-exporting all 10 leaves |
| [`Defs`](Papers/arxiv_2106_08866/Defs.lean) | Elliptic coefficient fields `IsNonnegEllipticCoeff`, weighted gradients, weighted Sobolev spaces `WLq` and `WLqLoc` |
| [`AlgebraicLemmas`](Papers/arxiv_2106_08866/AlgebraicLemmas.lean) | Signed powers `signedRpow`, monotone ball exhaustion, radial weights `weightCoeff`, `radialPow`, and `weightedLaplacian` |
| [`Solutions`](Papers/arxiv_2106_08866/Solutions.lean) | Weak pairing `energyPairing` and entire weak solutions `IsEntireSolution` (`Definitions 3`, `(3)`, `(4)–(5)`) |
| [`Capacity`](Papers/arxiv_2106_08866/Capacity.lean) | `IsLocLipschitz`, `IsCondenser`, `IsCapAdmissible`, `(L, p)`-capacity, coefficient decay `HasCoeffDecay`, and Propositions 1–8 |
| [`SharpSolutions`](Papers/arxiv_2106_08866/SharpSolutions.lean) | Radial entire solutions (`Examples 2, 4, 5, 7`), rank-one Theorem 7 counterexample, and uniform-`α(μ)` counterexamples for Examples 4–5 |
| [`SharpCapacities`](Papers/arxiv_2106_08866/SharpCapacities.lean) | Two-sided concentric capacity estimates for `weightCoeff` (`Examples 1, 3, 6`) |
| [`CaccioppoliBase`](Papers/arxiv_2106_08866/CaccioppoliBase.lean) | Local gradient/energy integrability, smooth mollification, and core `lipschitz_caccioppoli_step` |
| [`Caccioppoli`](Papers/arxiv_2106_08866/Caccioppoli.lean) | Capacitary Caccioppoli inequalities for `q > 0`, `q > 1`, two-scale `q > 1`, and `q = 1` |
| [`LiouvilleTheorems`](Papers/arxiv_2106_08866/LiouvilleTheorems.lean) | Concentric radial cutoffs, `eCondenserCap_concentric_lt_top`, and Theorems 1–6 |
| [`LinearLiouville`](Papers/arxiv_2106_08866/LinearLiouville.lean) | Theorems 7 (`v < u` a.e.), `theorem_7_density_zero` (`u ≥ v` a.e.), Theorem 8, and `(30)` counterexample |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Equation `(2)` | `IsNonnegEllipticCoeff`, `isNonnegEllipticCoeff_iff` | Symmetric, locally bounded, non-negative definite |
| Definition 1 (`W^{L,q}(\mathcal{Q})`) | `WLq`, `WLq.norm_eq`, `WLq.ofContDiff` | Completion of smooth functions on bounded open `Q` |
| Definition 2 (`W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`) | `WLqLoc`, `WLqLoc.ofContDiff` | Coherent local family across bounded preconnected open sets |
| Definition 3, Equations `(3)`, `(7)` | `IsEntireSolution`, `isEntireSolution_iff`, `isEntireSolution_sub` | Includes systems `(4)–(5)` as `v = 0` / `u = 0` |
| Definition 4 (`\mathrm{Lip}_{\mathrm{loc}}`) | `IsLocLipschitz`, `isLocLipschitz_of_contDiff` | Local Lipschitz condition on compact sets |
| Definition 5 (Condenser) | `IsCondenser`, `isCondenser_concentric` | Non-overlapping closed sets in `\mathbb{R}^n` (`\mathcal{E} = \mathbb{R}^n`, lines 166–170) |
| Definition 6 (`\mathrm{cap}_{L,p}`, `\mathrm{cap}_p`, `(8)`) | `eCondenserCap`, `condenserCap`, `eLaplacianCap`, `laplacianCap` | Extended and real-valued condenser capacities |
| Proposition 1 (`\label{prop1}`, `(9)`) | `proposition_1`, `proposition_1_of_bound` | Sharp bound via annular supremum |
| Inequality `(10)` | `eLaplacianCap_concentric_le_rpow`, `laplacianCap_concentric_le` | Standard `p`-capacity bound `(1 + R^2)^{(n-p)/2}` for `1 ≤ R`; see [Formalization Notes](#formalization-notes) |
| Hypothesis `(11)` & Proposition 2 (`\label{prop2}`, `(12)`) | `HasCoeffDecay`, `proposition_2` | Asymptotic `(L, p)`-capacity decay with uniform `\hat{C}(n, p, A, \sigma)` |
| Theorem 1 (`\label{thm1}`, `(13)`) | `theorem_1` | Proved for all `n : ℕ` (`q > 0`) |
| Proposition 3 (`\label{prop3}`) | `proposition_3` | `\sigma \ge n - 2` gives finite `\liminf \mathrm{cap}_{L,2}` |
| Example 1 (`(14)–(15)`) | `example_1`, `eCondenserCap_weightCoeff_concentric_bounds` | Sharpness of Proposition 3 |
| Theorem 2 (`\label{thm2}`) | `theorem_2` | Follows from `theorem_1` and `proposition_3` |
| Example 2 | `example_2` | Sharpness of Theorem 2 for `0 < q < 1` |
| Theorem 3 (`\label{thm3}`, `(16)`) | `theorem_3` | Proved for all `n : ℕ` (`q > 1`) |
| Proposition 4 (`\label{prop4}`) | `proposition_4` | `-2 < \sigma < n - 2`, `p \ge 2n/(\sigma+2)` |
| Proposition 5 (`\label{prop5}`) | `proposition_5` | Subcritical `q \le (n - \nu(\sigma+2))/(n - \sigma - 2)` |
| Example 3 (`(17)–(18)`) | `example_3` | Sharpness of Propositions 4 and 5 |
| Theorem 4 (`\label{thm4}`) & Remark 1 | `theorem_4`, `theorem_2` | Subcritical `1 < q < n/(n - \sigma - 2)`; `\sigma \ge n - 2` in `theorem_2` |
| Example 4 | `example_4`, `example_4_uniform_alpha_counterexample` | Sharpness of `\sigma > -2`; `\alpha` depends on `(n, q, \sigma, \mu)`, see [Formalization Notes](#formalization-notes) |
| Theorem 5 (`\label{thm5}`, `(19)`) | `condenserCapProduct`, `realCondenserCapProduct`, `theorem_5` | Two-scale capacity criterion for `q > 1`, all `n : ℕ` |
| Example 5 | `example_5`, `example_5_uniform_alpha_counterexample` | Sharpness of `q \le n/(n - \sigma - 2)`; `\alpha` depends on `(n, q, \sigma, \mu)`, see [Formalization Notes](#formalization-notes) |
| Proposition 6 (`\label{prop6}`) | `proposition_6` | Two-scale capacity bound for `p_1, p_2` |
| Proposition 7 (`\label{prop7}`) | `proposition_7` | Critical/subcritical two-scale capacity bound |
| Example 6 (`(20)–(23)`) | `example_6`, `eCondenserCap_weightCoeff_double_concentric_bounds` | Sharpness of Propositions 6 and 7 |
| Theorem 6 (`\label{thm6}`) & Remark 2 | `theorem_6`, `example_3`, `example_4`, `example_5` | Critical case `q = n/(n - \sigma - 2)` included |
| Theorem 7 (`\label{thm7}`) | `theorem_7`, `theorem_7_density_zero`, `theorem_7_counterexample_of_ae_le` | Repaired `v < u` a.e. + sharp density-zero + counterexample; see [Formalization Notes](#formalization-notes) |
| Proposition 8 (`\label{prop8}`) | `proposition_8` | `\sigma > -2` implies `(24)` |
| Theorem 8 (`\label{thm8}`) | `theorem_8` | Unconditional `u = v` a.e. under `u \ge v` a.e., `\sigma > -2` |
| Example 7 | `example_7` | Sharpness of Theorems 7, 8 and Proposition 8 |
| Caccioppoli estimates (`(26)–(72)`) | `caccioppoli_q_gt_zero`, `caccioppoli_q_gt_one`, `caccioppoli_two_scale`, `caccioppoli_q_eq_one_measure`, `caccioppoli_q_gt_zero_literal_counterexample` | Includes smooth counterexample for literal `(w+\varepsilon)^{-2}` in `(30)` |

## Formalization Notes

All references below are to the compiled source text in `main.tex` (`arXiv:2106.08866v1`).

### 1. Theorem 7: `u \ge v` a.e. vs. `u > v` a.e.

- **Location**: `main.tex` (`arXiv:2106.08866v1`), Theorem 7 (`\label{thm7}`, lines 717–727) and its proof (lines 1467–1560), as well as the corollary remark for Theorem 8 (`\label{thm8}`, lines 741–752).
- **Discrepancy**: The statement of Theorem 7 assumes the nonstrict inequality `u \ge v` a.e. in `\mathbb{R}^n` together with `\liminf_{R \to \infty} \mathrm{cap}_{L,2}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n) R^{-n} = 0` (`(24)`), and concludes `u = v` a.e. However, line 1470 of the proof assumes the strict inequality `u(x) > v(x)`, which is used in `(70)`–`(72)` to pass from `w(w + \varepsilon)^{-1}` to `1` over all of `B_{R/2}` and deduce `c_3 \mathrm{cap}_{L,2}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n) \ge R^n`.
- **Counterexample**: When only `u \ge v` a.e. holds, degenerating non-negative definite coefficients allow nontrivial entire solutions with zero normalized `(L, 2)`-capacity limit. Specifically, in every dimension `n \ge 2`, taking the rank-one coefficient matrix `a(x) = 2(1 + x_0^2)^{5/4} \mathbf{1}_{\{|x_k| \le 1 \,\forall k \neq 0\}}(x) \, e_0 \otimes e_0` localized to a slab of bounded cross-section and a smooth compactly-cross-sectioned solution `u(x) \ge 0` (with `v = 0`) that is strictly positive on `[-1/2, 1/2]^n`, the `(L, 2)`-capacity of `(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R)` satisfies `\mathrm{cap}_{L,2}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n) R^{-n} \to 0`, yet `u \neq 0` on a set of positive measure.
  - **Verified Lean witness**: [`theorem_7_counterexample_of_ae_le`](Papers/arxiv_2106_08866/SharpSolutions.lean#L867) in [`SharpSolutions.lean`](Papers/arxiv_2106_08866/SharpSolutions.lean).
- **Repaired and sharp results**:
  - [`theorem_7`](Papers/arxiv_2106_08866/LinearLiouville.lean#L72) in [`LinearLiouville.lean`](Papers/arxiv_2106_08866/LinearLiouville.lean) formalizes Theorem 7 faithfully under the strict assumption `v < u` a.e. (and holds in every dimension `n : \mathbb{N}`).
  - [`theorem_7_density_zero`](Papers/arxiv_2106_08866/LinearLiouville.lean#L133) establishes the sharp asymptotic density-zero conclusion under the literal nonstrict inequality `u \ge v` a.e.: `\liminf_{R \to \infty} \mathrm{vol}(\{x \in B_{R/2} : v(x) < u(x)\}) R^{-n} = 0`.
  - [`theorem_8`](Papers/arxiv_2106_08866/LinearLiouville.lean#L562) confirms that Theorem 8 itself holds unconditionally under the literal nonstrict hypothesis `u \ge v` a.e. whenever `n \ge 2` and the coefficient decay condition `(11)` holds with `\sigma > -2` (proved directly by annular sublinear Caccioppoli iteration and dominated convergence, bypassing the deduction from Theorem 7 on line 741).

### 2. Nonlinear-Term Exponent in Displays `(28)`, `(30)`, `(36)` and Adjacent Unnumbered Displays

- **Location**: `main.tex` (`arXiv:2106.08866v1`), proof of Theorem 1: unnumbered display after `(27)` (lines 840–848), `(28)` (lines 857–865), `(30)` (lines 877–887), unnumbered display defining `I(R)` (lines 948–951), and `(36)` (lines 959–962).
- **Discrepancy**: In `(26)` (lines 814–823) and `(27)` (lines 827–837), the nonlinear difference integral correctly appears as `\int_{B_R} (|u|^{q-1}u - |v|^{q-1}v)(w + \varepsilon)^{-1} \varphi^2 \,dx`. In the subsequent displays (line 847, `(28)` line 864, `(30)` line 886, `I(R)` line 950, and `(36)` line 961), the exponent on `(w + \varepsilon)` is printed as `-2` rather than `-1`. Under `(w + \varepsilon)^{-2}`, choosing `u = \delta u_0`, `v = 0`, and `\varepsilon = \delta \to 0^+` for a radial entire solution `(u_0, 0)` scales the gradient integral on the left-hand side of `(30)` like `O(1)` while scaling the right-hand side like `\delta^{-1} \to +\infty`, violating `(30)`.
- **Counterexample**: For `n = 2`, `q = 1`, `R = 2`, smooth uniformly elliptic radial coefficients `a(x) = (1 + |x|^2)^{2} I_2` (`weightCoeff (-4)`), `u_0(x) = (1 + |x|^2)^{-1/2}`, `u = \delta u_0`, `v = 0`, and sufficiently small `\varepsilon = \delta > 0`, the literal `(30)` inequality with exponent `-2` on the right-hand side fails strictly.
  - **Verified Lean witness**: [`caccioppoli_q_gt_zero_literal_counterexample`](Papers/arxiv_2106_08866/LinearLiouville.lean#L756) in [`LinearLiouville.lean`](Papers/arxiv_2106_08866/LinearLiouville.lean).
- **Valid formulation**: Formalized with the consistent exponent `(w + \varepsilon)^{-1}` in [`caccioppoli_q_gt_zero`](Papers/arxiv_2106_08866/Caccioppoli.lean#L377) and [`caccioppoli_q_gt_zero_integrable_I`](Papers/arxiv_2106_08866/Caccioppoli.lean#L340) in [`Caccioppoli.lean`](Papers/arxiv_2106_08866/Caccioppoli.lean).

### 3. Example 4: Parameter Dependence of `\alpha`

- **Location**: `main.tex` (`arXiv:2106.08866v1`), Example 4 (lines 512–522).
- **Discrepancy**: Example 4 considers `n \ge 2`, `q > 1`, `\sigma \le -2`, and `(n - \sigma - 2)/2 > \mu > -(\sigma + 2)/2`, and states that `(u, v)` with `u(x) = \alpha (1 + |x|^2)^{-\mu}` and `v(x) = 0` is an entire solution for the operator `(14)` where "`\alpha` is a sufficiently small positive constant which depends only on `\mu`" (lines 519–521). However, the pointwise differential inequality `L_\sigma u + u^q \le 0` forces `\alpha` to depend also on `q` and `\sigma` (and, in general, `n`), so no positive `\alpha(\mu)` works uniformly across all admissible `(q, \sigma)`.
- **Counterexample**: Fix `n = 2` and `\mu = 1`. Given any `\alpha > 0`, choosing `\delta = 1 / (k + 14)` sufficiently small with `q = 1 + \delta > 1` and `\sigma = -2 - \delta \le -2` satisfies all hypotheses (`-(\sigma + 2)/2 = \delta/2 < 1 < 1 + \delta/2 = (n - \sigma - 2)/2`), yet evaluating at `|x|^2 = \delta^{-1} - 1` yields `L_\sigma u(x) + u(x)^q = \alpha \delta^{1+\delta}(\alpha^\delta - 2(3 - \delta)\delta^{1 - 3\delta/2}) > 0` once `\alpha^\delta > 6\sqrt{\delta}`, so `(u, 0)` fails to be an entire solution.
  - **Verified Lean witness**: [`example_4_uniform_alpha_counterexample`](Papers/arxiv_2106_08866/SharpSolutions.lean#L990) in [`SharpSolutions.lean`](Papers/arxiv_2106_08866/SharpSolutions.lean).
- **Valid formulation**: [`example_4`](Papers/arxiv_2106_08866/SharpSolutions.lean#L247) in [`SharpSolutions.lean`](Papers/arxiv_2106_08866/SharpSolutions.lean) establishes existence of `\alpha > 0` depending on `(n, q, \sigma, \mu)` for every admissible parameter tuple.

### 4. Example 5: Parameter Dependence of `\alpha`

- **Location**: `main.tex` (`arXiv:2106.08866v1`), Example 5 (lines 565–574).
- **Discrepancy**: Example 5 considers `n \ge 2`, `n - 2 > \sigma > -2`, `q > n / (n - \sigma - 2)`, and `(n - 2 - \sigma)/2 > \mu \ge (\sigma + 2)/(2(q - 1))`, and states that `(u, v)` with `u(x) = \alpha (1 + |x|^2)^{-\mu}` and `v(x) = 0` is an entire solution for `(14)` where "`\alpha` is a sufficiently small positive number which depends only on `\mu`" (lines 571–573). As in Example 4, the admissible upper bound on `\alpha` vanishes as `\sigma` approaches `n - 2 - 2\mu`, so `\alpha > 0` cannot be chosen independently of `(q, \sigma)`.
- **Counterexample**: Fix `n = 3` and `\mu = 1/4`. Given any `\alpha > 0`, taking `q = 7`, `\delta = \min(1/10, (\alpha^6/4)^2)`, and `\sigma = 1/2 - \delta` satisfies all hypotheses (`-2 < \sigma < 1`, `3/(1 - \sigma) < 7`, and `(\sigma + 2)/12 \le 1/4 < (1 - \sigma)/2`), yet evaluating at `|x|^2 = \delta^{-1} - 1` yields `\alpha^6 > \frac{4 - \delta}{2}\delta^{3/4 - \delta/2}` since `\sqrt{\delta} \le \alpha^6/4`, giving `L_\sigma u(x) + u(x)^7 > 0` and refuting the entire-solution inequality.
  - **Verified Lean witness**: [`example_5_uniform_alpha_counterexample`](Papers/arxiv_2106_08866/SharpSolutions.lean#L1082) in [`SharpSolutions.lean`](Papers/arxiv_2106_08866/SharpSolutions.lean).
- **Valid formulation**: [`example_5`](Papers/arxiv_2106_08866/SharpSolutions.lean#L270) in [`SharpSolutions.lean`](Papers/arxiv_2106_08866/SharpSolutions.lean) establishes existence of `\alpha > 0` depending on `(n, q, \sigma, \mu)` for every admissible parameter tuple.

### 5. Inequality `(10)`: Restriction to `1 \le R`

- **Location**: `main.tex` (`arXiv:2106.08866v1`), Inequality `(10)` (lines 224–228).
- **Discrepancy**: The cited background `p`-capacity bound `\mathrm{cap}_p(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n) \le C(1 + R^2)^{(n-p)/2}` is stated for all `R > 0`, which fails as `R \to 0^+` whenever `p > n` (since the left-hand side scales as `R^{n-p} \to +\infty` while the right-hand side approaches `C`).
- **Valid formulation**: [`laplacianCap_concentric_le`](Papers/arxiv_2106_08866/Capacity.lean) proves the `(1 + R^2)^{(n-p)/2}` bound for `1 \le R` (which suffices for Proposition 2's large-`R` asymptotics), while [`eLaplacianCap_concentric_le_rpow`](Papers/arxiv_2106_08866/Capacity.lean) proves the exact `R^{n-p}` upper bound for all `R > 0`.
