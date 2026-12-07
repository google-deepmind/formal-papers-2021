# Green's Function for the Fractional KdV Equation on the Periodic Domain via Mittag-Leffler's Function (`arXiv:2101.02269v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Green's function for the fractional KdV equation on the periodic domain via Mittag-Leffler's function*
- **Author(s)**: Uyen Le, Dmitry E. Pelinovsky
- **Copyright**: Copyright © 2021 Uyen Le, Dmitry E. Pelinovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02269 (`arXiv:2101.02269v2`); DOI: https://doi.org/10.1515/fca-2021-0063; Fract. Calc. Appl. Anal., Vol. 24, No 5 (2021), pp. 1507-1534
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview

This directory formalizes in Lean 4 (`v4.36.0`) the analytical theory of the $2\pi$-periodic
Green's function
$$G_{\mathbb{T}}(c, \alpha, x)
  = \frac{1}{2\pi} \sum_{n \in \mathbb{Z}} \frac{\mathrm{e}^{\mathrm{i} n x}}{c + |n|^\alpha}
  = \frac{1}{2\pi c} + \frac{1}{\pi} \sum_{n = 1}^\infty \frac{\cos(n x)}{c + n^\alpha}$$
associated with the fractional KdV operator $(c + D^\alpha) G = \delta$ on $\mathbb{T} = [-\pi, \pi]$
for wave speed $c > 0$ and fractional dispersion exponent $\alpha > 0$, as developed by Uyen Le and
Dmitry E. Pelinovsky in `arXiv:2101.02269v2` (`GreenFunction.tex`).

- **Canonical carriers**: Periodic Sobolev spaces use `TauCeti.CircleSobolev (α / 2) ℂ` over
  `AddCircle (2 * Real.pi)` (`Mathlib.Analysis.Fourier.AddCircle`), Mittag-Leffler functions use
  `Real.mittagLeffler` / `Complex.mittagLeffler` (`PaperLib.Analysis.SpecialFunctions.MittagLeffler`),
  and symmetric decreasing rearrangements on the circle use `MeasureTheory.periodicSymmRearr`
  (`PaperLib.Analysis.Sobolev.CircleRearrangement`).
- **Expository conjectures and numerical figures**: **Conjecture 1** (`GreenFunction.tex:196`) and
  **Conjecture 2** (`GreenFunction.tex:204`) are stated by the authors as open conjectures for
  general supercritical exponents $\alpha \in (2, 4]$; their analytically proved special cases in
  the paper ($\alpha = 4$ periodic oscillatory roots and non-monotonicity in Appendix B, and
  $\alpha = 4$ whole-line closed form and zeros in Remark B.1) are formalized in full in
  `AppendixBRoots.lean` and `AppendixB.lean`. The MATLAB root approximations and figure plots in
  Section 5 (`GreenFunction.tex:640`–`693`) and Remark B.2 (`GreenFunction.tex:908`–`921`) are
  numerical illustrations of the analytical formulas proved in Sections 3–5 and Appendices A–C.

---

## Formalization Notes

Six localized statement/display discrepancies in `arXiv:2101.02269v2` (`GreenFunction.tex`) are
formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
their literal printed forms and paired with sharp repaired theorems so that **Theorem 1**
(`thm_main`) and all downstream propositions hold unconditionally:

1. **Domain of $x$ in Lemma 2.4 and Eq. (2.7) (`GreenFunction.tex:335`)**:
   Eq. (2.7) writes $E_\alpha(-x^\alpha)$ for all $x \in \mathbb{R}$, whereas the cosine integral
   is even in $x$ and equals $E_\alpha(-|x|^\alpha)$. At the integer exponent $\alpha = 1$ and
   $x = -1$, $E_1(-(-1)^1) = \mathrm{e} \neq \mathrm{e}^{-1}$. Disproved in
   `Papers.arxiv_2101_02269.not_lem_2_4_as_printed` and proved in repaired forms for $x \ge 0$
   (`Papers.arxiv_2101_02269.lem_2_4_repaired_nonneg`) and all $x \in \mathbb{R}$ via $|x|^\alpha$ (`Papers.arxiv_2101_02269.lem_2_4_repaired_abs`).
2. **Integral prefactor $\frac{1}{\pi c}$ vs. $\frac{1}{\pi}$ in Propositions 3.1 & 3.2 and Eqs. (4.2), (4.6) (`GreenFunction.tex:367,434,492,548`)**:
   In Eq. (3.1), only the $n = 0$ Fourier mode carries $\frac{1}{2\pi c}$, while the $n \ge 1$
   modes have prefactor $\frac{1}{\pi}$ without $\frac{1}{c}$; the same $\frac{1}{\pi c}$ factor
   is printed in Eq. (4.2) and Eq. (4.6), whereas the subsequent integration-by-parts Eqs. (4.1),
   (4.3), (5.1), (5.2), and (C.1) are exact as printed (because
   $\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(-c t^\alpha) = -c t^{\alpha - 1} E_{\alpha, \alpha}(-c t^\alpha)$
   supplies a genuine $-\frac{1}{c}$ factor). Disproved as printed in `Papers.arxiv_2101_02269.not_prop_3_1_as_printed`,
   `Papers.arxiv_2101_02269.not_prop_3_2_as_printed`, `Papers.arxiv_2101_02269.not_eq_4_2_as_printed`, and `Papers.arxiv_2101_02269.not_eq_4_7_as_printed`, and proved with
   the sharp $\frac{1}{\pi}$ prefactor in `Papers.arxiv_2101_02269.prop_3_1_repaired`, `Papers.arxiv_2101_02269.prop_3_2_repaired`, and
   `Papers.arxiv_2101_02269.hasDerivAt_greenPeriodic_Ioo`.
3. **Exponent upper bound $\alpha \le 2$ in Lemma 4.1 and Eq. (4.10) (`GreenFunction.tex:606`)**:
   The periodic fractional Pólya–Szegő inequality cited from Claasen–Johnson (2019) requires
   $\alpha \in (1, 2]$ ($s = \alpha/2 \in (1/2, 1]$). For $\alpha = 4$ and $c = 81/4$, unique
   variational minimization (`variational_minimizer_greenCircleSobolev`) together with
   `deriv_greenPeriodic_four_pos_counterexample` refutes both the homogeneous and inhomogeneous
   inequalities without $\alpha \le 2$. Disproved in `Papers.arxiv_2101_02269.not_lem_4_1_as_printed` and
   `Papers.arxiv_2101_02269.not_lem_4_1_inhomogeneous_as_printed`, and proved for $\alpha \in (1, 2]$ in `Papers.arxiv_2101_02269.lem_4_1_repaired`.
4. **Missing $\sqrt{c}$ in Eq. (A.7) (`GreenFunction.tex:763`)**:
   Eq. (A.7) prints $G_{\mathbb{T}}(c, 2, \pi) = \frac{1}{2\sinh(\sqrt{c}\pi)}$ instead of
   $\frac{1}{2\sqrt{c}\sinh(\sqrt{c}\pi)}$ (omitting the $\sqrt{c}$ present in Eq. A.5). Disproved
   at $c = 4$ in `Papers.arxiv_2101_02269.not_eq_A8_as_printed` and proved in `Papers.arxiv_2101_02269.greenPeriodic_two_pi`.
5. **Exponent $n^2$ vs. $n^4$ in Eqs. (B.5)–(B.6) (`GreenFunction.tex:843,847`)**:
   The intermediate Fourier series displays at $\alpha = 4$ print denominator $4 a^4 + n^2$ instead
   of $4 a^4 + n^4$ (while the closed forms on the right-hand sides are exact). Disproved at
   $a = 1$ ($c = 4$) in `Papers.arxiv_2101_02269.not_eq_B6_B7_as_printed` and proved in `Papers.arxiv_2101_02269.greenPeriodic_four_zero_and_pi`.
6. **Contour-shift remainder for $I_1(a, b)$ (unnumbered display after Eq. C.4, `GreenFunction.tex:961`) and logarithmic inversion Eqs. (C.6)–(C.7)**:
   Shifting the $\mathrm{sech}^2(t/2)\cosh(at)\mathrm{e}^{\mathrm{i}bt}$ integral from
   $\mathbb{R}$ to $\mathbb{R} + 2\pi\mathrm{i}$ across the double pole at $z = \pi\mathrm{i}$
   produces a boundary integral along $\mathrm{Im}\, z = 2\pi$ bounded by $\mathcal{O}(\mathrm{e}^{-2\pi b})$
   rather than $\mathcal{O}(\mathrm{e}^{-3\pi b})$, and at $a = 1/4$ where $\cos(2\pi a) = 0$ the
   remainder contains a $-2\sqrt{2}\pi(b - 1/4)\mathrm{e}^{-3\pi b}$ term. Disproved in
   `Papers.arxiv_2101_02269.not_eq_C5_remainder_as_printed` and proved with the sharp $\mathcal{O}(\mathrm{e}^{-2\pi b})$
   bound in `Papers.arxiv_2101_02269.appendix_c_I1_contour_bound` and `Papers.arxiv_2101_02269.appendix_c_I1_uniform_bound`. Furthermore, all
   remaining Appendix C results—the exact Eq. (C.1) remainder decomposition of
   $G_{\mathbb{T}}(c, \alpha, \pi)$ (`appendix_c_eq_C1_greenPeriodic_pi`), the $I_2(a, b)$
   integration-by-parts bound (unnumbered display after Eq. C.4), $I(a, b) = 0$ root existence and
   Eq. (C.5) asymptotics (`appendix_c_zero_asymptotic`, `appendix_c_zero_rel_asymptotic`), and
   subcritical root existence near $\alpha = 2^+$ with the logarithmic inversion asymptotics
   Eqs. (C.6)–(C.7) (`appendix_c_exists_subcritical_root_near_two`, `appendix_c_eq_C8_C9_asymptotic`,
   `witness_appendix_c_eq_C8_C9_asymptotic`)—are proved in full in `AppendixCBase.lean`,
   `AppendixC.lean`, and `AppendixCAlpha.lean` (noting, as remarked by the authors at
   `GreenFunction.tex:993`–`995`, that Eq. C.7 characterizes the zero of the leading-order
   integral $I(a, b)$ in Eq. C.1 without analyzing the remainder integral between
   $G_{\mathbb{T}}(\pi)$ and $I(a, b)$).

---

## Module Architecture

### Paper Modules (`Papers/arxiv_2101_02269*`)

| Module | LOC | Scope in `GreenFunction.tex` (`arXiv:2101.02269v2`) |
| :--- | ---: | :--- |
| `Papers/arxiv_2101_02269.lean` | 58 | Umbrella module re-exporting all eight top-level paper sub-modules (transitively all 12 sub-modules) |
| `Papers/arxiv_2101_02269/Defs.lean` | 1,187 | Sections 1 & 2: Fourier partial sums, conditional ($\alpha > 0$) and absolute ($\alpha > 1$) convergence, distributional fundamental-mode identity, Lemmas 2.1–2.4, Remarks 2.1–2.4, and `not_lem_2_4_as_printed` |
| `Papers/arxiv_2101_02269/IntegralRep.lean` | 1,457 | Section 3: Poisson-cosine kernel bounds, repaired Mittag-Leffler integral representations (Propositions 3.1 & 3.2), `not_prop_3_1_as_printed`, `not_prop_3_2_as_printed`, and Remark 3.1 |
| `Papers/arxiv_2101_02269/Section4Subcritical.lean` | 1,332 | Section 4 (Part I) & Section 5: Eqs. (4.3), (5.1), (5.2), Proposition 4.1, Remark 4.1, repaired parametric differentiation Eq. (4.6), Eqs. (4.2) & (4.6) disproofs, Proposition 4.2, and origin blowup for $\alpha \in (0, 1]$ |
| `Papers/arxiv_2101_02269/MainTheorem.lean` | 1,298 | Section 4 (Part II) & Section 1 main result: variational minimizer on `TauCeti.CircleSobolev (α / 2) ℂ`, Remark 4.2, Definition 4.1, repaired Lemma 4.1, `not_lem_4_1_as_printed`, `not_lem_4_1_inhomogeneous_as_printed`, Proposition 4.3, **Theorem 1** (`thm_main`), and witnesses |
| `Papers/arxiv_2101_02269/AppendixA.lean` | 926 | Appendix A: exact hyperbolic closed form at $\alpha = 2$, second-order ODE and jump condition, `not_eq_A8_as_printed`, Proposition A.1, smoothness at $\pi$, and Prudnikov–Brychkov–Marichev integral 2.5.46(7) |
| `Papers/arxiv_2101_02269/AppendixBBase.lean` | 570 | Appendix B (Part I): exact closed form Eq. (B.4), derivative Eq. (B.3), fourth-order ODE & BCs Eqs. (B.1)–(B.2), endpoint values Eqs. (B.5)–(B.6), and `not_eq_B6_B7_as_printed` |
| `Papers/arxiv_2101_02269/AppendixBRoots.lean` | 689 | Appendix B (Part II): transcendental root sequence Eq. (B.7), derivative sign equivalence Eq. (B.8), Proposition B.1 (`prop_appendix_b`), and `deriv_greenPeriodic_four_pos_counterexample` |
| `Papers/arxiv_2101_02269/AppendixB.lean` | 293 | Appendix B (Part III): re-exports `AppendixBBase` & `AppendixBRoots`, large-$a$ asymptotic Eq. (B.10), and whole-line Remark B.1 / Conjecture 2 at $\alpha = 4$ |
| `Papers/arxiv_2101_02269/AppendixCBase.lean` | 700 | Appendix C (Part I): parameters $(a, b)$ Eq. (C.3), leading-order bridge Eq. (C.1), integral split Eq. (C.4), and fourfold IBP asymptotic $I_2(a, b) = -a/b^2 + \mathcal{O}(a/b^4)$ |
| `Papers/arxiv_2101_02269/AppendixCContour.lean` | 670 | Appendix C (Part II): Cauchy rectangle strip-shift residue identity across $z = \pi\mathrm{i}$ and boundary kernel parameterizations |
| `Papers/arxiv_2101_02269/AppendixC.lean` | 981 | Appendix C (Part III): re-exports `AppendixCBase` & `AppendixCContour`, $I_1$ contour-shift & uniform $\mathcal{O}(\mathrm{e}^{-2\pi b})$ bounds, `not_eq_C5_remainder_as_printed`, and $I(a, b) = 0$ root existence & Eq. (C.5) asymptotic (`appendix_c_zero_asymptotic`) |
| `Papers/arxiv_2101_02269/AppendixCAlpha.lean` | 1,469 | Appendix C (Part IV): Eq. (C.1) remainder decomposition for $2 < \alpha < 6$, Eq. (C.5) relative asymptotic, subcritical root existence near $\alpha = 2^+$, and logarithmic asymptotics Eqs. (C.6)–(C.7) (`appendix_c_eq_C8_C9_asymptotic`) |

### Supporting General-Theory Modules (`PaperLib/`)

| Module | LOC | Mathematical Content |
| :--- | ---: | :--- |
| `PaperLib/Analysis/SpecialFunctions/MittagLefflerHankel.lean` | 1,260 | Hankel/sectorial contour integral representation and large-argument power-decay bounds for $E_{\alpha, \beta}(-x)$ ($0 < \alpha < 2$ and $\alpha \ge 2$) |
| `PaperLib/Analysis/SpecialFunctions/MittagLefflerPollard.lean` | 828 | Pollard's spectral measure and complete monotonicity of $x \mapsto E_\alpha(-x)$ on $[0, \infty)$ for $\alpha \in (0, 1]$, plus strict positivity of $E_{\alpha, \alpha}(-x)$ for $\alpha \in (0, 1]$ |
| `PaperLib/Analysis/SpecialFunctions/MittagLefflerLaplace.lean` | 575 | Laplace transform identity $\int_0^\infty \mathrm{e}^{-st} t^{\alpha - 1} E_{\alpha, \alpha}(-c t^\alpha)\,\mathrm{d}t = (s^\alpha + c)^{-1}$ across both $0 < \alpha \le 2$ and $\alpha > 2$ ($c^{1/\alpha}\cos(\pi/\alpha) < s$) |
| `PaperLib/Analysis/SpecialFunctions/MittagLefflerCosine.lean` | 1,198 | Cosine integral representation of $E_\alpha(-|x|^\alpha)$ for $\alpha \in (0, 2)$, limit at $+\infty$, and explicit breakdown at $\alpha = 3, x = 0$ |
| `PaperLib/Analysis/Sobolev/CircleRearrangement.lean` | 872 | Periodic symmetric decreasing rearrangement `MeasureTheory.periodicSymmRearr` on $\mathbb{R} / 2\pi\mathbb{Z}$, equimeasurability, layer-cake identity, and $L^p$ preservation |
| `PaperLib/Analysis/Sobolev/CircleRieszRearrangement.lean` | 1,056 | Baernstein polarization on `AddCircle (2 * Real.pi)` and Riesz rearrangement inequality for symmetric decreasing kernels on the circle |
| `PaperLib/Analysis/Sobolev/CirclePolyaSzego.lean` | 1,115 | Periodic fractional Pólya–Szegő inequality $\|\tilde{u}\|_{\dot{H}^{\alpha/2}(\mathbb{T})}^2 \le \|u\|_{\dot{H}^{\alpha/2}(\mathbb{T})}^2$ on `TauCeti.CircleSobolev (α / 2) ℂ` for $\alpha \in (1, 2]$ |
| `PaperLib/Analysis/SpecialFunctions/HyperbolicCotangent.lean` | — | Real and complex $\coth$ / `mulCoth` identities used in Appendix A |
| `PaperLib/Analysis/SpecialFunctions/HyperbolicSecant.lean` | — | Real and complex $\mathrm{sech}$, $\mathrm{csch}$, $\csc$ identities and derivatives used in Appendices A and C |
| `PaperLib/Analysis/Complex/HardySpace/HalfPlane.lean` | — | Half-plane complex-analytic helpers used in Appendix C contour analysis |

---

## Declaration Map (`GreenFunction.tex` → Lean 4)

| Paper Item (`GreenFunction.tex`) | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- |
| Periodic Green's function Eqs. (1.3)–(1.4) (`L109`–`117`) | `greenPartialSum`, `greenPeriodic`, `hasSum_and_tendsto_greenPeriodic_of_one_lt`, `tendsto_greenPartialSum_of_mem_Icc_ne_zero`, `greenPartialSum_fundamental_mode`, `greenPeriodic_fundamental_mode_of_one_lt` | `Defs.lean` |
| **Theorem 1** (`L142`–`146`) | `thm_main` (with concrete witnesses `witness_thm_main_half`, `witness_thm_main_three_halves`, `witness_thm_main_two`) | `MainTheorem.lean` |
| Critical speed $c_\alpha = (\cos(\pi / \alpha))^{-\alpha}$ Eq. (3.9) (`L437`–`440`) | `criticalSpeed`, `criticalSpeed_gt_one`, `criticalSpeed_four` | `Defs.lean` |
| **Lemma 2.1** (Eq. 2.3, `L252`–`268`) | `lem_2_1_deriv_mittagLeffler`, `lem_2_1_deriv_mittagLeffler_complex` | `Defs.lean` |
| **Lemma 2.2** (Eq. 2.4, `L270`–`281`) & Remark 2.1 (`L283`–`294`) | `lem_2_2_pollard_complete_monotone`, `rem_2_2_nonneg_self`, `rem_2_1_bernstein_widder` | `Defs.lean` |
| **Lemma 2.3** (Eqs. 2.5–2.6, `L297`–`315`) & Remark 2.2 (`L317`–`319`) | `lem_2_3_asymptotics_lt_two`, `lem_2_3_asymptotics_ge_two`, `rem_2_2_deriv_asymptotics` | `Defs.lean` |
| Remark 2.3 (`L321`–`333`) | `rem_2_1_exp_and_cos`, `rem_2_3_explicit_cases`, `rem_2_3_one_terms_zero` | `Defs.lean` |
| **Lemma 2.4** (Eq. 2.7, `L335`–`342`) & Remark 2.4 (`L343`–`354`) | `lem_2_4_repaired_nonneg`, `lem_2_4_repaired_abs`, `not_lem_2_4_as_printed`, `rem_2_4_three_zero_discrepancy` | `Defs.lean` |
| **Proposition 3.1** (Eq. 3.1, `L367`–`376`) | `prop_3_1_repaired`, `not_integrableOn_prop_3_1_at_zero_of_le_one`, `not_prop_3_1_as_printed` | `IntegralRep.lean` |
| **Proposition 3.2** (`L434`–`443`) & Remark 3.1 (`L457`–`460`) | `prop_3_2_repaired`, `not_prop_3_2_as_printed`, `rem_3_1_supercritical_bounded`, `rem_3_1_not_integrable_supercritical` | `IntegralRep.lean` |
| Origin blowup for $\alpha \in (0, 1]$ (`L467`–`470`) | `tendsto_greenPeriodic_nhdsWithin_zero_atTop` | `Section4Subcritical.lean` |
| Eqs. (4.2), (4.3), (5.1), (5.2) & **Proposition 4.1** (`L479`–`520`) | `greenPeriodic_pi_eq_alternating_series`, `greenPeriodic_pi_eq_mittagLefflerOne_integral`, `not_eq_4_2_as_printed`, `prop_4_1` | `Section4Subcritical.lean` |
| Remark 4.1 (`L522`–`529`) | `rem_4_1_positivity_via_pollard` | `Section4Subcritical.lean` |
| **Proposition 4.2** (`L536`–`552`) & Eq. (4.6) | `hasDerivAt_greenPeriodic_Ioo`, `prop_4_2`, `not_eq_4_7_as_printed` | `Section4Subcritical.lean` |
| Variational problem Eqs. (4.7)–(4.8) (`L564`–`583`) | `greenEnergyFunctional`, `greenEnergyFunctional_equiv_norm_sq`, `greenVariationalObjective`, `greenCircleSobolev`, `toContinuousMap_greenCircleSobolev`, `variational_minimizer_greenCircleSobolev`, `greenBilinearForm`, `variational_euler_lagrange_iff` | `MainTheorem.lean` |
| Remark 4.2 (`L584`–`586`) | `rem_4_2_dirac_delta_sobolev_duality` | `MainTheorem.lean` |
| **Definition 4.1** (Eq. 4.9, `L591`–`604`) | `def_4_1_properties`, `def_4_1_eq_on_Icc` | `MainTheorem.lean` |
| **Lemma 4.1** (Eq. 4.10, `L606`–`612`) | `lem_4_1_repaired`, `not_lem_4_1_as_printed`, `not_lem_4_1_inhomogeneous_as_printed` | `MainTheorem.lean` |
| **Proposition 4.3** (`L554`–`558`) | `prop_4_3_le_two`, `prop_4_3` | `MainTheorem.lean` |
| **Appendix A / Proposition A.1** (Eqs. A.1–A.7, `L712`–`773`) | `greenAlphaTwoClosedForm`, `greenPeriodic_two_eq_closedForm`, `greenPeriodic_two_zero`, `greenPeriodic_two_eq_initial_value`, `greenPeriodic_two_pi`, `not_eq_A8_as_printed`, `hasDerivAt_greenPeriodic_two_Ioo`, `greenPeriodic_two_ode_off_zero`, `greenPeriodic_two_jump_at_zero`, `rem_appendix_a_smooth_at_pi`, `prop_appendix_a`, `integral_exp_mul_cos_div_one_add_exp_sq` | `AppendixA.lean` |
| **Appendix B** Eqs. (B.1)–(B.6) (`L787`–`850`) | `alphaFourScale`, `greenAlphaFourProfile`, `greenAlphaFourClosedForm`, `greenPeriodic_four_eq_closedForm`, `hasDerivAt_greenPeriodic_four_Ioo`, `greenPeriodic_four_ode_and_bc`, `greenPeriodic_four_zero_and_pi`, `not_eq_B6_B7_as_printed` | `AppendixBBase.lean` |
| **Appendix B / Proposition B.1** (Eqs. B.7–B.9, `L852`–`902`) | `greenPeriodic_four_pi_eq_zero_iff`, `existsUnique_alphaFourTranscendentalRoot`, `greenPeriodic_four_deriv_neg_iff`, `prop_appendix_b`, `deriv_greenPeriodic_four_pos_counterexample` | `AppendixBRoots.lean` |
| **Appendix B** Eq. (B.10) & Remark B.1 (`L890`–`906`) | `greenWholeLineFour`, `greenPeriodic_four_large_scale_asymptotic`, `rem_appendix_b_wholeLine_alpha_four` | `AppendixB.lean` |
| **Appendix C** Eqs. (C.1)–(C.4) & $I_2$ asymptotic (`L926`–`967`) | `appendixCParamA`, `appendixCParamB`, `appendixCParams_subcritical_bounds`, `appendixCIntegral`, `appendixCIntegralOne`, `appendixCIntegralTwo`, `appendix_c_leading_integral_bridge`, `appendix_c_integral_split_and_asymptotic`, `appendix_c_I2_uniform_bound`, `appendix_c_I2_asymptotic_mul_a` | `AppendixCBase.lean` |
| **Appendix C** contour residue machinery (`L956`–`961`) | `integral_univ_even`, `contour_strip_shift_identity`, `complex_sech_kernel`, `complex_sech_kernel_shift`, `complex_exp_phase_shift` | `AppendixCContour.lean` |
| **Appendix C** $I_1$ contour bound & Eq. (C.5) (`L956`–`973`) | `appendix_c_I1_contour_bound`, `appendix_c_I1_uniform_bound`, `not_eq_C5_remainder_as_printed`, `appendix_c_zero_asymptotic` | `AppendixC.lean` |
| **Appendix C** Eq. (C.1) bridge, Eq. (C.5) relative, Eqs. (C.6)–(C.7) (`L927`–`992`) | `appendix_c_eq_C1_greenPeriodic_pi`, `appendix_c_zero_rel_asymptotic`, `appendix_c_exists_subcritical_root_near_two`, `appendix_c_eq_C8_C9_asymptotic`, `witness_appendix_c_eq_C8_C9_asymptotic` | `AppendixCAlpha.lean` |
