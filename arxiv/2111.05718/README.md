# General bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions (`arXiv:2111.05718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Junchao Chen and Bao-Feng Feng, *General bright and dark
soliton solutions to the massive Thirring model via KP hierarchy reductions*
(`arXiv:2111.05718v1`, `MTDarkBright20211108.tex`).

All definitions, propositions, lemmas, theorems, explicit one- and two-soliton formulas,
algebraic soliton limits, monotonicity analyses, and sharp repairs for minor source
discrepancies noted below are proved under standard Lean axioms with zero `sorry`s inside
`namespace Papers.arxiv_2111_05718`.

## Source & Attribution

- **Title**: *General bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions*
- **Author(s)**: Junchao Chen, Bao-Feng Feng
- **Copyright**: Copyright © 2021 Junchao Chen, Bao-Feng Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05718 (`arXiv:2111.05718v1`); arXiv nlin.SI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

The top-level umbrella [`Papers/arxiv_2111_05718.lean`](Papers/arxiv_2111_05718/) re-exports
twelve modules in `Papers/arxiv_2111_05718/`:

| Module | Paper Coverage (`MTDarkBright20211108.tex`) | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | §1--§3 core definitions (Eqs. (1)--(71)) | `IsMTSolution`, `IsMTLabSolution`, `laxU`, `laxV`, `IsZeroCurvature`, `bilinearD`, `IsMTBrightBilinear`, `IsMTDarkBilinear`, `brightTauF`/`G`/`GB`, `multiBrightF`/`G`/`H`/`U`/`V`, `kpTau`, `multiDarkF`/`G`/`H`/`U`/`V`, `DarkConstraint` |
| `Bilinearization.lean` | §1 Lax pair & lab coordinates; §2.1 Prop. 1; §3.1 Prop. 2 | `isMTSolution_iff_laxZeroCurvature`, `isMTSolution_iff_isMTLabSolution`, `mtLb_literal_counterexample`, `proposition1_mt_bright_bilinearization`, `proposition2_mt_dark_bilinearization` |
| `DeterminantCalculus.lean` | Bordered-determinant, Jacobi identity, and derivative calculus used in §2.2 & §3.2 | `det_fromBlocks_finOne`, `deriv_det_of_rankOne`, `det_jacobi_twoBorder`, `det_fromBlocks_diag_conj`, `det_one_add_diagonal_mul_diagonal`, `star_det_eq_det_conjTranspose` |
| `BrightKPBilinear.lean` | §2.2 Lemma 1 (Eqs. (12)--(15)) | `lemma1_bright_kp_bilinear` and bordered derivative/shift identities |
| `BrightReduction.lean` | §2.2 Dimension reduction, Lemma 2, Theorem 1 (Eqs. (32)--(33)) | `brightTauF_shift_diag`, `brightTauG_shift_diag`, `brightTauF_deriv_y_eq_x`, `lemma2_bright_conjugate_reduction`, `multiBright_isMTBrightBilinear`, `theorem1_multi_bright_soliton`, `theorem1_nonvacuous_one_bright` |
| `BrightDynamics.lean` | §4.1 One-bright soliton profiles, amplitudes, and monotonicity (Fig. 1) | `multiBrightXi_reparametrize`, `brightOneF_eq`/`G_eq`/`H_eq`, `brightOneF_ne_zero`, `brightOne_normSq_u`/`v`, `brightOne_amplitude_bounds`, `brightAmp_mono_sigma_pos`, `brightAmp_mono_sigma_neg` |
| `BrightDynamicsAdvanced.lean` | §4.1 Algebraic bright soliton limit & two-bright solitons (Figs. 2--3) | `brightAlgebraic_tendsto`, `brightAlgebraic_isMTSolution`, `brightAlgebraic_v_literal_counterexample`, `brightTwoSoliton_f_eq`/`g_eq`/`h_eq`, `brightTwoSoliton_bound_state_witness` |
| `DarkKPBilinear.lean` | §3.2 Lemma 3 (Eqs. (41)--(44)) | `kpTau_bilinear1`--`4`, `lemma3_kp_bilinear` |
| `DarkReduction.lean` | §3.3 Dimension & conjugate reductions, Theorem 2 (Eqs. (68)--(71)) | `kpTau_shift_kl`, `kpTau_deriv_ta`/`tb`, `kpTau_conj_reduction`, `multiDark_isMTDarkBilinear`, `theorem2_multi_dark_soliton`, `theorem2_nonvacuous_one_dark` |
| `DarkDynamics.lean` | §4.2 One-dark soliton profiles, sign classification, $\tanh$ form & asymptotics | `multiDarkXi_reparametrize`, `darkOneF_eq`/`G_eq`/`H_eq`, `darkOne_normSq_u`/`v`, `darkOne_sign_classification`, `darkOne_tanh_u`/`v`, `darkOne_asymptotics` |
| `DarkDynamicsAdvanced.lean` | §4.2 Grayness, velocity-amplitude relations, monotonicity & black solitons (Fig. 4) | `darkGrayness_repaired`, `darkGrayness_literal_counterexample`, `darkConstraint_re_im`, `darkVelocity_repaired_params`, `darkAlphaScaling_literal_counterexamples`, `darkAmplitude_case1`/`case2`, `darkAmplitude_case1_mono`/`case2_mono`, `darkBlackSoliton_u`/`v` |
| `DarkAlgebraicAndTwoSoliton.lean` | §4.2 Algebraic dark soliton limit & two-dark solitons / no bound states (Figs. 5--6) | `darkAlgebraic_eta10_literal_counterexample`, `darkAlgebraic_asymptotic_expansion`, `darkAlgebraic_tendsto`, `darkAlgebraic_isMTSolution`, `darkTwoSoliton_f_eq`/`g_eq`/`h_eq`, `darkTwoSoliton_no_bound_state` |

## Formalization Notes

The compiled preprint `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`)
contains five minor, locally repairable formula discrepancies. For each item below, a concrete
counterexample to the literal printed expression and a verified sharp repair are proved under
standard Lean axioms:

1. **Sign in the second laboratory-coordinate equation (Eq. (5), `MTDarkBright20211108.tex:108`, `arXiv:2111.05718v1`)**:
   Under $X = x + t$, $T = x - t$ (line 112), $\partial_t = \partial_X - \partial_T$, so Eq. (2)
   transforms to $\mathrm{i}(v_X - v_T) + u + \sigma v|u|^2 = 0$, whereas Eq. (5) prints
   $\mathrm{i}(v_T - v_X) + u + \sigma v|u|^2 = 0$.
   - Counterexample to the literal sign (on the smooth plane wave $u = v = e^{2\mathrm{i}(x+t)}$ with $\sigma = 1$):
     `Papers.arxiv_2111_05718.mtLb_literal_counterexample` (`Bilinearization.lean`).
   - Repaired equivalence: `Papers.arxiv_2111_05718.isMTSolution_iff_isMTLabSolution`.

2. **Denominator sign in the bright algebraic soliton component $v$ (Eq. (80), `MTDarkBright20211108.tex:931`, `arXiv:2111.05718v1`)**:
   Because $u = g/f^*$ and $v = h/f$ carry complex-conjugate denominators, the $a_1 \to 0$ limit of $f$
   yields denominator $2(x - t/b_1^2 + x_0) - \mathrm{i}/b_1$ in $v$, rather than $+ \mathrm{i}/b_1$ as printed
   at line 931.
   - Counterexample to the literal formula (at $\sigma = b_1 = 1$, $x_0 = \theta'_{10} = 0$, $(x, t) = (0, 0)$):
     `Papers.arxiv_2111_05718.brightAlgebraic_v_literal_counterexample` (`BrightDynamicsAdvanced.lean`).
   - Repaired limit and MT PDE verification: `Papers.arxiv_2111_05718.brightAlgebraicV`,
     `Papers.arxiv_2111_05718.brightAlgebraic_tendsto`, and
     `Papers.arxiv_2111_05718.brightAlgebraic_isMTSolution`.

3. **Center grayness expressions for the dark one-soliton (`MTDarkBright20211108.tex:1083`, `arXiv:2111.05718v1`)**:
   Line 1083 prints the center graynesses as $|\rho_1 \cos\phi_1|$ and $|\rho_2 \cos(2\phi_0 + \phi_2)|$.
   Evaluating the $\tanh(\eta_1 + \eta_0 \pm \mathrm{i}\phi_0)$ formulas (lines 1069--1081) at the center
   $\eta_1 + \eta_0 = 0$ gives $\tanh(\pm \mathrm{i}\phi_0) = \pm \mathrm{i}\tan\phi_0$ and hence
   $|u| = |\rho_1 \cos(\phi_1 + \phi_0) / \cos\phi_0|$ and
   $|v| = |\rho_2 \cos(\phi_0 + \phi_2) / \cos\phi_0|$ (when $\cos\phi_0 \ne 0$).
   - Counterexample to the literal formulas (at $\sigma = \rho_1 = \rho_2 = \alpha = 1$, $p_1 = \sqrt{2} + 2\mathrm{i}$):
     `Papers.arxiv_2111_05718.darkGrayness_literal_counterexample` (`DarkDynamicsAdvanced.lean`).
   - Repaired center moduli: `Papers.arxiv_2111_05718.darkGrayness_repaired`.

4. **Missing/spurious $\alpha$ factors in the dark one-soliton velocity-amplitude formulas (`MTDarkBright20211108.tex:1093, 1097, 1111, 1113, 1125, 1127, 1128`, `arXiv:2111.05718v1`)**:
   Under $p_1 \mapsto \alpha p_1$, the constraint (line 1088) and velocity $\kappa_1$ (line 1037) are invariant
   in $\alpha$ while $b_1$ scales linearly with $\alpha$. Consequently, the exact relations are
   $b_1 = \frac{\alpha}{2}(1 + \rho_1^2 / (\kappa_1 \rho_2^2))$,
   $\hat{k}_1^\pm = (\rho_1^2 / \rho_2^2)[1 + 2\sigma\rho_1\rho_2 \pm 2\sqrt{\sigma\rho_1\rho_2(1 + \sigma\rho_1\rho_2)}]$,
   $\Delta_1^\pm = (\rho_1^2 + \kappa_1 \rho_2^2 \pm 2\sqrt{\kappa_1(1 + \rho_1\rho_2)\rho_1^2\rho_2^2}) / (\rho_1\rho_2)$
   with $\Delta_1^\pm / \kappa_1$ in $A_v$, and $\hat{k}_0^u = (1 + \rho_1\rho_2)\rho_1^2/\rho_2^2$,
   $\hat{k}_0^v = \rho_1^2/(\rho_2^2(1 + \rho_1\rho_2))$. The printed expressions coincide at $\alpha = 1$
   (Fig. 4) but differ for $\alpha \ne 1$.
   - Counterexample at $\alpha = 5$ ($\sigma = 1, \rho_1 = 2, \rho_2 = 3, b_1 = 45, a_1 = \sqrt{950}$):
     `Papers.arxiv_2111_05718.darkAlphaScaling_literal_counterexamples` (`DarkDynamicsAdvanced.lean`).
   - Repaired parameterization, amplitudes, monotonicity, and black solitons:
     `Papers.arxiv_2111_05718.darkVelocity_repaired_params`, `darkAmplitude_case1`/`case2`,
     `darkAmplitude_case1_mono`/`case2_mono`, `darkBlackSoliton_u`/`v`.

5. **Phase shift $\eta_{10}$ in the dark algebraic soliton expansion (`MTDarkBright20211108.tex:1148`, `arXiv:2111.05718v1`)**:
   Line 1148 sets $\eta_{10} = x_0 - \delta'$, which introduces an $O(1)$ factor $e^{2x_0}$ so that
   $f \to 1 - \mathrm{sgn}(a_1)\mathrm{sgn}(b_1)e^{2x_0} \ne 0$ when $x_0 \ne 0$. Obtaining the expansion
   at lines 1142--1146 requires $\eta_{10} = a_1 x_0 - \delta'$.
   - Counterexample to literal $\eta_{10} = x_0 - \delta'$ (at $\sigma = \rho_1 = \rho_2 = \alpha = 1$, $x_0 = 1$, $x = t = 0$):
     `Papers.arxiv_2111_05718.darkAlgebraic_eta10_literal_counterexample` (`DarkAlgebraicAndTwoSoliton.lean`).
   - Repaired asymptotic expansion, limit, and MT PDE verification:
     `Papers.arxiv_2111_05718.darkAlgebraic_asymptotic_expansion`,
     `Papers.arxiv_2111_05718.darkAlgebraic_tendsto`, and
     `Papers.arxiv_2111_05718.darkAlgebraic_isMTSolution`.

- **Figures & minor typographical notes**: Figures 1--6 in `arXiv:2111.05718` are
  illustrative amplitude-velocity and profile plots; all analytical monotonicity, black-soliton,
  bound-state, and non-existence properties depicted in Figs. 1--6 are formally proved. Minor prose
  typos noted in passing: line 345 writes $\bar{\Phi}_n$ for $\mu\bar{\Phi}_n$ in the intermediate
  bordered matrix for $g_{n+1,m+1}$; line 1022 (Fig. 3 caption) writes $\sigma_1 = -1$ for $\sigma = -1$;
  line 1063 writes background $\rho_1$ for $\rho_2$ on the $v$ component.
