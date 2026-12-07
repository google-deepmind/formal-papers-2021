# Stabilization and Blow-Up in the Relativistic Model of Cold Collisional Plasma

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Olga S. Rozanova and Eugeniy V. Chizhonkov, *"Stabilization and blow-up in the relativistic model of cold collisional plasma"* (`arXiv:2103.11685v1`, March 2021), built on Mathlib and TauCeti under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Every declaration lives strictly inside `namespace Papers.arxiv_2103_11685`.

## Source & Attribution

- **Title**: *Stabilization and blow-up in the relativistic model of cold collisional plasma*
- **Author(s)**: Olga S. Rozanova, Eugeniy V. Chizhonkov
- **Copyright**: Copyright © 2021 Olga S. Rozanova, Eugeniy V. Chizhonkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11685 (`arXiv:2103.11685v1`, March 2021); DOI: https://doi.org/10.1007/s00033-021-01615-6; arXiv math-ph
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Discrepancies & repairs**: Several literal statements and printed intermediate formulas in Section 3 of `arXiv:2103.11685v1` are refuted by explicit counterexamples under standard Lean axioms and replaced by sharp repaired theorems; see [Formalization Notes](#formalization-notes).
- **Figures & numerical experiments**: `pic05.ps` (`Figure 1`, Section 3.2) depicts the phase trajectory in $(D, Q)$ together with the outer and inner Chaplygin limiters (`1`–`4`: $\Lambda_{mp}, \Lambda_{mm}, \Lambda_{pm}, \Lambda_{pp}$) up to $D = 1/2$, formalized in [`Papers/arxiv_2103_11685/PhaseLimiters.lean`](Papers/arxiv_2103_11685/PhaseLimiters.lean) and [`Papers/arxiv_2103_11685/Revolutions.lean`](Papers/arxiv_2103_11685/Revolutions.lean); empirical numerical plots (`pic1.EPS`–`pic4.EPS`, written `pic1.eps`–`pic4.eps` in Section 4.2) are not mathematical theorem statements, while the underlying Lagrangian discrete particle ODE system, ordering/overturning criterion, Gaussian laser-wakefield profile, and collision-frequency formulas of Section 4 are formalized in [`Papers/arxiv_2103_11685/LagrangianAlgorithm.lean`](Papers/arxiv_2103_11685/LagrangianAlgorithm.lean).

## Module Map

| Module | Content & Source Correspondence |
| --- | --- |
| [`Papers/arxiv_2103_11685.lean`](Papers/arxiv_2103_11685/) | Root export importing all 19 formalization modules |
| [`Papers/arxiv_2103_11685/Kinematics.lean`](Papers/arxiv_2103_11685/Kinematics.lean) | Space-time partials, mixed-partial symmetry, $\gamma(P)$, $V(P)$, $K(P)$, $\mathcal{E}(P,E)$, $K_-(P,E)$ |
| [`Papers/arxiv_2103_11685/Model.lean`](Papers/arxiv_2103_11685/Model.lean) | 3D relativistic cold plasma Maxwell system Eq. (1), planar 1D Eq. (2), dimensionless rescaling Eq. (3), Gauss reduction Eqs. (4)–(5), extended system Eq. (7), simple waves Eq. (13) |
| [`Papers/arxiv_2103_11685/Characteristics.lean`](Papers/arxiv_2103_11685/Characteristics.lean) | Global characteristic flow Eq. (9), Dawson's identity, dissipation Eq. (10), curvature bounds Eq. (12), variational ODEs Eq. (11), Eulerian $C^1$/$C^2$ equivalence |
| [`Papers/arxiv_2103_11685/ProjectivePhase.lean`](Papers/arxiv_2103_11685/ProjectivePhase.lean) | Nonrelativistic ellipse Eq. (14), projective system Eq. (15), Quadrants I–IV, Quadrant-IV blow-up locus, elliptic comparison $u, \lambda, F, T$ |
| [`Papers/arxiv_2103_11685/EllipticComparison.lean`](Papers/arxiv_2103_11685/EllipticComparison.lean) | Riccati & $\lambda$ comparison, repaired cross-bounds for Eq. (18), blow-up criterion [`first_revolution_blowup_of_cross_bound`](Papers/arxiv_2103_11685/EllipticComparison.lean) |
| [`Papers/arxiv_2103_11685/FirstRevolutionPrufer.lean`](Papers/arxiv_2103_11685/FirstRevolutionPrufer.lean) | Prüfer polar lifts, constant-frequency period $2\pi/\omega$, quadrant-energy estimates, exponential $(P_c, E_c)$ decay |
| [`Papers/arxiv_2103_11685/FirstRevolution.lean`](Papers/arxiv_2103_11685/FirstRevolution.lean) | Repaired ellipse [`ellipticRepairedCond0`](Papers/arxiv_2103_11685/FirstRevolution.lean), repaired Proposition 3.1 [`repaired_prop2_1`](Papers/arxiv_2103_11685/FirstRevolution.lean) & [`repaired_prop2_1_general`](Papers/arxiv_2103_11685/FirstRevolution.lean) |
| [`Papers/arxiv_2103_11685/ODEIntervalEnclosure.lean`](Papers/arxiv_2103_11685/ODEIntervalEnclosure.lean) | Kernel-decidable dyadic interval Taylor-2 propagator and soundness theorem [`mem_of_runCharSteps`](Papers/arxiv_2103_11685/ODEIntervalEnclosure.lean) |
| [`Papers/arxiv_2103_11685/FirstRevolutionCounterexamples.lean`](Papers/arxiv_2103_11685/FirstRevolutionCounterexamples.lean) | Refutations of literal Proposition 3.1 ($\beta = 0$ & $\beta < 0$), diagonal Eq. (18), Eq. (16), $T_+$, Remark 3.1 |
| [`Papers/arxiv_2103_11685/BlowupCriterionCounterexamples.lean`](Papers/arxiv_2103_11685/BlowupCriterionCounterexamples.lean) | Refutations of literal Proposition 3.2 (Eq. (17)) |
| [`Papers/arxiv_2103_11685/HyperbolicRegime.lean`](Papers/arxiv_2103_11685/HyperbolicRegime.lean) | Hyperbolic ($\nu > 2$) comparison functions, cross-bounds, and errata refutations |
| [`Papers/arxiv_2103_11685/OverdampedCounterexamples.lean`](Papers/arxiv_2103_11685/OverdampedCounterexamples.lean) | Counterexamples to literal Proposition 3.3 lacking uniform positive density / derivative bounds |
| [`Papers/arxiv_2103_11685/OverdampedStabilization.lean`](Papers/arxiv_2103_11685/OverdampedStabilization.lean) | Repaired Proposition 3.3 [`exists_nu_global_classicalPlasmaSolution_of_bounded_pos_density`](Papers/arxiv_2103_11685/OverdampedStabilization.lean) |
| [`Papers/arxiv_2103_11685/PhaseLimiters.lean`](Papers/arxiv_2103_11685/PhaseLimiters.lean) | Phase slope Eq. (19), Chaplygin limiters $\Sigma_{ij}$, sharp bilateral quadrant bounds, collisionless invariant |
| [`Papers/arxiv_2103_11685/Revolutions.lean`](Papers/arxiv_2103_11685/Revolutions.lean) | Damped half-turn time, $\nu$-monotonicity, guaranteed multi-revolution $C^2$ smoothness |
| [`Papers/arxiv_2103_11685/GaussianBenchmark.lean`](Papers/arxiv_2103_11685/GaussianBenchmark.lean) | Gaussian wakefield benchmark (Eq. (32)): global $4\pi$ smoothness, $6\pi$ outer zone, critical zone separation at $\rho_0 = 1$ |
| [`Papers/arxiv_2103_11685/CollisionlessBlowup.lean`](Papers/arxiv_2103_11685/CollisionlessBlowup.lean) | Collisionless ($\nu = 0$) periodicity, period-energy monotonicity, secular blow-up (Theorem 3.1), simple-wave converse |
| [`Papers/arxiv_2103_11685/SmallDeviations.lean`](Papers/arxiv_2103_11685/SmallDeviations.lean) | Hill equation Eq. (20), blow-up dichotomy (Lemma 3.1), small-deviation stabilization (Theorem 3.2), simple-wave Eq. (24) |
| [`Papers/arxiv_2103_11685/LagrangianAlgorithm.lean`](Papers/arxiv_2103_11685/LagrangianAlgorithm.lean) | Lagrangian displacement Eqs. (25)–(26), $M$-particle scheme Eqs. (27)–(31), ordering/crossing blow-up, odd symmetry, Gaussian laser pulse Eq. (32), collision frequency Eqs. (33)–(34) |

## Formalization Notes

Source: Olga S. Rozanova & Eugeniy V. Chizhonkov, *"Stabilization and blow-up in the relativistic model of cold collisional plasma"*, `arXiv:2103.11685v1` (March 2021, `eng_relcol9.tex`, DOI [`10.1007/s00033-021-01615-6`](https://doi.org/10.1007/s00033-021-01615-6), CC BY 4.0).

Literal Propositions 3.1 and 3.2 are refuted by explicit counterexamples and replaced by sharp repaired theorems, and the remaining discrepancies below are likewise resolved with explicit counterexamples to the literal printed claims alongside repaired theorems; all results are proved under standard Lean axioms inside `namespace Papers.arxiv_2103_11685`.

### 1. Nonrelativistic Ellipse Condition Eq. (14) in Literal Proposition 3.1
- **Location**: Section 3.1, Proposition 3.1 and Eq. (14) (`eng_relcol9.tex:369–382`).
- **Discrepancy**: For relativistic data ($K_- < 1$), Eq. (14) ($\beta^2 + 2\alpha - 1 < 0$) together with $\beta < 0$ (or $\beta = 0 \land \alpha > 0$) does not guarantee smoothness through one revolution: when $K_- < 1$, the lower-curvature bound weakens from $1$ to $K_-$, allowing finite-time blow-up in $(0, 2\pi)$ under both branches.
- **Refutations**: [`not_prop2_1_literal_beta_zero`](Papers/arxiv_2103_11685/FirstRevolutionCounterexamples.lean) ($\nu = 1/16$, $P_0 = 2$, $E_0(\rho) = -1 + \frac{63}{128}\arctan\rho$, blow-up in $(0, 15/4) \subset (0, 2\pi)$) and [`not_prop2_1_literal_beta_neg`](Papers/arxiv_2103_11685/FirstRevolutionCounterexamples.lean) ($\nu = 1/16$, $P_0(\rho) = 2 - \frac{1}{16}\arctan\rho$, $E_0(\rho) = -1 + \frac{63}{128}\arctan\rho$).
- **Repair**: [`ellipticRepairedCond0`](Papers/arxiv_2103_11685/FirstRevolution.lean) ($\beta^2 + 2\alpha - 1 + (K_-^{-1} - 1)\alpha^2 < 0$, which collapses to Eq. (14) at $K_- = 1$); [`repaired_prop2_1`](Papers/arxiv_2103_11685/FirstRevolution.lean) proves first-revolution smoothness under `ellipticRepairedCond0` restricted to Quadrant III ($0 \le E_0'$, i.e., $0 \le \alpha$ with $\beta \le 0$); and [`repaired_prop2_1_general`](Papers/arxiv_2103_11685/FirstRevolution.lean) covers general signs of $(\alpha, \beta)$ under the strengthened relativistic bound $\sqrt{\beta^2 + \alpha^2 / K_-} / K_- < 1 - \alpha$.

### 2. Diagonal Bounds Eq. (18) vs. Cross-Bounds (Section 3.1, elliptic & hyperbolic)
- **Location**: Section 3.1, Eq. (18) (`eng_relcol9.tex:408–415`) and hyperbolic comparison formulas (`eng_relcol9.tex:479–488`).
- **Discrepancy**: Because $\lambda_0 = (1 - \alpha)/\beta < 0$ when $\beta < 0$ and $1 - \alpha > 0$, $\lambda_\pm$ has the opposite monotonicity direction to $u_\pm$, so $\psi_- = u_- + \lambda_-$ and $\psi_+ = u_+ + \lambda_+$ are neither a valid lower bound nor a valid upper bound on $Q_c^{-1} = u_c + \lambda_c$. (The hyperbolic proof `lines 481–488` additionally reverses signs and writes $\sqrt{1 + \tanh^2 \varphi}$ instead of $\sqrt{1 - \tanh^2 \varphi}$.)
- **Refutations**: [`not_forall_theta_pm_bound`](Papers/arxiv_2103_11685/FirstRevolutionCounterexamples.lean) ($\nu = 0$, $P_0(\rho) = 1 - \frac{1}{8}\sin\rho$, $E_0 = 0$, $\theta = 1/2$) and [`not_ode_and_not_eq_hyperbolicPsiPrinted`](Papers/arxiv_2103_11685/HyperbolicRegime.lean).
- **Repairs**: [`repaired_theta_pm_bounds`](Papers/arxiv_2103_11685/EllipticComparison.lean) ($u_- + \lambda_+ \le Q_c^{-1} \le u_+ + \lambda_-$) and [`repaired_hyperbolic_theta_pm_bounds`](Papers/arxiv_2103_11685/HyperbolicRegime.lean).

### 3. Printed Pole Times Eq. (16), $T_+$, Factorization (lines 431, 469, 504), and Remark 3.1
- **Location**: Section 3.1, Eq. (16) (`eng_relcol9.tex:390`), $T_+$ (`426`), factorizations (`431`/`469`/`504`), and Remark 3.1 (`471`).
- **Discrepancies**:
  - $T_\pm$ in `lines 390, 426` omit the square root in the outer denominator ($\sqrt{K_\pm - \nu^2/4}$ vs. $K_\pm - \nu^2/4$).
  - `lines 431, 469, 504` omit $\beta\cos\varphi_\pm$ (or $\beta\cosh\varphi_+$) in the denominator of $\psi_\pm / F_\pm$ (and `line 504` additionally writes $+ 1$ rather than $1 - \dots$ under the outer radical).
  - Remark 3.1 (`line 471`) writes $(\nu\alpha + 2\beta)/\widetilde{K}_-$ in $F_-(\theta)$ instead of $(\nu\alpha + 2 K_- \beta)/(2\widetilde{K}_-)$.
- **Refutations**: [`not_vanish_ellipticAngle_at_printed_T`](Papers/arxiv_2103_11685/FirstRevolutionCounterexamples.lean), [`not_eq_ellipticPsiPlusPrintedFactor`](Papers/arxiv_2103_11685/FirstRevolutionCounterexamples.lean), [`not_eq_ellipticFMinusPrinted`](Papers/arxiv_2103_11685/FirstRevolutionCounterexamples.lean), and [`not_ode_and_not_eq_hyperbolicPsiPrinted`](Papers/arxiv_2103_11685/HyperbolicRegime.lean).
- **Repairs**: [`ellipticBlowupAngleTime`](Papers/arxiv_2103_11685/ProjectivePhase.lean), [`ellipticU_add_ellipticLambda_eq_mul_ellipticF`](Papers/arxiv_2103_11685/ProjectivePhase.lean), [`ellipticF`](Papers/arxiv_2103_11685/ProjectivePhase.lean), and [`hyperbolicU_add_hyperbolicLambda_eq_mul_hyperbolicF`](Papers/arxiv_2103_11685/HyperbolicRegime.lean).

### 4. Literal Proposition 3.2 (Eq. (17))
- **Location**: Section 3.1, Proposition 3.2 and Eq. (17) (`eng_relcol9.tex:396–404`) and proof `line 455`.
- **Discrepancy**: Because the lower comparison in Eq. (18) is the cross-bound $u_- + \lambda_+$, the criterion requires $\beta < 0$ (Quadrant III/IV start) and uses $u_-(\theta_0) + \lambda_+(\theta_0) > 0$ rather than Eq. (17) (which drops the $\lambda_+$-vs-$\lambda_-$ correction and mixes $K_-$ with $K_- - \nu^2/4$). Even restricting to $\beta < 0$ everywhere, global $C^2$ solutions exist while both Eq. (17) and proof `line 455` hold strictly at $\rho_0 = 0$.
- **Refutations**: [`not_prop2_2_full_revolution_before_blowup`](Papers/arxiv_2103_11685/BlowupCriterionCounterexamples.lean) and [`not_prop2_2_quadrantIV_beta_neg`](Papers/arxiv_2103_11685/BlowupCriterionCounterexamples.lean).
- **Repair**: [`first_revolution_blowup_of_cross_bound`](Papers/arxiv_2103_11685/EllipticComparison.lean).

### 5. Literal Proposition 3.3
- **Location**: Section 3.1, Proposition 3.3 (`eng_relcol9.tex:492–496`).
- **Discrepancy**: Smoothness and boundedness of $(P_0, E_0)$ alone do not give a large-$\nu$ globally smooth solution: uniform positivity of initial electron density ($1 - E_0' \ge \delta > 0$) and uniform boundedness of first derivatives $(P_0', E_0')$ are both necessary.
- **Refutations**: [`not_prop2_3_literal`](Papers/arxiv_2103_11685/OverdampedCounterexamples.lean) ($P_0 = 0$, $E_0 = 2\sin\rho$, negative initial density) and [`not_prop2_3_even_positive_density`](Papers/arxiv_2103_11685/OverdampedCounterexamples.lean) ($P_0 = \sin(\rho^2)$, $E_0 = 0$, density $\equiv 1$, unbounded $P_0'$).
- **Repair**: [`exists_nu_global_classicalPlasmaSolution_of_bounded_pos_density`](Papers/arxiv_2103_11685/OverdampedStabilization.lean).

### 6. Section 3.2 Bilateral Quadrant Subscripts, Collisionless Limiter Curves, and Gaussian $6\pi$ Zone
- **Location**: Section 3.2 (`eng_relcol9.tex:544–547` for $\Sigma_{ij}$ inequalities, `566` for $C(1 - D^2) = K_j Q^2 + D^2$, and `569–574` for the $n = 3$, $6\pi$ claim on $|\rho_0| \in (0.69, 1.2)$).
- **Discrepancies**:
  - In `lines 544–547`, the $m$ ($K_-$) and $p$ ($K_+ = 1$) subscripts are transposed because $1/K(P)$ reverses inequalities relative to $K(P)$.
  - In `line 566`, the integral curves of $\mathrm{d}Q^2/\mathrm{d}D = 2\Sigma_{ij}(D, Q)$ at $\nu = 0$ satisfy $C(1 - D)^2 = K_j Q^2 + D^2$, not $C(1 - D^2) = K_j Q^2 + D^2$.
  - In `lines 569–574`, for Eq. (32) benchmark data, the $n = 2$ ($4\pi$) Chaplygin bound holds globally on $\mathbb{R}$, while the $n = 3$ ($6\pi$) bound holds outside $|\rho_0| \in (0.67, 1.21)$ and fails strictly at $\rho_0 = 1$ (where the $5/2$-power Chaplygin threshold fails, while the true PDE solution survives 4 oscillations as noted at `line 576`).
- **Refutations**: [`not_forall_printed_quadrant_sigma_bounds`](Papers/arxiv_2103_11685/PhaseLimiters.lean), [`not_conserved_printed_one_sub_sq`](Papers/arxiv_2103_11685/PhaseLimiters.lean), and [`exampleGaussianField_critical_zone_at_one`](Papers/arxiv_2103_11685/GaussianBenchmark.lean).
- **Repairs**: [`phaseSlopePsi_bounds_quadrantI`](Papers/arxiv_2103_11685/PhaseLimiters.lean)–[`phaseSlopePsi_bounds_quadrantIV`](Papers/arxiv_2103_11685/PhaseLimiters.lean), [`hasDerivAt_collisionlessLimiterInvariant`](Papers/arxiv_2103_11685/PhaseLimiters.lean), [`exists_classicalPlasmaSolution_exampleGaussianField_two_revolutions`](Papers/arxiv_2103_11685/GaussianBenchmark.lean), and [`exampleGaussianField_outer_zone_three_revolutions`](Papers/arxiv_2103_11685/GaussianBenchmark.lean).

### 7. Routine Local Typos Noted Without Changing Main Results
- **Location**: `eng_relcol9.tex:724`, `800`.
- **Details**: Line 724 prints $2\alpha^2 - 1$ instead of $2\alpha - 1$ when rewriting $A_{\Theta_1} < |\lambda_0|$ in the asymptotic sketch of Theorem 3.2 (formalized directly by non-asymptotic quadratic invariants in [`global_classicalPlasmaSolution_of_le_smallDeviationRadius`](Papers/arxiv_2103_11685/SmallDeviations.lean)); line 800 prints $W^2$ for $Q^2$ in Eq. (29) (formalized in [`hasDerivAt_particleQ`](Papers/arxiv_2103_11685/LagrangianAlgorithm.lean)).
