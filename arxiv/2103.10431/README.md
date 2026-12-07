# Convexification Inversion Method for Nonlinear SAR Imaging (`arXiv:2103.10431v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in:

> M. V. Klibanov, V. A. Khoa, A. V. Smirnov, L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, and V. N. Astratov,
> *Convexification inversion method for nonlinear SAR imaging with experimentally collected data*,
> `arXiv:2103.10431v1` ([https://arxiv.org/abs/2103.10431](https://arxiv.org/abs/2103.10431)).

All declarations in [`Papers/arxiv_2103_10431.lean`](Papers/arxiv_2103_10431/) and the companion paper-independent module [`PaperLib/Analysis/Sobolev/WkpHilbert.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/WkpHilbert.lean) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or `sorry`s.

## Source & Attribution

- **Title**: *Convexification inversion method for nonlinear SAR imaging with experimentally collected data*
- **Author(s)**: M. V. Klibanov, V. A. Khoa, A. V. Smirnov, L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov
- **Copyright**: Copyright © 2021 M. V. Klibanov, V. A. Khoa, A. V. Smirnov, L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10431 (`arXiv:2103.10431v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all mathematical definitions, reductions, estimates, and theorems in Sections 2–4 and the mathematical PDE, dimensionless-rescaling, Fourier data propagation, truncation, and slant-range postprocessing formulas of Section 5 (preamble `\eqref{eq:1}`–`\eqref{eq:dimenless}`, Section 5.1 *Data preprocessing* `\eqref{trunc}`, and Section 5.2 *Some details*) in `ex_article.tex` (`arXiv:2103.10431v1`). Experimental laboratory configurations, discrete finite-difference implementations, numerical parameter choices, and measured sandbox reconstructions reported in Section 5 are empirical observations outside the formal mathematical statements and are not formalized.

Three literal display discrepancies in the compiled preprint (`arXiv:2103.10431v1`) are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

### Paper-Independent Foundation

- [`PaperLib/Analysis/Sobolev/WkpHilbert.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/WkpHilbert.lean): Canonical Hilbert space structure `MeasureTheory.WkpHilbert Ω k` ($H^k(\Omega)$) wrapping `TauCeti.Wkp` with its basis-invariant Hilbert–Schmidt weak-jet inner product, restriction/cast/directional-derivative operators, classical `ContDiffOn` embedding, and quadratic witnesses.

### Paper Formalization (`Papers.arxiv_2103_10431`)

- [`Papers/arxiv_2103_10431.lean`](Papers/arxiv_2103_10431/): Root umbrella re-exporting all modules below.
- [`IncidentWaveAsymptotics.lean`](Papers/arxiv_2103_10431/IncidentWaveAsymptotics.lean): Stripmap SAR geometry (`sourceLine`, `centralRay`, `slantRangePlane`), 3D forward wave Cauchy problem, chirp/disk antenna cutoff (`antennaCutoffBump`), Lippmann–Schwinger model, Lemma 3.1 (``, `lem1_antennaDiskIntegral_inside`, `lem1_antennaDiskIntegral_outside`), and the 3D-evaluation discrepancy counterexample (`lem1_literal_3d_eval_counterexample`).
- [`HyperbolicReduction.lean`](Papers/arxiv_2103_10431/HyperbolicReduction.lean): 1D hyperbolic coefficient inverse problem (`IsAdmissibleCoeff1D`), $C^4$ travel-time diffeomorphism (`travelTime`, `invTravelTime`), Liouville transform (`liouville_pde_iff`, `invTravelTime_eq_integral_and_coeff_unique`), causal Volterra jump (`IsCausalVolterraSolution.characteristic_limits`), nonlocal nonlinear BVP reduction (`timeDerivField_solves_nonlocal_bvp`, `timeDerivField_solves_nonlocal_bvp_witness`), absorbing boundary conditions (Remark 3 ``, `neumann_eq_deriv_dirichlet_of_absorbingBCLeft`), dimensionless rescaling, spatial Fourier propagation (`spatialFourierMode_propagation`, `spatialFourierSynthesis_eq_timeShift`), and truncation/postprocessing operators.
- [`CausalVolterra.lean`](Papers/arxiv_2103_10431/CausalVolterra.lean): Global Picard-iteration existence and forward-lightcone continuity of causal Volterra solutions (`exists_isCausalVolterraSolution`) for arbitrary continuous potentials together with nonzero potential witnesses (`isCausalVolterraSolution_unit_potential`, `isCausalVolterraSolution_sample_liouville`; Remark 5 ``).
- [`RectangleSobolev.lean`](Papers/arxiv_2103_10431/RectangleSobolev.lean): Space-time rectangle `rectOpens`, Carleman triangle `triangleOpens`, Lipschitz domain proof (`isLipschitzDomainWith_rectOpens`), test-function density (`denseRange_ofRectTestFunction`), weak partial operators, and $H^4(R) \hookrightarrow C^2(\overline{R})$ embedding bounds (`c2EmbedConst`, `abs_h4Eval_le_c2EmbedConst`, Remark 7 ``).
- [`RectangleTraces.lean`](Papers/arxiv_2103_10431/RectangleTraces.lean): Edge $L^2$ and $H^1$ trace operators (`traceLeftCLM`, `traceRightCLM`, `traceBottomCLM`, `traceTopCLM`, `traceBottomH1CLM`, `traceLeftH1CLM`), homogeneous boundary subspaces `h02Submodule` and `h04Submodule`, convex admissible sets `admBall` and `admClosedBall`, and Carleman weight `carlemanWeight`.
- [`CarlemanEstimate.lean`](Papers/arxiv_2103_10431/CarlemanEstimate.lean): Space-time Carleman estimate for $\partial_{yy} - 2\partial_{yt}$ (`carleman_estimate_explicit`, `carleman_estimate`, `carleman_estimate_h04`, Theorem 4.1 ``).
- [`CarlemanCounterexamples.lean`](Papers/arxiv_2103_10431/CarlemanCounterexamples.lean): Compiling counterexamples (`h02_literal_display_counterexample`, `carleman_literal_top_weight_counterexample`) for the literal $H_0^2(R)$ and top-weight displays in Section 4.2.
- [`TikhonovFunctional.lean`](Papers/arxiv_2103_10431/TikhonovFunctional.lean): Nonlocal nonlinear operator $\mathcal{S}(V)$ (`nonlinearDiffOp`), potential recovery `recoveredPotential`, weighted Tikhonov functional `tikhonovCost`, Fréchet differentiability (`hasFDerivAt_tikhonovCost`), $H_0^4(R)$ Riesz gradient (`tikhonovGrad`), exact Bregman identity, and Lipschitz gradient Theorem 4.5 (``, `tikhonovGrad_lipschitzOn_admClosedBall`).
- [`StrictConvexitySetup.lean`](Papers/arxiv_2103_10431/StrictConvexitySetup.lean): Explicit strict convexity threshold `strictConvexityThreshold`, constant `strictConvexityConst`, continuous `C²(\bar R)` extensions, and pointwise Bregman/Carleman splitting lemmas for Theorem 4.2.
- [`StrictConvexityBregman.lean`](Papers/arxiv_2103_10431/StrictConvexityBregman.lean): Global strict convexity Bregman estimates (`strictConvexity_bregman_bound`, `strictConvexity_bregman_fderiv_bound`) and Theorem 4.2 (``, `global_strict_convexity`).
- [`StrictConvexity.lean`](Papers/arxiv_2103_10431/StrictConvexity.lean): Unique minimization and variational inequality Theorem 4.3 (``, `existsUnique_tikhonovMinimizer`, `tikhonovMinimizer`, `tikhonovMinimizer_eq`), and shifted functional `shiftedTikhonovCost` / `shiftedTikhonovMinimizer`.
- [`AccuracyEstimate.lean`](Papers/arxiv_2103_10431/AccuracyEstimate.lean): Noise-dependent parameters `sigmaLam`, `sigmaGamma`, Hölder exponent `accuracyExponent`, shifted-functional accuracy (`shiftedMinimizer_accuracy_estimate`), and Theorem 4.4 (``, `tikhonovMinimizer_accuracy_estimate`).
- [`GradientDescent.lean`](Papers/arxiv_2103_10431/GradientDescent.lean): Gradient descent operator `gradDescentStep`, sequence `gradDescentSeq`, contraction on $\overline{B(M, q_0, q_1)}$, global convergence Theorem 4.6 (``, `global_gradient_descent_convergence`), combined accuracy-and-convergence Theorem 4.7 (``, `global_gradient_descent_accuracy`), and joint intended-domain non-vacuity witness (`sar_convexification_joint_nonvacuity_witness`).

## Formalization Notes

This document records compiled mathematical discrepancies identified during formalization of `ex_article.tex` (`arXiv:2103.10431v1`, *Convexification inversion method for nonlinear SAR imaging with experimentally collected data* by M. V. Klibanov, V. A. Khoa, A. V. Smirnov, L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, and V. N. Astratov). Each substantive discrepancy below is accompanied by a compiling Lean 4 counterexample satisfying all standing assumptions of the section and by the repaired formalization.

### Substantive Discrepancies with Compiling Counterexamples

### 1. 3D vs. Planar Evaluation of the Antenna Cutoff in Lemma 3.1 (``)

- **Source location**: `ex_article.tex` (`arXiv:2103.10431v1`), Lemma 3.1 (``, `\eqref{asymp}`, lines 444–445 vs. proof line 488).
- **Discrepancy**: In the display `\eqref{asymp}` for $(x, y) \in S(\mathbf{x}_0, \theta, D)$, the leading $O(1/k)$ term is written with the 3D evaluation $m(\eta, \theta, \mathbf{x}, \mathbf{x}_0, D)$ at $\mathbf{x} = (x, y, z)$. By `\eqref{mm}` (lines 359–366), $m(\eta, \theta, \mathbf{x}, \mathbf{x}_0, D) = 0$ whenever $|\mathbf{x} - \mathbf{x}_0| \ge D/2$ in $\mathbb{R}^3$. However, line 488 of the proof evaluates $m$ at the planar point $(x, y)$ (i.e., $(x, y, z_0)$ on the antenna plane $z = z_0$). For any observation point with $(x, y)$ inside the disk $S(\mathbf{x}_0, \theta, D)$ and $|z - z_0| \ge D$, literal 3D evaluation gives $m(\eta, \theta, \mathbf{x}, \mathbf{x}_0, D) = 0$ while the disk integral has nonzero leading $O(1/k)$ oscillatory amplitude.
- **Counterexample**: [`lem1_literal_3d_eval_counterexample`](Papers/arxiv_2103_10431/IncidentWaveAsymptotics.lean) constructs an explicit smooth radial antenna cutoff `antennaCutoffBump` satisfying `IsAntennaCutoff3D η D x₀ m` and evaluates the integral at $\mathbf{x} = (x_0, y_0, z_0 + D)$ (where $(x, y) \in S(\mathbf{x}_0, \theta, D)$ and $m(\mathbf{x}) = 0$), proving that the literal 3D asymptotic formula with relative remainder $O(1/k)$ cannot hold.
- **Repaired formalization**: [`antennaDiskIntegral_asymptotic`](Papers/arxiv_2103_10431/IncidentWaveAsymptotics.lean) and [`lem1_antennaDiskIntegral_inside`](Papers/arxiv_2103_10431/IncidentWaveAsymptotics.lean) evaluate `m` at `planarEmbed z₀ ![x 0, x 1] = (x, y, z₀)`, matching the proof at line 488.

### 2. Omitted `= 0` in the Definition of $H_0^2(R)$ (`ex_article.tex` lines 773–774)

- **Source location**: `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2, unnumbered display defining $H_0^2(R)$ (lines 773–774).
- **Discrepancy**: The display prints
  $$H_0^2(R) := \{u \in H^2(R) : u(0, t) = u_y(0, t),\; u_y(b, t) = 0\},$$
  omitting `= 0` between $u(0, t)$ and $u_y(0, t)$. Later in Section 4.2 (lines 928–941), subtracting two elements of $B(M, q_0, q_1)$ produces functions $W \in H_0^4(R)$ with homogeneous Dirichlet and Neumann traces $W(0, t) = W_y(0, t) = 0$ and $W_y(b, t) = 0$. Under the literal condition $u(0, t) = u_y(0, t)$ without vanishing at $y = 0$, the Carleman estimate (Theorem 4.1) fails because $y = 0$ boundary contributions are not annihilated.
- **Counterexample**: [`h02_literal_display_counterexample`](Papers/arxiv_2103_10431/CarlemanCounterexamples.lean) constructs $u(y, t) = 1 + y - y^2 / (2b) \in H^2(R)$ satisfying $u(0, \cdot) = u_y(0, \cdot) = 1$ and $u_y(b, \cdot) = 0$, and proves that the Carleman estimate fails for this $u$ under either top-edge weight $e^{-2\lambda \beta \widetilde{T}}$ or $e^{-2\lambda \widetilde{T}}$.
- **Repaired formalization**: [`h02Submodule`](Papers/arxiv_2103_10431/RectangleTraces.lean) and [`h04Submodule`](Papers/arxiv_2103_10431/RectangleTraces.lean) impose the intended homogeneous lateral Cauchy–Neumann conditions $u(0, \cdot) = u_y(0, \cdot) = 0$ and $u_y(b, \cdot) = 0$.

### 3. Top-Edge Exponential Weight in Theorem 4.1 (``)

- **Source location**: `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2, Theorem 4.1 (``, lines 789–803).
- **Discrepancy**: On the rectangle $R = (0, b) \times (0, \widetilde{T})$ with Carleman weight $\psi_\lambda(y, t) = e^{-2\lambda(y + \beta t)}$ ($0 < \beta < 1/2$), the negative boundary integral at $t = \widetilde{T}$ is printed with multiplier $-C e^{-2\lambda \widetilde{T}}$ instead of $-C e^{-2\lambda \beta \widetilde{T}}$. At $t = \widetilde{T}$, the weight satisfies $\psi_\lambda(y, \widetilde{T}) = e^{-2\lambda(y + \beta \widetilde{T})} \le e^{-2\lambda \beta \widetilde{T}}$, whereas $e^{-2\lambda \widetilde{T}}$ is strictly smaller than $\psi_\lambda(y, \widetilde{T})$ whenever $y + \beta \widetilde{T} < \widetilde{T}$. Consequently, for $2b \le \widetilde{T}$ and $0 < \beta < 1/2$, a smooth $H_0^4(R)$ function supported near $(y, t) = (0, \widetilde{T})$ makes the bulk Carleman term exponentially larger than both the RHS and the printed top-edge term as $\lambda \to \infty$.
- **Counterexample**: [`carleman_literal_top_weight_counterexample`](Papers/arxiv_2103_10431/CarlemanCounterexamples.lean) constructs an explicit $C^4$ truncated polynomial spline `topWFunc` belonging to `h04Submodule hb hTpos` for all $b > 0$, $\widetilde{T} \ge 2b$, and $\beta \in (0, 1/2)$, and proves that the literal inequality with $-C e^{-2\lambda \widetilde{T}}$ fails for sufficiently large $\lambda$.
- **Repaired formalization**: [`carleman_estimate_explicit`](Papers/arxiv_2103_10431/CarlemanEstimate.lean) and [`carleman_estimate`](Papers/arxiv_2103_10431/CarlemanEstimate.lean) state and prove Theorem 4.1 with the top-edge factor $e^{-2\lambda \beta \widetilde{T}}$.

### Minor Typographical and Numbering Notes

- Under `siamart171218.cls` (`[review,onefignum,onetabnum]`, without `onethmnum`, so `\numberwithin{theorem}{section}` at class line 1643 applies) and `tcilatex.tex` (line 628, where `remark` is declared on an independent unsectioned counter because `\newsiamremark{remark}{Remark}` is commented out in `ex_shared.tex`), the eight numbered `lemma`/`theorem` items compile as Lemma 3.1 (``, 1st theorem-like claim overall) and Theorems 4.1–4.7 (``, ``, ``, ``, ``, ``, ``, claims 2–8 overall), while the remarks compile as Remarks 1–9 (`` = Remark 3, `` = Remark 6, `` = Remark 7).
- Line 646 writes $\sqrt{c(y)}$ for $\sqrt{c(x)}$ in $dy/dx$; lines 712–713 and 717 write $x, t > 0$ for $y, t > 0$ in `\eqref{R2}` and `\eqref{vv}`.
- Prose around `\eqref{JJ}` (line 836) prints $J_{\lambda,\gamma} : H^5(R) \to \mathbb{R}_+$, whereas `\eqref{JJ}`, Remark 7 (``), and Theorems 4.2–4.5 use $H^4(R)$ (`tikhonovCost`).
- Several displays print `\alpha` in place of the Carleman weight parameter `\beta`: `\lambda_0(\alpha, R)` (line 791), $R_{\alpha, \mu, b}$ (lines 853, 1178–1179), $\alpha(\widetilde{T} - 4b)$ (line 963), and $(0, 2\alpha b - \mu)$ (lines 1179, 1211). Line 1217 omits `\beta` and writes $H^4(\Omega)$ for $H^4(R)$ (lines 1213, 1219), and line 1170 prints $\partial_y V_y^{(n)}$ for $\partial_y V^{(n)} = V_y^{(n)}$.
