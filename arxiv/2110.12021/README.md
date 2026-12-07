# Stability of a Parametrically Driven, Coupled Oscillator System: An Auxiliary Function Method Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew McMillan, Yin Lu Young, and Mary Robinson, *"Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary Function Method Approach"* (`arXiv:2110.12021v1`).

## Formalization Notes

During formalization of Andrew McMillan, Yin Lu Young, and Mary Robinson, *"Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary Function Method Approach"* (`arXiv:2110.12021v1`, `template.tex`), five typographical or sign discrepancies in the compiled source text were identified (items 1–5), together with a formulation refinement distinguishing bounded-trajectory averages from global stability (item 6). Each item below cites the exact source location, gives a compiling Lean witness or counterexample on the source's own objects, and records the repaired Lean theorem.

### 1. Extra SOS Nonnegativity Constraint on the Circle Multiplier in Eq. (14)

- **Source location**: `template.tex`, Section 3, Eq. (14), line 203 (`arXiv:2110.12021v1`).
- **Note**: In the sum-of-squares $\mathcal{S}$-procedure program for the equality constraint $1 - x_3^2 - x_4^2 = 0$, line 203 prints the additional constraint
  $$S(x_1, x_2, y_1, y_2, x_3, x_4)(1 - x_3^2 - x_4^2) \in \mathcal{S}[x_1, x_2, y_1, y_2, x_3, x_4].$$
  Because $1 - x_3^2 - x_4^2$ changes sign across the unit circle $x_3^2 + x_4^2 = 1$, requiring $S(z)(1 - x_3^2 - x_4^2)$ to be a global sum of squares forces $S(z) = 0$ everywhere on $x_3^2 + x_4^2 = 1$, eliminating the equality $\mathcal{S}$-procedure multiplier whenever $h \ne 0$.
- **Lean counterexamples & repair (`CoupledOscillator.lean`)**:
  - `eval_eq_zero_on_circle_of_isSumSq_mul_circleConstraintPoly6`: proves that `IsSumSq (S * circleConstraintPoly6)` forces `eval z S = 0` for every $z \in \mathbb{R}^6$ with $z_4^2 + z_5^2 = 1$.
  - `isSumSq_C_mul_circleConstraintPoly6_iff`, `not_isSumSq_pos_half_mul_circleConstraintPoly6`, and `not_isSumSq_neg_half_mul_circleConstraintPoly6`: prove that `C c * circleConstraintPoly6` is a sum of squares if and only if $c = 0$, with explicit counterexamples at $c = 1/2$ and $c = -1/2$.
  - `isEqualitySOSCert_parametric_stable_witness` and `not_isSumSq_witnessParamQuadS_mul_circleConstraintPoly6`: construct an explicit quadratic SOS certificate `(witnessParamQuadV, witnessParamQuadS)` certifying $U = 0$ at $(\omega_0, g, h, r, \phi) = (1, 1, 1/4, 0, 0)$ under the equality $\mathcal{S}$-procedure (`Dynamics.AuxiliaryFunction.IsEqualitySOSCert`), while proving `¬ IsSumSq (witnessParamQuadS * circleConstraintPoly6)`.

### 2. Sign of $\operatorname{Im}(\mu)$ in the Floquet Instability Criterion

- **Source location**: `template.tex`, Section 4, line 265 (`arXiv:2110.12021v1`).
- **Note**: For $y_\pm(t) = e^{-i\mu t} f_\pm(t)$ (Eq. (23)) with $(2\pi/\gamma)$-periodic $f_\pm$, line 265 states: *"Wherever $\text{Im}(\mu) < 0$, $y_+(t)$ will be unstable as $t \to \infty$."* Because $|e^{-i\mu t}| = e^{\operatorname{Im}(\mu) t}$, the regime $\operatorname{Im}(\mu) < 0$ yields exponential decay $\|y_\pm(t)\| \to 0$ as $t \to +\infty$, whereas unbounded growth occurs when $\operatorname{Im}(\mu) > 0$ (and for $x_\pm(t) = e^{-(g \pm i r)\omega_0 t / 2} y_\pm(t)$, when $\operatorname{Im}(\mu) > g\omega_0 / 2$).
- **Lean counterexample & repair (`FloquetTheory.lean`)**:
  - `counterexample_line_265_im_neg_stable`: exhibits a nontrivial solution $y(t) = e^{-i\mu t} f(t)$ of the Liouville-reduced equation at $(\omega_0, h, \gamma, g, r, s) = (1, 0, 1, 4, 0, 1)$ with $\mu = -i\sqrt{3}$ ($\operatorname{Im}(\mu) = -\sqrt{3} < 0$) and $f(t) = 1$, proving `Tendsto y atTop (𝓝 0)` and `∀ t ≥ 0, ‖y t‖ ≤ 1`.
  - `tendsto_norm_floquet_zero_iff`, `unbounded_floquet_iff`, `tendsto_norm_decoupled_floquet_zero_iff`, and `unbounded_decoupled_floquet_iff`: establish the exact necessary and sufficient exponential decay and unboundedness criteria in terms of $\operatorname{Im}(\mu)$.

### 3. Coupling Coefficient Powers in the Harmonic-Balance Recursion (Eq. (25))

- **Source location**: `template.tex`, Section 4, Eq. (25), line 274 (`arXiv:2110.12021v1`).
- **Note**: Substituting $y_\pm(t) = e^{-i\mu t} \sum_n A_n^\pm e^{in\gamma t}$ (Eqs. (23)–(24)) into $\ddot{y}_\pm + \omega_0^2[1 - (g \pm ir)^2/4 + h\sin(\gamma t)]y_\pm = 0$ (Eq. (22)) and using $\sin(\gamma t) = (e^{i\gamma t} - e^{-i\gamma t})/(2i) = -i(e^{i\gamma t} - e^{-i\gamma t})/2$ produces the coupling coefficient $-i\omega_0^2 h / 2$ on $(A_{n-1}^\pm - A_{n+1}^\pm)$, i.e., $+i\omega_0^2 h / 2$ on $(A_{n+1}^\pm - A_{n-1}^\pm)$ (matching Eq. (27) on line 297, which prints $i h \omega_0^2 / 2$). Line 274 instead prints $i\omega_0 h^2 / 2$.
- **Lean counterexample & repair (`DispersionAnalysis.lean`)**:
  - `counterexample_line_274_coupling_coeff`: proves that for $\omega_0 = 2$ and $h = 1$, $i \cdot 2 \cdot 1^2 / 2 = i \ne 2i = i \cdot 2^2 \cdot 1 / 2$.
  - `fourierMode_ode_residual` and `harmonic_balance_recurrence_of_isComplexHillSol`: derive the exact harmonic-balance recurrence with coefficient $i\omega_0^2 h / 2$.

### 4. Parenthesization of $(n\gamma - \mu)^2$ in the Dispersion Diagonal

- **Source location**: `template.tex`, Section 4, line 278 (`arXiv:2110.12021v1`).
- **Note**: Differentiating $e^{i(n\gamma - \mu)t}$ twice gives $-(n\gamma - \mu)^2 e^{i(n\gamma - \mu)t}$, so the dispersion diagonal is $D_{\pm,n}(\mu) = \omega_0^2 - (n\gamma - \mu)^2 + i\omega_0(g \pm ir)(n\gamma - \mu)$ (matching Eq. (28) on line 305, which prints $\omega_0^2 - (\gamma - \mu)^2$). Line 278 prints $(n\gamma - \mu^2)$ without outer parentheses around $n\gamma - \mu$.
- **Lean counterexample & repair (`DispersionAnalysis.lean`)**:
  - `counterexample_line_278_dispersion_diag`: proves that at $(\omega_0, g, r, \gamma, n, \mu) = (1, 0, 0, 1, 1, 2)$, the printed formula evaluates to $1 - (1 - 2^2) = 4 \ne 0 = 1 - (1 - 2)^2$.
  - `liouvilleDispersionDiag_eq_directDispersionDiag`: proves equality of the Liouville-reduced and direct harmonic-balance dispersion diagonals with $(n\gamma - \mu)^2$.

### 5. Sign of the Lower-Subdiagonal $\mathbf{M}^*(h)$ Block in Eq. (26)

- **Source location**: `template.tex`, Section 4, Eq. (26), line 284 (`arXiv:2110.12021v1`).
- **Note**: With $\mathbf{M}(h) = (ih\omega_0^2/2) I_2$ (Eq. (27), line 297), its conjugate transpose is $\mathbf{M}^*(h) = -(ih\omega_0^2/2) I_2$, which already carries the minus sign from the $e^{-i\gamma t}$ Fourier mode (as used in the $(2,1)$ entry on line 283). Line 284 prints $-\mathbf{M}^*(h) = +(ih\omega_0^2/2) I_2$ in the $(3,2)$ entry, breaking the tridiagonal recurrence symmetry.
- **Lean counterexample & repair (`DispersionAnalysis.lean`)**:
  - `counterexample_line_284_block_sign`: proves that for $(\omega_0, h) = (1, 2)$, $-\mathbf{M}^*(h) \ne \mathbf{M}^*(h)$ and at $(g, r, \gamma, s, \mu) = (0, 0, 1, 1, 1)$ the corrected scalar $3 \times 3$ dispersion determinant `tridiagScalar3` evaluates to $2$, whereas the literal Eq. (26) sign (`tridiagScalar3Paper`) evaluates to $-4$.
  - `det_dispersionMatrix6`: establishes the exact block-tridiagonal factorization into $3 \times 3$ scalar tridiagonal determinants `det_tridiagScalar3`.

### 6. Bounded-Trajectory Average $\overline{\Phi}^* = 0$ vs. Global Stability (Section 3, line 197)

- **Source location**: `template.tex`, Section 3, Eq. (13), line 197 (`arXiv:2110.12021v1`).
- **Note**: Defining $\overline{\Phi}^*$ strictly over trajectories bounded in phase space (`IsAsymptoticallyMeanSqZero`) does not by itself exclude unbounded trajectories on an unstable manifold. For instance, at $(\omega_0, g, h, \gamma, r, \phi) = (1, 1, 3, 0, 0, \pi)$, every phase-space bounded trajectory decays to $0$, yet the anti-phase mode $(0, e^t)$ blows up exponentially. Combining an equality SOS certificate at $U = 0$ with coercivity of the auxiliary polynomial $V$ in $(x_1, x_2, y_1, y_2)$ on the unit circle $x_3^2 + x_4^2 = 1$ yields full global stability across all initial conditions (`IsGloballyMeanSqStable`), implying both phase-space boundedness and $T^{-1}\int_0^T (x_1^2 + x_2^2)\,dt \to 0$.
- **Lean witness & certification (`StabilityCertificates.lean`)**:
  - `isAsymptoticallyMeanSqZero_and_hasUnbounded_hyperbolic_witness`: proves `IsAsymptoticallyMeanSqZero 1 1 3 0 0 Real.pi ∧ HasUnboundedOscillatorTrajectory 1 1 3 0 0 Real.pi`.
  - `isGloballyMeanSqStable_of_isEqualitySOSCert_coercive`, `uniformQuadAuxV_coercive`, `isGloballyMeanSqStable_uniform_all_freq_all_phase`, and `isGloballyMeanSqStable_zeroPhase_dampingStabilityBound`: certify global mean-square stability and absence of unbounded trajectories (`not_hasUnboundedOscillatorTrajectory_*`) across all initial conditions.

## Source & Attribution

- **Title**: *Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary Function Method Approach*
- **Author(s)**: Andrew N. McMillan, Yin Lu Young, Mary Robinson
- **Copyright**: Copyright © 2021 Andrew N. McMillan, Yin Lu Young, Mary Robinson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12021 (`arXiv:2110.12021v1`); DOI: https://doi.org/10.1063/5.0076248; Published (`math.DS`, DOI `10.1063/5.0076248`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2110_12021/` live inside `namespace Papers.arxiv_2110_12021` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized analytical theory (Sections 2–5, `arXiv:2110.12021v1`)**:
  - Long-time averages along autonomous ODE trajectories, vanishing Lie-derivative time averages, cohomological invariance, weak upper bounds, convexity in the auxiliary function $V$, and strong min-max / invariant-measure duality (`AuxiliaryMethod.lean`).
  - Polynomial Lie derivatives, sum-of-squares $\mathcal{S}$-procedure and equality certificates, Gram-matrix semidefinite-programming equivalence, hierarchy antitonicity, Putinar completeness on coordinate boxes, and autonomous $(d + 2)$-variable trigonometric, quasiperiodic, and Fourier polynomial lifts (`AuxiliaryMethod.lean`).
  - First- and second-order parametrically driven coupled oscillator ODEs (Eq. (11)), total energy balance and conservation, $\mathrm{SO}(2)$ rotational equivariance at $\phi = 0$, decoupling into damped Mathieu equations at $r = 0$, coupling sign-reversal symmetries $r \mapsto -r$, parametric resonance frequencies $2\Omega_r$ and $2\Omega_r \pm \omega_0 r$, 6D and 4D autonomous polynomial lifts (Eq. (12)), and SOS soundness for $\Phi = x_1^2 + x_2^2$ (`CoupledOscillator.lean`).
  - Hill's equation, Wronskian constancy, monodromy matrix existence, uniqueness, unimodularity ($\det \mathbf{M} = 1$), and similarity invariance, Floquet multiplier decomposition $x_{\lambda_j}(t) = e^{-i\mu_j t} u_{\lambda_j}(t)$, zero-phase complex normal-mode decoupling $x_\pm = x_1 \pm i x_2$, Liouville integrating-factor reduction, and exact asymptotic growth/decay criteria (`FloquetTheory.lean`).
  - Bilateral and one-sided Fourier series expansions, three-term harmonic-balance recurrence relations for arbitrary periodic Floquet factors and full summable bilateral Fourier series, $6 \times 6$ block-tridiagonal dispersion determinant factorization into $3 \times 3$ scalar tridiagonal factors, the $2 \times 2$ simplified dispersion relation and exact Arnold-tongue stability boundary $2|h|\omega_0^2 \le |\gamma^2 - 4\omega_0^2|$, and proof of un-conservativeness of the simplified dispersion relation at $\omega_0 = 1$ on $|\gamma| \le 1$, $h \in [0, 1]$ (`DispersionAnalysis.lean`).
  - Asymptotic and global mean-square stability classification, coercive Lyapunov-SOS global stability ruling out unbounded trajectories, the hyperbolic witness separating bounded-trajectory averages from global stability, explicit quadratic SOS certificates at $\omega_0 = 1$ valid uniformly across all $\gamma, \phi \in \mathbb{R}$ for $|h| \le g / (4(1 + g + 2|r|))$ and at zero phase $\phi = 0$ for $|h| \le g / (2(1 + g))$, explicit unbounded anti-phase trajectories, the asymmetric $\pm 2\omega_0 r y_1 y_2$ inter-oscillator energy-transfer identity, coupling sign symmetry $r \mapsto -r$, strict monotonicity of certified stability bounds in damping $g > 0$, and benchmark witnesses at $\omega_0 = 1$, $g = 0.01$, $r \in \{0.2, 0.4\}$ (`StabilityCertificates.lean`).
  - Arbitrary-phase complex normal-mode formulation $x_\pm = x_1 \pm i x_2$, coupled harmonic-balance recurrence with intra-mode coupling $i\omega_0^2 h \cos(\phi/2)/2$ and cross-mode coupling $\omega_0^2 h \sin(\phi/2)/2$, $4 \times 4$ and $2 \times 2$ Floquet dispersion matrices, exact undamped ($g = 0$) Arnold-tongue instability characterizations ($0 < \operatorname{Im}(\mu)$), and the undamped ($g = 0$) one-, two-, and three-tongue resonance selection theorem for $\phi \in \{0, \pi, \pi/2\}$ (`PhaseTongueSelection.lean`).
- **Numerical experiments outside symbolic proof scope**: The paper's $80 \times 80$ parameter-grid Mosek/YALMIP semidefinite-programming sweeps and MATLAB `ode45` direct numerical simulation trajectories (Figs. 1–5) are numerical computations rather than symbolic theorems; their analytical stability criteria, benchmark parameter points, monotonicity, and phase-dependent resonance counts are proved symbolically.

## Section-to-Module Map

| Source Section (`template.tex`, `arXiv:2110.12021v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(10), lines 103–168) | [`AuxiliaryMethod.lean`](Papers/arxiv_2110_12021/AuxiliaryMethod.lean) | `IsAutoTrajectoryOn`, `maxLongTimeAvgOn_attained_euclidean`, `longTimeAvgReal_inner_gradient_eq_zero`, `maxLongTimeAvgOn_le_iInf_inner_gradient`, `tobasco_goluskin_doering_duality`, `isSOSSProcedureCert_iff_exists_posSemidef`, `trigLift_equiv_nonautonomous`, `hasDerivAt_trigLiftPolyField_iff`, `quasiperiodicLift_torus_and_conservation`, `hasDerivAt_trigLift_fourierPoly_iff` |
| Section 3 (Eqs. (11)–(14), lines 169–210) | [`CoupledOscillator.lean`](Papers/arxiv_2110_12021/CoupledOscillator.lean) | `IsCoupledOscillatorSol`, `isCoupledOscillatorSol_iff_iteratedDeriv`, `hasDerivAt_coupledOscEnergy`, `isCoupledOscillatorSol_rotate_iff`, `isCoupledOscillatorSol_zero_coupling_iff`, `omegaR`, `isCoupledOscillatorSol_iff_exists_polyLift`, `hasDerivAt_coupledOscPolyFieldPhase_circle_iff`, `limsup_timeAvg_le_of_isEqualitySOSCert`, `isEqualitySOSCert_parametric_stable_witness` |
| Section 4, Part 1 (Eqs. (15)–(23), lines 211–265) | [`FloquetTheory.lean`](Papers/arxiv_2110_12021/FloquetTheory.lean) | `IsHillEquationSol`, `existsUnique_monodromyMatrix`, `det_hillMonodromyMatrix`, `hillMonodromyMatrix_invariants`, `exists_floquet_solution_of_eigenvalue`, `isCoupledOscillatorZeroPhaseSol_iff_xPlus_and_xMinus`, `isComplexDecoupledSol_iff_isComplexHillSol`, `exists_floquet_sol_complexHillCoeff`, `tendsto_norm_floquet_zero_iff`, `unbounded_floquet_iff` |
| Section 4, Part 2 & Section 5.1 (Eqs. (24)–(28), lines 266–324) | [`DispersionAnalysis.lean`](Papers/arxiv_2110_12021/DispersionAnalysis.lean) | `bilateralFourierEval`, `onesidedFourierEval`, `liouvilleDispersionDiag_eq_directDispersionDiag`, `harmonic_balance_recurrence_of_isComplexHillSol`, `exists_floquet_sol_harmonic_balance`, `det_dispersionMatrix6`, `det_tridiagScalar3`, `simplifiedMatrix2_all_roots_real_iff`, `exists_unstable_root_simplifiedMatrix2_of_lt`, `simplifiedMatrix2_unconservative_vs_dispersionMatrix6` |
| Sections 5.2–5.3 (lines 325–359) | [`StabilityCertificates.lean`](Papers/arxiv_2110_12021/StabilityCertificates.lean) | `IsAsymptoticallyMeanSqZero`, `IsGloballyMeanSqStable`, `HasUnboundedOscillatorTrajectory`, `isGloballyMeanSqStable_of_isEqualitySOSCert_coercive`, `isAsymptoticallyMeanSqZero_and_hasUnbounded_hyperbolic_witness`, `isEqualitySOSCert_uniform_all_freq_all_phase`, `isGloballyMeanSqStable_uniform_all_freq_all_phase`, `hasUnboundedOscillatorTrajectory_damped_antiPhase`, `hasDerivAt_oscillatorEnergy_sub`, `isAsymptoticallyMeanSqZero_neg_coupling_iff`, `isEqualitySOSCert_zeroPhase_dampingStabilityBound`, `isGloballyMeanSqStable_zeroPhase_dampingStabilityBound`, `strictMonoOn_dampingStabilityBound`, `strictMonoOn_dampingCouplingStabilityBound` |
| Section 5.4 (lines 360–371) | [`PhaseTongueSelection.lean`](Papers/arxiv_2110_12021/PhaseTongueSelection.lean) | `IsComplexNormalModeSol`, `isCoupledOscillatorSol_iff_complexNormalMode`, `complexNormalMode_iteratedDeriv`, `coupled_harmonic_balance_recurrence`, `coupledModeDispersionMatrix4`, `det_coupledModeDispersionMatrix4_phase_zero`, `det_coupledModeDispersionMatrix4_phase_pi`, `exists_unstable_root_intraModeDispersionMatrix2_iff`, `exists_unstable_root_crossModeDispersionMatrix2_iff`, `activeTongueFreqs`, `three_regime_tongue_selection`, `six_tongue_freqs_pairwise_distinct` |
