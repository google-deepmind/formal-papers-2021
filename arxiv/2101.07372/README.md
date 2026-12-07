# Stability Bounds of a Delay Visco-Elastic Rheological Model with Substrate Friction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stability bounds of a delay visco-elastic rheological model with substrate friction*
- **Author(s)**: Malik A Dawi, Jose J Munoz
- **Copyright**: Copyright © 2021 Malik A Dawi, Jose J Munoz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07372 (`arXiv:2101.07372v1`, file `MalikMunoz_DDE.tex`); arXiv q-bio.TO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies a one-dimensional visco-elastic Maxwell–Kelvin rheological element with active
rest-length adaptation (`L'(t) = γ (l(t - τ) - L(t - τ))`) coupled to viscous substrate friction
(`-η l'(t) = k₁ (l(t) - l₀) + k₂ (l(t) - L(t)) - f(t)`). Under the sufficient analytical stability
condition
$$k_1 + k_2 - \gamma \eta - k_1 \gamma \tau > 0,$$
this formalization proves **Proposition 1** at both levels:
1. **Spectral stability**: using D-subdivision curves and a homotopy / Rouché / argument-principle
   argument in the complex plane, all roots of the transcendental characteristic quasipolynomial
   $$f(m) = m^2 + \gamma m e^{-m\tau} + \frac{k_1 + k_2}{\eta} m + \frac{\gamma k_1}{\eta} e^{-m\tau}$$
   lie strictly in the open left half-plane $\mathrm{Re}(m) < 0$ with a uniform spectral gap.
2. **Solution-level exponential asymptotic stability**: using a self-contained Lyapunov–Krasovskii
   functional, every continuous solution `(l, L)` of the unloaded or forced linear DDE system—and in
   particular the unique global IVP solution with constant history `(l₀, L₀)` on `[-τ, 0]`—converges
   exponentially to the equilibrium `(l₀ + f / k₁, l₀ + f / k₁)` as $t \to +\infty$.

## Module Structure

All declarations reside strictly inside `namespace Papers.arxiv_2101_07372` with zero `sorry`s:

1. **`Papers/arxiv_2101_07372/Model.lean`**:
   - Linear and non-dimensional strain measures (`linearStrain`, `nonlinearStrain`) and elastic /
     visco-elastic stress laws (`elasticStress`, `viscoelasticStress`).
   - Coupled forced and unloaded delay differential equations (`IsForcedLinearDelaySol`,
     `IsLinearDelaySol`), equivalent first-order $2 \times 2$ matrix-vector DDE system
     (`stateMatrixA`, `stateMatrixB`, `forcingVec`, `IsMatrixDelaySol`,
     `isLinearDelaySol_iff_isMatrixDelaySol`), and formal counterexample for the printed sign of
     $\mathbf{c}$ (`printedForcingVec_steady_state`, `printedForcingVec_not_equiv_linearDelaySol`).
   - Unique steady-state equilibrium $l^* = L^* = l_0 + f / k_1$ (`steady_state_unique`,
     `steady_state_isForcedLinearDelaySol`), force-shift reduction to the unloaded system
     (`isForcedLinearDelaySol_iff_shifted`), and global existence and uniqueness on $[-\tau, \infty)$
     by the method of steps (`existsUnique_linearDelaySol`).
2. **`Papers/arxiv_2101_07372/Characteristic.lean`**:
   - Characteristic matrix $M(m) = m I + A + B e^{-m\tau}$ (`charMatrix`), characteristic
     quasipolynomial `charFun`, determinant identity `det_charMatrix_eq_charFun`, and single-mode
     and finite-superposition modal solution constructions
     (`real_part_exponential_mode_isLinearDelaySol`,
     `sum_real_part_exponential_modes_isLinearDelaySol`).
   - Real and imaginary decomposition (`charFun_re`, `charFun_im`), conjugate symmetry
     (`charFun_conj`), entire analyticity (`differentiable_charFun`, `analyticOnNhd_charFun`),
     D-curves $R(\omega)$ and $S(\omega)$ (`dCurveRe`, `dCurveIm`), linear lower bound
     $S^-(\omega)$ (`dCurveImLower`), stability margin (`stabilityMargin`), non-crossing of the
     imaginary axis (`charFun_ne_zero_of_re_eq_zero`), and formal counterexample for the omitted
     sign function in Eq. (15) (`printedStepanSum_ne_neg_one_of_stable`).
3. **`Papers/arxiv_2101_07372/Stability.lean`**:
   - Uniform a priori bound on closed right-half-plane roots
     (`norm_lt_of_charFun_eq_zero_of_re_nonneg`) and Hurwitz stability at $\tau = 0$
     (`charFun_zero_delay_re_neg`).
   - **Proposition 1 (spectral)** (`charFun_re_neg_of_stabilityMargin_pos`): complete
     complex-analytic proof via homotopy in $\tau$ and Rouché's theorem / the argument principle on
     a bounding rectangle that
     $k_1 + k_2 - \gamma \eta - k_1 \gamma \tau > 0 \implies \forall m,\ f(m) = 0 \implies \mathrm{Re}(m) < 0$.
   - Uniform spectral gap (`exists_spectral_gap_of_stabilityMargin_pos`), asymptotic convergence of
     all modal solutions to $(l_0, l_0)$ (`tendsto_steady_state_of_modal_solution`), parameter
     monotonicity (`stabilityMargin_strictAnti_tau`, `stabilityMargin_strictAnti_gamma`,
     `stabilityMargin_strictAnti_eta`, `stabilityMargin_strictMono_k2`), and non-necessity of the
     sufficient condition at strictly positive delay (`exists_stable_pos_delay_with_neg_stabilityMargin`).
4. **`Papers/arxiv_2101_07372/SolutionStability.lean`**:
   - **Proposition 1 (solution-level)** (`linearDelaySol_exp_decay_of_stabilityMargin_pos`,
     `linearDelaySol_tendsto_steady_state_of_stabilityMargin_pos`, `proposition1_ivp_stability`):
     self-contained Lyapunov–Krasovskii proof that every continuous solution—and the unique global
     IVP solution with constant history $(l_0, L_0)$ on $[-\tau, 0]$—decays exponentially to
     $(l_0, l_0)$ under $k_1 + k_2 - \gamma \eta - k_1 \gamma \tau > 0$.
   - Forced linear DDE solution convergence to $(l_0 + f / k_1, l_0 + f / k_1)$
     (`forcedLinearDelaySol_tendsto_equilibrium_of_stabilityMargin_pos`) and nontrivial initial-data
     non-vacuity witness (`proposition1_nonvacuous_witness`).
5. **`Papers/arxiv_2101_07372/RegimesAndNonlinear.lean`**:
   - Implicit backward Euler discretization (`backwardEulerStep`, `backwardEulerSeq`,
     `backwardEulerStep_satisfies_discrete_dde`, `backwardEulerSeq_preserves_steady_state`) and
     errata refutations (`printedBackwardEuler_not_consistent_with_steady_state`,
     `printedBackwardEuler_L0_not_consistent_with_steady_state`).
   - Prescribed constant deformation $l(t) = l_0$ (Section 3.2.2): reaction force
     `prescribedDeformationReaction`, reduced characteristic function
     `prescribedDeformationCharFun`, exact oscillation threshold $\gamma\tau > 1/e$
     (`prescribed_no_real_root_iff`), exact Hurwitz stability threshold $\gamma\tau < \pi/2$
     (`prescribed_charFun_re_neg_of_lt_pi_div_two`, `prescribed_imag_root_at_pi_div_two`,
     `prescribed_unstable_root_of_gt_pi_div_two`), and Figure 4a–4b parameter verifications
     (`prescribed_fig4a_oscillatory_and_stable`, `prescribed_fig4b_unstable`).
   - Constant external forcing invariance (`forced_stability_independent_of_force`).
   - Singularity-guarded nonlinear strain-based DDE model (`IsNonlinearDelaySol`,
     `steady_state_isNonlinearDelaySol`, `nonlinearRestoringStress`), exact Fréchet derivative
     (`hasFDerivAt_nonlinearRestoringStress`), effective tangent stiffnesses $\hat{k}_1, \hat{k}_2$
     (`effectiveStiffnessK1`, `effectiveStiffnessK2`, `linearizedRestoring_eq_effectiveLinear`,
     `printedEffectiveStiffnessK1_erratum`, `printedEffectiveStiffnessK1_ne_exact`), instantaneous
     spectral stability (`nonlinear_instantaneous_spectral_stability`), and non-equilibrium
     non-vacuity witness (`nonlinear_instantaneous_spectral_stability_witness`).
6. **`Papers/arxiv_2101_07372.lean`**:
   - Public entry module re-exporting all five submodules.

## Formalization Notes

Four typographical sign/term omissions in the compiled LaTeX source (`MalikMunoz_DDE.tex`,
`arXiv:2101.07372v1`) were identified, corrected in the formalized definitions/theorems, and
documented with formal counterexample theorems in [Formalization Notes](#formalization-notes). Note that Figures 2–8
of the paper present numerical phase diagrams and time-stepping simulations (computed outside the
analytic proofs); the formalization verifies the underlying analytic criteria, thresholds, and
concrete parameter regimes (including Figures 4a–4b and the stability margin benchmarks).

This document records typographical errors identified in the compiled LaTeX source
`MalikMunoz_DDE.tex` (`arXiv:2101.07372v1`) of Malik A. Dawi and
Jose J. Muñoz, *"Stability bounds of a delay visco-elastic rheological model with substrate
friction"*. Each item below has a machine-checked counterexample theorem under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Erratum 1: Sign of the forcing vector $\mathbf{c}$ in Eq. (7) (``)

- **Location**: `MalikMunoz_DDE.tex`, line 191 (Eq. (7), ``, Section 3.1).
- **Printed formula**:
  $$\dot{\mathcal{L}}(t) + \mathbf{A}\mathcal{L}(t) + \mathbf{B}\mathcal{L}(t-\tau) + \mathbf{c} = \mathbf{0},
  \qquad \mathbf{c} = \begin{pmatrix} +k_1 l_0 / \eta \\ 0 \end{pmatrix}.$$
- **Correction**: Expanding the unloaded mechanical balance law in Eq. (5) (``),
  $-\eta \dot{l}(t) = k_1(l(t) - l_0) + k_2(l(t) - L(t))$, into
  $\dot{l}(t) + \frac{k_1 + k_2}{\eta} l(t) - \frac{k_2}{\eta} L(t) - \frac{k_1 l_0}{\eta} = 0$
  gives
  $$\mathbf{c} = \begin{pmatrix} -k_1 l_0 / \eta \\ 0 \end{pmatrix}.$$
- **Counterexample**: With the printed sign $c_0 = +k_1 l_0 / \eta$ and any $k_1, \eta, \gamma, l_0 \neq 0$,
  any constant equilibrium $\mathcal{L}(t) \equiv (l^*, L^*)^\top$ of the matrix equation satisfies
  $l^* = L^* = -l_0 \neq l_0$, while the unloaded rest state $(l_0, l_0)$ solves the scalar system
  Eq. (5) (``) yet fails the printed matrix system.
- **Formalization**: Corrected in `Papers.arxiv_2101_07372.forcingVec`
  (`Papers/arxiv_2101_07372/Model.lean`), proved equivalent to the scalar system in
  `Papers.arxiv_2101_07372.isLinearDelaySol_iff_isMatrixDelaySol`, and refuted for the printed
  sign in `Papers.arxiv_2101_07372.printedForcingVec_steady_state` and
  `Papers.arxiv_2101_07372.printedForcingVec_not_equiv_linearDelaySol`.

---

### Erratum 2: Omitted sign function $\mathrm{sgn}$ in Stépán's criterion Eq. (15) (``)

- **Location**: `MalikMunoz_DDE.tex`, line 265 (Eq. (15), ``, proof of
  Proposition 1, Section 3.1).
- **Printed formula**:
  $$\sum_{k=1}^r (-1)^k S(\rho_k) = -1.$$
- **Correction**: Theorem 2.19 of Stépán (1989) uses the alternating sum of signs
  $\sum_{k=1}^r (-1)^k \mathrm{sgn}(S(\rho_k)) = -1$ rather than the raw values $S(\rho_k)$.
- **Counterexample**: At the Hurwitz-stable parameter point
  $(k_1, k_2, \eta, \gamma, \tau) = (1, 1, 1, 1, 0)$ (where `stabilityMargin = 1 > 0` and all
  characteristic roots lie in $\mathrm{Re}(m) < 0$), $R(\omega) = -\omega^2 + 1$ has the unique
  non-negative root $\rho_1 = 1$ ($r = 1$ odd), and $S(1) = 3$, giving
  $(-1)^1 S(1) = -3 \neq -1$, whereas $(-1)^1 \mathrm{sgn}(S(1)) = -1$.
- **Formalization**: Refuted in `Papers.arxiv_2101_07372.printedStepanSum_ne_neg_one_of_stable`
  (`Papers/arxiv_2101_07372/Characteristic.lean`). Proposition 1 itself is proved directly without
  relying on Eq. (15), both spectrally via Rouché's theorem and the argument principle
  (`Papers/arxiv_2101_07372/Stability.lean`) and at the solution level via a Lyapunov–Krasovskii
  functional (`Papers/arxiv_2101_07372/SolutionStability.lean`).

---

### Erratum 3: Omitted $L_n +$ term and $L_0$ typo in backward Euler Eq. (21) (``)

- **Location**: `MalikMunoz_DDE.tex`, lines 319–321 (Eq. (21), ``, Section 3.2.1).
- **Printed formula**:
  $$L_{n+1} = \Delta t\,\gamma\,(l_{n-\tau} - L_{n-\tau}), \qquad
  l_{n+1} = \frac{1}{\eta/\Delta t + k_1 + k_2}\left(\frac{\eta}{\Delta t} l_n + f_{n+1} + k_1 L_0 + k_2 L_{n+1}\right).$$
- **Correction**: Implicit backward Euler discretization of Eqs. (19)–(20) (``),
  $\dot{L}(t) = \gamma(l(t-\tau) - L(t-\tau))$ and
  $-\eta \dot{l}(t) + f = k_1(l(t) - l_0) + k_2(l(t) - L(t))$, with step $\Delta t = \tau / N_\tau$
  requires adding $L_n$ in the first update and using the reference length $l_0$ in the second:
  $$L_{n+1} = L_n + \Delta t\,\gamma\,(l_{n - N_\tau} - L_{n - N_\tau}), \qquad
  l_{n+1} = \frac{1}{\eta/\Delta t + k_1 + k_2}\left(\frac{\eta}{\Delta t} l_n + f_{n+1} + k_1 l_0 + k_2 L_{n+1}\right).$$
- **Counterexamples**:
  1. At the unloaded steady state $l_n = L_n = l_0 \neq 0$, $f_{n+1} = 0$, the printed first
     equation yields $L_{n+1} = \Delta t\,\gamma\,(l_0 - l_0) = 0 \neq l_0$, collapsing $L_{n+1}$
     to zero in a single step regardless of $\Delta t > 0$.
  2. Even after restoring $L_n +$, replacing $k_1 l_0$ by $k_1 L_0$ fails to preserve the unloaded
     steady state $(l_0, l_0)$ whenever $k_1 \neq 0$ and $L_0 \neq l_0$.
- **Formalization**: Corrected in `Papers.arxiv_2101_07372.backwardEulerStep` and
  `Papers.arxiv_2101_07372.backwardEulerSeq` (`Papers/arxiv_2101_07372/RegimesAndNonlinear.lean`),
  verified in `backwardEulerStep_satisfies_discrete_dde` and `backwardEulerSeq_preserves_steady_state`,
  and refuted for both printed typos in `printedBackwardEuler_not_consistent_with_steady_state` and
  `printedBackwardEuler_L0_not_consistent_with_steady_state`.

---

### Erratum 4: Denominator $l(t_0)$ instead of $l_0$ in $\hat{k}_1$, Eq. (25)

- **Location**: `MalikMunoz_DDE.tex`, line 430 (Eq. (25), Section 4).
- **Printed formula**:
  $$\hat{k}_1 = \frac{k_1}{l(t_0)} + \frac{k_2}{L(t_0)}\left(1 - \frac{l(t_0)}{L(t_0)}\right).$$
- **Correction**: Differentiating the nonlinear restoring stress
  $k_1 \frac{l - l_0}{l_0} + k_2 \frac{l - L}{L}$ from Eq. (22) (``) at
  $(l(t_0), L(t_0))$ gives Eq. (24) (``,
  $-\eta \delta \dot{l} = \frac{k_1}{l_0}\delta l + \frac{k_2}{L(t_0)}\delta l - \frac{k_2 l(t_0)}{L(t_0)^2}\delta L$),
  whose passive stiffness coefficient is $k_1 / l_0$, so
  $$\hat{k}_1 = \frac{k_1}{l_0} + \frac{k_2}{L(t_0)}\left(1 - \frac{l(t_0)}{L(t_0)}\right).$$
- **Counterexample**: For any $k_1, l_0, l(t_0) \neq 0$ with $l(t_0) \neq l_0$ (for instance
  $k_1 = k_2 = 1$, $l_0 = 1$, $l(t_0) = 2$, $L(t_0) = 1$), the exact linearized stiffness is
  $\hat{k}_1 = 1/1 + 1\cdot(1 - 2) = 0$, whereas the printed formula gives $1/2 + 1\cdot(1 - 2) = -1/2$.
- **Formalization**: Corrected in `Papers.arxiv_2101_07372.effectiveStiffnessK1`
  (`Papers/arxiv_2101_07372/RegimesAndNonlinear.lean`), verified in
  `hasFDerivAt_nonlinearRestoringStress`, `linearizedRestoring_eq_effectiveLinear`, and
  `nonlinear_instantaneous_spectral_stability`, and refuted for the printed formula in
  `printedEffectiveStiffnessK1_erratum` and `printedEffectiveStiffnessK1_ne_exact`.
