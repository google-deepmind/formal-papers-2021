# Quadratic Optimization-Based Nonlinear Control for Protein Conformation Prediction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alireza Mohammadi and Mark W. Spong, *"Quadratic Optimization-Based
Nonlinear Control for Protein Conformation Prediction"*
([`arXiv:2104.13147v1`](https://arxiv.org/abs/2104.13147), `eess.SY`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quadratic Optimization-Based Nonlinear Control for Protein Conformation Prediction*
- **Author(s)**: Alireza Mohammadi, Mark W. Spong
- **Copyright**: Copyright © 2021 Alireza Mohammadi, Mark W. Spong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13147 (`arXiv:2104.13147v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes)
  section are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Main Results

All formalizable mathematical definitions, propositions, remarks, and supplementary derivations in
the compiled source (`root.tex`, `arXiv:2104.13147v1`) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with
repaired statements and explicit counterexamples documented in
[Formalization Notes](#formalization-notes). Section V (`prot_simStudies.tex`) presents MATLAB/PROTOFOLD I numerical
simulations (time-profile plots and runtimes) rather than mathematical theorems; its analytical
parameter formulas (Eq. `(17)` and feasibility at $\rho = 2$) are formalized in `ODSControl.lean`,
while the numerical simulation plots themselves are outside the mathematical scope.

- **Kinematics and KCM Potentials (`Defs.lean`)**: Rodrigues axis-angle rotations in
  $\mathrm{SO}(3)$, $O(N)$ cumulative peptide-chain rotations, backbone atom coordinates,
  Coulombic and Lennard-Jones potentials with exact negative-gradient spatial force identities, KCM
  torques, and the control-affine dynamics $\dot{\boldsymbol{\theta}} =
  \mathcal{J}^\top\mathcal{F} + \mathbf{u}_c$.
- **Trajectory Discretization (`TrajectoryRelation.lean`)**: Identification of the KCM iteration
  with forward Euler on $\dot{\boldsymbol{\theta}}^{\mathrm{KCM}} = \boldsymbol{\tau} /
  |\boldsymbol{\tau}|_\infty$, regularity transfer away from zero-torque equilibria, repaired
  $O(h)$ convergence bounds (`prop_trajRel_kcmRefField`, `prop_trajRel_kcmRefField_tube`,
  `prop_trajRel_torque_lower_bound`, `prop_trajRel_torque_lower_bound_tube`), and counterexamples
  to the unguarded formulation.
- **ODS Quadratic Programming & Regularity (`ODSControl.lean`)**: Equivalence of the velocity-space
  and box-constrained QPs (under the sign correction in `odsLinearCost`), Slater LP width
  $\omega = \min_i c_i$ and unique-maximizer characterization, uniqueness and repaired Lipschitz
  regularity away from equilibrium (`prop_LipCont_unique`, `prop_LipCont_pointwise`,
  `prop_LipCont_local`), equilibrium discontinuity counterexample, large-bound recovery of
  $\mathbf{u}_{\mathrm{KCM}}$, and the simulation saturation law.
- **Entropy Bounds, HJB Verification & Complexity (`EntropyAndOptimalControl.lean`)**: Clausius
  entropy-loss rate bound in terms of $|\mathbf{u}_c|_\infty$, completion-of-squares HJB
  verification at KCM equilibria and nonzero-drift counterexample, big-$O$ complexity estimates, and
  a concrete 3D three-atom linkage non-vacuity witness (`intended_domain_protein_chain_nonvacuous`).

## Reusable Mathematical Modules

Paper-independent numerical analysis and optimization infrastructure developed for this
formalization lives in:
- `PaperLib/NumericalAnalysis/TimeIntegration/ForwardEulerError.lean` — localized normed-space
  Forward Euler local truncation defect, discrete Grönwall convergence bounds, closed-tube iterate
  localization, and linear order-1 sharpness witnesses.
- `PaperLib/Optimization/Control/BoxQuadraticProgram.lean` — box-constrained positive-definite
  QP existence, uniqueness, Stampacchia variational and KKT characterizations, Rayleigh Lipschitz
  stability in the linear cost, unconstrained recovery, diagonal clipping, and symmetric-box
  Slater margin.

## Module Map

| Compiled source (`arXiv:2104.13147v1`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Notation, Sec. II-A/B, Sec. III Eqs. (1)–(8), (10) | `Papers/arxiv-2104.13147/Defs.lean` | `Vec3`, `Conformation`, `maxNorm`, `l1Norm`, `axisAngleRotation`, `cumulativeRotation`, `cartesianFreeEnergy`, `hasGradientAt_cartesianFreeEnergy`, `kcmTorque`, `kcmIter`, `kcmControlAffineRHS`, `kcmFeedback`, `kcmRefField` |
| Sec. III Prop. 3.2, Rem. 3.3, Supp. Sec. D | `Papers/arxiv-2104.13147/TrajectoryRelation.lean` | `kcmIter_eq_forwardEuler_iterate`, `closedLoop_trajectory_iff_kcmRefField`, `prop_trajRel_kcmRefField`, `prop_trajRel_kcmRefField_tube`, `prop_trajRel_torque_lower_bound`, `prop_trajRel_small_torque_counterexample`, `prop_trajRel_iterate_escape_counterexample` |
| Sec. IV Eqs. (11)–(16), Prop. 4.1, Rem. 4.2, Sec. V Eq. (17), Supp. Sec. C | `Papers/arxiv-2104.13147/ODSControl.lean` | `odsVelocityObjective`, `odsLinearCost`, `odsFeedback`, `odsVelocityObjective_minimizer_iff_isBoxQPMinimizer`, `odsLinearCostLiteral_counterexample`, `IsSlaterLPFeasible`, `slaterOptimalWidth`, `existsUnique_slaterLP_maximizer_iff`, `prop_LipCont_unique`, `prop_LipCont_pointwise`, `prop_LipCont_local`, `prop_LipCont_zero_torque_counterexample`, `odsFeedback_eq_kcmFeedback_of_bounds`, `odsFeedback_sim_apply` |
| Supp. Sec. A Eqs. (s1)–(s3), Sec. B Eqs. (s4)–(s6), Sec. E, 3D chain witness | `Papers/arxiv-2104.13147/EntropyAndOptimalControl.lean` | `clausiusEntropy`, `entropyRate`, `hasDerivAt_clausiusEntropy`, `abs_entropyRate_le`, `abs_entropyRate_le_of_boxSet`, `arkunCostFunctional`, `hjbResidual`, `arkunCostFunctional_ge_of_hjb`, `hjb_literal_nonzero_drift_counterexample`, `IsBigOAtTop`, `card_offDiagAtomPairs`, `intended_domain_protein_chain_nonvacuous` |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source of
Alireza Mohammadi and Mark W. Spong, *"Quadratic Optimization-Based Nonlinear Control for Protein
Conformation Prediction"* (`arXiv:2104.13147v1`), together with the repaired statements and
compiling counterexamples formalized in Lean 4 on the paper's canonical conformation and torque
carriers (`Conformation N`, `GeneralizedForce N`, `kcmTorque`, `kcmFeedback`, `odsFeedback`).

---

### 1. Missing Hypotheses in Proposition 3.2 (Small Torques and Iterate Containment)

- **Source location**: Section III, `section/prot_ContProbFormulation.tex:27-42` (Proposition 3.2,
  Eq. `(9)`) and Supplementary Material Section D,
  `section/Supp.tex:110-115` (`arXiv:2104.13147v1`).
- **Discrepancy**:
  1. The hypotheses bound $\sup_{\mathcal{N}_{\boldsymbol{\theta}_0}} |\mathcal{J}^\top\mathcal{F}|
     \le \lambda$ and the Lipschitz constant $\lambda'$ of the unnormalized torque $\boldsymbol{\tau}
     = \mathcal{J}^\top\mathcal{F}$, whereas both the closed-loop ODE under $\mathbf{u}_{\mathrm{KCM}}$
     (Eq. `(8)`) and the forward Euler KCM iteration (Eq. `(5)`) evolve under the $\ell_\infty$-normalized
     reference vector field $\dot{\boldsymbol{\theta}}^{\mathrm{KCM}} = \boldsymbol{\tau} /
     |\boldsymbol{\tau}|_\infty$. When $|\boldsymbol{\tau}|_\infty \ll 1$, the Lipschitz constant of
     $\dot{\boldsymbol{\theta}}^{\mathrm{KCM}}$ scales inversely with $|\boldsymbol{\tau}|_\infty$,
     violating Eq. `(9)` even inside a convex ball where all iterates stay inside
     $\mathcal{N}_{\boldsymbol{\theta}_0}$.
  2. Even when $|\boldsymbol{\tau}|_\infty \ge 1$ on an open neighborhood $\mathcal{N}_{\boldsymbol{\theta}_0}$
     and $\boldsymbol{\theta}([0, t^\ast]) \subseteq \mathcal{N}_{\boldsymbol{\theta}_0}$, discrete
     forward Euler iterates $\boldsymbol{\theta}_k$ can step outside $\mathcal{N}_{\boldsymbol{\theta}_0}$
     before time $t^\ast$ unless either iterate membership or a closed $r$-tube around
     $\boldsymbol{\theta}([0, t^\ast])$ in $\mathcal{N}_{\boldsymbol{\theta}_0}$ is assumed.
- **Formalization & Counterexamples**: Repaired in `TrajectoryRelation.lean` under explicit regularity
  on `kcmRefField` (`prop_trajRel_kcmRefField`, `prop_trajRel_kcmRefField_tube`) and under a uniform
  positive lower bound $\mu \le |\boldsymbol{\tau}|_\infty$ (`prop_trajRel_torque_lower_bound`,
  `prop_trajRel_torque_lower_bound_tube`). Compiling `Conformation 2` witnesses to both failures are
  proved in `prop_trajRel_small_torque_counterexample` and
  `prop_trajRel_iterate_escape_counterexample`.

---

### 2. Sign Error in Eq. (15) Linear Cost Term $\mathbf{G}(\boldsymbol{\theta})$

- **Source location**: Section IV, `section/prot_ODSQP.tex:72-87` (Eqs. `(14)` and
  `(15)`, `arXiv:2104.13147v1`).
- **Discrepancy**: Expanding $\bigl[(\mathcal{J}^\top\mathcal{F} + \mathbf{u}_c) -
  \dot{\boldsymbol{\theta}}^{\mathrm{KCM}}\bigr]^\top \mathbf{Q}
  \bigl[(\mathcal{J}^\top\mathcal{F} + \mathbf{u}_c) - \dot{\boldsymbol{\theta}}^{\mathrm{KCM}}\bigr]$
  in Eq. `(13)` gives $\mathbf{u}_c^\top \mathbf{Q} \mathbf{u}_c + 2
  \mathbf{G}(\boldsymbol{\theta})^\top \mathbf{u}_c + \text{const}$ with
  $\mathbf{G}(\boldsymbol{\theta}) = +\mathbf{Q}\bigl(\mathcal{J}^\top(\boldsymbol{\theta})
  \mathcal{F}(\boldsymbol{\theta}) - \dot{\boldsymbol{\theta}}^{\mathrm{KCM}}(\boldsymbol{\theta})\bigr)$,
  not $-\mathbf{Q}\bigl(\mathcal{J}^\top\mathcal{F} - \dot{\boldsymbol{\theta}}^{\mathrm{KCM}}\bigr)$
  as printed in Eq. `(15)`. With the leading minus sign, the unconstrained minimizer in Eq. `(14)`
  becomes $-\mathbf{u}_{\mathrm{KCM}}$ instead of $\mathbf{u}_{\mathrm{KCM}}$.
- **Formalization & Counterexample**: `odsLinearCost` uses the positive sign, proved equivalent to
  Eq. `(13)` in `odsVelocityObjective_minimizer_iff_isBoxQPMinimizer` and recovering
  $\mathbf{u}_{\mathrm{KCM}}$ in `odsFeedback_eq_kcmFeedback_of_bounds`. The literal minus sign
  (`odsLinearCostLiteral`) is refuted on `Conformation 2` in `odsLinearCostLiteral_counterexample`.

---

### 3. Equilibrium Discontinuity and LP Maximizer Uniqueness in Proposition 4.1 & Section V Simulation Claim

- **Source location**: Section IV, `section/prot_ODSQP.tex:91-127` (Proposition 4.1, Eq. `(16)`)
  and Section V, `section/prot_simStudies.tex:58` (`arXiv:2104.13147v1`).
- **Discrepancy**:
  1. In Eq. `(16)`, the linear program $\max\{\omega : \mathbf{A}\mathbf{u}_c + \omega \mathbf{e}_{4N}
     \le \mathbf{c}\}$ always has optimal value $\omega^\ast = \min_i c_i$, and its maximizing pair
     $(\mathbf{u}_c, \omega)$ is unique if and only if all bounds $c_i$ are equal
     (`existsUnique_slaterLP_maximizer_iff`); for non-uniform bounds such as $\mathbf{c} = (1, 2, 2, 2)$,
     the maximizing $\mathbf{u}_c$ is non-unique (`slaterLP_nonunique_maximizer_witness`).
  2. Even when $\omega^\ast > 0$ with unique maximizer $(0, \omega^\ast)$, $\mathbf{Q} \succ 0$, and
     $\mathcal{J}^\top\mathcal{F}$ is globally $1$-Lipschitz, $\mathbf{u}_c^\ast(\boldsymbol{\theta})$ is
     discontinuous at any equilibrium $\boldsymbol{\theta}_0$ where $\mathcal{J}^\top(\boldsymbol{\theta}_0)
     \mathcal{F}(\boldsymbol{\theta}_0) = \mathbf{0}$ because $\dot{\boldsymbol{\theta}}^{\mathrm{KCM}}$
     has a jump discontinuity across zero torque.
  3. In Section V (`prot_simStudies.tex:58`), tightening to $\rho = 2$ with $c_0 > 0$ in Eq. `(17)`
     still yields $\omega = c_0 \rho / \sqrt{2N} > 0$, so Proposition 4.1's first condition holds and the
     box QP remains uniquely feasible at every conformation (`existsUnique_odsQP_simControlBound`).
- **Formalization & Counterexamples**: `prop_LipCont_pointwise` and `prop_LipCont_local` add the
  non-equilibrium condition `kcmTorque J F θ₀ ≠ 0` to prove pointwise and neighborhood Lipschitz
  regularity, while `prop_LipCont_zero_torque_counterexample` constructs an explicit `Conformation 2`
  witness satisfying all three stated hypotheses of Proposition 4.1 (with `kcmTorque J F θ ≠ 0` for
  all $\boldsymbol{\theta} \neq \mathbf{0}$) where neither `odsFeedback` nor `odsFeedbackLiteral`
  admits a punctured limit as $\boldsymbol{\theta} \to \mathbf{0}$, so every value assignment at
  $\boldsymbol{\theta}_0 = \mathbf{0}$ is discontinuous and fails pointwise Lipschitz continuity.

---

### 4. Sign Mismatch in Supplementary Eqs. `(s5)`–`(s6)` When $\tilde{\mathbf{G}}(\mathbf{0}) \neq \mathbf{0}$

- **Source location**: Supplementary Material Section B, `section/Supp.tex:78-91` (Eqs. `(s5)`
  and `(s6)`, `arXiv:2104.13147v1`).
- **Discrepancy**: In Eq. `(s5)` (`\mathbf{u}_c^\ast = -\frac{1}{2\rho}\mathbf{P}^{-1}\nabla V +
  \tilde{\mathbf{G}}(\mathbf{0})`), the shift $\tilde{\mathbf{G}}(\mathbf{0}) =
  \mathcal{J}^\top(\boldsymbol{\theta}^{\mathrm{ref}})\mathcal{F}(\boldsymbol{\theta}^{\mathrm{ref}})$
  carries $+1$ instead of $-1$ relative to the drift subtraction $\mathcal{J}^\top\mathcal{F} -
  \tilde{\mathbf{G}}(\mathbf{0})$ in Eq. `(s6)` and unshifted control cost $\rho \mathbf{u}_c^\top
  \mathbf{P} \mathbf{u}_c$ in Eq. `(s4)`. When $\tilde{\mathbf{G}}(\mathbf{0}) = \mathbf{0}$ (a KCM
  equilibrium), `(s5)`–`(s6)` are exact (`hjb_completion_of_squares_eq_zero`,
  `arkunCostFunctional_ge_of_hjb`); when $\tilde{\mathbf{G}}(\mathbf{0}) \neq \mathbf{0}$, a smooth
  quadratic solution of Eq. `(s6)` exists whose Eq. `(s5)` control incurs strictly higher Eq. `(s4)`
  cost on $[0, 1]$ than zero control.
- **Formalization & Counterexample**: `hjbOptimalControlShifted` provides the sign-consistent shifted
  formula (`hjb_shifted_completion_of_squares`), and `hjb_literal_nonzero_drift_counterexample`
  exhibits the finite-horizon suboptimality witness on `Conformation 2`.
