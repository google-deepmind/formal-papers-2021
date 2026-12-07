# Heavy Ball Neural Ordinary Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record seven minor repairable discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2110.04840v1`) during formalization. Each item
is accompanied by a formal counterexample and amended statement proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2110_04840`.

1. **Section 2.1, rescaled discrete heavy ball system (Eq. (5), `main.tex:595, 610–612`)**
   - *Source statement*: With the forward-difference momentum definition
     $\bm{m}^k := (\bm{x}^{k+1} - \bm{x}^k)/\sqrt{s}$ and $\beta := 1 - \gamma\sqrt{s}$, the
     display Eq. (5) rewrites Eq. (4) as
     $\bm{m}^{k+1} = (1 - \gamma\sqrt{s})\bm{m}^k - \sqrt{s}\nabla F(\bm{x}^k)$ and
     $\bm{x}^{k+1} = \bm{x}^k + \sqrt{s}\bm{m}^{k+1}$.
   - *Discrepancy & counterexample*: Under the forward-difference convention
     $\bm{m}^k = (\bm{x}^{k+1} - \bm{x}^k)/\sqrt{s}$, both literal displays are shifted by one
     index relative to Eq. (4) (they instead match the backward-difference
     definition $\bm{m}^k = (\bm{x}^k - \bm{x}^{k-1})/\sqrt{s}$). On the smooth convex quadratic
     $F(x) = \tfrac{1}{2}x^2$ with $s = 1$, $\gamma = \tfrac{1}{2}$, $\beta = \tfrac{1}{2}$,
     $x^0 = 0$, $x^{-1} = -2$, both literal equations fail at $k = 0$
     (`Papers.arxiv_2110_04840.heavyBall_rescaled_index_counterexample`).
   - *Repair*: The index-consistent coupled system is
     $\bm{m}^{k+1} = (1 - \gamma\sqrt{s})\bm{m}^k - \sqrt{s}\nabla F(\bm{x}^{k+1})$ and
     $\bm{x}^{k+2} = \bm{x}^{k+1} + \sqrt{s}\bm{m}^{k+1}$, proved equivalent to
     Eq. (4) in `Papers.arxiv_2110_04840.heavyBallStep_iff_rescaled_system`,
     `Papers.arxiv_2110_04840.heavyBallIter_rescaled_system`, and
     `Papers.arxiv_2110_04840.heavyBallIter_diff_quotient`.

2. **Section 2.2, Proposition 1 (Eq. (11), `main.tex:755–760` vs. Appendix B.1 `main.tex:2823–2837`)**
   - *Source statement*: Proposition 1 labels the second-order adjoint variable as
     $\bm{a}(t) := \partial\mathcal{L}/\partial\bm{h}(t)$ and asserts
     $\frac{d^2\bm{a}}{dt^2} - \gamma\frac{d\bm{a}}{dt} = \bm{a}\frac{\partial f}{\partial\bm{h}}$.
   - *Discrepancy & counterexample*: The proof in Appendix B.1 (`main.tex:2823–2837`) applies the
     SONODE velocity-adjoint equation Eqs. (54)–(55) to the momentum adjoint
     $\bm{a}_{\bm{m}}(t) = \partial\mathcal{L}/\partial\bm{m}(t)$ (with terminal conditions
     $\bm{a}_{\bm{m}}(T) = \bm{0}$, $\bm{a}_{\bm{m}}'(T) = -d\mathcal{L}/d\bm{h}_T$). For
     time-varying Jacobians $\bm{J}_h(t) = \partial f/\partial\bm{h}$, the position adjoint
     $\bm{a}_{\bm{h}}$ does not satisfy Eq. (11) (differentiating
     $\bm{a}_{\bm{h}}' = -\bm{a}_{\bm{m}}\bm{J}_h$ introduces a $-\bm{a}_{\bm{m}}\bm{J}_h'$ term).
     For $E = \mathbb{R}$, $\gamma = 0$, and the smooth bounded Jacobian
     $\bm{J}_h(t) = \frac{6}{1 + t^2}\bm{I}$, the exact first-order HBNODE adjoint pair
     $\bm{a}_{\bm{h}}(t) = (-1 - 3t^2)\mathrm{id}$, $\bm{a}_{\bm{m}}(t) = (t + t^3)\mathrm{id}$
     satisfies $\bm{a}_{\bm{m}}(0) = 0$, $\bm{a}_{\bm{m}}'(0) = -\bm{a}_{\bm{h}}(0)$, and
     Eq. (11) for $\bm{a}_{\bm{m}}$, while $\bm{a}_{\bm{h}}$ fails
     Eq. (11) at $t = 1$
     (`Papers.arxiv_2110_04840.prop_adjoint_hbnode_second_order_position_adjoint_counterexample`).
   - *Repair*: Stating Proposition 1 for the momentum adjoint $\bm{a} = \bm{a}_{\bm{m}}$ matches
     Appendix B.1 and Remark 2 and is proved in
     `Papers.arxiv_2110_04840.prop_adjoint_hbnode_second_order` and
     `Papers.arxiv_2110_04840.hbnode_second_order_adjoint_terminal`.

3. **Appendices A.1.2–A.1.3 and Section 4, matrix-exponential adjoint and relative gradient (Eqs. (33)–(34), (43)–(44), (17)–(18), `main.tex:990–1017, 2618–2627, 2678–2684, 3040–3081`)**
   - *Source statement*: Appendix A.1.2 defines
     $\bm{A}(t) = -\exp\bigl(-\int_T^t \frac{\partial f}{\partial\bm{h}}(\bm{h}_0(\tau), \tau, \theta_0)\,d\tau\bigr)$
     and states that it satisfies
     $\frac{d\bm{A}}{dt}(t) = -\bm{A}(t)\frac{\partial f}{\partial\bm{h}}(\bm{h}_0(t), t, \theta_0)$
     almost everywhere, from which Appendix A.1.3 and Section 4 conclude
     $\frac{d\bm{h}_T}{d\bm{h}_t} = \exp\bigl(-\int_T^t \frac{\partial f}{\partial\bm{h}}(\tau)\,d\tau\bigr)$
     without a commutativity assumption.
   - *Discrepancy & counterexample*: For $N \ge 2$ and time-varying non-commuting matrix Jacobians,
     $\frac{d}{dt}\exp(\bm{B}(t)) \neq \exp(\bm{B}(t))\bm{B}'(t)$ and the true state-transition
     matrix is the time-ordered exponential (Peano–Baker / Magnus series) rather than the ordinary
     matrix exponential of the integral. For the smooth affine $2 \times 2$ Jacobian
     $\bm{J}_h(\tau) = \bigl[\begin{smallmatrix} 1 & 2\tau \\ 0 & 0 \end{smallmatrix}\bigr]$,
     $\bm{A}(t) = -\exp(-\int_0^t \bm{J}_h(\tau)\,d\tau)$ fails the adjoint ODE at $t = 1$
     ($1 \neq 2 e^{-1}$ in entry $(0, 1)$,
     `Papers.arxiv_2110_04840.expMatrixAdjoint_noncommuting_counterexample`), and the exact
     state-transition matrix at $T = 1, t_0 = 0$ has entry $(0, 1)$ equal to $2e - 4 \neq e - 1$
     (`Papers.arxiv_2110_04840.relativeGradientMatrix_noncommuting_counterexample`).
   - *Repair*: Under the commutativity condition
     $\mathrm{Commute}\bigl(\int_T^t \bm{J}_h(\tau)\,d\tau, \bm{J}_h(t)\bigr)$ (covering all
     scalar $N = 1$ systems, autonomous/constant Jacobians, and pairwise-commuting families), both
     the matrix-exponential adjoint ODE and the relative gradient state-transition formula hold
     identically (`Papers.arxiv_2110_04840.hasDerivAt_expMatrixAdjoint_of_commute`,
     `Papers.arxiv_2110_04840.hasDerivAt_expMatrixAdjoint_of_pairwise_commute`,
     `Papers.arxiv_2110_04840.hasDerivAt_expMatrixAdjoint_const`,
     `Papers.arxiv_2110_04840.relativeGradientMatrix_eq_stateTransition_of_commute`).

4. **Appendix A.2, SONODE block adjoint covector sign (`main.tex:2769–2771` vs. `main.tex:2745, 2804`)**
   - *Source statement*: Lines 2769–2771 write
     $\bm{a}_{\bm{h}}(t) = \frac{d\mathcal{L}}{d\bm{z}_T}\bm{A}_{\bm{h}}(t)$ and
     $\bm{a}_{\bm{v}}(t) = \frac{d\mathcal{L}}{d\bm{z}_T}\bm{A}_{\bm{v}}(t)$, omitting the leading
     minus sign from line 2745 ($\bm{a}(t) = -\frac{d\mathcal{L}}{d\bm{z}_T}\bm{A}(t)$) and line
     2804 (Eq. (55), $\bm{a}_{\bm{v}}(T) = -\frac{d\mathcal{L}}{d\bm{z}}\bm{A}_{\bm{v}}(T) = \frac{d\mathcal{L}}{d\bm{v}_T}$).
   - *Discrepancy & counterexample*: With $\bm{A}(T) = -\bm{I}$ (`main.tex:2743, 2761–2763`), the
     unsigned formula produces $-\frac{d\mathcal{L}}{d\bm{v}_T}$ instead of
     $+\frac{d\mathcal{L}}{d\bm{v}_T}$ at $t = T$
     (`Papers.arxiv_2110_04840.sonode_adjoint_sign_counterexample`).
   - *Repair*: Retaining the minus sign yields $\bm{a}_{\bm{h}}(t) = -\frac{d\mathcal{L}}{d\bm{z}_T}\bm{A}_{\bm{h}}(t)$
     and $\bm{a}_{\bm{v}}(t) = -\frac{d\mathcal{L}}{d\bm{z}_T}\bm{A}_{\bm{v}}(t)$, matching
     Eq. (55) (`Papers.arxiv_2110_04840.sonode_vectorAdjoint_blocks_eq`,
     `Papers.arxiv_2110_04840.sonode_vectorAdjoint_blocks_terminal`).

5. **Section 4, real orthogonal Schur decomposition of $-\bm{M}$ (Eq. (19), `main.tex:1024–1033`)**
   - *Source statement*: Section 4 asserts that by Schur decomposition there exists a real
     orthogonal matrix $\bm{Q}$ and an upper-triangular matrix $\bm{U}$ whose diagonal contains
     the eigenvalues of $-\bm{M}$ such that $-\bm{M} = \bm{Q}\bm{U}\bm{Q}^\top$.
   - *Discrepancy & counterexample*: A real matrix with non-real eigenvalues has no real
     upper-triangular orthogonal Schur form. For $N = 1$, $t = 0$, $T = 1$, $\gamma = 0$,
     $\bm{J} = \bm{I}$, $\bm{F} = -\bm{I}$, the matrix $-\bm{M}$ has characteristic polynomial
     $X^2 + 1$ with no real roots, so no real orthogonal $\bm{Q}$ and upper-triangular $\bm{U}$
     satisfy $-\bm{M} = \bm{Q}\bm{U}\bm{Q}^\top$
     (`Papers.arxiv_2110_04840.no_real_schur_oscillatory_hbnode`).
   - *Repair*: Over $\mathbb{C}$, $-\bm{M}$ always admits a complex unitary ordered Schur
     decomposition $-\bm{M} = \bm{Q}\bm{T}\bm{Q}^*$ with $\bm{Q} \in U(2N)$ and block
     upper-triangular exponential preserving the $\ell_2$ gradient ratio lower bound
     (`Papers.arxiv_2110_04840.exists_unitary_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix`);
     over $\mathbb{R}$, the real orthogonal form holds whenever $\chi_{-\bm{M}}$ splits over
     $\mathbb{R}$
     (`Papers.arxiv_2110_04840.exists_orthogonal_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix_of_splits`).

6. **Appendix D, Proof of Proposition 4 (`main.tex:3103, 3107`)**
   - *Source statement*: The displayed characteristic polynomial factorization writes
     $\mathrm{ch}_{\bm{H}}(\lambda) = -\mathrm{ch}_{\bm{J}\bm{F}}(\lambda(\lambda+\gamma))$.
   - *Discrepancy & counterexample*: Both $\det(\lambda \bm{I}_{2N} - \bm{H})$ and
     $\det(\lambda(\lambda+\gamma)\bm{I}_N - \bm{J}\bm{F})$ are monic polynomials in $\lambda$ of
     degree $2N$, so the leading minus sign is extraneous; at $N = 1$, $\gamma = 0$,
     $\bm{J} = \bm{F} = 0$, $\lambda = 1$, the left-hand side equals $1$ whereas the negated
     right-hand side equals $-1$
     (`Papers.arxiv_2110_04840.charpoly_ghbnodeAvgMatrix_neg_counterexample`).
   - *Repair*: The exact identity $\chi_{\bm{H}}(X) = \chi_{\bm{J}\bm{F}}(X(X + \gamma))$ holds
     over any commutative ring (`Papers.arxiv_2110_04840.charpoly_ghbnodeAvgMatrix`,
     `Papers.arxiv_2110_04840.eval_charpoly_ghbnodeAvgMatrix`), leaving Proposition 4
     (`Papers.arxiv_2110_04840.exists_eigenvalue_pairs_neg_ghbnodeIntegratedMatrix`) unaffected.

7. **Appendix C, RNN backpropagation-through-time Jacobian factor (Eq. (70), `main.tex:2996, 2999`)**
   - *Source statement*: For the RNN cell Eq. (69)
     $\bm{h}_t = \sigma(\bm{U}\bm{h}_{t-1} + \bm{W}\bm{x}_t + \bm{b})$, Eq. (70)
     writes the step Jacobian as $\bm{D}_k \bm{U}^\top$ with
     $\bm{D}_k = \mathrm{diag}(\sigma'(\bm{U}\bm{h}_k + \bm{W}\bm{x}_{k+1}))$.
   - *Discrepancy & counterexample*: Differentiating $\bm{h}_{k+1} = \sigma(\bm{U}\bm{h}_k + \bm{W}\bm{x}_{k+1} + \bm{b})$
     with respect to $\bm{h}_k$ yields $\bm{D}_k \bm{U}$ (without transposing $\bm{U}$) evaluated
     at $\bm{U}\bm{h}_k + \bm{W}\bm{x}_{k+1} + \bm{b}$ (including the bias $\bm{b}$). Both
     discrepancies are exhibited in
     `Papers.arxiv_2110_04840.rnn_bptt_transpose_and_bias_counterexample`.
   - *Repair*: The exact single-step and multi-step rollout Fréchet derivatives with $\bm{D}_k\bm{U}$
     and bias $\bm{b}$ are proved in `Papers.arxiv_2110_04840.hasFDerivAt_rnnCellStep`,
     `Papers.arxiv_2110_04840.hasFDerivAt_rnnRollout`, and
     `Papers.arxiv_2110_04840.hasFDerivAt_rnnLoss_comp_rollout`.

## Source & Attribution

- **Title**: *Heavy Ball Neural Ordinary Differential Equations*
- **Author(s)**: Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M. Nguyen, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang
- **Copyright**: Copyright © 2021 Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M. Nguyen, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04840 (`arXiv:2110.04840v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, propositions, remarks, and appendix
derivations of `arXiv:2110.04840v1` in Lean 4 inside `namespace Papers.arxiv_2110_04840`. All
formalized results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms or `sorry`:

- **Heavy Ball ODEs, HBNODEs, and GHBNODEs (Sections 1, 2.1, 2.2, 3, and Appendix E.6)**:
  classical heavy ball momentum iteration via `Optimization.heavyBallStep` /
  `Optimization.heavyBallIter` and its rescaled difference-quotient system; equivalence between
  the first-order and second-order heavy ball ODEs and HBNODEs; trainable sigmoid damping
  (`Real.sigmoid`) and softplus skip-connection (`Real.softplus`) parameterizations; bounded
  gating activations (`hardTanh`, `Real.tanh`) and linear state-norm growth bounds preventing
  finite-time blow-up in GHBNODEs; mechanical energy dissipation along damped heavy ball
  trajectories; and the Rosenbrock and Beale benchmark optimization functions with their unique
  global minimizers and stationary HBODE equilibria.
- **First- and Second-Order Adjoint Sensitivity Theory (Sections 2.2, 3, Appendices A and B)**:
  first-order matrix and vector adjoint sensitivity equations via both the differentiation
  approach and a non-circular Bochner integration-by-parts / dominated-convergence proof
  (including an absolutely continuous / almost-everywhere derivative formulation matching
  Lipschitz activations); Bochner-integral matrix-exponential adjoint and relative gradient
  propagation with a non-commuting $2 \times 2$ counterexample and sharp commuting repair;
  Fréchet Jacobian bridges and SONODE block-adjoint equations; Proposition 1 and Remark 1 showing
  that the second-order HBNODE momentum adjoint equation is a heavy ball ODE with the same damping
  parameter $\gamma$ under time reversal $\tau = T - t$ (plus a counterexample showing the
  position adjoint does not satisfy the same second-order ODE for time-varying Jacobians);
  Proposition 2 and Remark 2 establishing the coupled first-order HBNODE adjoint system and its
  heavy ball momentum formulation; and Proposition 3 establishing the coupled first-order GHBNODE
  adjoint system.
- **Spectrum Structure, Ordered Schur Bounds, and RNN Backpropagation (Section 4, Appendices C and D)**:
  Bochner interval integral bridge for the integrated HBNODE and GHBNODE Jacobian blocks; exact
  characteristic polynomial factorization $\chi_{\bm{H}}(X) = \chi_{\bm{J}\bm{F}}(X(X + \gamma))$
  over commutative rings; Proposition 4 proving that the $2N$ complex eigenvalues of $-\bm{M}$
  partition into $N$ pairs summing to $(t - T)\gamma$ (and $-\gamma$ for $\bm{H}$,
  $-(t - T)\gamma$ for $\bm{M}$); real-part lower-bound counts when $t \le T$ and
  $\gamma \le 2a$; ordered unitary Schur decomposition (over `EuclideanSpace ℂ`) and real-splitting
  orthogonal specialization (over `EuclideanSpace ℝ`), block matrix exponential decomposition,
  exact Euclidean $\ell_2$ gradient norm ratio identities, and non-vanishing block projection
  lower bounds with damped-oscillator non-vacuity witnesses; and exact Fréchet derivatives for
  discrete RNN cell rollout and backpropagation through time.

Seven minor repairable discrepancies in the source preprint (concerning Eq. (5)
index alignment, Proposition 1 position-vs-momentum adjoint labeling, non-commuting matrix
exponentials in Appendix A.1.2–A.1.3 / Section 4, the SONODE block-covector sign in Appendix A.2,
real vs. complex unitary Schur triangularization in Section 4, the leading minus sign in Appendix
D, and the RNN BPTT transpose/bias in Appendix C) are documented with formal counterexamples and
amended theorems in `## Formalization Notes`.

Empirical deep-learning experiments reported in Section 5 (point-cloud separation, MNIST and
CIFAR-10 classification, F-16 plane vibration time series, and MuJoCo Walker2D kinematic
simulations) are numerical evaluations outside the formal mathematical statements.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2110.04840v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(3)) | `Papers/arxiv_2110_04840/HeavyBallDynamics.lean`, `Papers/arxiv_2110_04840/AdjointSensitivity.lean` | `IsNODETrajectory`, `IsVectorAdjointSolution`, `loss_param_grad_eq_integral_adjoint` |
| Section 2.1 (Eqs. (4)–(8)) | `Papers/arxiv_2110_04840/HeavyBallDynamics.lean` | `heavyBallMomentumSeq`, `heavyBallStep_iff_rescaled_system`, `heavyBallIter_rescaled_system`, `heavyBall_rescaled_index_counterexample`, `IsHBODEFirstOrder`, `IsHBODESecondOrder`, `IsGradientFlowTrajectory`, `hbMechanicalEnergy`, `hbode_energy_deriv` |
| Section 2.2 Forward (Eqs. (9)–(10)) | `Papers/arxiv_2110_04840/HeavyBallDynamics.lean` | `trainableDamping`, `IsHBNODESecondOrder`, `IsHBNODEFirstOrder`, `isHBNODEFirstOrder_iff_isHBNODESecondOrder_of_isOpen` |
| Proposition 1 & Remark 1 (Eqs. (11)–(12)) | `Papers/arxiv_2110_04840/AdjointSensitivity.lean` | `IsHBNODESecondOrderAdjoint`, `prop_adjoint_hbnode_second_order`, `hbnode_second_order_adjoint_terminal`, `prop_adjoint_hbnode_second_order_position_adjoint_counterexample`, `timeReversedAdjoint`, `remark_adjoint_hbnode_time_reversed`, `isHBNODESecondOrderAdjoint_iff_timeReversed` |
| Proposition 2 & Remark 2 (Eqs. (13)–(14)) | `Papers/arxiv_2110_04840/AdjointSensitivity.lean` | `IsHBNODEFirstOrderAdjoint`, `hbnodeBlockJacobian`, `hasFDerivAt_hbnodeVectorField`, `prop_adjoint_hbnode_first_order`, `remark_adjoint_hbnode_first_order`, `isHBNODEFirstOrderAdjoint_of_momentum_system` |
| Section 3 & Proposition 3 (Eqs. (15)–(16)) | `Papers/arxiv_2110_04840/HeavyBallDynamics.lean`, `Papers/arxiv_2110_04840/AdjointSensitivity.lean` | `hardTanh`, `IsGHBNODEFirstOrder`, `ghbnode_norm_sub_le_of_bounded_activation`, `ghbnode_norm_le_of_bounded_activation`, `IsGHBNODEAdjoint`, `ghbnodeBlockJacobian`, `hasFDerivAt_ghbnodeVectorField`, `prop_adjoint_ghbnode` |
| Appendix A.1.1 & A.2 (Eqs. (23)–(32), (54)–(55)) | `Papers/arxiv_2110_04840/AdjointSensitivity.lean` | `hasDerivAt_comp_matrixAdjoint_sensitivity`, `sensitivity_terminal_eq`, `initialState_sensitivity_terminal_eq`, `param_sensitivity_terminal_eq`, `sonodeMatrixAdjoint_blocks_iff`, `sonode_vectorAdjoint_blocks_eq`, `sonode_adjoint_sign_counterexample`, `sonode_second_order_adjoint` |
| Appendices A.1.2 & A.1.3 (Eqs. (33)–(44)) | `Papers/arxiv_2110_04840/AdjointIntegration.lean` | `matrixAdjoint_state_ibp`, `matrixAdjoint_state_ibp_ae`, `integration_approach_adjoint_sensitivity`, `integration_approach_adjoint_sensitivity_ae`, `expMatrixAdjoint`, `relativeGradientMatrix`, `expMatrixAdjoint_noncommuting_counterexample`, `relativeGradientMatrix_noncommuting_counterexample`, `hasDerivAt_expMatrixAdjoint_of_commute`, `relativeGradientMatrix_eq_stateTransition_of_commute` |
| Section 4 & Appendix D (Proposition 4, Eq. (18), Eqs. (77)–(80)) | `Papers/arxiv_2110_04840/SpectrumLongTerm.lean` | `ghbnodeBlockMatrix`, `ghbnodeAvgMatrix`, `ghbnodeIntegratedMatrix`, `intervalIntegral_ghbnodeBlockMatrix_eq_ghbnodeIntegratedMatrix`, `charpoly_ghbnodeAvgMatrix`, `charpoly_ghbnodeAvgMatrix_neg_counterexample`, `exists_eigenvalue_pairs_neg_ghbnodeIntegratedMatrix`, `re_ge_of_pair_sum_eq`, `card_eigenvalues_re_ge_of_neg_ghbnodeIntegratedMatrix` |
| Section 4 Schur & Lower Bounds (Eqs. (19)–(22)) | `Papers/arxiv_2110_04840/SchurGradientBounds.lean` | `no_real_schur_oscillatory_hbnode`, `exp_conj_unitary`, `norm_vecMul_exp_neg_div_eq_complex`, `norm_vecMul_fromBlocks_zero₂₁_le_complex`, `exists_unitary_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix`, `exists_orthogonal_schur_block_exp_norm_lower_bound_neg_ghbnodeIntegratedMatrix_of_splits` |
| Appendix C (Eqs. (69)–(71)) | `Papers/arxiv_2110_04840/RNNBackprop.lean` | `rnnCellStep`, `rnnDiagActivationDeriv`, `hasDerivAt_rnnCellStep_coord`, `rnnRollout`, `rnnStepJacobian`, `rnnJacobianProduct`, `hasFDerivAt_rnnCellStep`, `hasFDerivAt_rnnRollout`, `hasFDerivAt_rnnLoss_comp_rollout`, `rnnTotalLoss`, `rnn_bptt_transpose_and_bias_counterexample` |
| Appendix E.6 | `Papers/arxiv_2110_04840/HeavyBallDynamics.lean` | `rosenbrock`, `rosenbrockGrad`, `rosenbrockMin`, `rosenbrock_eq_zero_iff`, `beale`, `bealeGrad`, `bealeMin`, `beale_eq_zero_iff` |
