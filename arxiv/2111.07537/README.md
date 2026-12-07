# Formalization of Cai–Chen–Wang–Xie (`arXiv:2111.07537v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Yongyong Cai, Jingrun Chen, Cheng Wang, Changjian Xie, *"Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for The Landau-Lifshitz Equation with Large Damping Parameters"*, [`arXiv:2111.07537v1`](https://arxiv.org/abs/2111.07537) (2021-11-15, `math.NA`).

All declarations in [`Papers/arxiv_2111_07537.lean`](Papers/arxiv_2111_07537/) (`namespace Papers.arxiv_2111_07537`) and its shared finite-difference Sobolev library [`PaperLib/NumericalAnalysis/FiniteDifference/BoxNeumannSobolev.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/BoxNeumannSobolev.lean) compile with zero `sorry` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms are used.

## Scope & Summary

- **Compiled source**: `manuscript_arXiv.tex` (`2,464` compiled lines up to `\end{document}`; zero active figures; the numerical experiments block at `L1403–1913` is commented out in the compiled source).
- **Coverage**: Every compiled definition, algorithm (Algorithms 2.1 and 2.2), unique solvability claim, preliminary estimate (inverse inequalities, discrete gradient of cross products, discrete Sobolev inequality, `ℓ²` and `H_h^1` sphere-projection stability lemmas from Appendices A–B), consistency/truncation bound, and the main convergence theorem (Theorem 2.1) is formalized in full on canonical `Mathlib` and `PaperLib` 3D Neumann finite-difference carriers.
- **Average-gradient operator note & repair**: As proved in [`LiteralAvgGradErrata.lean`](Papers/arxiv_2111_07537/LiteralAvgGradErrata.lean) and detailed under `## Formalization Notes` below, the compiled expression $\mathcal{A}_h \nabla_h m_h = \nabla_h (\mathcal{A}_x u_h, \mathcal{A}_y v_h, \mathcal{A}_z w_h)$ (`manuscript_arXiv.tex:415–420`, `literalAvgGrad` / `literalAvgGradSq`) leaves off-diagonal difference quotients uncentered by $h/2$ and incurs an $\Omega(h)$ error on smooth homogeneous-Neumann unit-sphere fields (`literalAvgGradSq_not_second_order`). Replacing it with the intended row-wise directional averaging `avgGradX`/`avgGradY`/`avgGradZ` and `avgGradSq` restores second-order spatial truncation accuracy (`truncation_error_le`) and yields the complete proof of Theorem 2.1 (`convergence_alg22`).
- **First-step initialization in Theorem 2.1**: Because Algorithm 2.2 does not define $\tilde{m}_h^1$ when starting from $m_h^0, m_h^1$, [`Convergence.lean`](Papers/arxiv_2111_07537/Convergence.lean) exports `convergence_alg22` (with `tilde_m 1 = m_sol 1`), `convergence_alg22_general_init` (with $\|\nabla_h (\mathcal{P}_h m(t_1) - \tilde{m}^1)\|_2 \le C_{\mathrm{init}}(k^2 + h^2)$), and `convergence_alg22_from_two` (summing $p = 2 \dots n$ with no condition on $\tilde{m}^1$).

## Source & Attribution

- **Title**: *Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for The Landau-Lifshitz Equation with Large Damping Parameters*
- **Author(s)**: Yongyong Cai, Jingrun Chen, Cheng Wang, Changjian Xie
- **Copyright**: Copyright © 2021 Yongyong Cai, Jingrun Chen, Cheng Wang, Changjian Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.07537 (`arXiv:2111.07537v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Average-gradient operator $\mathcal{A}_h \nabla_h$ (`manuscript_arXiv.tex:415–420`, `arXiv:2111.07537v1`)**:
   - *Compiled statement*: In Section 2.2 (`manuscript_arXiv.tex:415–420`), the manuscript writes $\mathcal{A}_h \nabla_h m_h = \nabla_h \mathcal{A}_h m_h$ with $\mathcal{A}_h m_h = (\mathcal{A}_x u_h, \mathcal{A}_y v_h, \mathcal{A}_z w_h)$, where $\mathcal{A}_x u_{i,j,\ell} = \tfrac{1}{2}(u_{i,j,\ell} + u_{i-1,j,\ell})$, $\mathcal{A}_y v_{i,j,\ell} = \tfrac{1}{2}(v_{i,j,\ell} + v_{i,j-1,\ell})$, and $\mathcal{A}_z w_{i,j,\ell} = \tfrac{1}{2}(w_{i,j,\ell} + w_{i,j,\ell-1})$, calling $\mathcal{A}_h \nabla_h$ a second-order approximation to $\nabla$ and asserting $\|\tau^{n+2}\|_2 \le \mathcal{C}(k^2 + h^2)$ in `(consistency-2)` (`manuscript_arXiv.tex:910–919`).
   - *Mathematical divergence*: Pairing $\mathcal{A}_x$ with component $u_h$ (and $\mathcal{A}_y$ with $v_h$, $\mathcal{A}_z$ with $w_h$) rather than with differentiation axis $D_x$ (and $D_y$, $D_z$) centers the three diagonal entries $D_x \mathcal{A}_x u_h, D_y \mathcal{A}_y v_h, D_z \mathcal{A}_z w_h$, while leaving the six off-diagonal entries such as $D_x (\mathcal{A}_y v_{i,j,\ell}) = \frac{1}{2}\big(\frac{v_{i+1,j,\ell} - v_{i,j,\ell}}{h} + \frac{v_{i+1,j-1,\ell} - v_{i,j-1,\ell}}{h}\big)$ off-center in the $x$-direction by $h/2$ with an $\Omega(h)$ spatial truncation error.
   - *Formalized counterexample (under standard Lean axioms)*: In [`LiteralAvgGradErrata.lean`](Papers/arxiv_2111_07537/LiteralAvgGradErrata.lean), on the explicit smooth (`ContDiff ℝ ⊤`), unit-sphere (`|m| = 1`), homogeneous-Neumann (`∂_n m = 0` on all faces of `[0, 1]^3`) vector field $m(x_0, x_1, x_2) = (\cos(3 x_0^2 - 2 x_0^3), \sin(3 x_0^2 - 2 x_0^3), 0)$ (`errataCounterexampleField`), we prove `literalAvgGrad_counterexample_linear_order` (for every $N \ge 32$ and $h = 1/N$, the $(0, 1)$ off-diagonal entry at cell $p = (\lfloor N/8 \rfloor, 1, 1)$ has error $\ge 1/N$), `literalAvgGradSq_counterexample_linear_order` (at the same cell for $N \ge 32$, $|\mathrm{literalAvgGradSq}(m_h)_p - |\nabla m|_p^2| \ge (1/2)/N$), and `literalAvgGradSq_not_second_order` (no uniform constant $C$ gives an $O(h^2)$ bound).
   - *Sharp repair*: Applying each backward averaging operator along the differentiation axis (`avgGradX`, `avgGradY`, `avgGradZ`, and `avgGradSq` in [`Defs.lean`](Papers/arxiv_2111_07537/Defs.lean)) gives $(\mathcal{A}_h \nabla_h m_h)_{i,j,\ell} = [\mathcal{A}_x D_x m_h,\, \mathcal{A}_y D_y m_h,\, \mathcal{A}_z D_z m_h]_{i,j,\ell}^T$, which reduces to second-order centered differences in the interior along all three coordinate axes (and matches homogeneous Neumann reflection at boundary cells). Under this repair, [`NeumannConsistency.lean`](Papers/arxiv_2111_07537/NeumannConsistency.lean) and [`TruncationError.lean`](Papers/arxiv_2111_07537/TruncationError.lean) prove second-order consistency (`truncation_error_le`), and [`Convergence.lean`](Papers/arxiv_2111_07537/Convergence.lean) proves Theorem 2.1 (`convergence_alg22`).
2. **First intermediate step $\tilde{m}_h^1$ in Theorem 2.1 (`manuscript_arXiv.tex:425–439, 500–506`)**:
   Algorithm 2.2 generates $(\tilde{m}_h^{n+2}, m_h^{n+2})$ from $(m_h^{n+1}, m_h^n)$ starting at $n = 0$ (producing $\tilde{m}_h^2, m_h^2$), so $\tilde{m}_h^1$ is not produced by `(scheme-1-1)` while `(convergence-0)` (`L502`) begins its $H_h^1$ sum at $p = 1$. [`Convergence.lean`](Papers/arxiv_2111_07537/Convergence.lean) formalizes all three natural readings: `convergence_alg22` (with $\tilde{m}^1 = m^1$), `convergence_alg22_general_init` (with $\|\nabla_h(\mathcal{P}_h m(t_1) - \tilde{m}^1)\|_2 \le C_{\mathrm{init}}(k^2 + h^2)$), and `convergence_alg22_from_two` (summing $p \in [2, n]$ without assuming anything about $\tilde{m}^1$).
3. **Time-level index in $q_h^{n+2}$ (`manuscript_arXiv.tex:496`)**:
   In the rewritten linear system at `L496`, the manuscript prints $\hat{\mathbf{m}}_h^{n+1}$ in the nonlinear term of $q_h^{n+2}$, whereas `(scheme-1-1)` (`L437`) writes $\hat{\mathbf{m}}_h^{n+2}$. `alg22RHS` in [`Defs.lean`](Papers/arxiv_2111_07537/Defs.lean) matches `(scheme-1-1)` (`L437`).
4. **Factor order in `(expansion-1)` (`manuscript_arXiv.tex:582–583`)**:
   Equation `(expansion-1)` prints the second term as $(A_x \mathbf{g}_h) \times (D_x \mathbf{f}_h)$ (opposite sign to $(D_x \mathbf{f}_h) \times (A_x \mathbf{g}_h)$ in `(expansion-2)` at `L605`). `vecFwdDiffX_cross` / `Y` / `Z` in [`Prelims.lean`](Papers/arxiv_2111_07537/Prelims.lean) formalize the identity `(expansion-2)`, from which `(lem27_2)` (`gridGradNormSq_cross_le`) follows.
5. **Outflow-face behavior of forward cell averages (`manuscript_arXiv.tex:617`)**:
   With homogeneous Neumann ghost values at the outflow face $\alpha = N - 1$, $A_\alpha f$ has the boundary value $f_{N-1}$ so $\|A_\alpha f\|_4^4 \le \frac{3}{2}\|f\|_4^4$ on the full grid, while on the active forward-difference support $\alpha + 1 < N$ the exact bound $\|A_\alpha f\|_4 \le \|f\|_4$ holds (`gridL4Pow_vecFwdAvgX_active_le` / `Y` / `Z` in [`Prelims.lean`](Papers/arxiv_2111_07537/Prelims.lean)), which is all `(est-cross-1-2)` and `gridGradNormSq_cross_le` require.
6. **Inductive step `(convergence-3)` for arbitrary $\alpha > 3$ (`manuscript_arXiv.tex:1250–1255`)**:
   In `(convergence-3-2)`, the coefficient $\tfrac{3}{2}(1 + \delta)(1 + \gamma_0/12) + \gamma_0/8$ can exceed $2$ when $\gamma_0 = \alpha - 3$ is large. Using the inductive Grönwall bound `(convergence-6-1)` at the preceding step $Q$ gives $\|\nabla_h \tilde{e}_h^p\|_2^2 \le C_\alpha (k^2 + h^2)^2$ ($p \le Q + 1$), which makes the $(n = Q + 1)$ right-hand side $O(k^4 + h^4) \le \frac{1}{4} k^{11/4}$ for small $k$, closing `inductive_apriori_step` ([`ConvergenceStep.lean`](Papers/arxiv_2111_07537/ConvergenceStep.lean)) uniformly for every $\alpha > 3$.
7. **Planar-angle notation in Appendices A and B (`manuscript_arXiv.tex:1965–2440`)**:
   Appendices A and B write planar trigonometric angle relations for vectors in $\mathbb{R}^3$. [`ProjectionL2Stability.lean`](Papers/arxiv_2111_07537/ProjectionL2Stability.lean) and [`ProjectionH1Stability.lean`](Papers/arxiv_2111_07537/ProjectionH1Stability.lean) establish `(lem 6-2)`, `(lem 6-2-2)`, and `(lem 7-1)` directly in $\mathbb{R}^3$ via exact 3D Euclidean inner-product identities and tangential projection splitting.

## Shared Library Foundations

Paper-independent 3D finite-difference Neumann operators, discrete norms, and time-integration lemmas live in shared `PaperLib/` and `Mathlib` modules rather than being duplicated in `Papers/arxiv_2111_07537/`:

- [`PaperLib.NumericalAnalysis.FiniteDifference.BoxNeumannLaplacian`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/BoxNeumannLaplacian.lean): `Matrix.neumannLaplacian3D`, discrete positive definiteness, invertibility of $I + c(-\Delta_h)$, and vanishing on constants.
- [`PaperLib.NumericalAnalysis.FiniteDifference.BoxNeumannSobolev`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/BoxNeumannSobolev.lean): 3D cell-centered inner product `boxCellInner3D`, $\ell^2$/$\ell^4$/$\ell^\infty$/$H_h^1$ norms, discrete summation by parts (`boxCellInner3D_neumannLaplacian3D_self`), discrete inverse inequalities (`gridLinftyNorm_le_box_h1_inverse`, `gridLinftyNorm_le_inv_boxCellL2Norm3D`, `boxCellL4Norm3D_le_inv_boxCellL2Norm3D`), and the discrete $\ell^4$ Sobolev inequality (`boxCellL4Norm3D_le_sobolev`), with explicit `Fin 2 × Fin 2 × Fin 2` witnesses.
- [`PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/Multistep/BDF.lean): `LinearMultistep.bdf2GNorm` and `LinearMultistep.bdf2_g_identity`.
- [`PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/DiscreteGronwall.lean): `discrete_gronwall_nonneg_forcing_exp_sum`.
- `Mathlib.LinearAlgebra.CrossProduct`: 3D vector cross product `⨯₃`.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2111_07537.lean`](Papers/arxiv_2111_07537/) | Top-level barrel module importing all 13 formalization modules |
| [`Defs.lean`](Papers/arxiv_2111_07537/Defs.lean) | PDE `(c1)`, grid operators, norms, repaired `avgGradSq` & literal `literalAvgGradSq`, Algorithms 2.1–2.2, unique solvability |
| [`Prelims.lean`](Papers/arxiv_2111_07537/Prelims.lean) | Cross-product algebra, summation by parts, BDF2 $G$-norm identity, inverse & Sobolev inequalities, averaging bounds |
| [`NeumannConsistency.lean`](Papers/arxiv_2111_07537/NeumannConsistency.lean) | Third normal-derivative BC `(scheme-BC-5-3)` and second-order spatial truncation bounds for `vecLaplacian`, `avgGradX/Y/Z` |
| [`CrossAndAvgEstimates.lean`](Papers/arxiv_2111_07537/CrossAndAvgEstimates.lean) | Cross-product gradient estimate `(lem27_2)`, centered average-gradient $\ell^2$/$\ell^4$ estimates, non-vacuity witness |
| [`Consistency.lean`](Papers/arxiv_2111_07537/Consistency.lean) | BDF2 temporal consistency, $O(h^5)$ symmetric ghost extrapolation `(exact-5)`, and error evolution equation `(ccc73)` |
| [`TruncationError.lean`](Papers/arxiv_2111_07537/TruncationError.lean) | Full discrete $\ell^\infty$ and $\ell^2$ truncation error estimate `(consistency-2)` |
| [`LiteralAvgGradErrata.lean`](Papers/arxiv_2111_07537/LiteralAvgGradErrata.lean) | Explicit smooth Neumann counterexample disproving $O(h^2)$ accuracy of literal `literalAvgGrad` / `literalAvgGradSq` |
| [`ProjectionL2Stability.lean`](Papers/arxiv_2111_07537/ProjectionL2Stability.lean) | $\ell^2$ projection stability `(lem 6-2)` and cross-time inner-product estimate `(lem 7-1)` with non-vacuity witness |
| [`ProjectionH1Stability.lean`](Papers/arxiv_2111_07537/ProjectionH1Stability.lean) | $H_h^1$ projection stability `(lem 6-2-2)` and `(bound-3-1)` with non-constant non-vacuity witness |
| [`EnergyStepBounds.lean`](Papers/arxiv_2111_07537/EnergyStepBounds.lean) | Exact-trajectory bounds, `(condition-alpha-1)`, energy step estimate `(convergence-2)`, and refined step `(convergence-5-3)` |
| [`ConvergenceInductive.lean`](Papers/arxiv_2111_07537/ConvergenceInductive.lean) | Inductive a-priori recovery `(bound-4)` / `(bound-5-3)` and discrete Grönwall core `(convergence-6-1)` |
| [`ConvergenceStep.lean`](Papers/arxiv_2111_07537/ConvergenceStep.lean) | Step-wise Grönwall assembly and recovery of `(bound-2)` at time level $Q+1$ for all $\alpha > 3$ |
| [`Convergence.lean`](Papers/arxiv_2111_07537/Convergence.lean) | Main convergence Theorem 2.1 (`convergence_alg22`, `_general_init`, `_from_two`) and joint non-vacuity witness |

## Statement Correspondence

| Source item (`manuscript_arXiv.tex`) | Line(s) | Lean declaration(s) |
| :--- | :--- | :--- |
| Landau–Lifshitz PDE `(c1)` | `L345–351` | `cubeDomain`, `spatialDeriv`, `spatialSecondDeriv`, `continuousLaplacian`, `continuousGradSq`, `timeDeriv`, `IsLLSolution` |
| Discrete spaces, `(BC-1)`, operators, `(initial data-1)` | `L377–445` | `GridScalar`, `GridVec`, `cellPoint`, `interpVec`, `vecLaplacian`, `vecFwdDiffX/Y/Z`, `literalAvgGrad`, `avgGradSq` |
| Discrete norms & spaces (§2.3) | `L464–478` | `gridInner`, `gridNormSq`, `gridL2Norm`, `gridL4Pow`, `gridL4Norm`, `gridLinfNorm`, `gridGradNormSq`, `gridGradL2Norm`, `gridGradL4Norm`, `gridGradLinfNorm`, `gridH1Norm` |
| Algorithm 2.1 & unique solvability | `L401–420`, `L497` | `IsAlg21Step`, `alg21RHS`, `existsUnique_alg21Step` |
| Algorithm 2.2 `(scheme-1-1)`–`(scheme-1-2)` & unique solvability | `L425–439`, `L489–498` | `IsAlg22Step`, `alg22RHS`, `projUnitSphere`, `extrapVec`, `existsUnique_alg22Step` |
| Theorem 2.1 `(cccthm2)` / `(convergence-0)` | `L500–506` | `convergence_alg22`, `convergence_alg22_general_init`, `convergence_alg22_from_two` |
| Lemma `(ccclemC1)` / `(inverse-1)` | `L516–524` | `gridLinfNorm_le_h1_inverse`, `gridLinfNorm_le_inv_l2`, `gridGradL4Norm_le_inv_l2` |
| Lemma `(lem27)`: `(lem27_1)` & `(lem27_2)` | `L567–650` | `gridInner_cross_vecLaplacian`, `vecFwdDiffX/Y/Z_cross`, `gridLinfNorm_vecFwdAvgX/Y/Z_le`, `gridL4Norm_vecFwdAvgX/Y/Z_le`, `gridGradNormSq_cross_le` |
| Lemma `(lem: Sobolev-1)` / `(Sobolev-1)` | `L654–662` | `gridL4Norm_le_sobolev`, `gridL4Norm_sq_le_young` |
| Lemma `(lem 6-0)`: `(lem 6-2)` & App. A | `L668–679`, `L1924–2060` | `proj_apriori_linf_bound`, `proj_apriori_grad_l4_bound`, `pointwise_proj_l2_stability`, `proj_l2_stability`, `proj_l2_stability_exists_k` |
| Lemma `(lem 6-0)`: `(lem 6-2-2)` & App. A | `L681–685`, `L2061–2349` | `exists_proj_h1_stability`, `exists_proj_h1_l2_norm_stability`, `exists_proj_h1_l2_norm_five_quarters` |
| Lemma `(lem 7-0)`: `(lem 7-1)` & App. B | `L692–714`, `L2351–2440` | `pointwise_proj_cross_time_inner_le`, `proj_cross_time_inner_le` |
| Boundary identity `(scheme-BC-5-3)` | `L835–894` | `third_normal_deriv_eq_zero_of_isLLSolution` |
| Ghost extrapolation accuracy `(exact-5)` | `L822–833`, `L896–907` | `fifth_order_ghost_extrap_le`, `fifth_order_ghost_extrap_isLLSolution` |
| Truncation error estimate `(consistency-2)` | `L910–919` | `truncError`, `gridLinfNorm_truncError_le`, `truncation_error_le` |
| Discrete error equation `(ccc73)` | `L921–935` | `error_evolution_eq` |
| Exact bounds `(bound-1)`–`(bound-5-3)` & `(bound-3-1)`, `(bound-4)` | `L938–998` | `exact_traj_hat_bounds`, `gridGradLinfNorm_hat_um_le`, `gridGradL4Norm_hat_um_le`, `gridLinfNorm_vecLaplacian_hat_um_le`, `apriori_bounds_up_to` |
| Coefficient bound `(condition-alpha-1)` | `L1207–1220` | `alpha1Sq`, `largeDampingDelta`, `large_damping_coeff_ineq` |
| Energy estimates `(rhs)`, `(I1)`–`(I6)`, `(convergence-2)`, `(convergence-5-3)` | `L1006–1355` | `abs_gridInner_avgGradSq_smul_le`, `abs_gridInner_avgGradDot_smul_le`, `energy_step_bound`, `projection_l2_lower_bound`, `projection_step_refine` |
| Induction & Grönwall `(convergence-3-3)`, `(convergence-6-1)` | `L1224–1380` | `gronwall_bound_of_steps`, `gronwall_bound_of_apriori`, `inductive_apriori_step` |

## Non-Vacuity & Sanity Checks

- `lem27_two_nonvacuity_witness` ([`CrossAndAvgEstimates.lean`](Papers/arxiv_2111_07537/CrossAndAvgEstimates.lean)): exhibits nonzero grid fields on `Fin 2 × Fin 2 × Fin 2` (`h = 1/2`, `δ = 1`) satisfying `(lem27_2)` with strictly positive LHS and RHS.
- `proj_l2_stability_nonvacuity_witness` ([`ProjectionL2Stability.lean`](Papers/arxiv_2111_07537/ProjectionL2Stability.lean)): exhibits explicit vectors and small `k` satisfying every hypothesis of `proj_l2_stability` with `0 < ‖e‖_2`.
- `proj_h1_stability_nonvacuity_witness` ([`ProjectionH1Stability.lean`](Papers/arxiv_2111_07537/ProjectionH1Stability.lean)): constructs a non-constant rational unit-sphere field and perturbation on `N ≥ 2` satisfying `(bound-3-1)` with strictly positive gradient errors.
- `convergence_alg22_nonvacuity_witness` ([`Convergence.lean`](Papers/arxiv_2111_07537/Convergence.lean)): jointly satisfies every PDE, regularity, step-size, initial-error (`\tilde{m}^1 = m^1`), and Algorithm 2.2 trajectory hypothesis of `convergence_alg22` on `T = 1`, `α = 4`, `n = 2` (`N ≥ 2`), with strictly positive discrete error $0 < \|\mathcal{P}_h m(t_2) - m^2\|_2$.
- `literalAvgGradSq_not_second_order` ([`LiteralAvgGradErrata.lean`](Papers/arxiv_2111_07537/LiteralAvgGradErrata.lean)): verifies on a smooth (`ContDiff ℝ ⊤`), unit-sphere (`vecNorm = 1`), homogeneous-Neumann field that literal `literalAvgGradSq` fails $O(h^2)$ accuracy.
