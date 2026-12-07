# Flatness-based Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2111.00951v1` (*math.OC*, 2021) proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or domain-specific axioms.

## Formalization Notes

All counterexamples and amended statements below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) against `main.tex` (`arXiv:2111.00951v1`).

### 1. Inversion Formula Eq. (50b) (`main.tex:1114`)

- **Source location**: Section V.A, Eq. (50b) (`main.tex:1114`).
- **Note**: For $\mathbf{\mu} = \Psi(\mathbf{v}) = T\mathbf{z}_B - g\mathbf{z}_W$ with $R_B^W = R_z(\psi)R_y(\theta)R_x(\phi)$, the compiled manuscript writes
  $$\phi = \arctan\!\left(\frac{\mu_1 \sin\psi - \mu_2 \cos\psi}{(\mu_3 + g)\cos\theta}\right),$$
  placing $\cos\theta$ in the denominator rather than the numerator. However, from $\mathbf{z}_B = R_B^W \mathbf{e}_3$, projecting onto $(\mathbf{x}_C, \mathbf{y}_C, \mathbf{z}_W)$ yields $(\mu_1\sin\psi - \mu_2\cos\psi)/(\mu_3 + g) = \sin\phi / (\cos\phi\cos\theta) = \tan\phi / \cos\theta$, so the inverse relation is
  $$\phi = \arctan\!\left(\frac{(\mu_1 \sin\psi - \mu_2 \cos\psi)\cos\theta}{\mu_3 + g}\right).$$
- **Counterexamples (`Papers/arxiv_2111_00951/ErrataCounterexamples.lean`)**:
  - `erratum1_invPsiPaper_ne`: at $g = 9.81$, $\mathbf{\mu} = (1, 1, 1 - g)$, and $\psi = 0$ (satisfying $\mu_3 + g = 1 > 0$), Eq. (50b) (`invPsiPaper`) violates the right-inverse identity $\Psi(\Psi^{-1}_{\mathrm{paper}}(\mathbf{\mu}, \psi)) \neq \mathbf{\mu}$ (second coordinate $\sqrt{2} \neq 1$), whereas the repaired map `invPsi` satisfies $\Psi(\mathrm{invPsi}\; g\; \mathbf{\mu}\; \psi) = \mathbf{\mu}$.
  - `erratum1_prop3_violation`: along a constant-acceleration trajectory with $g = 9.81$, $\mathbf{\mu} = (12, -12, 10 - g)$, $\epsilon = \pi/3$, $\overline{T} = 25$, $\delta = 0.001$, $a_2 = 8$, all hypotheses of Proposition 3 (Eq. (63a) and Eq. (63b)) hold, yet `invPsiPaper` produces $|\phi| > \epsilon$.
- **Amended definitions and theorems (`FlatnessConeAndReduced.lean`, `SafetyTracking.lean`)**: `invPsi`, `psiMap_invPsi`, `abs_invPsi_phi_theta_le_of_mem_epsilonCone`, and `input_safeguard_prop`.

### 2. Missing Initial Velocity Bound in Corollary 2 and Proposition 3 (`main.tex:1332–1346, 1457–1547`)

- **Source location**: Section V.B, Corollary 2 (`main.tex:1332–1346`), and Section V.C, Proposition 3 (`main.tex:1457–1547`).
- **Note**: The compiled statement of Corollary 2 assumes only the conditions of Theorem 2 (`CBF_QP_Feasibility`), while its proof (`main.tex:1340`) invokes Corollary 1 (`bounded_vel_corollary`, `main.tex:1279–1285`) to obtain $\|\dot{\mathbf{r}}(t) - \dot{\mathbf{r}}^{\mathrm{ref}}(t)\|_\infty \le 2\delta a_2 / a_1$. Corollary 1 requires the additional initial velocity assumption $\|\dot{\mathbf{r}}(\tau_0) - \dot{\mathbf{r}}^{\mathrm{ref}}(\tau_0)\|_\infty \le 2\delta a_2 / a_1$, which is omitted from both Corollary 2 and Proposition 3 (whose proof depends on Corollary 2).
- **Counterexample (`Papers/arxiv_2111_00951/ErrataCounterexamples.lean`)**:
  - `erratum2_cor2_and_prop3_violation`: constructs a smooth ($C^\infty$) double-integrator trajectory on $[0, 1)$ with $a_1 = 11$, $a_2 = 10$, $\lambda_1 = 10$, $\lambda_2 = 1$, $\delta = 1$, $\overline{T} = 150$, $\epsilon = \pi/3$, reference $\mathbf{r}^{\mathrm{ref}}(t) = \frac{1}{2}t^2(0, 0, 80 - g)$, and tracking error $e(t) = \frac{19}{9}e^{-10t} - \frac{10}{9}e^{-t}$ along $\mathbf{x}_W$. Every hypothesis of Theorem 2 holds, $\mathbf{\mu}(s)$ equals the exact unique `(CBF-QP)` minimizer `cbfQpSol`, and the reference bounds Eq. (63a) and Eq. (63b) hold on $[0, 1)$, yet omitting Corollary 1's initial velocity bound ($|e'(0)| = 20 > 20/11 = 2\delta a_2 / a_1$) causes both Corollary 2 ($|\mu_1^*(0) - \ddot{r}^{\mathrm{ref}}_1(0)| = 210 > 40 = 4\delta a_2$) and Proposition 3 ($T(0) > \overline{T}$ and $|\theta(0)| > \epsilon$) to fail at $t = 0$.
- **Amended theorems (`SafetyTracking.lean`)**: `cbf_qp_feas_set_bound_cor` and `input_safeguard_prop` explicitly include `hinit_v : ∀ q : Fin 3, |v τ₀ q - rRef' τ₀ q| ≤ 2 * δ * a₂ / a₁`.

### 3. Yaw-Rate Formula Eq. (4f) vs. Euler Kinematics Eq. (1b)–(1c) (`main.tex:167–170, 217`)

- **Source location**: Section II.A, Eq. (4f) (`main.tex:217`) compared with Eq. (1b)–(1c) (`main.tex:167–170`).
- **Note**: Eq. (4f) writes the body-frame yaw rate as $r = \mathbf{z}_B \cdot \dot{\psi}\mathbf{z}_W = \dot{\psi}\cos\phi\cos\theta$. However, from the Z-Y-X Euler angular-velocity relation $\mathbf{\omega} = N(\mathbf{\xi})\dot{\mathbf{\xi}}$ in Eq. (1b)–(1c), the third component of $\mathbf{\omega}$ is
  $$r = -\dot{\theta}\sin\phi + \dot{\psi}\cos\phi\cos\theta = -\dot{\theta}\sin\phi + \mathbf{z}_B \cdot (\dot{\psi}\mathbf{z}_W),$$
  which differs from Eq. (4f) by $-\dot{\theta}\sin\phi$ whenever $\dot{\theta}\sin\phi \neq 0$.
- **Counterexample (`Papers/arxiv_2111_00951/ErrataCounterexamples.lean`)**:
  - `erratum3_flatR_ne_angVelMap`: along the smooth trajectory $\mathbf{r}(t) = (\frac{1}{6}t^3 + \frac{1}{2}t^2, \frac{1}{2}t^2, 0)$ with $\psi(t) \equiv 0$ and $g = 9.81$, the flatness-recovered Euler trajectory $\mathbf{\xi}(t)$ is differentiable at $t = 0$ with $\ddot{z}(0) + g = g > 0$ and `flatR g (r'' 0) 0 = 0`, whereas $(N(\mathbf{\xi}(0))\dot{\mathbf{\xi}}(0))_3 = g / ((1 + g^2)\sqrt{2 + g^2}) \neq 0$, matching `flatRRepaired`.
- **Amended definitions and theorems (`QuadcopterModel.lean`, `FlatnessConeAndReduced.lean`)**: `flatRRepaired`, `angVelMap_third_eq_flatRRepaired`, and `flatMap_angVel_consistency`.

## Source & Attribution

- **Title**: *Flatness-based Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees*
- **Author(s)**: Victor Freire, Xiangru Xu
- **Copyright**: Copyright © 2021 Victor Freire, Xiangru Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00951 (`arXiv:2111.00951v1`); DOI: https://doi.org/10.1109/TCST.2023.3250954; arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and explicit analytical/convex-programming examples in the compiled manuscript `main.tex` (`arXiv:2111.00951v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2111_00951`.

Explicit scope boundaries and modeling choices:

- **Time-varying high-order CBFs (Section II.C, `HighOrderCBF`)**: `HasRelativeDegree` and `IsHighOrderCBF` formalize global `C^r` differentiability (`Differentiable ℝ`) on `ℝ × (Fin n → ℝ)` for the iterated modified Lie derivatives `\bar L_f^j h`, and `HasNonnegSup` directly captures `\sup_{u \in U} \ge 0` in `[-∞, +∞]` without `sSup` default artifacts. This global setup instantiates cleanly on the double-integrator barriers `hUpper` and `hLower` in Section V.
- **Appendix B obstacles `O₃..O₅` (`ExperimentalExamples`)**: In Example 3 and Appendix B, the start/goal zones `C₁..C₄`, cuboid obstacles `O₁, O₂`, flight box `B`, and convex corridor sets `S₁..S₆` are formalized using their exact numerical inequalities. Obstacles `O₃` (hoop), `O₄` (desk), and `O₅` (ladder) are described only qualitatively in prose in Appendix B without bounding coordinates, so formal verification proves `C₁..C₄, S₁..S₆ ⊆ B \ (O₁ ∪ O₂)` together with consecutive corridor overlaps and a continuous-time `d = 4` B-spline trajectory inside `B \ (O₁ ∪ O₂)`.
- **Experimental section (`Section VI`)**: Continuous-time B-spline, SOCP constraint, and CBF-QP feasibility properties are proved formally on the paper's exact Table 1–2 parameters and concrete non-degenerate trajectories; physical Crazyflie 2.1 flight-test trajectories and numerical solver timing benchmarks are outside formal proof.
- **Statement discrepancies (`## Formalization Notes`)**: Three compiled-source discrepancies (Eq. (50b), Corollary 2 and Proposition 3, and Eq. (4f) vs. Eq. (1c)) are documented with compiling counterexamples in `ErrataCounterexamples.lean` and amended statements in `QuadcopterModel.lean`, `FlatnessConeAndReduced.lean`, and `SafetyTracking.lean`.

## Canonical Upstream Carriers Reused

- `Mathlib`: `EuclideanSpace ℝ (Fin 3)`, `crossProduct`, `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `convexHull ℝ`, `ContDiffOn`, `HasDerivAt`, `HasDerivWithinAt`, `iteratedDerivWithin`, `Polynomial`, `intervalIntegral`.
- `PaperLib.NumericalAnalysis.Approximation.BSpline`: Cox-de Boor basis `BSpline.basis`, `BSpline.clampedUniformKnot`, nonnegativity, partition of unity, and local support.
- `PaperLib.NumericalAnalysis.Approximation.BSplineCalculus`: shifted integer-indexed B-spline basis `BSpline.zBasis` and right/two-sided derivative recursion.
- `PaperLib.Optimization.Conic.SecondOrderCone`: canonical second-order cone `ProperCone.secondOrderCone`.
- `PaperLib.Analysis.ODE.LyapunovComparison`: Grönwall/barrier exponential comparison lemma `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`.
- `PaperLib.Optimization.Control.BoxControl`: exact box-constrained separable quadratic minimization (`Dynamics.separableQuadMinimizer`).

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| Section II.A (`Eq. (1a)–(4f)`) | `QuadcopterModel.lean` | `rotMatrix`, `rotMatrix_mem_SO3`, `angVelMap`, `flatMap`, `rotMatrix_flatMap_eq`, `flatRRepaired` |
| Section IV.A Lemma 3 (`Eq. (27)`), Section V.A (`Eq. (49)–(50c)`), `Eq. (1b)` | `FlatnessConeAndReduced.lean` | `epsilonCone`, `abs_flatPhi_theta_le_of_mem_epsilonCone`, `psiMap`, `invPsiPaper`, `invPsi`, `psiMap_invPsi`, `angVelMapInv`, `flatMap_angVel_consistency` |
| Section II.B, Section III, Appendix A (`Definition 1`, `Lemma 2`, `Proposition 1`) | `BSplineVCP.lean` | `IsPaperKnotSeq`, `IsClampedUniform`, `BMat`, `vcp`, `vcp_eq_sum_BMat`, `smooth_strong_convexity`, `inclusion_prop` |
| B-spline smoothness `P1` (`C^{d-1}`, `C^∞`) | `BSplineCalculusBridge.lean` | `hasDerivWithinAt_Ici_bsplineDerivCurve`, `contDiffOn_and_iteratedDerivWithin_bsplineCurve`, `contDiffOn_bsplineCurve_Ioo` |
| Section II.D (`Eq. (14)`), Section IV (`Lemmas 4–6`, `Theorem 1`, `Proposition 2`) | `TrajectoryPlanning.lean` | `socSet`, `posSet_of_cp`, `velSet_of_cp`, `angSet_of_cp`, `thrustSet_of_cp`, `angVelSet_of_cp`, `FlatSocpFeasible`, `thm1`, `thm1_extremes`, `convex_sets_prop` |
| Section V (`Eq. (51)–(55d)`, `CBF-QP`) | `SafetyTrackingQP.lean` | `mkReducedState`, `doubleIntA`, `doubleIntB`, `safeTube`, `hUpper`, `hLower`, `cbfFeasibleSet`, `cbfQpSol`, `cbfQpSol_lipschitz` |
| Section II.C (`Definition 2`, `Lemma 1`) | `HighOrderCBF.lean` | `modLieDeriv`, `lieDeriv`, `HasRelativeDegree`, `IsHighOrderCBF`, `nuFunc`, `highOrderCBF_invariant`, `mem_cbfFeasibleSet_iff_admissibleSets` |
| Section V (`Theorem 2`, `Corollaries 1–2`, `Proposition 3`, `Remark 12`) | `SafetyTracking.lean` | `CBF_QP_Feasibility`, `bounded_vel_corollary`, `cbf_qp_feas_set_bound_cor`, `input_safeguard_prop`, `cbfSocpFeasibleSet_empty_witness` |
| Formalization notes witnesses | `ErrataCounterexamples.lean` | `erratum1_invPsiPaper_ne`, `erratum1_prop3_violation`, `erratum2_cor2_and_prop3_violation`, `erratum3_flatR_ne_angVelMap` |
| Section VI `Example 1` (Tables 1–2) | `ExperimentalExample1.lean` | `example1_nondegenerate_witness`, `example1_table_params` |
| Section VI `Examples 2–3`, Appendix B | `ExperimentalExamples.lean` | `example2_slowzone_local`, `example3_forest_corridor` |
