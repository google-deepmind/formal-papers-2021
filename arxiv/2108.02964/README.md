# A Logic Theory Pattern for Linearized Control Systems (`arXiv:2108.02964v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Andrea Domenici** and **Cinzia Bernardeschi**, *"A Logic Theory Pattern
for Linearized Control Systems"*, `arXiv:2108.02964v1` (EPTCS 338, 2021, pp. 46–52,
DOI: `https://doi.org/10.4204/EPTCS.338.7`).

## Formalization Notes

The notes below record two minor formula discrepancies in the compiled source of Andrea Domenici and
Cinzia Bernardeschi, *A Logic Theory Pattern for Linearized Control Systems*, `arXiv:2108.02964v1`
(`f-ide2021pp.tex`, EPTCS 338, 2021, pp. 46–52), together with their
Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2108_02964`.

---

### Item 1: 1-Based Row-Major Index Stride in `JP1` (Section 4.3, lines 358–366 of `arXiv:2108.02964v1`)

#### Source location

- **Version**: `arXiv:2108.02964v1`
- **File**: `f-ide2021pp.tex`, Section 4.3 (``), lines 358–366:
  ```text
  JP1(i, j: below(2)): real =                              % Jacobian at P1
      LET idx = 3*(i - 1) + j IN COND
          idx = 1 -> df1_dx(P1), idx = 2 -> df1_dy(P1),
          idx = 3 -> df2_dx(P1), idx = 4 -> df2_dy(P1)
      ENDCOND

  trJP1: real = JP1(1, 1) + JP1(2, 2)                      % trace of JP1

  detJP1: real = JP1(1, 1)*JP1(2, 2) - JP1(1, 2)*JP1(2, 1) % determinant of JP1
  ```

#### Description

In lines 364–366, the `2 × 2` Jacobian `JP1` is indexed using 1-based row and column indices
`(i, j) ∈ {1, 2} × {1, 2}` (even though line 358 declares `i, j: below(2)`, which in PVS is
0-based `{0, 1}`), while the `COND` table in lines 359–362 uses the linear index formula
`idx = 3 * (i - 1) + j` (stride `3` instead of stride `2`). For `(i, j) ∈ {1, 2} × {1, 2}`,
`3 * (i - 1) + j` evaluates to:
- `(1, 1) ↦ 1`,
- `(1, 2) ↦ 2`,
- `(2, 1) ↦ 4` (selecting `df2_dy(P1)` rather than `df2_dx(P1)` and skipping `idx = 3`),
- `(2, 2) ↦ 5` (falling outside the four `COND` branches `{1, 2, 3, 4}`).

On 0-based `below(2)` indices `(i, j) ∈ {0, 1} × {0, 1}`, `3 * (i - 1) + j` evaluates to
`-3, -2, 0, 1`, missing the branches `2, 3, 4`. With stride `2`, the standard 1-based `2 × 2`
row-major formula `2 * (i - 1) + j` maps `(1, 1), (1, 2), (2, 1), (2, 2)` bijectively onto
`1, 2, 3, 4`.

#### Lean counterexamples and amended statements

In `Papers/arxiv_2108_02964/Defs.lean`, `Papers/arxiv_2108_02964/Linearization.lean`,
`Papers/arxiv_2108_02964/PendulumModel.lean`, and `Papers/arxiv_2108_02964/PendulumAnalysis.lean`:
- `Papers.arxiv_2108_02964.pvsRowMajorIdx` models `3 * (i - 1) + j`, with
  `pvsRowMajorIdx_values`, `pvsRowMajorIdx_below_two_values`, `pvsRowMajorIdx_skips_three`
  (showing `pvsRowMajorIdx i j ≠ 3` for all `i, j ∈ {1, 2}`), and
  `pvsRowMajorIdx_two_two_notMem_one_to_four` (showing
  `pvsRowMajorIdx 2 2 = 5 ∉ {1, 2, 3, 4}`).
- `Papers.arxiv_2108_02964.rowMajorIdx` models the repaired `2 × 2` row-major formula
  `2 * (i - 1) + j`, with `rowMajorIdx_values` and `pvsRowMajorIdx_sub_rowMajorIdx`.
- The Jacobians `Papers.arxiv_2108_02964.jacobianP1` and `Papers.arxiv_2108_02964.jacobianP2`
  are defined directly as `2 × 2` matrices on `Matrix (Fin 2) (Fin 2) ℝ` and verified to equal the
  canonical Jacobian matrix `jacobianMatrix (pendulumField sys)` at `P₁` and `P₂` in
  `Papers.arxiv_2108_02964.jacobianMatrix_pendulumField_eqPoint1` and
  `Papers.arxiv_2108_02964.jacobianMatrix_pendulumField_eqPoint2`.

---

### Item 2: Parameter Criterion in `lem4` for Positive Characteristic Discriminant at `P₁` (Section 4.4, lines 398–406 of `arXiv:2108.02964v1`)

#### Source location

- **Version**: `arXiv:2108.02964v1`
- **File**: `f-ide2021pp.tex`, Section 4.4 (``), lines 398–406:
  > For example, it has been proved that the system has non-oscillating solutions in $\mathrm{P}_1$
  > (i.e., the discriminant of the characteristic polynomial is positive) if and only if the ratio
  > of viscous friction to rotational inertia is greater than four:
  > ```text
  > lem4: LEMMA K = b/I AND K > 4 IFF discrJP1 > 0
  > ```

#### Description

At the lower equilibrium `P₁ = (0, 0)`, the Jacobian matrix of the pendulum state-space model is
\[
\mathbf{J}(\mathrm{P}_1) = \begin{bmatrix} 0 & 1 \\ -g/R & -b/I \end{bmatrix},
\]
with trace $\mathrm{tr}(\mathbf{J}(\mathrm{P}_1)) = -b/I$ and determinant
$\det(\mathbf{J}(\mathrm{P}_1)) = g/R$. Consequently, the discriminant of the characteristic
polynomial $\lambda^2 - \mathrm{tr}(\mathbf{J}(\mathrm{P}_1))\lambda + \det(\mathbf{J}(\mathrm{P}_1))$ is
\[
\mathrm{discrJP1} = \left(\frac{b}{I}\right)^2 - 4\frac{g}{R} = K^2 - 4\frac{g}{R}
\]
where $K = b / I > 0$. Because the literal formula in `lem4` writes $K > 4$ instead of
$K^2 > 4 (g / R)$ (or $K > 2\sqrt{g / R}$), neither direction of $K > 4 \iff \mathrm{discrJP1} > 0$
holds for general positive physical parameters $M, R, b, g > 0$:
1. When $g / R > K^2 / 4$ with $K > 4$ (for example, $M = 1$, $R = 1$, $b = 5$, $g = 9.81$, so
   $I = 1$ and $K = 5 > 4$), one has $\mathrm{discrJP1} = 25 - 39.24 = -14.24 < 0$.
2. When $g / R < K^2 / 4$ with $0 < K \le 4$ (for example, $M = 1$, $R = 10$, $b = 300$,
   $g = 9.81$, so $I = 100$ and $K = 3 \le 4$), one has
   $\mathrm{discrJP1} = 9 - 3.924 = 5.076 > 0$.

#### Lean counterexamples and amended statements

In `Papers/arxiv_2108_02964/PendulumModel.lean` and `Papers/arxiv_2108_02964/PendulumAnalysis.lean`:
- **Forward counterexample**: `Papers.arxiv_2108_02964.lem4ForwardCounterexample` (`M = 1`,
  `R = 1`, `b = 5`, `g = 981 / 100`) and theorem
  `Papers.arxiv_2108_02964.lem4_forward_counterexample` prove that all physical positivity
  assumptions hold, `4 < b / I`, and `discrJP1 < 0`.
- **Reverse counterexample**: `Papers.arxiv_2108_02964.lem4BackwardCounterexample` (`M = 1`,
  `R = 10`, `b = 300`, `g = 981 / 100`) and theorem
  `Papers.arxiv_2108_02964.lem4_backward_counterexample` prove that all physical positivity
  assumptions hold, `b / I ≤ 4`, and `0 < discrJP1`.
- **Amended equivalences**:
  - `Papers.arxiv_2108_02964.lem4_corrected_iff`:
    `0 < discrJP1 sys ↔ 4 * (sys.g / sys.R) < (sys.b / sys.rotInertia) ^ 2`
  - `Papers.arxiv_2108_02964.lem4_corrected_normalized_iff`:
    `0 < discrJP1 sys ↔ 4 < (sys.b / sys.rotInertia) ^ 2 / (sys.g / sys.R)`
  - `Papers.arxiv_2108_02964.lem4_corrected_sqrt_iff`:
    `0 < discrJP1 sys ↔ 2 * Real.sqrt (sys.g / sys.R) < sys.b / sys.rotInertia`
  - `Papers.arxiv_2108_02964.lem4_unit_naturalFreq_iff`: under the normalized natural-frequency
    condition `sys.g = sys.R` (`g / R = 1`),
    `0 < discrJP1 sys ↔ 4 < (sys.b / sys.rotInertia) ^ 2`.
  - `Papers.arxiv_2108_02964.lem4_quad_naturalFreq_iff`: under the frequency regime
    `sys.g = 4 * sys.R` (`g / R = 4`),
    `0 < discrJP1 sys ↔ 4 < sys.b / sys.rotInertia`.

## Source & Attribution

- **Title**: *A Logic Theory Pattern for Linearized Control Systems*
- **Author(s)**: Andrea Domenici, Cinzia Bernardeschi
- **Copyright**: Copyright © 2021 Andrea Domenici, Cinzia Bernardeschi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.02964 (`arXiv:2108.02964`, version `arXiv:2108.02964v1`); DOI: https://doi.org/10.4204/EPTCS.338.7; EPTCS 338, 2021, pp. 46-52
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, and theorem in `arXiv:2108.02964v1` (Sections
2–5 of `f-ide2021pp.tex`) is formalized inside
`namespace Papers.arxiv_2108_02964` on canonical `Mathlib` and `PaperLib` carriers
(`EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin 2)`, `Matrix (Fin n) (Fin n) ℝ`, `ℂ[X]`, and
`ODE.IsLyapunovStable` / `ODE.IsLocallyAsymptoticallyStable`). All declarations are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and
zero `sorry`.

Two minor formula discrepancies in the compiled source (the stride-`3` 1-based row-major index
expression `3*(i - 1) + j` in `JP1` in Section 4.3 and the omitted `g / R` frequency factor and
square in `lem4` in Section 4.4) are documented in `## Formalization Notes` with
compiling counterexamples and amended theorems.

## Section-to-Module Mapping

| Source Section (`f-ide2021pp.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2108_02964`) |
|:--- |:--- |:--- |
| Section 2 (``, lines 79–132): PVS vectors and functions | `Papers/arxiv_2108_02964/Defs.lean` | `vect2`, `vect2_apply_zero`, `vect2_apply_one`, `vect2_eq_iff`, `vect2_eta`, `continuous_vect2_left`, `continuous_vect2_right` |
| Section 3 (``, lines 134–165): Rigid pendulum ODE, state-space generating functions, and equilibria | `Papers/arxiv_2108_02964/Defs.lean`, `Papers/arxiv_2108_02964/PendulumModel.lean`, `Papers/arxiv_2108_02964/PendulumConsistency.lean` | `RigidPendulum`, `RigidPendulum.rotInertia`, `RigidPendulum.dampingRatio`, `RigidPendulum.naturalFreqSq`, `IsForcedPendulumSol`, `IsFreePendulumSol`, `pendulumGF1`, `pendulumGF2`, `pendulumField`, `eqPoint1`, `eqPoint2`, `isForcedPendulumSol_iff_deriv_state`, `isFreePendulumSol_iff_hasDerivAt_pendulumField`, `hasDerivAt_pendulumField_iff_isFreePendulumSol`, `isEquilibriumPoint_pendulumField_iff`, `isEquilibriumPoint_eqPoint1`, `isEquilibriumPoint_eqPoint2`, `isEquilibriumPoint_pendulumField_Ico_two_pi_iff` |
| Section 4.1 (``, lines 191–287) & Section 5 (``, lines 424–440): System model, coordinate slices, restriction derivatives, and partial derivatives | `Papers/arxiv_2108_02964/Defs.lean`, `Papers/arxiv_2108_02964/PendulumModel.lean` | `coordUpdate`, `coordSlice`, `partialDeriv`, `jacobianMatrix`, `IsEquilibriumPoint`, `gradCLM`, `planarGradCLM`, `matrixCLM`, `planarMatrixCLM`, `phi1X`, `phi1Y`, `phi2X`, `phi2Y`, `dphi1X`, `dphi1Y`, `dphi2X`, `dphi2Y`, `df1Dx`, `df1Dy`, `df2Dx`, `df2Dy` |
| Section 4.2 (``, lines 289–348) & Section 5 (``, lines 442–451): Model consistency and general `n`-dimensional / planar multivariable differentiability | `Papers/arxiv_2108_02964/ModelConsistency.lean`, `Papers/arxiv_2108_02964/PendulumConsistency.lean` | `IsCoordRestriction`, `IsFirstCoordRestriction`, `IsSecondCoordRestriction`, `partialDeriv_eq_of_isCoordRestriction_and_extension`, `partialDeriv_zero_eq_of_firstCoordRestriction`, `partialDeriv_one_eq_of_secondCoordRestriction`, `hasFDerivAt_of_hasDerivAt_and_continuousAt_other`, `differentiableAt_of_partialDeriv_ball_continuousAt`, `hasFDerivAt_fin2_of_hasDerivAt_zero_and_continuousAt_one`, `hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero`, `differentiableAt_fin2_of_partialDeriv_ball_continuousAt`, `exists_partialDeriv_at_origin_not_differentiableAt`, `hasFDerivAt_of_hasFDerivAt_components`, `hasFDerivAt_vect2_of_hasFDerivAt`, `der1theta`, `der1dtheta`, `der2theta`, `der2dtheta`, `restr1x1`, `restr1y1`, `restr2x1`, `restr2y1`, `extens1`, `extens2`, `exist_pd1P1`, `continuous_pdx1P1`, `exist_pd2P1`, `continuous_pdx2P1`, `exist_pd1P2`, `continuous_pdx1P2`, `exist_pd2P2`, `continuous_pdx2P2`, `hasFDerivAt_pendulumGF1`, `hasFDerivAt_pendulumGF2`, `hasFDerivAt_pendulumField` |
| Section 4.3 (``, lines 350–392) & Section 5 (``, lines 453–465): Linearization, characteristic polynomial, discriminant, eigenvalues, and row-major index analysis | `Papers/arxiv_2108_02964/Linearization.lean`, `Papers/arxiv_2108_02964/PendulumModel.lean`, `Papers/arxiv_2108_02964/PendulumAnalysis.lean` | `charPolyEval`, `charDiscr`, `eigenval1`, `eigenval2`, `charpoly_eval_eq_charPolyEval`, `eigenval1_add_eigenval2`, `eigenval1_mul_eigenval2`, `charPolyEval_eq_mul_sub_eigenvals`, `charpoly_eq_mul_X_sub_eigenvals`, `eigenvals_of_charDiscr_pos`, `eigenvals_of_charDiscr_eq_zero`, `eigenvals_of_charDiscr_neg`, `pvsRowMajorIdx`, `rowMajorIdx`, `rowMajorIdx_values`, `pvsRowMajorIdx_values`, `pvsRowMajorIdx_below_two_values`, `pvsRowMajorIdx_skips_three`, `pvsRowMajorIdx_two_two_notMem_one_to_four`, `jacobianP1`, `trJP1_eq`, `detJP1_eq`, `discrJP1_eq`, `charpolJP1_lam1JP1`, `charpolJP1_lam2JP1`, `jacobianP2`, `trJP2_eq`, `detJP2_eq`, `discrJP2_eq`, `charpolJP2_lam1JP2`, `charpolJP2_lam2JP2` |
| Section 4.4 (``, lines 394–413) & Section 5 (``, lines 467–479): Parameter regime analysis (`lem4`), linearized ODE oscillation dichotomy, and equilibrium stability | `Papers/arxiv_2108_02964/Linearization.lean`, `Papers/arxiv_2108_02964/PendulumAnalysis.lean` | `lem4_forward_counterexample`, `lem4_backward_counterexample`, `lem4_corrected_iff`, `lem4_corrected_normalized_iff`, `lem4_corrected_sqrt_iff`, `lem4_unit_naturalFreq_iff`, `lem4_quad_naturalFreq_iff`, `hasDerivAt_linearizedPendulumP1_iff`, `overdamped_linearized_pendulum_closed_form`, `overdamped_linearized_pendulum_at_most_one_zero`, `criticallyDamped_linearized_pendulum_closed_form`, `nonoscillating_linearized_pendulum_at_most_one_zero`, `overdamped_linearized_pendulum_pos_barrier`, `underdamped_linearized_pendulum_exists_zero`, `isLocallyAsymptoticallyStable_euclideanFin2_of_hasFDerivAt_hurwitz`, `not_isLyapunovStable_euclideanFin2_of_contDiffAt_det_neg`, `isLocallyAsymptoticallyStable_pendulumField_eqPoint1`, `isLyapunovStable_pendulumField_eqPoint1`, `not_isLyapunovStable_pendulumField_eqPoint2`, `not_isLocallyAsymptoticallyStable_pendulumField_eqPoint2`, `earthUnderdampedPendulum_nonvacuity`, `earthOverdampedPendulum_nonvacuity` |
