# Deducing Properties of ODEs from Their Discretization (`arXiv:2104.05951v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. R. W. Quispel, D. I. McLaren, and C. Evripidou, *"Deducing properties of ODEs from their discretization"* (`arXiv:2104.05951v1`, 2021-04-13).

## Source & Attribution

- **Title**: *Deducing properties of ODEs from their discretization*
- **Author(s)**: G. R. W. Quispel, D. I. McLaren, C. Evripidou
- **Copyright**: Copyright © 2021 G. R. W. Quispel, D. I. McLaren, C. Evripidou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.05951 (`arXiv:2104.05951v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproven conjecture assumptions:

1. **General Darboux polynomial and measure-preservation theory (`PaperLib/Analysis/ODE/DarbouxPolynomial/{Defs,Discrete,Continuous,MeasurePreservation}.lean`, recalled in `Papers/arxiv_2104_05951/DarbouxTheory.lean`)**:
   - Discrete Darboux polynomials and functions (`ODE.IsDiscreteDarbouxOn`, `ODE.IsDiscreteDarbouxFunOn`, Eq. 8), multiplicative closure, and discrete ratio invariance.
   - Finiteness of the Jacobian-factor cofactor ansatz up to any total degree bound (`ODE.ansatzCofactor`, `ODE.finite_image_ansatzCofactor`, with sharpness `ODE.infinite_ansatzExponents_of_totalDegree_eq_zero`, Eqs. 9–10) and linearity of the degree-bounded discrete Darboux polynomial search problem (`ODE.discreteDarbouxSubmodule`, Note (a)).
   - Inverse-density measure preservation (`ODE.invDensityMeasure`, `ODE.invDensityMeasure_image_eq`, `ODE.measurePreserving_restrict_invDensityMeasure`, Note (b)).
   - Continuous Darboux polynomials and functions (`ODE.IsContinuousDarbouxPoly`, `ODE.IsContinuousDarbouxOn`), the $h \to 0$ continuum-limit bridge from discrete cofactors to continuous Darboux cofactors (`ODE.lieDeriv_eq_of_discreteDarboux_tendsto`, `ODE.lieDeriv_eq_of_discreteDarboux_tendsto_dep`, Eq. 11), Goriely's multiplicative power-product calculus (`ODE.darbouxZPowProd`, `ODE.darbouxRPowProd`, Eqs. 12–13), first-integral construction along `IsIntegralCurveOn` (`ODE.IsContinuousDarbouxOn.first_integral`, Implication (a)), exponential time-dependent invariants (`ODE.IsContinuousDarbouxOn.eq_mul_exp_const`, Implication (b)), and Liouville–Jacobi divergence-cofactor preserved measures (`ODE.det_jacobianMatrix_flow_eq_exp_integral`, `ODE.measurePreserving_restrict_flow_invDensityMeasure`, Implication (c)).

2. **Kahan's discretization and continuum divergence limit (`Papers/arxiv_2104_05951/KahanDiscretization.lean`)**:
   - Polynomial vector fields `polyVectorField` on `ι → ℝ`, real-analyticity via `TauCeti.Analysis.MvPolynomial.Jacobian` (`analyticOnNhd_polyVectorField`, `contDiff_polyVectorField`), and agreement of `NumericalAnalysis.jacobianMatrix` with `TauCeti.jacobiMatrixAt` (`jacobianMatrix_polyVectorField_apply`).
   - General quadratic ODEs via canonical `QuadraticVectorField` (`quadraticFieldOfCoeffs`), polarized symmetric discretization (Eq. 3), linearly implicit resolvent and Kahan map rearrangement equivalence (`isKahanStep_iff_eq_kahanMap`, `kahanMap_sub_div_eq`, `isKahanStep_iff_kahanMatrix_inv_mulVec`, Eq. 4), first-order consistency at $h = 0$ (`tendsto_kahanMap_slope_zero`, `hasDerivAt_kahanMap_zero`), general Kahan continuum divergence limit (`tendsto_det_jacobianMatrix_kahanMap_slope_zero`, `sum_contCofactors_eq_vectorFieldDiv_of_kahan_prod`), time-reversal birationality (`kahanMap_neg_kahanMap`, `injOn_kahanMap`), and the three-dimensional benchmark ODE `exampleOde` (`exampleQuadraticField`, `examplePolyField`, Eq. 2).

3. **Appendix polynomial factors and rational Jacobian (`Papers/arxiv_2104_05951/ExampleKahanJacobian.lean`)**:
   - The six explicit polynomial factors `polyK1`–`polyK4` and `polyD1`–`polyD2` (`factorK1`–`factorK4`, `factorD1`–`factorD2`) from the Appendix, total degrees, closed-form rational Kahan map coordinates `kahanMap_exampleOde_eq`, and the rational Jacobian determinant factorization $J(x) = \frac{K_1 K_2 K_3 K_4}{D_1 D_2^4}$ (`det_jacobianMatrix_kahanMap_exampleOde`, Eq. 7).

4. **Affine Darboux polynomials and continuum limits (`Papers/arxiv_2104_05951/ExampleDarboux.lean`)**:
   - The four affine Darboux polynomials $P_1 = z - y - 3$, $P_2 = 2z + y$, $P_3 = y$, $P_4 = x + y + z - 1$ (`polyP1`–`polyP4`, `darbouxP1`–`darbouxP4`), the discrete cofactors $C_1 = K_3/D_2$, $C_2 = K_1/D_2$, $C_3 = K_2/D_2$, $C_4 = K_4/(D_1 D_2)$ (`discreteCofactor1`–`discreteCofactor4`), their realization in the cofactor ansatz (`mem_image_ansatzCofactor_discreteCofactor1`–`4`, `mem_image_ansatzCofactor_jacobian`), and the counterexample `errataWitnessPoint_standing_assumptions` documenting the cyclic label permutation in Table 1.
   - Continuum limits $\bar{C}_1 = z$, $\bar{C}_2 = z - 3$, $\bar{C}_3 = z - 1$, $\bar{C}_4 = z - 2$ (`tendsto_discreteCofactor1_slope`–`tendsto_discreteCofactor4_slope`), continuous Darboux identities, and constant cofactor differences (Eq. 14).

5. **Trajectory ratios and rational first integrals (`Papers/arxiv_2104_05951/ExampleIntegrals.lean`)**:
   - Exponential trajectory ratios along `IsIntegralCurveOn` (Eqs. 15–17), rational first integrals $I_1 = \frac{P_3^2}{P_1 P_4}$ and $I_2 = \frac{P_3 P_4}{P_1 P_2}$ (`firstIntegral1`, `firstIntegral2`, Eqs. 18–19), conservation along trajectories (`firstIntegral1_trajectory_eq`, `firstIntegral2_trajectory_eq`), and functional independence via the three-dimensional cross-product identity (`crossProduct_fderiv_firstIntegrals`, `linearIndependent_fderiv_firstIntegrals`, `integrability_witness_exampleOde`).

6. **Inverse-density preserved measure (`Papers/arxiv_2104_05951/ExamplePreservedMeasure.lean`)**:
   - Preservation of the inverse-density measure $|y(2z + y)(z - y - 3)(x + y + z - 1)|^{-1}\,dx\,dy\,dz$ (`examplePreservedMeasure`, Eq. 20) under Kahan's map (`examplePreservedMeasure_image_kahanMap`, `exists_open_ball_examplePreservedMeasure_kahanMap`) and the continuous divergence identity via the Kahan bridge (`sum_contCofactors_eq_vectorFieldDiv`, `sum_contCofactors_eq_vectorFieldDiv_via_kahan`, `isContinuousDarbouxOn_exampleDensityPoly`).

7. **Explicit closed-form solution and local IVP (`Papers/arxiv_2104_05951/ExampleExplicitFlow.lean`)**:
   - The closed-form rational-exponential solution `explicitSol` (Eqs. 21–23), algebraic derivation from the Darboux ratios (`eq_explicitSol_of_darboux_ratios`), ODE verification (`hasDerivAt_explicitSol`), initial-value problem parameterization `exampleFlow` (`exampleFlow_zero`), local `IsIntegralCurveOn` existence off the Darboux hyperplanes (`exists_pos_isIntegralCurveOn_exampleFlow`), automatic denominator nonvanishing along integral curves (`explicitSolDenom_ne_zero_of_isIntegralCurveOn`), and uniqueness `ivp_uniqueness_exampleOde`.

8. **Global chamber flow (`Papers/arxiv_2104_05951/ExampleGlobalChamber.lean`)**:
   - Global-in-time $C^2$ measure-preserving flow (`contDiffOn_exampleFlow`, `measurePreserving_restrict_exampleFlow`) on the nonempty open invariant chamber `exampleGlobalChamber`, together with the open-ball positive finite-measure witness `exists_open_ball_exampleFlow_measurePreserving`.

## Formalization Notes

### Cyclic Label Permutation Between Table 1 and the Appendix (`i = 1, 2, 3`)

- **Source location**: `main.tex` (`arXiv:2104.05951v1`), Section 3 Table 1 (lines 154–157) and Appendix (lines 219–221).
- **Description**: In the Appendix, the six explicit factors of the Kahan Jacobian determinant $J(x) = \frac{K_1 K_2 K_3 K_4}{D_1 D_2^4}$ are printed as
  $$K_1 = -\tfrac{1}{4}h^2 y + \tfrac{3}{4}h^2 z - \tfrac{3}{4}h^2 - \tfrac{1}{2}hz - h + 1,$$
  $$K_2 = -\tfrac{1}{4}h^2 y - \tfrac{1}{4}h^2 z - \tfrac{3}{4}h^2 - \tfrac{1}{2}hz + h + 1,$$
  $$K_3 = -\tfrac{1}{4}h^2 y - \tfrac{3}{4}h^2 z + \tfrac{3}{4}h^2 - \tfrac{1}{2}hz + 2h + 1,$$
  with $(x_1, x_2, x_3) = (x, y, z)$. With these Appendix definitions kept verbatim (`polyK1`–`polyK4`, `polyD1`–`polyD2` in `Papers.arxiv_2104_05951.ExampleKahanJacobian`), the linear factors $K_1, K_2, K_3$ appear in Table 1 ($C_1 = K_1/D_2$, $C_2 = K_2/D_2$, $C_3 = K_3/D_2$) cyclically permuted relative to the affine Darboux polynomials $P_1, P_2, P_3$:
  1. For $P_1 = z - y - 3$, the matching discrete cofactor is $C_1 = K_3 / D_2$, whose continuum limit is $\lim_{h \to 0} \frac{C_1 - 1}{h} = z = \bar{C}_1$ (whereas $(K_1/D_2 - 1)/h \to z - 3$).
  2. For $P_2 = 2z + y$, the matching discrete cofactor is $C_2 = K_1 / D_2$, whose continuum limit is $\lim_{h \to 0} \frac{C_2 - 1}{h} = z - 3 = \bar{C}_2$ (whereas $(K_2/D_2 - 1)/h \to z - 1$).
  3. For $P_3 = y$, the matching discrete cofactor is $C_3 = K_2 / D_2$, whose continuum limit is $\lim_{h \to 0} \frac{C_3 - 1}{h} = z - 1 = \bar{C}_3$ (whereas $(K_3/D_2 - 1)/h \to z$).
  4. Row $i = 4$ matches as printed: $P_4 = x + y + z - 1$ has discrete cofactor $C_4 = K_4 / (D_1 D_2)$ and continuum limit $\bar{C}_4 = z - 2$.
- **Lean witness & repair**:
  - In `Papers.arxiv_2104_05951.ExampleDarboux`, the factors `factorK1`–`factorK4` and `factorD1`–`factorD2` follow the Appendix formulas verbatim, and `discreteCofactor1`–`discreteCofactor4` assign $C_1 = K_3/D_2$, $C_2 = K_1/D_2$, $C_3 = K_2/D_2$, $C_4 = K_4/(D_1 D_2)$, establishing the exact discrete Darboux identities (`isDiscreteDarbouxOn_polyP1`–`isDiscreteDarbouxOn_polyP4`), exact continuum limits (`tendsto_discreteCofactor1_slope`–`tendsto_discreteCofactor4_slope`), and the cofactor product $C_1 C_2 C_3 C_4 = J$ (`det_jacobianMatrix_kahanMap_eq_prod_discreteCofactors`).
  - At the state `errataWitnessPoint = ![0, 1, 0]` and step size `h = 1`, `Papers.arxiv_2104_05951.errataWitnessPoint_standing_assumptions` verifies that all standing regularity, forward/backward Kahan resolvent invertibility, nonvanishing Jacobian determinant, and nonvanishing Darboux polynomial conditions hold simultaneously, while `Papers.arxiv_2104_05951.darbouxP1_kahanMap_ne_unpermuted`–`Papers.arxiv_2104_05951.darbouxP3_kahanMap_ne_unpermuted` refute the unpermuted Table 1 ratios $K_1/D_2$, $K_2/D_2$, $K_3/D_2$ on $P_1, P_2, P_3$, and `tendsto_unpermuted_cofactor1_slope`–`tendsto_unpermuted_cofactor3_slope` record the permuted $h \to 0$ continuum limits.

## Entrypoint

Import `Papers.arxiv_2104_05951` (`Papers/arxiv_2104_05951.lean`) to access all definitions and theorems.
