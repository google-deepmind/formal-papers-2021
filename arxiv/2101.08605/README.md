# Analytical Minimum Length-Scale Relationships in Robust Topology Optimization (`arXiv:2101.08605v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, closed-form integral-convolution formulas,
parameter selection bounds, error estimates, and optimization invariance theorems from
Denis Trillet, Pierre Duysinx, and Eduardo Fernández, *Note on the minimum length scale and its
defining parameters* (subtitle: *Analytical relationships for Topology Optimization based on
uniform manufacturing uncertainties*, `arXiv:2101.08605v2`, submitted 2021-01-21; retitled in v2 as
*Analytical relationships for imposing minimum length scale in the robust Topology Optimization
formulation*).

## Formalization Notes

Formalization notes for Denis Trillet, Pierre Duysinx, and Eduardo Fernández, *Note on the minimum
length scale and its defining parameters* (`arXiv:2101.08605v2`, submitted 2021-01-21).

1. **Smoothed Heaviside projection (`Article.tex:150–154`, Eq. 3, and `Article.tex:659–663`, Eq. 18)**
   - **Compiled text**: Both equations print a product in the numerator and denominator:
     $$\bar{\rho}_i = \frac{\tanh(\beta \eta)\,\tanh(\beta(\tilde{\rho}_i - \eta))}{\tanh(\beta \eta)\,\tanh(\beta(1 - \eta))}, \qquad \varepsilon = \frac{\tanh(\beta \eta_i)\,\tanh(\beta(\eta_\varepsilon - \eta_i))}{\tanh(\beta \eta_i)\,\tanh(\beta(1 - \eta_i))}.$$
   - **Discrepancy & counterexample**: With multiplication instead of addition, the factor $\tanh(\beta \eta)$ cancels identically; at $\tilde{\rho}_i = 0$ (and $\beta = 1, \eta = 1/2$), the expression evaluates to $-1 \neq 0$ (violating $\bar{\rho}_i \in [0, 1]$), and at $\varepsilon = 1/2$ Eq. (18) does not reduce to $\tanh(\beta(\eta_\varepsilon - \eta_i)) = 2\varepsilon - 1 = 0$ in Eq. (19) (`Article.tex:668`).
   - **Formalization**: `smoothedHeaviside` in `Papers/arxiv_2101_08605/ThreeFieldScheme.lean` uses the standard additive Wang–Lazarov–Sigmund (2011) projection $(\tanh(\beta \eta) + \tanh(\beta(\tilde{\rho}_i - \eta))) / (\tanh(\beta \eta) + \tanh(\beta(1 - \eta)))$, and `printedHeavisideProduct_counterexample` proves the counterexample at $(\beta, \eta, t) = (1, 1/2, 0)$.

2. **Right-hand side notation in the determined parameter system (`Article.tex:564–571`, Eq. 15)**
   - **Compiled text**: Lines 3 and 4 of Eq. (15) print
     $$t_\mathrm{ero} = r_\mathrm{min.Solid}^\mathrm{int}(r_\mathrm{fil}, \eta_\mathrm{ero}, \eta_\mathrm{int}, \eta_\mathrm{dil}), \qquad t_\mathrm{dil} = r_\mathrm{min.Solid}^\mathrm{int}(r_\mathrm{fil}, \eta_\mathrm{ero}, \eta_\mathrm{int}, \eta_\mathrm{dil}).$$
   - **Discrepancy & counterexample**: The right-hand sides repeat $r_\mathrm{min.Solid}^\mathrm{int}$ from line 1 instead of the offset functions $t_\mathrm{ero}(r_\mathrm{fil}, \eta_\mathrm{ero}, \eta_\mathrm{int}, \eta_\mathrm{dil})$ and $t_\mathrm{dil}(r_\mathrm{fil}, \eta_\mathrm{ero}, \eta_\mathrm{int}, \eta_\mathrm{dil})$ defined in Eq. (14) (`Article.tex:552–558`). At $(r_\mathrm{fil}, \eta_\mathrm{ero}, \eta_\mathrm{int}, \eta_\mathrm{dil}) = (6, 3/4, 1/2, 1/4)$, Eq. (14) gives $t_\mathrm{dil} = 6 - 3\sqrt{2} \neq 3 = r_\mathrm{min.Solid}^\mathrm{int}$.
   - **Formalization**: `dilationOffset` and `erosionOffset` in `Papers/arxiv_2101_08605/ParameterSelection.lean` follow Eq. (14), and `determinedSystemTypo_counterexample` proves $t_\mathrm{dil} \neq r_\mathrm{min.Solid}^\mathrm{int}$ on that benchmark parameter tuple.

## Source & Attribution

- **Title**: *Note on the minimum length scale and its defining parameters* (subtitle: *Analytical relationships for Topology Optimization based on uniform manufacturing uncertainties*; v2 title on arXiv: *Analytical relationships for imposing minimum length scale in the robust Topology Optimization formulation*)
- **Author(s)**: Denis Trillet, Pierre Duysinx, Eduardo Fernández
- **Copyright**: Copyright © 2021 Denis Trillet, Pierre Duysinx, Eduardo Fernández (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08605v2 (`arXiv:2101.08605v2`, submitted 2021-01-21); arXiv `math.OC`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized in `namespace Papers.arxiv_2101_08605` and proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero extra axioms.

- **Formalized mathematical content**:
  - Discrete cone-weighted density filter and smoothed Heaviside three-field projection (Section 2, Eqs. 1–3), including `[0, 1]` box preservation, field ordering `ρ̄_ero ≤ ρ̄_int ≤ ρ̄_dil`, complement symmetry, and sharp Heaviside convergence as `β → +∞`.
  - Continuous 1D hat-kernel convolution (Section 3, Eqs. 5–12), exact pulse-width calibration `h = 2 r_fil (1 - √(1 - η_ero))`, all four integration regimes of Figure 3, all eight piecewise analytical length-scale equations of Table 1, zone partition continuity and monotonicity, and solid-void complement duality.
  - Parameter selection at `η_int = 1 / 2` (Section 4, Eqs. 13–16), exact equivalence `r_fil ≤ 2 r_min.Solid^int ↔ 3 / 4 ≤ η_ero` and `r_fil ≤ 2 r_min.Void^int ↔ η_dil ≤ 1 / 4`, erosion and dilation offset distances `t_ero` and `t_dil`, and maximum solid feature radius scaling `r_max.Solid^dil = r_max.Solid^int + t_dil` (Eq. 22).
  - Error analysis (Section 5, Eqs. 17–20): discretization rounding bound under mesh refinement, exact and asymptotic smoothed Heaviside cut-off threshold shifts via `Real.artanh`, and monotonicity of the initial pulse width with respect to a non-infinitesimal eroded size `r_min.Solid^ero = α r_fil`.
  - Robust topology optimization formulations (Section 2 Eq. 4 and Section 6.3 Eq. 23): invariance of the intermediate-volume formulation P.I under changes in `η_dil`, equivalence of P.I with P.II at `η_dil = η_int`, and a concrete separating witness for P.II.
- **Boundary**: Finite-element PDE solves, numerical 2D heat-sink and force-inverter simulations, and MATLAB scripts (`SizeSolution.m`, `NumericalSolution.m`) in Section 6 are outside the scope of the analytical mathematical claims.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2101_08605/ThreeFieldScheme.lean` | Section 2 (Eqs. 1–3) | `hatWeight`, `densityFilter`, `smoothedHeaviside`, `threeFieldProjection`, `threeFieldProjection_ordered`, `tendsto_smoothedHeaviside_of_lt`, `tendsto_smoothedHeaviside_of_gt`, `printedHeavisideProduct_counterexample` |
| `Papers/arxiv_2101_08605/ContinuousLengthScale.lean` | Section 3 (Eqs. 5–12, Fig. 3, Table 1) | `hatKernel1D`, `solidPulseConv`, `erodedPulseWidth`, `solidPulseConv_regimeA`–`D`, `solidLengthRatio`, `solidLengthRatio_zone1`–`4`, `voidLengthRatio`, `voidLengthRatio_zone1`–`4`, `voidLengthRatio_eq_solidLengthRatio_dual` |
| `Papers/arxiv_2101_08605/ParameterSelection.lean` | Section 4 (Eqs. 13–16) & Eq. 22 | `solidMinRadius`, `voidMinRadius`, `filterRadius_le_two_mul_solidMinRadius_iff`, `filterRadius_le_two_mul_voidMinRadius_iff`, `dilationOffset`, `erosionOffset`, `erosionOffset_eq_dilationOffset_of_symm`, `dilatedMaxSolidRadius`, `determinedSystemTypo_counterexample` |
| `Papers/arxiv_2101_08605/ErrorAnalysis.lean` | Section 5 (Eqs. 17–20) | `normalizedDiameterError_le`, `cutoffPostProcess`, `exactCutoffThreshold`, `approxCutoffThreshold`, `tendsto_exactCutoffThreshold`, `nonInfinitesimalPulseRatio`, `nonInfinitesimalPulseRatio_ge_zero` |
| `Papers/arxiv_2101_08605/RobustFormulation.lean` | Section 2 (Eq. 4) & Section 6.3 (Eq. 23) | `fullRobustObjective`, `simplifiedObjective`, `problemIFeasible`, `problemIIFeasible`, `problemI_feasible_invariant_etaDil`, `problemI_eq_problemII_at_etaInt`, `problemI_vs_problemII_separation` |
| `Papers/arxiv_2101_08605.lean` | Umbrella export | Re-exports all five modules above |
| `## Formalization Notes` | Source discrepancies | Details the two typographical formula discrepancies in `arXiv:2101.08605v2` |
