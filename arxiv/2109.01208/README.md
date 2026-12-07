# Online Distributed Optimization in Radial Power Distribution Systems: Closed-Form Expressions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulation, closed-form Volt-Var Control (VVC) and
Volt-Watt Control (VWC) analytical solutions, and synchronous ENDiCO-CLF distributed control
algorithm from Rabayet Sadnan, Tom Asaki, and Anamika Dubey (`arXiv:2109.01208v1`).

## Formalization Notes

The following discrepancies were identified when formalizing
`SGC2021.tex` (`arXiv:2109.01208v1`). Each entry records the
compiled source location, a factual mathematical explanation, a compiling Lean counterexample on
genuine standing-assumption parameters, and the sharp amended statement.

### 1. Missing Square in the Principal-Axis Rotation Angle Radicand (Section III-A, Eq. (10))

- **Source location**: `SGC2021.tex`, Section III-A, Eq. (10) (line 300).
- **Note**: For the ellipse $A x_4^2 + B x_4 x_5 + C x_5^2 + D x_4 + E x_5 + F = 0$ with
  $A = z^2 = z_1^2 + z_2^2$, $B = -2 z_2$, and $C = 1$, eliminating the cross-term under a planar
  rotation by angle $\theta$ requires $(C - A)\sin(2\theta) + B\cos(2\theta) = 0$, i.e.,
  $\cot(2\theta) = \frac{1 - z^2}{2 z_2}$ and
  $\tan\theta = -\frac{1}{2 z_2}\bigl(1 - z^2 - \sqrt{(z^2 - 1)^2 + 4 z_2^2}\bigr)$.
  Equation (10) prints $\sqrt{(z^2 - 1) + 4 z_2^2}$ without squaring $(z^2 - 1)$. Whenever
  $0 < z^2 < 1 - 4 z_2^2$ (the standard per-unit regime for distribution feeders), the un-squared
  expression $(z^2 - 1) + 4 z_2^2$ is strictly negative.
- **Counterexample**: `Papers.arxiv_2109_01208.vvcConicAngle_radicand_neg_witness`
  (`Papers/arxiv_2109_01208/VoltVarControl.lean`) exhibits $r = 1/10$, $x_{\mathrm{imp}} = 1/10$,
  where $(z^2 - 1) + 4 z_2^2 = -47/50 < 0$ while $(z^2 - 1)^2 + 4 z_2^2 = 2501/2500 > 0$.
- **Formalized statement**: `Papers.arxiv_2109_01208.vvcConicAngle` defines $\theta$ using
  $\sqrt{((z_1^2 + z_2^2) - 1)^2 + 4 z_2^2}$, and
  `Papers.arxiv_2109_01208.vvcConicAngle_crossTerm_eq_zero` /
  `Papers.arxiv_2109_01208.vvcConicQuad_rotate_eq` prove exact elimination of the rotated
  cross-term for every $z_2 \ne 0$.

### 2. Omission of Lower DER Capability Bounds in Closed-Form Dispatches (Section III-A, Eq. (16) and Section III-B, Eq. (19))

- **Source location**: `SGC2021.tex`, Section III-A, Eq. (16) (line 358) and Section III-B, Eq. (19) (line 422).
- **Note**:
  - In VVC, Eq. (2) restricts reactive power to
    $-\sqrt{S_{DRj}^2 - p_{Dj}^2} \le q_{Dj} \le \sqrt{S_{DRj}^2 - p_{Dj}^2}$, whereas Eq. (16)
    sets $q_{Dj}^{(t)} = x_5^* = \min\{x_5^{unb*}, x_5^{vub}, u_5\}$ without enforcing the lower
    bound $l_5 = -\sqrt{S_{DRj}^2 - p_{Dj}^2}$. When downstream reactive export yields $Q < 0$
    sufficiently negative that $x_5^{unb*} < l_5$ (or high voltage yields $x_5^{vub} < l_5$), Eq. (16)
    outputs an infeasible reactive setpoint $q_{Dj}^{(t)} < l_5$.
  - In VWC, Eq. (3) restricts active power to $0 \le p_{Dj} \le S_{DRj}$, whereas
    Eq. (19) sets $p_{Dj}^{(t)} = x_5^* = \min\{x_5^{vub}, u_5\}$ without clamping below at $0$.
    When reverse active export or high upstream voltage forces $x_5^{vub} < 0$, Eq. (19) outputs a
    negative active power dispatch $p_{Dj}^{(t)} < 0$.
- **Counterexamples**:
  - VVC: `Papers.arxiv_2109_01208.vvcClosedFormDispatch_below_lower_witness`
    (`Papers/arxiv_2109_01208/VoltVarControl.lean`) constructs a feasible per-unit operating point
    with $r = x_{\mathrm{imp}} = 1/20$, $v_{\mathrm{parent}} = 1 \in (\underline{v}, \overline{v})$,
    and positive quadratic discriminant where Eq. (16) yields $q_{\mathrm{disp}} \le -9/50 <
    -\sqrt{3}/20 = -u_5$.
  - VWC: `Papers.arxiv_2109_01208.vwcClosedFormDispatch_neg_witness`
    (`Papers/arxiv_2109_01208/VoltWattControl.lean`) constructs a feasible per-unit operating point
    with $r = 1/20$, $x_{\mathrm{imp}} = 1/2$, $v_{\mathrm{parent}} = 1 \in (\underline{v},
    \overline{v})$, and positive quadratic discriminant where Eq. (19) yields $p_{\mathrm{disp}} < 0$.
- **Amended statements**: `Papers.arxiv_2109_01208.vvcClampedDispatch` clamps Eq. (16) below at
  $l_5$ (`le_vvcClampedDispatch`, `vvcClampedDispatch_le_cap`), and
  `Papers.arxiv_2109_01208.vwcClampedDispatch` clamps Eq. (19) below at $0$
  (`vwcClampedDispatch_nonneg`, `vwcClampedDispatch_le_cap`).

### 3. Lossless Current Approximation in Voltage-Cap Quadratics (Section III-A, Eq. (15) and Section III-B, Eq. (18))

- **Source location**: `SGC2021.tex`, Section III-A, Eq. (15) (lines 336–352) and Section III-B, Eq. (18) (lines 396–416).
- **Note**: To project onto the upper bus voltage limit $x_3 \le u_3$, Eqs. (15) and (18)
  substitute the approximation $x_4 \approx \frac{P^2 + (Q - x_5)^2}{V}$ (for VVC) and
  $x_4 \approx \frac{(P - x_5)^2 + Q^2}{V}$ (for VWC), using the parent squared voltage $V$ in the
  denominator. Along the exact AC branch relation, the receiving-end apparent power satisfies
  $P^2 + (Q - x_5)^2 = v_j l_{ij}$ (respectively $(P - x_5)^2 + Q^2 = v_j l_{ij}$), so at an active
  upper voltage boundary $v_j = u_3$ the exact denominator is $u_3$ rather than $V$. When $V < u_3$,
  $1/V > 1/u_3$ underestimates the voltage rise and therefore overestimates the maximum voltage-safe
  dispatch ($x_5^{vub,\mathrm{exact}} < x_5^{vub,\mathrm{approx}}$).
- **Counterexamples**:
  - `Papers.arxiv_2109_01208.vvcExactVoltageUpperBound_le_vvcVoltageUpperBound` and
    `Papers.arxiv_2109_01208.vwcExactVoltageUpperBound_le_vwcVoltageUpperBound` prove the general
    inequality $x_5^{vub,\mathrm{exact}} \le x_5^{vub,\mathrm{approx}}$ whenever $0 < V \le u_3$.
  - `Papers.arxiv_2109_01208.p1VVC_exact_optimal_witness` and
    `Papers.arxiv_2109_01208.p1VWC_exact_optimal_witness` exhibit explicit rational per-unit
    instances with $v_{\mathrm{parent}} = 401/400 < 441/400 = \overline{v}$ where the exact AC
    voltage-cap roots ($1/4$ for VVC and $5/8$ for VWC) achieve exact global Problem P1 optimality
    (`IsP1VVCOptimal`, `IsP1VWCOptimal`), whereas Eqs. (15) and (18) return strictly larger values
    that violate $v_j \le \overline{v}$.
- **Amended statements**: `Papers.arxiv_2109_01208.vvcExactVoltageUpperBound` and
  `Papers.arxiv_2109_01208.vwcExactVoltageUpperBound` evaluate the quadratic coefficients at $u_3$,
  and `Papers.arxiv_2109_01208.isP1VVCOptimal_exactDispatch` /
  `Papers.arxiv_2109_01208.isP1VWCOptimal_exactDispatch` establish exact global Problem P1
  optimality.

## Source & Attribution

- **Title**: *Online Distributed Optimization in Radial Power Distribution Systems: Closed-Form Expressions*
- **Author(s)**: Rabayet Sadnan, Tom Asaki, Anamika Dubey
- **Copyright**: Copyright © 2021 Rabayet Sadnan, Tom Asaki, Anamika Dubey
- **Source**: https://arxiv.org/abs/2109.01208 (`arXiv:2109.01208v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, derivations, closed-form dispatch formulas, optimality theorems, and
controller locality/equilibrium properties in Sections II and III of `arXiv:2109.01208v1`
(Equations (1a)–(19) and Algorithm 1) are formalized completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), stated directly on the shared branch-flow and
single-branch conic carriers in `PaperLib.Optimization.BranchFlow.Basic` and
`PaperLib.Optimization.BranchFlow.SingleBranch`.

Section IV presents numerical time-series simulations on an IEEE 123-bus test feeder (Tables I–II
and Figures 3–6), which are empirical experiments rather than mathematical theorems; the Section IV-A
benchmark parameters ($120\%$ inverter kVA sizing $S_{DR} = \frac{6}{5} P_{\mathrm{rated}}$, IEEE
voltage bounds $[0.95^2, 1.05^2]$ pu, and FPI damping parameters $\alpha \in \{0, 10\}$) are
formalized alongside concrete non-degenerate rational witnesses.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2109_01208.NetworkModel` | §II-A, §II-B, §IV-A | Radial unique-parent DistFlow equations (`IsRadialDistFlow`), SOCP relaxation bridge, VVC/VWC inverter capability sets (`IsVVCInverterFeasible`, `IsVWCInverterFeasible`), local 5-variable OPF Problem P1 (`IsP1VVCFeasible`, `IsP1VWCFeasible`, `IsP1VVCOptimal`, `IsP1VWCOptimal`), FPI boundary update (`fpiUpdate`) with geometric contraction (`iterate_fpiUpdate_sub`, `tendsto_iterate_fpiUpdate`), and benchmark witnesses. |
| `Papers.arxiv_2109_01208.VoltVarControl` | §III-A, §III-C | VVC Problem P2 (`IsP2VVCFeasible`), parametric linear solution (`vvcLinParam`), planar elliptic solution space (`vvcConicLocus`, `vvcConicCenterL`, `vvcConicCenterU`, `vvcConicAngle`), unconstrained minimum-loss dispatch (`vvcUnboundedMinCurrent`, `vvcUnboundedMinControl`), lossless and exact AC voltage-cap quadratics (`vvcVoltageUpperBound`, `vvcExactVoltageUpperBound`), closed-form and clamped VVC dispatches (`vvcClosedFormDispatch`, `vvcClampedDispatch`), global loss optimality (`isP1VVCOptimal_exactDispatch`), and ENDiCO-CLF VVC locality and stationary exactness (`endicoCLFVVCDispatch`, `endicoCLF_vvc_stationary_exactness`). |
| `Papers.arxiv_2109_01208.VoltWattControl` | §III-B, §III-C | VWC Problem P3 (`IsP3VWCFeasible`), parametric linear solution (`vwcLinParam`), planar elliptic solution space (`vwcConicLocus`, `vwcConicCenterL`, `vwcConicCenterU`), unconstrained maximum-generation dispatch (`vwcMaxGenCurrent`, `vwcMaxGenDispatch`), lossless and exact AC voltage-cap quadratics (`vwcVoltageUpperBound`, `vwcExactVoltageUpperBound`), closed-form and clamped VWC dispatches (`vwcClosedFormDispatch`, `vwcClampedDispatch`), global generation optimality (`isP1VWCOptimal_exactDispatch`), and ENDiCO-CLF VWC locality and stationary exactness (`endicoCLFVWCDispatch`, `endicoCLF_stationary_exactness`). |
