# Variational Symmetries of Lagrangian Systems with Higher-Order Derivatives

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ege Coban, Ilmar Gahramanov, and Dilara Kosva, *"Variational symmetries
of Lagrangian systems with higher-order derivatives"* (`arXiv:2112.13440v2`,
*Eur. Phys. J. Plus* (2023) 138: 605).

## Scope

All definitions, intermediate lemmas, symmetry classifications, conserved integrals,
cyclic-coordinate reductions, and joint non-vacuity witnesses across Sections 2–5 of
`varsym.tex` (`arXiv:2112.13440v2`) are formalized inside
`namespace Papers.arxiv_2112_13440` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), building on Mathlib's differential calculus (`iteratedDeriv`,
`fderiv`, `deriv`, `ContDiffAt`, `ContDiffOn`, `ContDiff`, `ContDiffAt.localInverse`) and the
shared `PaperLib` modules `PaperLib.Analysis.Calculus.PlanarPartial` and
`PaperLib.Analysis.ConstCoeffODE.{Operator,Companion,ExponentialBasis}`. Six mathematical
statement discrepancies in the compiled
preprint (`varsym.tex:331, 344, 353, 408, 436, 510`) are formally refuted under standard Lean
axioms and proved in repaired form in [Formalization Notes](#formalization-notes). Section 6 (*Conclusions*) is
qualitative outlook with no further mathematical claims.

## Source & Attribution

- **Title**: *Variational symmetries of Lagrangian systems with higher-order derivatives*
- **Author(s)**: Ege Coban, Ilmar Gahramanov, Dilara Kosva
- **Copyright**: Copyright © 2021 Ege Coban, Ilmar Gahramanov, Dilara Kosva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13440 (`arXiv:2112.13440v2`); DOI: https://doi.org/10.1140/epjp/s13360-023-04241-5; Eur. Phys. J. Plus (2023) 138: 605
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Root export module: [`Papers/arxiv_2112_13440.lean`](Papers/arxiv_2112_13440/).

| Module | Source section (`varsym.tex`) | Key contents |
| :--- | :--- | :--- |
| `Jets.lean` | §2 (`70–75`), §5 (`463–466`) | Jet vectors `jetVec`, truncation `jetTrunc`, coordinate partials `jetPartial`, `timePartial`, `spacePartial`, chain rules, `eulerLagrangeHigh`, `eulerLagrange2`, `IsEulerLagrangeOn`, `IsEulerLagrange2On`, `curve1D`, `curve2D`. |
| `Prolongation.lean` | §2 (`78–102`), §5 (`467–470`) | Evolutionary characteristic `evoChar`, `prolongationHigh`, `prolongation1_eq`, `prolongation2_eq`, and parametric curve derivatives `reparamIteratedDeriv` / `hasDerivAt_s_reparamIteratedDeriv`. |
| `VariationalSymmetry.lean` | §2 (`90–106`), §5 (`467–470`) | Infinitesimal symmetry identities `variationalSymmetryLHS`, `variationalSymmetryLHS2`, predicates `VariationalSymmetryCondHigh`, `VariationalSymmetryCond2`, and derivation `variationalSymmetry_of_actionInvariance` from action invariance. |
| `HighOrder.lean` | §2 (`107–111`), §5 (`477–480`) | Rund–Trautman / Noether–Bessel–Hagen charges `conservedChargeHigh` and `conservedCharge2`, off-shell identity `hasDerivAt_conservedChargeHigh_offShell`, conservation theorems `conservedChargeHigh_const` / `conservedCharge2_const`, and `highOrder_nonvacuity_witness`. |
| `CyclicCoords.lean` | §3 (`208–247`) | Ostrogradsky conjugate momentum `conjugateMomentum2`, `IsCyclicCoord2`, cyclic & gauge-shifted conservation (`conjugateMomentum2_const_of_cyclic`, `conjugateMomentum2_sub_gauge_const`), `totalDeriv1`, and `gaugeShiftLagrangian2` (`isCyclicCoord2_gaugeShiftLagrangian2`, `eulerLagrange2_gaugeShiftLagrangian2`). |
| `ExtendedTransform.lean` | §3 (`217–227`) | Extended point transformations `coordTimeDeriv`, `coordSpaceDeriv`, `coordVel1`, `coordAcc`, `coordJet2`, `transformedLagrangian2`, reparametrization chain rules, and `contDiffAt_of_reparam`. |
| `CyclicReduction.lean` | §3 (`222–257`) | Exact derivative `jetPartial_transformed_eq_dt_mul_variationalSymmetryLHS2`, equivalence `jetPartial_transformed_eq_zero_iff`, `variationalSymmetryCond2_of_transformed`, and `conservedCharge2_const_of_transformed`. |
| `CyclicMomentum.lean` | §3 (`229–247`) | Identification `conjugateMomentum2_transformed_eq_conservedCharge2` of primed conjugate momentum with `conservedCharge2`, and `cyclicCoords_nonvacuity_witness`. |
| `SpinningParticle.lean` | §2.1 (`116–205`) | 1D & 2D spinning particle Lagrangians, PDE splitting (`SpinningSymmetryPDEs`), ODE classification (`solve_fourthOrderOscillatorOn`, `spinning_solve_PDEs`), conserved integrals `I₁..I₆`, and `spinning_nonvacuity_witness`. |
| `HarmonicOscillator.lean` | §4.1 (`262–286`) | Higher-derivative harmonic oscillator `hoLagrangian`, `hoSymmetry_classification_on`, `hoSymmetry_classification`, and integrals `hoIntegral1`..`hoIntegral5`. |
| `HarmonicOscillatorReduction.lean` | §4.1 (`287–317`) | Exponential reduction `hoCoordX`/`hoCoordT`, cyclic `hoCyclicLagrangian`, E–L equivalence `isEulerLagrange2On_hoCyclicLagrangian_iff`, `hoCyclicMomentum_pushCurve_eq_hoIntegral2`, and `ho_nonvacuity_witness`. |
| `QuarticExample.lean` | §4.2 (`319–368`) | Quartic Lagrangian `quarticLagrangian`, 8-parameter symmetry classification (`quarticSymmetry_classification_on`, `quarticSymmetry_classification_pos`), integrals `I₁..I₇`, and §4.2 errata disproofs (`quartic_eq331_lit_ne_actual`, `quartic_eq344_lit_ne_actual`, `quarticGaugeLit_not_symmetry`). |
| `QuarticReduction.lean` | §4.2 (`369–386`) | `c₁ = 1` reduction `quarticCoordX`/`quarticCoordT`, gauge `quarticCyclicGaugeF`, cyclic Lagrangian `quarticCyclicLagrangian`, `eulerLagrange2_quarticCyclicLagrangian_eq_orig`, `quarticCyclicMomentum_eq_three_mul_quarticIntegral1`, and `quartic_nonvacuity_witness`. |
| `ChernSimons.lean` | §4.3 (`388–427`) | 2D Chern–Simons-like system `csLagrangian`, 3-PDE equivalence `cs_variationalSymmetryCond2_iff_PDEs`, erratum `cs_eq408_lit_ne_actual`, ODE decomposition `csODE_sol_decomp`, and 8-parameter classification `csSymmetry_classification`. |
| `ChernSimonsReduction.lean` | §4.3 (`428–459`) | Integrals `csIntegral1`..`csIntegral8`, erratum `csIntegral7Lit_not_conserved`, polar reduction `csPolarLagrangian`, `csPolarMomentum_eq_csIntegral2`, `csPolarMomentum_eq_conservedCharge2_transformed`, and `cs_nonvacuity_witness`. |
| `ThirdOrderExample.lean` | §5 (`481–516`) | Third-order Lagrangian `thirdOrderLagrangian`, sixth-order E–L, 9-parameter symmetry sufficiency, integrals `I₁..I₉`, erratum `thirdOrderIntegral4Lit_not_conserved`, and `thirdOrder_nonvacuity_witness`. |
| `ThirdOrderClassification.lean` | §5 (`489–504`) | Necessity direction of the 9-parameter classification (`thirdOrderSymmetry_classification_on`, `thirdOrderSymmetry_classification`). |

## Notation and Minor Typographical Notes

Beyond the six mathematical errata formally disproved in [Formalization Notes](#formalization-notes), the compiled
TeX contains minor notational slips that are normalized directly in the Lean formalization:

- `varsym.tex:81, 86, 88`: `; i = 1, 2, ..., n` is carried over onto the scalar time-transformation
  display equations `t' = t + \zeta s` and `\zeta = \partial t' / \partial s`.
- `varsym.tex:219`: the right-hand side of  prints `L'(\mathbf{x}',
  \dot{\mathbf{x}}', \ddot{\mathbf{x}}'; t)` with `t` in place of `t'`.
- `varsym.tex:245`: the last `\dot{x}` factor in the `\ddot{x}_i` prolongation term omits the
  component subscript `i`.
- `varsym.tex:271`: the unsplit symmetry equation for the 1D harmonic oscillator prints indexed
  symbols `\eta_i`, `\ddot{q_i}`, and `\dot{q}` for the 1D variables `\eta`, `\ddot{x}`, and
  `\dot{x}`.
- `varsym.tex:308`: the prose around `p'` refers to the primed cyclic coordinate `x'` as `x`.
- Overall constant/sign factors between the Rund–Trautman conserved charge `Q` (or cyclic
  conjugate momentum `p'`) and the paper's numbered integrals `I_k` are recorded verbatim in
  each section's `conservedCharge*` and `*Momentum*` theorems (for example,
  `quarticCyclicMomentum_eq_three_mul_quarticIntegral1` establishes `p' = 3 I₁`, matching the
  `c₁ = 1` specialization of `conservedCharge2_quarticFamily`).

## Formalization Notes

This document records mathematical statement discrepancies identified in the compiled LaTeX source
`varsym.tex` (`arXiv:2112.13440v2`; Ege Coban, Ilmar Gahramanov,
Dilara Kosva, *"Variational symmetries of Lagrangian systems with higher-order derivatives"*,
Eur. Phys. J. Plus (2023) 138: 605) during formalization in Lean 4. Every discrepancy below is
formally refuted on canonical carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2112_13440` alongside its repaired formulation and
downstream proofs.

### 1. Section 4.2 — Missing `-x² \dot{x} \partial_x \zeta` term in the `\ddot{x}²` PDE (`varsym.tex:331`)

- **Compiled source claim (`varsym.tex:331`, `arXiv:2112.13440v2`)**: Substituting
  `L = \dot{x}^4 + 3 x^2 \ddot{x}^2` into the second-order symmetry condition prints the
  `\ddot{x}^2`-coefficient equation as `x \eta + x^2 \partial_x \eta - (3/2) x^2 d\zeta/dt = 0`,
  treating `d\zeta/dt = \dot{x} \partial_x \zeta + \partial_t \zeta` with coefficient `-3/2` on
  both terms.
- **Discrepancy**: Expanding `\ddot{x}'|_{s=0}` yields `-(5/2) x^2 \dot{x} \partial_x \zeta -
  (3/2) x^2 \partial_t \zeta`, not `-(3/2) x^2 (\dot{x} \partial_x \zeta + \partial_t \zeta)`.
- **Formal refutation & repair**:
  - Disproof: `Papers.arxiv_2112_13440.quartic_eq331_lit_ne_actual` (`QuarticExample.lean`)
    separates the actual `\ddot{x}^2` coefficient (`-5/2`) from the printed expression (`-3/2`)
    at `(x, t) = (1, 0)`, `\dot{x} = 1`, `\eta = 0`, `\zeta(x, t) = x`.
  - Repair & downstream proofs: `Papers.arxiv_2112_13440.variationalSymmetryLHS2_quarticLagrangian`
    establishes the exact polynomial expansion; since `x \neq 0`, the `\dot{x}`-linear term still
    forces `\partial_x \zeta = 0`, so `\zeta = \zeta(t)` and the symmetry classification
    `Papers.arxiv_2112_13440.quarticSymmetry_classification_on` hold intact.

### 2. Section 4.2 — Wrong denominator exponent on `4 \dot{x}^3 A' / x` (`varsym.tex:344`)

- **Compiled source claim (`varsym.tex:344`, `arXiv:2112.13440v2`)**: The second gauge PDE prints
  `3 x \dot{x}^3 \zeta'' + 4 (\dot{x}^3 / x^2) A' - 4 (\dot{x}^4 / x^2) A = \dot{x} \partial_x G +
  \partial_t G`.
- **Discrepancy**: Substituting `\eta = (3/4) x \zeta' + A(t)/x` gives `+ 4 (\dot{x}^3 / x) A'`,
  with `x` (not `x^2`) in the denominator of the `A'` term.
- **Formal refutation & repair**:
  - Disproof & repair: `Papers.arxiv_2112_13440.quartic_eq344_lit_ne_actual`
    (`QuarticExample.lean`) proves the general identity with `4 \dot{x}^3 A' / x` and separates it
    from the printed `4 \dot{x}^3 A' / x^2` at `Z = 0`, `A(t) = t`, `x(t) = 2 + t`, `t = 0` (`2 ≠ 1`).
  - Downstream proofs: `Papers.arxiv_2112_13440.variationalSymmetryCond2_quarticFamily` and
    `Papers.arxiv_2112_13440.quarticSymmetry_classification_on` derive the full 8-parameter
    symmetry family from the repaired PDE.

### 3. Section 4.2 — Missing factor `t` in the `c₄` term of gauge function `G` (`varsym.tex:353`)

- **Compiled source claim (`varsym.tex:353`, `arXiv:2112.13440v2`)**: The `c_4` component of the
  quartic gauge function prints `36 x \dot{x} - 18 \dot{x}^2 t^2 + 4 \dot{x}^3 t^3 / x - 18 x^2`.
- **Discrepancy**: Integrating `\partial_{\dot{x}} G = 36 c_4 x t` (since `A''(t) = 6 c_4 t`)
  produces `36 x \dot{x} t`, missing the factor `t` in the printed formula.
- **Formal refutation & repair**:
  - Disproof: `Papers.arxiv_2112_13440.quarticGaugeLit_not_symmetry` (`QuarticExample.lean`)
    proves that the literal printed gauge `Papers.arxiv_2112_13440.quarticGaugeLit` fails
    `VariationalSymmetryCond2` along `x(t) = 1 + t` on `(0, \infty)` for every `c_4 \neq 0`.
  - Repair & downstream proofs: `Papers.arxiv_2112_13440.quarticGauge` restores `36 x \dot{x} t`,
    verified in `Papers.arxiv_2112_13440.variationalSymmetryCond2_quarticFamily`,
    `Papers.arxiv_2112_13440.conservedCharge2_quarticFamily`, and
    `Papers.arxiv_2112_13440.quarticIntegral4_const`.

### 4. Section 4.3 — Sign reversal in the third Chern–Simons determining PDE (`varsym.tex:408`)

- **Compiled source claim (`varsym.tex:408`, `arXiv:2112.13440v2`)**: The third symmetry PDE for
  `L = (\lambda/2)(\dot{y}\ddot{x} - \dot{x}\ddot{y}) + (m/2)(\dot{x}^2 + \dot{y}^2)` prints
  `+ (m/2)(\dot{x}^2 + \dot{y}^2) d\zeta/dt` on the left-hand side.
- **Discrepancy**: Combining `L d\zeta/dt = +(m/2)(\dot{x}^2 + \dot{y}^2) d\zeta/dt + \cdots` with
  `- \dot{x} (\partial L/\partial \dot{x}) d\zeta/dt - \dot{y} (\partial L/\partial \dot{y}) d\zeta/dt
  = -m(\dot{x}^2 + \dot{y}^2) d\zeta/dt + \cdots` yields `-(m/2)(\dot{x}^2 + \dot{y}^2) d\zeta/dt`.
- **Formal refutation & repair**:
  - Disproof: `Papers.arxiv_2112_13440.cs_eq408_lit_ne_actual` (`ChernSimons.lean`) proves for
    any `m \neq 0` along `(x, y)(t) = (t, 0)` with `\zeta(q, t) = t`, `\eta = 0` that
    `Papers.arxiv_2112_13440.csEq408LitLHS` equals `+m / 2` while `variationalSymmetryLHS2`
    equals `-m / 2`.
  - Repair & downstream proofs: `Papers.arxiv_2112_13440.ChernSimonsSymmetryPDEs`,
    `Papers.arxiv_2112_13440.cs_variationalSymmetryCond2_iff_PDEs`, and
    `Papers.arxiv_2112_13440.csSymmetry_classification` formalize the corrected PDE system and
    recover the 8-parameter family (`\zeta = c_1`) of `varsym.tex:414–425`.

### 5. Section 4.3 — Wrong coordinate in `I₇` (`varsym.tex:436`)

- **Compiled source claim (`varsym.tex:436`, `arXiv:2112.13440v2`)**: The seventh integral of motion
  prints `I_7 = \lambda(-\dot{x} + \ddot{x} t) + m(-x + \dot{x} t)`.
- **Discrepancy**: Setting `c_7 = 1` (`\Gamma_7 = t \partial_y`, `G = m y + (\lambda/2) \dot{x}`) in
  the Rund–Trautman charge yields `m(-y + \dot{y} t)` rather than `m(-x + \dot{x} t)`.
- **Formal refutation & repair**:
  - Disproof: `Papers.arxiv_2112_13440.csIntegral7Lit_not_conserved` (`ChernSimonsReduction.lean`)
    shows for all `\lambda \neq 0`, `m \neq 0` that `(x(t), y(t)) = (\cos((m/\lambda) t),
    \sin((m/\lambda) t))` satisfies the Euler–Lagrange equations on `\mathbb{R}` while
    `Papers.arxiv_2112_13440.csIntegral7Lit` takes distinct values at `t = \pi \lambda / m` and
    `t = 0`.
  - Repair & downstream proofs: `Papers.arxiv_2112_13440.csIntegral7` uses `m(-y + \dot{y} t)` and
    is proved conserved along Euler–Lagrange solutions in
    `Papers.arxiv_2112_13440.conservedCharge2_csFamily` and
    `Papers.arxiv_2112_13440.csIntegral7_const`.

### 6. Section 5 — Wrong exponent `t²` in `I₄` for `L = \dddot{x}² / 2` (`varsym.tex:510`)

- **Compiled source claim (`varsym.tex:510`, `arXiv:2112.13440v2`)**: The fourth integral of motion
  for `L = \dddot{x}^2 / 2` prints `-120 x + 120 \dot{x} t - 60 \ddot{x} t^2 + 20 \dddot{x} t^2 -
  5 x^{(4)} t^4 + x^{(5)} t^5`.
- **Discrepancy**: Integrating `c_4 = 1` (`\eta = t^5`, `\zeta = 0`, `G = 60 \ddot{x} t^2 - 120 \dot{x} t
  + 120 x`) yields `+ 20 \dddot{x} t^3`, not `+ 20 \dddot{x} t^2`.
- **Formal refutation & repair**:
  - Disproof: `Papers.arxiv_2112_13440.thirdOrderIntegral4Lit_not_conserved`
    (`ThirdOrderExample.lean`) shows `x(t) = t^3 / 6` satisfies the Euler–Lagrange equation
    `x^{(6)} = 0` on `\mathbb{R}` while `Papers.arxiv_2112_13440.thirdOrderIntegral4Lit x 2 \neq
    Papers.arxiv_2112_13440.thirdOrderIntegral4Lit x 0`.
  - Repair & downstream proofs: `Papers.arxiv_2112_13440.thirdOrderIntegral4` restores
    `+ 20 \dddot{x} t^3`, verified conserved in
    `Papers.arxiv_2112_13440.conservedChargeHigh_thirdOrderFamily` and
    `Papers.arxiv_2112_13440.thirdOrderIntegral4_const`.
