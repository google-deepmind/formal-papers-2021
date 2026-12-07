# Formalization of `arXiv:2103.10662v3`: Ermakov-Pinney Equation for Time-Varying Mass Systems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Bijan Bagchi and Achal Vinod, *Ermakov-Pinney equation for time-varying mass systems* (`arXiv:2103.10662v3`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and all declarations isolated inside `namespace Papers.arxiv_2103_10662`.

## Formalization Notes

During the formalization of Bijan Bagchi and Achal Vinod, *Ermakov-Pinney equation for time-varying mass systems* (`arXiv:2103.10662v3`, `main.tex`), three minor statement discrepancies were identified, verified against concrete counterexamples under standard Lean axioms, and repaired so that all downstream results hold unconditionally on genuine carriers.

### 1. Eq. `(1.2)` (`main.tex:95`, `arXiv:2103.10662v3`): Pinney Wronskian Exponent and Parameter Symbol

- **Compiled source text**: Following `x'' + ω^2 x = λ^2 / x^3` (`(1.1)`, `main.tex:86`), line 95 states that `x(t) = (A r^2 + 2 B r s + C s^2)^{1/2}` satisfies `(1.1)` when `A, B, C` obey `AC - B^2 = \frac{h^2}{W}`, where `W` is the Wronskian of two linearly independent solutions `r, s` of `x'' + ω^2 x = 0`.
- **Note**: The inverse-cube coefficient in `(1.1)` is denoted `λ^2` rather than `h^2`, and scaling `r, s` shows that `A C - B^2` scales inversely with `W^2` rather than `W`: the exact Pinney constraint is `A C - B^2 = λ^2 / W^2`.
- **Lean counterexample**: `Papers.arxiv_2103_10662.pinney_linear_wronskian_counterexample` (`Basic.lean`) exhibits `ω = 1`, `λ = 1`, `r(t) = cos t`, `s(t) = 2 sin t` (so `W = 2 ≠ 0`), `A = 1`, `B = 0`, `C = 1/2`, which satisfy `A C - B^2 = λ^2 / W = 1/2`, yet `(A r^2 + 2 B r s + C s^2)^{1/2}` does not satisfy `(1.1)`.
- **Amended formalization**: `Papers.arxiv_2103_10662.pinney_solution_repaired` proves smoothness, strict positivity, and `(1.1)` under `A > 0`, `λ > 0`, `W ≠ 0`, and `A C - B^2 = λ^2 / W^2`, instantiated by `Papers.arxiv_2103_10662.pinney_harmonic_witness`.

### 2. Eq. `(4.3)` (`main.tex:234`, `arXiv:2103.10662v3`): Omitted Factor `ξ` in Polar Real-Part ODE

- **Compiled source text**: Substituting `σ(t) = ξ(t) e^{i η(t)}` (`(4.2)`) into the quartic-ansatz equation `σ'' + (m' / m) σ' + Ω^2 σ = 0` (`Ω^2 = ω^2 - τ₀`), Eq. `(4.3)` (`main.tex:234`) writes the real-part equation as `\ddot{\xi} + \frac{\dot{m}}{m}\dot{\xi} + (\Omega^2 - \dot{\eta}^2) = 0`.
- **Note**: Separating real and imaginary parts of `σ'' + (m' / m) σ' + Ω^2 σ = 0` gives the linear factor `ξ(t)` multiplying `(Ω^2 - (η')^2)`:
  `\ddot{\xi} + \frac{\dot{m}}{m}\dot{\xi} + (\Omega^2 - \dot{\eta}^2)\xi = 0`.
- **Lean counterexample**: `Papers.arxiv_2103_10662.polarRealPart_literal_counterexample` (`ExponentialMass.lean`) exhibits `m(t) = e^{-2t}`, `ξ(t) = 2 e^t > 0`, `η(t) = 0`, `ω = 2`, `τ₀ = 3 > 0` (`Ω^2 = 1`), which globally satisfies `(4.1)`, `(4.2)`, `(4.4)`, the repaired `(4.3)` equation, the modified Ermakov–Pinney equation `(3.5)`, and compatibility `(3.10)`, while the literal `(4.3)` left-hand side evaluates to `-1 ≠ 0` at `t = 0`.
- **Amended formalization**: `Papers.arxiv_2103_10662.polar_damped_ode_at_iff` and `Papers.arxiv_2103_10662.isComplexDampedOscSol_polar_iff` prove the exact equivalence of `IsComplexDampedOscSol (ω^2 - τ₀) m (ξ e^{i η})` with the repaired `(4.3)` equation and `(4.4)`.

### 3. Section 4 (`main.tex:251`, `arXiv:2103.10662v3`): Sign Sensitivity of `τ(σ(t))` vs `τ₀`

- **Compiled source text**: After deriving `m(t) = m_0 e^{-q t}`, `σ(t) = e^{q t / 2}`, and `τ_0 = ω^2 - q^2 / 4` (`(4.5)`–`(4.7)`), line 251 states: "`τ` is insensitive to the sign of `q`."
- **Note**: The constant parameter `τ_0(q) = ω^2 - q^2 / 4` is invariant under `q ↦ -q`, whereas the coupling function evaluated along `σ_q(t) = e^{q t / 2}` is `τ(σ_q(t)) = (ω^2 - q^2 / 4) e^{2 q t}`, which depends on the sign of `q` whenever `τ_0 ≠ 0`, `q ≠ 0`, and `t ≠ 0`.
- **Lean formalization**: `Papers.arxiv_2103_10662.tau0_sign_invariant` verifies `τ₀(-q) = τ₀(q)`, while `Papers.arxiv_2103_10662.tau_sigma_sign_sensitive` and `Papers.arxiv_2103_10662.tau_sigma_sign_sensitive_witness` (`ω = 1, q = 1, t = 1`) prove `τ(σ_q(t)) ≠ τ(σ_{-q}(t))`.

### Formalization Note on Figure 1 (`main.tex:254-260`, `images/massfunction1.jpg`)

In Eq. `(4.5)` (`main.tex:240`), `m(t) = m_0 e^{-q t}` is introduced with `q > 0`. In Figure 1 (`τ₀ = 0.01`, `m₀ = 1`, `q = 2\sqrt{ω^2 - τ₀}`), the plotted value `ω = 0.1` corresponds to the constant-mass (`m(t) = 1`) limiting boundary `q = 0`, whereas `ω ∈ {0.3, 0.5, 0.7, 0.9}` correspond to strictly decreasing curves with `q > 0` (`fig1_boundary_one_tenth`, `fig1_decay_branch`, and `fig1_curve_ordering` in `ExponentialMass.lean`).

## Source & Attribution

- **Title**: *Ermakov-Pinney equation for time-varying mass systems*
- **Author(s)**: Bijan Bagchi, Achal Vinod
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.10662 (`arXiv:2103.10662v3`); J. Phys. Conf. Ser. 2038, 012002 (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Dependencies

- **Coverage**: Formalizes all compiled equations, operator identities, ODE/PDE derivations, explicit exponential-mass solutions, and Figure 1 curves across Sections 1–5 of `main.tex` (`arXiv:2103.10662v3`). Three minor statement discrepancies in the preprint are documented in `## Formalization Notes` alongside concrete counterexamples and adjusted formulations. In Figure 1 (`images/massfunction1.jpg`, `ω ∈ {0.1, 0.3, 0.5, 0.7, 0.9}` with `τ₀ = 0.01`, `m₀ = 1`), the horizontal line `m(t) = 1` at `ω = 0.1` corresponds to the `q = 0` limiting boundary of `(4.5)` (`q > 0`), while `ω ∈ {0.3, 0.5, 0.7, 0.9}` yield strictly decaying curves (`q > 0`).
- **Canonical Upstream Carriers**:
  - `Mathlib.Analysis.Distribution.SchwartzSpace.Deriv`, `Mathlib.MeasureTheory.Function.L2Space`, `Mathlib.Analysis.Normed.Algebra.Exponential`, and `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`: Schwartz space `𝓢(ℝ, ℂ)`, `L^2(ℝ, ℂ)` inner products, Banach-space operator exponentials, and interval integrals.
  - `TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz`: scaled ground-state Hermite Schwartz functions used in the linear-independence proof.
  - `PaperLib.Analysis.ODE.Ermakov`: `ODE.IsHillLinearSol`, `ODE.IsErmakovSol`, and Pinney superposition.
  - `PaperLib.RingTheory.WeylAlgebra.Presentation`: `IsWeylPair` and `WeylAlgebra.lift`.
  - `PaperLib.Analysis.LocallyConvex.BastianiSmooth`: `LocallyConvex.HasDirectionalDerivAt` on locally convex topological vector spaces (`𝓢(ℝ, ℂ)`).

## Module Map

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2103_10662.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2103_10662.lean` | Umbrella export | Publicly re-exports `Basic`, `Constraints`, `ModifiedEP`, and `ExponentialMass` |
| [`Basic.lean`](Papers/arxiv_2103_10662/Basic.lean) | Section 1 (`(1.1)`–`(1.2)`), operator foundations, shared predicates | `classicalErmakov_iff`, `pinney_solution_repaired`, `pinney_harmonic_witness`, `pinney_linear_wronskian_counterexample`, `posOp`, `momOp`, `commOp`, `anticommOp`, `commOp_posOp_momOp`, `weylAlgebraSchwartzHom`, `l2Inner_posOp_symm`, `l2Inner_momOp_symm`, `linearIndependent_quadBasisOps`, `IsTDSESol1D`, `IsInvariantCoeffs`, `IsModifiedErmakovSol`, `IsFringTenneySol` |
| [`Constraints.lean`](Papers/arxiv_2103_10662/Constraints.lean) | Section 2 (`(2.1)`–`(2.13)`) | `factorizableStarkHamiltonian`, `starkHarmonicHamiltonian`, `isTDSESol1D_of_schwartz`, `quadInvariantOp`, `l2Inner_starkHarmonicHamiltonian_symm`, `l2Inner_quadInvariantOp_symm`, `autonomousPropagator`, `autonomousPropagator_ode`, `autonomousPropagator_inner_eq`, `hasDirectionalDerivAt_quadInvariantOp`, `IsLewisRiesenfeldInvariant`, `quadInvariantOp_solves_tdse`, `l2Inner_quadInvariantOp_const`, `commOp_quadInvariantOp_starkHarmonicHamiltonian`, `lewisRiesenfeld_quadInvariant_iff_constraints`, `isInvariantCoeffs_const_mass_iff`, `electricField_eq_closed_form`, `isInvariantCoeffs_of_electricField` |
| [`ModifiedEP.lean`](Papers/arxiv_2103_10662/ModifiedEP.lean) | Section 3 (`(3.1)`–`(3.10)`) | `eq2_8_iff_eq3_1`, `eq2_12_iff_eq3_2`, `eq2_9_iff_eq3_3`, `eq3_4_iff_eq3_5_at`, `isModifiedErmakovSol_iff_eq3_4`, `eq3_6_of_eq3_3_eq3_4`, `isModifiedErmakovSol_const_mass_iff`, `nonunique_sigma_system_of_invariant`, `nonunique_sigma_system_const_mass_witness`, `fringTenney_of_comp_ermakov`, `modifiedErmakov_eq_fringTenney_global`, `hasDerivAt_eps_eq3_8`, `eq2_10_iff_eq3_9`, `eq2_10_iff_eq3_10`, `const_mass_sq_mul_tau_of_eq3_10` |
| [`ExponentialMass.lean`](Papers/arxiv_2103_10662/ExponentialMass.lean) | Sections 4–5 (`(4.1)`–`(4.7)`), Figure 1 (`images/massfunction1.jpg`) | `IsComplexDampedOscSol`, `isModifiedErmakovSol_quartic_iff`, `polar_damped_ode_at_iff`, `isComplexDampedOscSol_polar_iff`, `madelungAngularMomentum_const`, `polarRealPart_literal_counterexample`, `expMass`, `expSigma`, `expTau0`, `expTau`, `expAlpha`, `expDelta`, `expField`, `expGamma`, `expEpsilon`, `isModifiedErmakovSol_expMass_iff`, `tau0_sign_invariant`, `tau_sigma_sign_sensitive`, `tau_sigma_sign_sensitive_witness`, `expMass_joint_system`, `expMass_decay_behaviors`, `expMass_concrete_nonvacuity`, `fig1MassParam`, `fig1_boundary_one_tenth`, `fig1_decay_branch`, `fig1_curve_ordering` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_10662'
lake exe axioms --module 'Papers.arxiv_2103_10662'
```
