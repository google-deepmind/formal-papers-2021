# Confined Position-Dependent Mass Harmonic Oscillators via Point Canonical Transformation (`arXiv:2105.02707v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Comment on `Exact solution of the position-dependent effective mass and angular frequency Schrödinger equation: harmonic oscillator model with quantized confinement parameter'* by C. Quesne.

## Formalization Notes

Source: C. Quesne, *Comment on `Exact solution of the position-dependent effective mass and angular frequency Schrödinger equation: harmonic oscillator model with quantized confinement parameter'*, `arXiv:2105.02707` (`arXiv:2105.02707v2`), `main.tex` (*J. Phys. A: Math. Theor.* 54 (2021) 368001).

Three minor statement discrepancies appear in the compiled source text of `arXiv:2105.02707v2`. Each is formally witnessed on genuine carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and accompanied by its sharp amended formulation.

### 1. Rosen–Morse II parameter condition (``, `main.tex:132`): `|B| < A^2` vs. `B < A^2`

- **Source statement**: Defines the Rosen–Morse II potential $U(u) = -A(A+1)\operatorname{sech}^2 u + 2B\tanh u$ on $(-\infty, \infty)$ under the condition $B < A^2$ (`main.tex:132`), followed at `main.tex:138–139` by bound-state eigenvalues $\epsilon_n = -(A - n)^2 - B^2/(A - n)^2$ for $n = 0, 1, \dots, n_{\max}$ with $n_{\max} < A - \sqrt{|B|}$.
- **Discrepancy for negative `B`**: When $B < 0$, the one-sided inequality $B < A^2$ permits $|B| \ge A^2$ (for instance, $A = 2$ and $B = -5$, where $0 < 2$ and $-5 < 2^2$). At $A = 2, B = -5$, we have $A - \sqrt{|B|} = 2 - \sqrt{5} < 0$, leaving no non-negative bound-state indices $n \in \mathbb{N}$ and rendering the $n = 0$ normalization radicand factor $(A - n)^2 - B^2 / (A - n)^2 = 4 - 25/4$ negative.
- **Counterexample in Lean**: `Papers.arxiv_2105_02707.rosenMorseII_bound_condition_counterexample` in `Papers/arxiv_2105_02707/RosenMorseII.lean`.
- **Formalization**: The exact necessary and sufficient condition for at least one bound state ($\exists n \in \mathbb{N},\; n < A - \sqrt{|B|}$) is $A > 0$ and $|B| < A^2$, proved in `Papers.arxiv_2105_02707.rosenMorseII_bound_nonempty_iff` in `Papers/arxiv_2105_02707/RosenMorseII.lean`.

### 2. Gegenbauer wavefunction argument at `B = 0` (``, `main.tex:169`): `tanh u` vs. `u`

- **Source statement**: For the $B = 0$ Rosen–Morse II specialization, Eq. (17) (``, `main.tex:167–170`) prints
  $$\phi_n(u) = \frac{\Gamma(2A-2n+1)}{2^{A-n}\Gamma(A-n+1)}\left(\frac{(A-n)n!}{\Gamma(2A-n+1)}\right)^{1/2} (\operatorname{sech} u)^{A-n} C_n^{(A-n+1/2)}(u),$$
  evaluating the Gegenbauer polynomial at $u$ rather than $\tanh u$ (whereas the general Jacobi formula at `main.tex:147` and the transformed wavefunction `` at `main.tex:223` use $\tanh u$ and $\tanh u(x) = x/a$, respectively).
- **Note**: With argument $u$, the printed function does not solve the constant-mass Rosen–Morse II Schrödinger equation; already for $A = 2, B = 0, n = 1, u = 1$ (where $C_1^{(3/2)}(u) = 3u$), it fails `ODE.schrodingerOp (rosenMorseIIPotential 2 0) φ 1 = rosenMorseIIEnergy 2 0 1 * φ 1`.
- **Counterexample in Lean**: `Papers.arxiv_2105_02707.rosenMorseII_literal_eq17_counterexample` (on `rosenMorseIIWavefunctionGegenbauerLiteral`) in `Papers/arxiv_2105_02707/RosenMorseII.lean`.
- **Formalization**: Evaluating `gegenbauerPoly ℝ (A - n + 1 / 2) n` at `Real.tanh u` (`Papers.arxiv_2105_02707.rosenMorseIIWavefunctionGegenbauer`) agrees pointwise with `rosenMorseIIWavefunction A 0 n` (`rosenMorseIIWavefunction_zero_eq_gegenbauer`), satisfies the constant-mass Schrödinger equation (`rosenMorseIIWavefunctionGegenbauer_schrodinger`), and is unit-normalized in $L^2(\mathbb{R})$ (`rosenMorseIIWavefunctionGegenbauer_norm_sq`).

### 3. Normalizability vs. boundary-vanishing threshold (`main.tex:232, 235` and `main.tex:268`)

- **Source statement**: At `main.tex:232` and `main.tex:235`, the bound-state range $n_{\max} < A$ of the constant-mass $B = 0$ Rosen–Morse II problem is tightened to $n_{\max} < A - 1$, with the prose comment that $n_{\max} < A - 1$ "is imposed by the normalizability condition of $\psi_n(x)$ on $(-a, +a)$".
- **Note**: Under the point canonical transformation $u(x) = \operatorname{arctanh}(x/a)$, the Jacobian $\frac{du}{dx} = \frac{1}{a}\sqrt{M(x)} = \frac{1}{a}(1 - x^2/a^2)^{-1}$ cancels the prefactor $[M(x)]^{1/2}$ in $|\psi_n(x)|^2 = \frac{1}{a}[M(x)]^{1/2} |\phi_n(u(x))|^2$, yielding $\int_{-a}^{a} |\psi_n(x)|^2\,\mathrm{d}x = \int_{-\infty}^{+\infty} |\phi_n(u)|^2\,\mathrm{d}u = 1$ for every $n < A$, not only for $n < A - 1$. For instance, at $A = 2, \omega_0 = 4, n = 1$ (where $a = 1$, $n < A$ holds, and $n < A - 1$ fails), $\psi_1(x) = \sqrt{3/2}\,x$ still satisfies $\int_{-1}^{1} |\psi_1(x)|^2\,\mathrm{d}x = 1$ and solves the PDM Schrödinger equation on $(-1, 1)$. Rather, $n < A - 1$ is the boundary-vanishing condition $\lim_{x \to \pm a} \psi_n(x) = 0$ (requiring $(A - n - 1)/2 > 0$, or weighted normalizability against $\sqrt{M(x)}$). The analogous remark applies to the shifted harmonic oscillator (`main.tex:268`), where $n < A - \frac{1}{2}(1 + \sqrt{1 + 2\omega_0 a^3 |b|})$ ensures $\psi_n(x) \to 0$ as $x \to \pm a$, while $L^2((-a, a))$ unit normalizability already holds for $n < A - \sqrt{|B|}$.
- **Counterexample in Lean**: `Papers.arxiv_2105_02707.confinedHarmonic_normalizability_counterexample` in `Papers/arxiv_2105_02707/HarmonicOscillator.lean` (verifying `a = 1`, `∫ x in Ioo (-1) 1, (ψ₁ x)^2 = 1`, the PDM Schrödinger equation on `Ioo (-1) 1`, failure of `Tendsto ψ₁ (𝓝[<] 1) (𝓝 0)`, and non-integrability of `√M * ψ₁^2` on `Ioo (-1) 1`).
- **Formalization**: The PDM Schrödinger equation and unit $L^2((-a, a))$ normalization are proved for the full sharp ranges `n < A` (`confinedHarmonicWavefunction_schrodinger`, `confinedHarmonicWavefunction_norm_sq`) and `n < A - √|B|` (`shiftedHarmonicWavefunction_schrodinger`, `shiftedHarmonicWavefunction_norm_sq`), while endpoint vanishing $\lim_{x \to \pm a} \psi_n(x) = 0$ is proved under `n < A - 1` (`tendsto_confinedHarmonicWavefunction_right_zero`, `tendsto_confinedHarmonicWavefunction_left_zero`) and `n < A - (1 + √(1 + 2 * ω₀ * a^3 * |b|)) / 2` (`tendsto_shiftedHarmonicWavefunction_right_zero`, `tendsto_shiftedHarmonicWavefunction_left_zero`).

## Source & Attribution

- **Title**: *Comment on `Exact solution of the position-dependent effective mass and angular frequency Schr\"odinger equation: harmonic oscillator model with quantized confinement parameter'*
- **Author(s)**: C. Quesne
- **Copyright**: Copyright © 2021 C. Quesne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02707 (`arXiv:2105.02707v2`); J. Phys. A: Math. Theor. 54 (2021) 368001 (6pp)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, identity, bound-state wavefunction, energy formula, Schrödinger eigenvalue equation, and normalization result in `arXiv:2105.02707v2` is formalized inside `namespace Papers.arxiv_2105_02707` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or unproved conjecture hypotheses. Three minor statement discrepancies in the compiled source text (`B < A^2` vs. `|B| < A^2`, the Gegenbauer argument `u` vs. `tanh u` at `B = 0`, and the `L²(-a, a)` normalizability vs. boundary-vanishing threshold `n < A - 1`) are documented with verified counterexamples and adjusted formulations in `## Formalization Notes`.

## Shared Mathematical Carriers

Statements are built on canonical upstream carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- 1D constant-mass Schrödinger operator: `ODE.schrodingerOp` (`PaperLib.Analysis.ODE.CrumDarboux`)
- Classical Jacobi and Gegenbauer polynomials: `Polynomial.jacobiPoly` (`PaperLib.Analysis.OrthogonalPolynomials.Jacobi`) and `Polynomial.gegenbauerPoly` (`PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical`)
- Shifted-weight `L²` norms and Gamma bridge: `Polynomial.integral_jacobiPoly_shifted_weight_sq` and `Polynomial.gegenbauerPoly_eq_jacobiPoly_gamma` (`PaperLib.Analysis.OrthogonalPolynomials.JacobiShiftedWeight`)
- Hyperbolic and inverse hyperbolic functions: `Real.sinh`, `Real.cosh`, `Real.tanh`, `Real.artanh` (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Mathlib.Analysis.SpecialFunctions.Artanh`, `TauCeti.Analysis.SpecialFunctions.Artanh`, `TauCeti.Analysis.SpecialFunctions.Hyperbolic`)
- Measure-theoretic change of variables and interval integration: `MeasureTheory.integral`, `MeasureTheory.IntegrableOn`, `intervalIntegral` (`Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`, `Mathlib.MeasureTheory.Function.JacobianOneDim`, `TauCeti.MeasureTheory.Function.Jacobian.OneDim`)

## Module Map

- `Papers/arxiv_2105_02707.lean`: top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2105_02707/PointCanonical.lean`: BenDaniel–Duke position-dependent mass Schrödinger operator (`pdmSchrodingerOp`), effective potential (`pctEffectivePotential`), energy map (`pctEnergy`), wavefunction transform (`pctWavefunction`), operator intertwining (`pdmSchrodingerOp_pct_eq`, `pdmSchrodingerOp_pct_of_primitive`, `pdmSchrodingerOp_pct_eigenvalue`), `L²` norm preservation (`integral_pctWavefunction_norm_sq_Ioo`, `integrableOn_pctWavefunction_norm_sq_Ioo_iff`), and non-vacuity witness (`pct_tanh_witness`).
- `Papers/arxiv_2105_02707/RosenMorseII.lean`: constant-mass Rosen–Morse II potential (`rosenMorseIIPotential`), bound-state energies (`rosenMorseIIEnergy`), Jacobi wavefunctions (`rosenMorseIIWavefunction`), `L²(ℝ)` normalization (`rosenMorseIIWavefunction_norm_sq`), repaired `B = 0` Gegenbauer specialization (`rosenMorseIIWavefunctionGegenbauer`), exact nonemptiness equivalence (`rosenMorseII_bound_nonempty_iff`), and counterexamples (`rosenMorseII_bound_condition_counterexample`, `rosenMorseII_literal_eq17_counterexample`).
- `Papers/arxiv_2105_02707/HarmonicOscillator.lean`: confined PDM harmonic oscillator (`confinedMass`, `confinedHarmonicPotential`, `confinedRadius`, `confinedHarmonicWavefunction`, `confinedHarmonicEnergy`), continuous unquantized bijectivity between `A > 1` and `a > 0` (`confinedRadius_surjOn`, `confinedRadius_bijOn`), Schrödinger equation (`confinedHarmonicWavefunction_schrodinger`), `L²((-a, a))` unit normalization for `n < A` (`confinedHarmonicWavefunction_norm_sq`), Jafarov et al. integer-`l` specialization (`jafarovRadius`, `jafarovNorm`, `jafarovWavefunction`), spectral non-equidistance (`confinedHarmonicEnergy_second_diff`), endpoint vanishing under `n < A - 1` (`tendsto_confinedHarmonicWavefunction_right_zero`, `tendsto_confinedHarmonicWavefunction_left_zero`), and normalizability-threshold witness (`confinedHarmonic_normalizability_counterexample`).
- `Papers/arxiv_2105_02707/ShiftedHarmonicOscillator.lean`: confined shifted PDM harmonic oscillator from the general `B ≠ 0` Rosen–Morse II potential (`shiftedConfinedCBar`, `shiftedRosenMorseB`, `shiftedHarmonicPotential`, `shiftedHarmonicWavefunction`, `shiftedHarmonicEnergy`), boundary and normalizability parameter bounds (`shiftedHarmonic_norm_bound_of_boundary_bound`, `shiftedHarmonic_boundary_condition_iff`, `shiftedHarmonic_norm_condition_iff`), Schrödinger equation (`shiftedHarmonicWavefunction_schrodinger`), `L²((-a, a))` unit normalization (`shiftedHarmonicWavefunction_norm_sq`), endpoint vanishing (`tendsto_shiftedHarmonicWavefunction_right_zero`, `tendsto_shiftedHarmonicWavefunction_left_zero`), spectral non-equidistance (`shiftedHarmonicEnergy_second_diff_ne_zero`), `b = 0` reduction (`shiftedHarmonicWavefunction_zero_eq`), and non-vacuity witness (`shiftedHarmonic_nonvacuity_witness`).
- `PaperLib/Analysis/OrthogonalPolynomials/JacobiShiftedWeight.lean`: reusable shifted-weight `L²([-1, 1])` norms for `Polynomial.jacobiPoly` and `Polynomial.gegenbauerPoly`, Gamma-normalized Gegenbauer-to-Jacobi bridge, non-vacuity witnesses, and endpoint-singularity sharpness.
