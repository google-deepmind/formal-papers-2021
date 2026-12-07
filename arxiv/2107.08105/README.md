# Irrotational Stokes Flow in Three Systems of Coordinates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eleftherios Protopapas, *Irrotational Stokes flow in three system of
coordinates* (`arXiv:2107.08105`), carried out under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source analyzed: Eleftherios Protopapas, *Irrotational Stokes flow in three system of coordinates*,
`arXiv:2107.08105` (main.tex).

### Note

#### 1. Inverse Euclidean Distance Factor in Cardioid Coordinates (Section 5, Eqs. `(26)` & `(30)` and lines 193, 214–216)

- **Source statement** (`arXiv:2107.08105`, Section 5, `main.tex` lines 177–184, 193, 214–216, and
  Section 6, line 225): In cardioid coordinates
  $$x = \frac{\mu \nu \cos \varphi}{(\mu^2 + \nu^2)^2}, \qquad
    y = \frac{\mu \nu \sin \varphi}{(\mu^2 + \nu^2)^2}, \qquad
    z = \frac{\mu^2 - \nu^2}{2(\mu^2 + \nu^2)^2},$$
  the paper introduces the `R`-separation prefactor
  $$R(\mu, \nu) = \sqrt{2}\,(\mu^2 + \nu^2)$$
  in Eq. `(30)` (`\eqref{eqn: Rpsicardio}`, with `1 / R` prefactor in Eq. `(26)`
  `\eqref{eqn: Rsepcardio}`) and describes it as *"the inverse of the euclidean distance"*
  (lines 214–216; also referenced in Section 6, line 225).
- **Note**: Computing the squared Euclidean norm directly from the coordinate immersion
  `\eqref{eqn: cardioid}` gives
  $$x^2 + y^2 + z^2 = \frac{4\mu^2\nu^2 + (\mu^2 - \nu^2)^2}{4(\mu^2 + \nu^2)^4}
    = \frac{(\mu^2 + \nu^2)^2}{4(\mu^2 + \nu^2)^4} = \frac{1}{4(\mu^2 + \nu^2)^2}.$$
  Hence for `(μ, ν) ≠ (0, 0)`, the Euclidean distance from the origin is
  `1 / (2(μ² + ν²))`, and its exact inverse is
  $$R_{\mathrm{dist}}(\mu, \nu) = 2(\mu^2 + \nu^2),$$
  differing from `√2 (μ² + ν²)` by a factor of `√2`.
- **Impact on downstream results**: None. Because the Stokes operator `E²` is linear and homogeneous,
  multiplying a stream function `ψ_c` by any nonzero constant factor (such as `2 / √2 = √2`) does
  not affect `E² ψ_c = 0` or the separated ODEs `\eqref{eqn: cardioxwri}`. In fact, the final series
  expansion Eq. `(31)` (`\eqref{psicardio}`) drops the constant factor altogether and uses the
  prefactor `1 / (μ² + ν²)`.
- **Formal verification**:
  - Exact Euclidean distance identity: `Papers.arxiv_2107_08105.cardioid_norm_coordMap` in
    `Cardioid.lean`.
  - Compiling counterexample: `Papers.arxiv_2107_08105.cardioid_inverse_distance_erratum_counterexample`
    at `(μ, ν, φ) = (1, 1, 0)`, verifying `‖cardioidCoords.coordMap (1, 1, 0)‖⁻¹ = 4` while
    `√2 * (1² + 1²) = 2√2 ≠ 4`.
  - Generalized `R`-separation for any nonzero scaling factor `c ≠ 0` (covering `c = 2`, `c = √2`,
    and `c = 1`): `Papers.arxiv_2107_08105.cardioid_Rsep_identity` and
    `Papers.arxiv_2107_08105.cardioid_scaled_eigenmode_solves_stokes` in `Cardioid.lean`.

## Source & Attribution

- **Title**: *Irrotational Stokes flow in three system of coordinates*
- **Author(s)**: Eleftherios Protopapas
- **Copyright**: Copyright © 2021 Eleftherios Protopapas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08105 (`arXiv:2107.08105v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Overview

The formalization models the axisymmetric rotational coordinate immersions in Euclidean `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`), derives the exact metric coefficients `h₁`, `h₂`, radial cylindrical
coordinate `ϖ`, and Stokes operator `E²` from first principles, establishes separation of variables
in parabolic coordinates and `R`-separation of variables in tangent-sphere and cardioid coordinates,
reduces the resulting radial ODEs to Bessel and modified Bessel equations of order `1` (`J₁`, `Y₁`,
`I₁`, `K₁`) and the harmonic oscillator equation (`cos`, `sin`), proves completeness of the general
ODE solutions via Wronskians and Cauchy uniqueness on `(0, ∞)` and `ℝ`, and verifies finite-sum
and termwise-differentiable series eigenfunction solutions of `E² ψ = 0` in Lean with standard
axioms.

## Section-to-Module Mapping

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2 (``) | `Papers.arxiv_2107_08105.RotationalStokes` | Rotational chart `RotationalCoords`, immersion `coordMap`, metric factors `metricH1`, `metricH2`, cylindrical radius `cylRadiusVarpi`, Stokes operator `stokesOp`, `stokesOp_eq_zero_iff_stokesDivSum`, linearity, `tsum_partial12_comm`, Wronskian basis theorem `existsUnique_linearComb_of_secondOrderODE` |
| Appendices A & B | `Papers.arxiv_2107_08105.BesselODEs` | Substitution equivalences `stokesModBesselODE_iff`, `stokesBesselODE_iff`, eigenmodes `modBesselMode1`/`2`, `besselMode1`/`2`, Wronskians, complete general solutions `stokesModBesselODE_iff_existsUnique_linearComb`, `stokesBesselODE_iff_existsUnique_linearComb`, `harmonicODE_iff_existsUnique_linearComb` |
| Section 3 (Parabolic) | `Papers.arxiv_2107_08105.Parabolic` | Parabolic chart `parabolicCoords`, explicit `E²` operator formula, separation equivalence, order-1 `I₁`/`K₁`/`J₁`/`Y₁` eigenmodes, finite-sum and series solutions of `E² ψ_p = 0` |
| Section 4 (Tangent sphere) | `Papers.arxiv_2107_08105.TangentSphere` | Tangent-sphere chart `tangentSphereCoords`, exact inverse distance `R(μ, ν) = √(μ² + ν²)`, `E²` formula, `R`-separation equivalence, `I₁`/`K₁`/`cos`/`sin` eigenmodes, finite-sum and series solutions of `E² ψ_t = 0` |
| Section 5 (Cardioid) | `Papers.arxiv_2107_08105.Cardioid` | Cardioid chart `cardioidCoords`, exact inverse distance `2(μ² + ν²)` (and discrepancy note for `√2(μ² + ν²)`), `E²` formula, `R`-separation equivalence, `I₁`/`K₁`/`J₁`/`Y₁` eigenmodes, finite-sum and series solutions of `E² ψ_c = 0` |
| Umbrella re-export | `Papers.arxiv_2107_08105` | Re-exports all five modules under `Papers.arxiv_2107_08105` |
