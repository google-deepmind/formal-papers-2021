# Inverted Solutions of KdV-Type and Gardner Equations (`arXiv:2107.14237v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper *"Inverted solutions of KdV-type and
Gardner equations"* by Anna Karczewska and Piotr Rozmej (`arXiv:2107.14237v1`). All theorems and
constructions are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Inverted solutions of KdV-type and Gardner equations*
- **Author(s)**: Anna Karczewska, Piotr Rozmej
- **Copyright**: Copyright © 2021 Anna Karczewska, Piotr Rozmej (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.14237 (`arXiv:2107.14237v1`); DOI: https://doi.org/10.12693/APhysPolA.140.445; Acta Physica Polonica A, (2021) Vol. 140, No. 5, pp. 445-449
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two minor typographical slips in `main.tex` (`arXiv:2107.14237v1`) are repaired in the Lean
formalization and accompanied by explicit counterexample theorems proved under standard Lean
axioms:

1. **Omitted amplitude factor $A$ in Equations (``) and (``)
   (`main.tex:95, 100-101`, `arXiv:2107.14237v1`)**: Substituting $u = A f$ (from ``
   with $D = 0$) into the fixed-frame KdV equation (``) yields $\frac{1}{6}\beta u_{xxx}
   = \frac{1}{6}\beta A f_{xxx}$, whereas the displayed equations (``) and
   (``) omit the factor $A$ on $\frac{1}{6}\beta f_{xxx}$. The repaired scaling and
   sign-reversal identities are proved in `Papers.arxiv_2107_14237.kdvResidual_smul` and
   `Papers.arxiv_2107_14237.kdvResidual_neg_smul_neg_alpha`, while
   `Papers.arxiv_2107_14237.kdvOK_displayed_without_amp_factor_counterexample` and
   `Papers.arxiv_2107_14237.kdvOK_neg_displayed_without_amp_factor_counterexample` (in
   `KdVSolutions.lean`) verify that the unscaled displays fail on genuine positive-amplitude KdV
   single-soliton solutions whenever $A \neq 1$ and $\beta \neq 0$.
2. **Printed sign $\alpha' = \alpha$ for the inverted 3-soliton (`main.tex:145`,
   `arXiv:2107.14237v1`)**: Immediately after the 3-soliton formula (``), `main.tex:145`
   writes *"Therefore, the inverted 3-soliton solution fulfilles the KdV equation with
   $\alpha' = \alpha$"*. In agreement with the abstract (`main.tex:43`), `main.tex:98, 120`, and
   Conclusion 1 (`main.tex:215`), the inverted wave $u' = -u$ satisfies the KdV equation with
   reversed parameter $\alpha' = -\alpha$. The repaired theorems are proved in
   `Papers.arxiv_2107_14237.isKdVSolution_invertWave_threeSolSmooth` and
   `Papers.arxiv_2107_14237.kdvResidual_invertWave_kdvThreeSoliton_eq_zero`, the residual
   formula $3\alpha u u_x$ for $\alpha' = \alpha$ is given in
   `Papers.arxiv_2107_14237.kdvResidual_invertWave_same_alpha`, and the un-negated
   $\alpha' = \alpha$ claim is refuted under standard Lean axioms on both the single soliton
   (`Papers.arxiv_2107_14237.not_isKdVSolution_invertWave_same_alpha`) and the three-soliton
   solution itself (`Papers.arxiv_2107_14237.not_isKdVSolution_invertWave_threeSolSmooth_same_alpha`
   and `Papers.arxiv_2107_14237.exists_kdvResidual_invertWave_threeSol_same_alpha_ne_zero`).

## Mathematical Scope

The paper establishes a common inversion symmetry for nonlinear shallow-water wave equations of
Korteweg-de Vries type in both fixed and moving reference frames, as well as over an uneven bottom:
whenever $u(x, t)$ solves one of the equations with dimensionless amplitude parameter $\alpha$, the
inverted wave $u'(x, t) = -u(x, t)$ solves the same equation with reversed parameter
$\alpha' = -\alpha$.

### Module Map

1. **`Papers/arxiv_2107_14237/Defs.lean`** (`Papers.arxiv_2107_14237.Defs`):
   - Dimensionless physical parameters: $\alpha = A / H$ (`alphaParam`, ``),
     $\beta = (H / L)^2$ (`betaParam`, ``), Bond number
     $\tau = T / (\varrho g H^2)$ (`bondNumber`, `main.tex:180`), modified third-order dispersion
     coefficient $\beta' = \frac{1 - 3\tau}{6}\beta$ (`gardnerBetaPrime`, `main.tex:206`),
     fifth-order dispersion coefficient (`fifthOrderDispersionCoeff`), and topographic parameter
     $\delta = a_h / H$ (`deltaParam`, `main.tex:220`).
   - Wave inversion (`invertWave`) and the reference-frame equivalence $(\hat{x}, \hat{t}) =
     (x - t, t)$ (`toMovingFrame`, `fromMovingFrame`, `movingFrameEquiv`, `main.tex:89-91`).
   - Differential residuals and classical solution predicates (including temporal differentiability
     and spatial $C^3$ or $C^5$ regularity) for the fixed- and moving-frame KdV (``,
     ``), extended KdV / KdV2 (``), fifth-order KdV (``),
     Gardner (``), and uneven-bottom generalized equations (``).

2. **`Papers/arxiv_2107_14237/KdVSolutions.lean`** (`Papers.arxiv_2107_14237.KdVSolutions`):
   - General travelling waves $u(x, t) = A f(B(x - v t)) + D$ (`travellingWave`, ``),
     chain-rule formulas for temporal and iterated spatial derivatives up to order 5, and
     moving-frame equivalences in both the unit-speed frame $\hat{x} = x - t$ (``) and
     arbitrary constant-velocity frames $\hat{x} = x - c t$ (`toMovingFrameVel`, `main.tex:52`).
   - KdV scaling and inversion symmetry (`kdvResidual_smul`, `kdvResidual_neg_smul_neg_alpha`,
     `isKdVSolution_invertWave_iff`, `isKdVMovingSolution_invertWave_iff`, ``,
     ``).
   - Single-soliton solution (`kdvSingleSoliton`, ``) on canonical `Real.sech`:
     parameter invariance and wave inversion under $(A, \alpha) \mapsto (-A, -\alpha)$, exact
     fixed- and moving-frame PDE verification, spatial non-constancy, and source counterexamples
     for ``, ``, and `main.tex:145`.

3. **`Papers/arxiv_2107_14237/KdVPeriodicSolutions.lean`**
   (`Papers.arxiv_2107_14237.KdVPeriodicSolutions`):
   - Periodic cnoidal wave solution (`kdvCnoidalWave`, ``) and Khare-Saxena
     superposition periodic solution (`kdvSuperpositionWave`, ``) on canonical TauCeti
     Jacobi elliptic functions and Legendre elliptic integrals (`TauCeti.Real.jacobiCn`,
     `jacobiSn`, `jacobiDn`, `jacobiAm`, `legendreEc`, `legendreK`).
   - Exact fixed-frame, unit-speed moving-frame, and constant-velocity moving-frame PDE proofs,
     $-\alpha$ inversion symmetry, spatial non-constancy, wavelength volume conservation
     (`integral_posPart_eq_negPart_kdvCnoidalWave`, `integral_posPart_eq_negPart_kdvSuperpositionWave`,
     `main.tex:80`), and joint concrete non-vacuity (`exists_nonconstant_periodic_kdv_solutions`).

4. **`Papers/arxiv_2107_14237/KdVTwoSolitonSolutions.lean`**
   (`Papers.arxiv_2107_14237.KdVTwoSolitonSolutions`):
   - Shared Hirota bilinear quotient PDE and inversion theorem (`isKdVSolution_hirota_tau`,
     `hirota_tau_invertWave`, `isKdVSolution_hirota_tau_invertWave`,
     `isKdVMovingSolution_hirota_tau_invertWave`, `main.tex:147`).
   - KdV two-soliton solution (``, ``, ``):
     globally smooth Hirota representation (`kdvTwoSolitonSmooth`), fixed- and moving-frame PDE
     and inversion proofs, regular-locus PDE verification on $\{\Theta_2(x, t) \neq 0\}$,
     non-constancy, and complex principal-square-root inversion (`kdvTwoSolitonComplex_neg`).

5. **`Papers/arxiv_2107_14237/KdVThreeSolitonSolutions.lean`**
   (`Papers.arxiv_2107_14237.KdVThreeSolitonSolutions`):
   - Real three-soliton formula (``--``, `kdvThreeSoliton`), globally
     smooth 4-mode Hirota representation (`kdvThreeSolitonSmooth`), exact fixed-frame PDE proof
     (`isKdVSolution_kdvThreeSolitonSmooth`), and open-neighborhood agreement on the regular locus
     (`kdvThreeSoliton_eq_smooth_on_nhds`).

6. **`Papers/arxiv_2107_14237/KdVThreeSolitonInversion.lean`**
   (`Papers.arxiv_2107_14237.KdVThreeSolitonInversion`):
   - Three-soliton positivity and non-constancy (`kdvThreeSolitonSmooth_nonconstant`), fixed- and
     moving-frame PDE verification and $-\alpha$ inversion for both `kdvThreeSolitonSmooth` and the
     regular locus of `kdvThreeSoliton`, arbitrary-velocity Hirota inversion, complex
     principal-square-root inversion (`kdvThreeSolitonComplex_neg`), and counterexamples refuting
     the printed $\alpha' = \alpha$ sign at `main.tex:145`.

7. **`Papers/arxiv_2107_14237/HigherOrderSolutions.lean`**
   (`Papers.arxiv_2107_14237.HigherOrderSolutions`):
   - Extended KdV equation (KdV2, ``, ``): fixed- and moving-frame
     equivalences and inversion symmetry, exact $\mathrm{sech}^2$ soliton (`kdv2Soliton`), and
     uniqueness of soliton height/width/velocity (`kdv2_sech_sq_unique_height`, `main.tex:165`).
   - Fifth-order KdV equation (``, ``): fixed- and moving-frame
     equivalences and inversion symmetry, and exact $\mathrm{sech}^4$ soliton
     (`fifthOrderKdVSoliton`).
   - Gardner equation (``, ``, ``): fixed- and moving-frame
     equivalences and inversion symmetry, and exact 1-parameter soliton solutions on both positive
     ($B \ge 0$) and negative ($B < -1$) branches (`gardnerSoliton`).
   - Conclusion 1 (`conclusion_one_flat_bottom`, `conclusion_one_moving_frame`,
     `conclusion_one_vel_moving_frame`, `main.tex:215`).

8. **`Papers/arxiv_2107_14237/UnevenBottom.lean`**
   (`Papers.arxiv_2107_14237.UnevenBottom`):
   - Section 2 uneven-bottom generalizations (``, `main.tex:218-232`): admissibility
     $h_{xx} = 0$ on constant, affine, and piecewise-linear ramp (`bottomRamp`) profiles,
     inversion of the universal topographic coupling term (`unevenBottomTerm_invertWave`), and
     Conclusion 2 (`conclusion_two_uneven_bottom`, `main.tex:231`).
   - Explicit nontrivial solutions over constant, sloped linear, and ramp bottoms, plus joint
     non-vacuity witnesses across all four flat-bottom and all four uneven-bottom equations
     (`exists_nonconstant_flat_bottom_solutions`, `exists_nonconstant_uneven_bottom_solutions`).
