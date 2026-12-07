# The Spherical Kapitza–Whitney Pendulum (`arXiv:2105.11980`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Spherical Kapitza-Whitney Pendulum*
- **Author(s)**: Ivan Polekhin
- **Copyright**: Copyright © 2022 Ivan Polekhin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.11980 (`arXiv:2105.11980v1`); DOI: https://doi.org/10.1134/s1560354722010075; Regular and Chaotic Dynamics (Rank #243)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview & Scope

This directory formalizes in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) all mathematical constructions, lemmas, theorems, and corollaries of Ivan Polekhin, *The Spherical Kapitza-Whitney Pendulum* (`arXiv:2105.11980`, `main.tex`). All paper-specific declarations live in `namespace Papers.arxiv_2105_11980` on canonical `EuclideanSpace ℝ (Fin 4)` and `PaperLib.Analysis.ODE` carriers (`IsolatingBlock`, `OscillatoryAveraging`).

- **Formalized mathematical scope**: Every mathematical statement and proof in Sections 2–4 (`main.tex` lines 58–456), including the Lagrangian equations of motion `(5)`, smooth cutoff modification `(6)`, fast-time averaged system `(8)`, isolating-block periodic-orbit existence via Brouwer-degree homotopy, Lemmas 1–4, Corollary 1, Theorem 1, and the Section 3 rotating and oscillating horizontal force instantiations, is proved under standard Lean axioms.
- **Numerical simulations**: The trajectory plots in Section 3 (`main.tex` lines 261–301, Figure 3) illustrating asymptotically stable solutions for concrete parameter values are numerical experiments rather than mathematical theorems and are not formalized.

## Module Map

- [`Papers/arxiv_2105_11980.lean`](Papers/arxiv_2105_11980/): Umbrella module publicly importing all four submodules below.
- [`EquationsOfMotion.lean`](Papers/arxiv_2105_11980/EquationsOfMotion.lean): Spherical pendulum kinematics, pivot motion $h(t) = a\varepsilon\sin(\frac{2\pi}{T}\frac{t}{\varepsilon})$, kinetic/potential energies, viscous friction, conjugate momenta, Euler–Lagrange equivalence (`eulerLagrange_iff_kapitzaWhitney`), smooth cutoffs $\sigma_\delta, \rho_c, \chi_{c,\delta}$, modified system `(6)`, fast-time averaged system `(8)` (`periodTimeAverage_modifiedFieldWithChi_eq_averagedField`), and Section 3 forcing functions.
- [`HemisphereBlock.lean`](Papers/arxiv_2105_11980/HemisphereBlock.lean): Compact upper-hemisphere phase block $M_{c,\delta}$ (`closedHemisphereBlock`, `openHemisphereBlock`), egress boundary slice $M^-_{c,\delta}$ (`hemisphereExitSet`), hyperbolicity of the vertical equilibrium $(0, \pi/2, 0, 0)$, strict isolating-block verification (`isParamStrictIsolatingBlock_openHemisphereBlock`), and periodic-orbit existence via Brouwer-degree homotopy (`exists_periodicSol_in_openHemisphereBlock`).
- [`TechnicalLemmas.lean`](Papers/arxiv_2105_11980/TechnicalLemmas.lean): Lemmas 1–4 (`lemma1_modified_second_deriv`, `lemma2_modified_momentum_deriv`, `lemma3_averaged_second_deriv`, `lemma4_averaged_momentum_deriv`), joint parameter selection (`exists_delta_and_c_for_systems`), and uniform $C^1$ and Lipschitz estimates on a neighborhood of $M_{c,\delta}$ (`exists_uniform_bounds_blockCutTwoTimeField`, `exists_lipschitz_blockCutField`).
- [`MainResult.lean`](Papers/arxiv_2105_11980/MainResult.lean): Boundary geometry of $M_{c,\delta}$, Corollary 1 (`corollary1_averaged_boundary_repulsion`, genuine `\eqref{eq8}` trajectories in $\{\cos\theta \ne 0\}$), periodic-orbit existence for the modified system `(6)` (`exists_modified_periodic_solution_in_block`), Theorem 1 (`theorem1_periodic_nonfalling_solution`), and Section 3 instantiations (`exists_periodic_nonfalling_solution_rotating`, `exists_periodic_nonfalling_solution_oscillating`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2105_11980` |
| :--- | :--- |
| Eq. `(1)`–`(4)` & `(5)` (lines 63–116) | `pivotDisplacement`, `pendulumPosition`, `kineticEnergy`, `potentialEnergy`, `viscousFrictionForce`, `conjMomentumTheta`, `conjMomentumPhi`, `kapitzaWhitneyField`, `eulerLagrange_iff_kapitzaWhitney` |
| Eq. `(6)` & cutoffs $\sigma_\delta, \rho_c, \chi_{c,\delta}$ (lines 127–144) | `rodHeight`, `momentumEnergy`, `sigmaCutoff`, `rhoCutoff`, `chiCutoff`, `modifiedField`, `modifiedField_eq_kapitzaWhitneyField_of_far` |
| Eq. `(8)` & fast-time average (lines 163–181) | `averagedField`, `averagedExtendedField`, `avg_fastPivotVelocity_eq_zero`, `avg_fastPivotVelocity_sq`, `periodTimeAverage_modifiedFieldWithChi_eq_averagedField` |
| Eq. `(9)` & block $M_{c,\delta}$ (lines 187–190, 401–404) | `closedHemisphereBlock`, `openHemisphereBlock`, `hemisphereExitSet`, `isParamStrictIsolatingBlock_openHemisphereBlock` |
| Theorem 1 (lines 200–259) | `exists_modified_periodic_solution_in_block`, `theorem1_periodic_nonfalling_solution` |
| Section 3 force fields (lines 303–310) | `rotatingForceX`, `rotatingForceZ`, `oscillatingForceX`, `oscillatingForceZ`, `exists_periodic_nonfalling_solution_rotating`, `exists_periodic_nonfalling_solution_oscillating` |
| Lemma 1 (lines 350–373) | `lemma1_modified_second_deriv` |
| Lemma 2 (lines 375–393) | `lemma2_modified_momentum_deriv` |
| Lemma 3 (lines 394–397) | `lemma3_averaged_second_deriv` |
| Lemma 4 (lines 398–400) | `lemma4_averaged_momentum_deriv`, `exists_delta_and_c_for_systems` |
| Corollary 1 (lines 406–456) | `corollary1_averaged_boundary_repulsion` |
