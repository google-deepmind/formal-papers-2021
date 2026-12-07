# A short noncomplex proof for the solution set of homogeneous second order linear differential equations with constant coefficients

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrik Lundström, *"A short noncomplex proof for the solution set of homogeneous second order linear differential equations with constant coefficients"* (`arXiv:2111.11842v2`, arXiv `math.HO`, 2021).

## Source & Attribution

- **Title**: *A short noncomplex proof for the solution set of homogeneous second order linear differential equations with constant coefficients*
- **Author(s)**: Patrik Lundström
- **Copyright**: Copyright © 2021 Patrik Lundström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11842 (`arXiv:2111.11842v2`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, definitions, and proofs in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Complete coverage**: The main theorem (`main.tex:118–132`), its three-regime real calculus proof via exponential rescaling and Dobos's integrating-factor invariants (`main.tex:143–204`), and the post-proof remark on exponential rewriting and characteristic roots (`main.tex:208–219`) are formalized in full without complex numbers.
- **Canonical carriers**: Solutions are represented via `ODE.IsSecondOrderLinearSol` and `ODE.secondOrderHomSolSubmodule` from `PaperLib.Analysis.ODE.LinearScalar`, and bridged to the polynomial differential operator `ODE.realPolyDiffOp` from `PaperLib.Analysis.ConstantCoeffODE.Basic`.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Theorem (`main.tex:118–132`), Proof (`main.tex:143–204`) | Real classification of all global $C^2$ solutions of $y'' + a y' + b y = 0$ for $a, b \in \mathbb{R}$ ($\alpha = a/2$, $\beta = \sqrt{\lvert a^2/4 - b \rvert}$) via rescaling $z(x) = e^{\alpha x} y(x)$ and Dobos's real integrating-factor invariants across the three cases $a^2/4 > b$, $a^2/4 = b$, and $a^2/4 < b$ | `Papers.arxiv_2111_11842.SolutionSet` (`alpha`, `beta`, `hyperbolicSol`, `repeatedSol`, `trigonometricSol`, `rescaledFun`, `deriv_rescaledFun`, `iteratedDeriv_two_rescaledFun`, `rescaled_ode_hyperbolic`, `rescaled_ode_repeated`, `rescaled_ode_trigonometric`, `hyperbolicInvariant₁`, `hyperbolicInvariant₂`, `trigonometricInvariant₁`, `trigonometricInvariant₂`, `solution_iff_hyperbolic`, `solution_iff_repeated`, `solution_iff_trigonometric`, `solution_iff`, `contDiff_and_ode_iff`, `mem_secondOrderHomSolSubmodule_iff`) |
| Post-proof Remark (`main.tex:208–219`) | Rewriting $e^{-\alpha x}(C_1 \cosh(\beta x) + C_2 \sinh(\beta x)) = D_1 e^{r_1 x} + D_2 e^{r_2 x}$ ($D_1 = (C_1 + C_2)/2$, $D_2 = (C_1 - C_2)/2$) where $r_{1,2} = -\alpha \pm \beta$ are the distinct real roots of $r^2 + a r + b = 0$, plus bridge to `ODE.realPolyDiffOp` | `Papers.arxiv_2111_11842.CharacteristicRoots` (`charPoly`, `charRoot₁`, `charRoot₂`, `expCoeff₁`, `expCoeff₂`, `hyperbolicSol_eq_exponential_comb`, `charRoot₁_is_root`, `charRoot₂_is_root`, `charRoot₁_ne_charRoot₂`, `charPoly_eq_mul_linear_factors`, `solution_iff_exponential_of_gt`, `realPolyDiffOp_charPoly_eq`, `realPolyDiffOp_charPoly_solution_iff`, `exists_witnesses_all_regimes`) |
