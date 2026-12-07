# Mathematical Modelling by Help of Category Theory: Models and Relations Between Them (`arXiv:2108.06288`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dmitrii Legatiuk, *Mathematical modelling by help of category theory: models and relations between them* (`arXiv:2108.06288v1`).

## Formalization Notes

1. **Quaternionic Linear Elasticity Operator (`Mathematics_Legatiuk.tex:355-362`, Section 4, Equation (3), `arXiv:2108.06288v1`)**

   * **Note**: In Section 4, Equation (3), the quaternionic formulation of static isotropic linear elasticity is written as

     $$D M D u = 0, \qquad D = \sum_{k=1}^3 \mathbf{e}_k \partial_k, \qquad u = u_0 + \mathbf{u},$$

     with the multiplication operator $M$ defined as

     $$M(u_0 + \mathbf{u}) := \frac{m-2}{2(m-1)} u_0 + \mathbf{u}, \qquad m := \nu^{-1},$$

     (and additionally with $u$ carrying a scalar part $u_0$ and without body force $\rho \mathbf{K}$). Under the standard quaternionic Dirac factorization of the homogeneous Lamé operator (compare Gürlebeck–Habetha–Sprößig, *Application of holomorphic functions in two and higher dimensions*, cited in the paper), the operator equivalent to $\mu \Delta \mathbf{u} + (\lambda + \mu)\,\mathrm{grad}\,\mathrm{div}\,\mathbf{u} = 0$ for pure-vector displacements $u = \mathbf{u}$ (with $\lambda = \frac{2\mu\nu}{1-2\nu}$) is $D M^{-1} D \mathbf{u} = 0$, where $M^{-1}(u_0 + \mathbf{u}) = \frac{2(m-1)}{m-2} u_0 + \mathbf{u}$ has the reciprocal scalar factor $\frac{2(m-1)}{m-2}$ rather than $\frac{m-2}{2(m-1)}$.
   * **Counterexample**: At valid isotropic parameters $\mu = 1$, $\nu = \frac{1}{4}$ ($\lambda = 1$, $m = 4$, $\rho = 1$, $\mathbf{K} = 0$), the smooth pure-vector displacement field $\mathbf{u}(x_1, x_2, x_3) = (x_1^2 - 3x_2^2, 0, 0)$ satisfies both the tensor elasticity system (Equation (1)) and the Lamé equation (Equation (2)) everywhere on $\mathbb{R}^3$, whereas $D M D \mathbf{u} = \frac{16}{3}\mathbf{e}_1 \neq 0$ (`Papers.arxiv_2108_06288.Elasticity.paperQuaternionic_counterexample` in [`Elasticity.lean`](Papers/arxiv_2108_06288/Elasticity.lean)).
   * **Formalized statement**: Replacing $M$ by $M^{-1}$ (factor $\frac{2(m-1)}{m-2}$ on the scalar part) and restricting to homogeneous pure-vector fields ($u_0 = 0$, $\mathbf{K} = 0$) makes $D M^{-1} D \mathbf{u} = 0$ strictly equivalent to the homogeneous Lamé equation for every $C^2$ displacement field whenever $\mu \neq 0$, $\nu \neq 0$, and $1 - 2\nu \neq 0$ (`Elasticity.satisfiesQuaternionicEquation_iff_satisfiesLameEquation`). While `Elasticity.satisfiesTensorSystem_iff_satisfiesLameEquation` establishes the PDE equivalence of Equations (1) and (2) for arbitrary body force $\mathbf{K}$, the categorical convertibility theorem `Elasticity.elasticity_mutuallyConvertible` restricts `tensorFunctor` and `lameFunctor` to the homogeneous case $\mathbf{K} = 0$ so that all three elasticity formulations act on the same homogeneous solution space.

2. **Arrow Orientation Between Sections 3 and 5 (`Mathematics_Legatiuk.tex:170-285` vs. `460-478`, `507-545`, `arXiv:2108.06288v1`)**

   * **Note**: In Section 3 (Definition 2, Definition 3, and Corollary 1, line 200), morphisms represent inclusion $\mathbf{Set}_{A_1} \subset \mathbf{Set}_{A_i} \subset \mathbf{Set}_{A_n}$, so the most complex object $\mathbf{Set}_{A_1}$ is initial and the simplest object $\mathbf{Set}_{A_n}$ is terminal. In Section 3 Proposition 1 Case (ii) (lines 218–225), arrows point from smaller to larger assumption sets ($\{A_1^{(1)}\} \to \{A_1^{(1)}, A_1^{(2)}\}$), whereas in Cases (i) and (iv) (lines 251–283) and in Section 5 (`Beam` at lines 460–478 and `AeroModel` at lines 507–545), arrows follow assumption-weakening $\mathbf{Set}_{\mathrm{B-E}} \to \mathbf{Set}_{\mathrm{R}} \to \mathbf{Set}_{\mathrm{T}}$ ($\supseteq$), making the simplest object initial and the most complex object terminal.
   * **Formalization note**: Under a fixed morphism convention, opposite orientations exchange initial and terminal objects whenever at least two distinct comparable models exist. Both orientations are duals of each other (`C.Obj` for inclusion $\subseteq$ and `C.Objᵒᵖ` for weakening $\supseteq$): `ModelCategory.isMostComplex_iff_nonempty_isInitial`, `ModelCategory.isSimplest_iff_nonempty_isTerminal`, `ModelCategory.isSimplest_iff_nonempty_isInitial_op`, and `ModelCategory.isMostComplex_iff_nonempty_isTerminal_op` in [`ModelCategory.lean`](Papers/arxiv_2108_06288/ModelCategory.lean).

3. **One-Way Timoshenko Beam Convertibility in Section 5.1 (`Mathematics_Legatiuk.tex:478-500`, `arXiv:2108.06288v1`)**

   * **Note**: In Section 5.1 (lines 493–494), the convertibility diagram for Timoshenko beam theory depicts both $\vartheta \colon C_2 \to C_1$ and a reverse arrow $\vartheta^{-1} \colon C_1 \to C_2$ between the coupled two-field system $C_2$ and the fourth-order scalar equation $C_1$, whereas Definition 4 defines convertibility via a single natural transformation $\vartheta \colon F \to G$ over the shared assumption set.
   * **Formalization note**: `ModellingExamples.timoshenkoSystem_implies_scalar` proves PDE elimination from $C_2$ to $C_1$ for $C^4$ solutions with $\kappa, \mu, F \neq 0$, and `ModellingExamples.timoshenko_convertibleFormulations` constructs the corresponding one-way natural transformation $C_2 \to C_1$ witnessing `ModelCategory.ConvertibleFormulations` (matching Definition 4, without constructing a reverse inverse $\vartheta^{-1} \colon C_1 \to C_2$).

4. **Typographical Note in Section 6 Universal Arrow Definition (`Mathematics_Legatiuk.tex:617`, `arXiv:2108.06288v1`)**

   * **Note**: At line 617, the text defines a universal arrow from $m$ to $S$ as a pair $\langle r, u \rangle$ consisting of an object $r$ and an arrow written as "$r \colon m \to Sr$" (a typographic slip for $u \colon m \to Sr$), with comparison pairs $\langle d, f \rangle$ written as "$f \colon c \to Sd$" (a typographic slip for $f \colon m \to Sd$).
   * **Formalization note**: `ModelCategory.IsUniversalArrow` in [`Convertible.lean`](Papers/arxiv_2108_06288/Convertible.lean) uses the standard Mac Lane signature $u \colon m \to Sr$ and $f \colon m \to Sd$ matching `StructuredArrow m S`.

## Source & Attribution

- **Title**: Mathematical modelling by help of category theory: models and relations between them
- **Author**: Dmitrii Legatiuk
- **Source**: [https://arxiv.org/abs/2108.06288](https://arxiv.org/abs/2108.06288) (`arXiv:2108.06288v1`, `Mathematics_Legatiuk.tex`)
- **Copyright**: Copyright © 2021 Dmitrii Legatiuk (retained under the Creative Commons license below)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2108_06288.lean`, `Papers/arxiv_2108_06288/*.lean`, and `README.md`) is an AI-generated adaptation translating the definitions, theorems, PDE examples, and categorical diagrams of `arXiv:2108.06288v1` into Lean 4. No endorsement by or affiliation with the original author is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2108_06288.lean`](Papers/arxiv_2108_06288/) (`Papers.arxiv_2108_06288`). All paper declarations live inside `namespace Papers.arxiv_2108_06288`.
- **Scope**: Formalizes all compiled definitions, theorems, propositions, corollaries, PDE convertibility examples (3D linear elasticity and 1D dynamic beam theories), and the 11-object bridge aerodynamic model category of `arXiv:2108.06288v1`. Unmodified discrepancies in the source text are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.
- **Axioms**: Every declaration depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

| Module | Source section (`Mathematics_Legatiuk.tex`) | Key Lean declarations (under `Papers.arxiv_2108_06288`) |
|:--- |:--- |:--- |
| [`ModelCategory.lean`](Papers/arxiv_2108_06288/ModelCategory.lean) | Sections 2, 3, 6 (Def. 5), App. A | `AssumptionSet`, `ModelCategory`, `AssumptionSet.MoreComplex`, `ModelCategory.IsTotallyOrdered`, `ModelCategory.isTotallyOrdered_iff_chain_and_top`, `ModelCategory.isMostComplex_iff_nonempty_isInitial`, `ModelCategory.isSimplest_iff_nonempty_isTerminal`, `ModelCategory.existsUnique_mostComplex_and_simplest_of_isTotallyOrdered`, `ModelCategory.partiallyOrdered_mostComplex_simplest_cases`, `ModelCategory.proposition_partiallyOrdered_realizability`, `ModelCategory.totallyOrdered_or_two_totallyOrdered_subcategories`, `ModelCategory.exists_nonempty_totallyOrdered_subcategory`, `ModelCategory.exists_maximal_totallyOrdered_subcategory`, `MathModel` |
| [`Convertible.lean`](Papers/arxiv_2108_06288/Convertible.lean) | Section 4 (Def. 4, Cor. 2), Section 6 (UMP) | `ModelCategory.ConvertibleFormulations`, `ModelCategory.MutuallyConvertibleFormulations`, `ModelCategory.IsConvertible`, `ModelCategory.equalComplexity_of_isConvertible`, `ModelCategory.convertibleFormulations_of_whiskerLeft`, `ModelCategory.IsUniversalArrow`, `ModelCategory.isUniversalArrow_iff_nonempty_isInitial_structuredArrow`, `ModelCategory.IsUniversalArrow.unique_obj` |
| [`Elasticity.lean`](Papers/arxiv_2108_06288/Elasticity.lean) | Section 4 (lines 340–392) | `Elasticity.SatisfiesTensorSystem`, `Elasticity.SatisfiesLameEquation`, `Elasticity.SatisfiesQuaternionicEquation`, `Elasticity.satisfiesTensorSystem_iff_satisfiesLameEquation`, `Elasticity.satisfiesQuaternionicEquation_iff_satisfiesLameEquation`, `Elasticity.paperQuaternionic_counterexample`, `Elasticity.elasticity_mutuallyConvertible` |
| [`Examples.lean`](Papers/arxiv_2108_06288/Examples.lean) | Section 5 (lines 394–612) | `ModellingExamples.beamCategory`, `ModellingExamples.SatisfiesBernoulliEuler`, `ModellingExamples.SatisfiesRayleigh`, `ModellingExamples.SatisfiesTimoshenkoScalar`, `ModellingExamples.SatisfiesTimoshenkoSystem`, `ModellingExamples.timoshenkoSystem_implies_scalar`, `ModellingExamples.beam_properties`, `ModellingExamples.timoshenko_convertibleFormulations`, `ModellingExamples.aeroModelCategory`, `ModellingExamples.aero_diagram_arrows`, `ModellingExamples.aero_properties`, `ModellingExamples.aero_five_chains` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2108_06288
```
