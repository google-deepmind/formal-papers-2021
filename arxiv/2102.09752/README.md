# Twisted Relative Rota–Baxter Operators on Leibniz Algebras and NS-Leibniz Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Apurba Das and Shuangjian Guo, *Twisted relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras* (`arXiv:2102.09752v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Bracket argument placement in cocycle compatibility for trivial linear deformations (Section 4, Subsection 4.1, Equation (4.7), `main.tex`, line 561)**
   - **Printed statement (`arXiv:2102.09752v1`)**: For $\phi_t = \mathrm{Id}_{\mathfrak{g}} + t L_x$ and $\psi_t = \mathrm{Id}_V + t(\rho^L(x) + H(x, K-))$, the paper states that $\psi_t \circ H = H \circ (\phi_t \otimes \phi_t)$ is equivalent to
     $$\rho^L(x)H(y, z) + H(x, KH(y, z)) = H(x, [y, z]) + H(y, [x, z]), \qquad H([x, y], [x, z]) = 0.$$
   - **Note**: Expanding $\psi_t(H(y, z)) = H(\phi_t(y), \phi_t(z))$ in powers of $t$ gives
     $$H(y, z) + t\big(\rho^L(x)H(y, z) + H(x, KH(y, z))\big) = H(y, z) + t\big(H([x, y], z) + H(y, [x, z])\big) + t^2 H([x, y], [x, z]).$$
     Comparing the coefficient of $t$ yields $H([x, y], z) + H(y, [x, z])$ on the right-hand side rather than $H(x, [y, z]) + H(y, [x, z])$. Because the left Leibniz bracket is not skew-symmetric in general (and even on a Lie algebra $[x, y] = -[y, x]$ carries the opposite sign), the printed right-hand side need not equal the left-hand side for elements $x \in \mathrm{Nij}(K)$ generating trivial linear deformations.
   - **Lean counterexample**: `Papers.arxiv_2102_09752.printed_eq_4_7_counterexample_complex` in `Papers/arxiv-2102.09752/CohomologyLinearDeformation.lean`, instantiated on the $2$-dimensional complex affine Lie (hence left Leibniz) algebra `AffineComplex2` ($\mathbb{C} \times \mathbb{C}$ with bracket $[(a_1, a_2), (b_1, b_2)] = (0, a_1 b_2 - a_2 b_1)$), its $1$-dimensional representation `affineComplex2Bimodule` ($\rho^L(a_1, a_2)v = a_1 v$, $\rho^R = 0$), the Loday–Pirashvili $2$-cocycle `affineComplex2Cocycle` ($H(y, z) = y_2 z_1$), the $H$-twisted relative Rota–Baxter operator $K = 0$, and the Nijenhuis element $x = (1, 0)$ (which defines a trivial linear deformation of $K = 0$), evaluated at $y = (0, 1)$ and $z = (1, 0)$ where the printed left-hand side equals $1$ while the printed right-hand side equals $0$.
   - **Formalized statement**: Replace $H(x, [y, z]) + H(y, [x, z])$ by $H([x, y], z) + H(y, [x, z])$, formalized in `IsNijenhuisElem` and proved equivalent to $\psi_t \circ H = H \circ (\phi_t \otimes \phi_t)$ for all $t$ in `linearPsi_cocycle_forall_iff` (`Papers/arxiv-2102.09752/CohomologyLinearDeformation.lean`).

## Source & Attribution

- **Title**: *Twisted relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras*
- **Author(s)**: Apurba Das, Shuangjian Guo
- **Copyright**: Copyright © 2021 Apurba Das, Shuangjian Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09752 (`arXiv:2102.09752v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2102.09752v1`.
- **Generality**: Algebraic structures in Sections 1–3, 4.1 (definitions and forward directions), 4.2, and 5 are formalized over an arbitrary commutative ring `R`, while characteristic-zero polynomial coefficient extraction in Subsection 4.1 (`linearPsi_*_forall_iff`, `exists_nijenhuisSet_of_isTrivialLinearDeformation`, `IsNijenhuisElem.isTrivialLinearDeformation_operatorD0`) is formalized over an arbitrary characteristic-zero field `𝕜` (specializing to `ℂ` in the paper).

## Section-to-Module Correspondence

| Source Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sections 1–2 (Twisted relative Rota–Baxter operators) | `Papers/arxiv-2102.09752/TwistedRotaBaxter.lean` | Loday–Pirashvili cochain complex (`lpDifferential`, `lpCohomology{Zero,One,Two}Equiv`), `IsTwistedRotaBaxterOp`, Nijenhuis operator construction (`isTwistedRotaBaxterOp_nijenhuis_id`, `cyclicShearNijenhuis`), morphisms (`IsTwistedRotaBaxterHom`), graph characterization (`isTwistedRotaBaxterOp_iff_graph_lie_mem`), induced Leibniz algebra (`InducedLeibniz`), `semidirectShearEquiv`, cochain modification (`isTwistedRotaBaxterOp_cochainModifiedOp`), gauge transformations (`isTwistedRotaBaxterOp_gaugeTransform`, `gaugeInducedEquiv`). |
| Section 3 & Subsection 4.1 (Cohomology & linear deformations) | `Papers/arxiv-2102.09752/CohomologyLinearDeformation.lean` | Induced representation `operatorBimodule`, operator cochain complex (`operatorDifferential`, `operatorDifferential_comp_eq_zero`), `OperatorHL1`, `GeneratesLinearDeformation`, `operatorD1_eq_zero_of_generatesLinearDeformation`, `LinearDeformationsEquivalent`, `mkOperatorHL1_eq_of_linearDeformationsEquivalent`, `IsTrivialLinearDeformation`, `IsNijenhuisElem`, `isTrivialLinearDeformation_iff_exists_nijenhuisSet`, and `printed_eq_4_7_counterexample_complex`. |
| Subsection 4.2 (Power-series extensions) | `Papers/arxiv-2102.09752/PowerSeriesExtensions.lean` | Formal power series modules `FormalPowerSeries`, Leibniz algebra `PowerSeriesLeibniz`, bimodule `powerSeriesBimodule`, `2`-cocycle `powerSeriesCocycle`, and Neumann-series automorphisms `powerSeriesLinearEquiv`. |
| Subsection 4.2 (Formal deformations: Definitions 4.6, 4.9, 4.10, Remark 4.7, Proposition 4.8, Theorem 4.11) | `Papers/arxiv-2102.09752/FormalDeformation.lean` | `IsFormalDeformation`, `isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries`, induced formal bracket deformation (`formalDeformationBracketCoeff_leibniz`), `operatorD1_eq_zero_of_isFormalDeformation`, `FormalDeformationsEquivalent`, and `mkOperatorHL1_eq_of_formalDeformationsEquivalent`. |
| Subsection 4.2 (Rigidity: Definition 4.12, Theorem 4.13) | `Papers/arxiv-2102.09752/Rigidity.lean` | `undeformedSeq`, `IsRigidTwistedRotaBaxterOp`, `isRigidTwistedRotaBaxterOp_of_cocycle_subset_nijenhuis`, and `rigidWitness_isRigid_complex`. |
| Section 5 (NS-Leibniz algebras) | `Papers/arxiv-2102.09752/NSLeibniz.lean` | `NSLeibnizRing`, `NSLeibnizAlgebra`, `IsLeibnizDendriform`, subadjacent Leibniz algebra (`SubadjacentLeibniz`), Nijenhuis construction (`NijenhuisNSLeibniz`), twisted Rota–Baxter construction (`TwistedRotaBaxterNS`), `compatibleNSOfLinearEquiv`, `nonempty_compatibleNSLeibniz_iff`, and `cyclicShearNS_complex_benchmark`. |
