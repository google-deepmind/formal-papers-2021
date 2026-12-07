# Approximating Convex Bodies Using Multiobjective Optimization (`arXiv:2103.06613v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Andreas Löhne, Fangyuan Zhao, and
Lizhen Shao, *On the approximation error for approximating convex bodies using multiobjective
optimization* (`arXiv:2103.06613v2`, *Applied Set-Valued Analysis and Optimization*, 3 (2021),
341–354, `doi:10.23952/asvao.3.2021.3.08`).

## Formalization Notes

None.

All formalizable definitions, propositions, lemmas, theorems, algorithm specifications, and tightness examples in `main.tex` (`arXiv:2103.06613v2`) hold verbatim under the paper's standing assumptions and are formalized without modification or extra axioms.

Notes on standing assumptions (`arXiv:2103.06613v2`):
- In Section 1 (`main.tex:163`), $Y \subseteq \mathbb{R}^q$ is a convex body in positive ambient dimension $q \ge 1$ (so $\sqrt{q^2 + q - 1}$ is well-defined and real); this standing hypothesis $1 \le q$ is made explicit in `ex_p1`, `prop_primaldis`, `hausdorffDist_dual_cpp`, and `exam_dual`.
- In Theorem `` (`main.tex:265`), the exposed faces of $\mathcal{P}$ and $\mathcal{D}$ are taken to be nonempty, matching standard convention in convex vector optimization so that $\Psi(\emptyset) = \mathcal{P}$ and $\Psi^{-1}(\emptyset) = \mathcal{D}$ are excluded when $\mathcal{P}$ has interior points or $\mathcal{D}$ is unbounded below in $-K$.

## Source & Attribution

- **Title**: *On the approximation error for approximating convex bodies using multiobjective
  optimization*
- **Author(s)**: Andreas Löhne, Fangyuan Zhao, Lizhen Shao
- **Copyright**: Copyright © 2021 Andreas Löhne, Fangyuan Zhao, Lizhen Shao (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2103.06613> (`arXiv:2103.06613v2`); published in *Applied
  Set-Valued Analysis and Optimization*, 3 (2021), 341–354, DOI:
  [`10.23952/asvao.3.2021.3.08`](https://doi.org/10.23952/asvao.3.2021.3.08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2103_06613/`, `README.md`,
  `## Formalization Notes`, and `Papers/arxiv_2103_06613.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating all definitions, geometric duality relations, primal and
  dual Benson-type algorithm transition semantics, Hausdorff approximation error bounds, and
  dimensional tightness constructions into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2103_06613.lean`](Papers/arxiv_2103_06613/)
  (`'Papers.arxiv_2103_06613'`, all declarations in `namespace Papers.arxiv_2103_06613`).
- Every formalizable definition, proposition, lemma, theorem, algorithm specification, and
  tightness example in `main.tex` is proved under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`PolyhedralCalc.lean`](Papers/arxiv_2103_06613/PolyhedralCalc.lean) | Section 2 (``, `lemma:dis`) | `allOnes`, `nonnegOrthant`, `dropLast`, `liftToZeroSum`, `zeroSumHyperplane`, `dualWeight`, `coupling`, `hausdorffDist_le_of_add_subset`, `polyhedron_eq_convexHull_extremePoints_add_recessionCone`, `setOf_forall_coupling_nonneg_eq_convexHull_add_nonnegOrthant` |
| [`ProblemSetup.lean`](Papers/arxiv_2103_06613/ProblemSetup.lean) | Sections 1–2 (`CPP`, `MOCP`, `prop:MOCP`, `prop:appY`, `dual_MOCP`, `P1`/`D1`/`P2`/`D2`) | `IsExtendedConvex`, `cppFeasible`, `cppImage`, `isConvexBody_cppImage`, `mocpLift`, `upperImage`, `mocpUpperImage`, `prop_mocp`, `prop_appY_outer`, `prop_appY_inner`, `dualObj`, `mocpLowerImage`, `weak_duality_upperImage_lowerImage`, `dualityMap`, `invDualityMap`, `weakDuality_P1_D1`, `weakDuality_P2_D2` |
| [`GeometricDuality.lean`](Papers/arxiv_2103_06613/GeometricDuality.lean) | Section 2 (`thm:duality`, Heyde 2013) | `IsWeaklyMinimalExposedFace`, `isWeaklyMinimalExposedFace_iff_weaklyMinimal`, `IsKMaximalExposedFace`, `dualityMap_mem_weaklyMinimalExposedFace`, `invDualityMap_mem_kMaximalExposedFace`, `invDualityMap_dualityMap`, `dualityMap_invDualityMap`, `dualityMap_subset_iff_superset`, `thm_duality` |
| [`PrimalAlgorithm.lean`](Papers/arxiv_2103_06613/PrimalAlgorithm.lean) | Section 3 (`alg:primal`, `remark_primal`, `prop:pouter`, `ex_p1`, `prop:primaldis`) | `PrimalStep`, `IsPrimalBensonResult`, `upperImage_subset_of_isPrimalBensonResult`, `remark_primal`, `prop_pouter`, `ex_p1`, `prop_primaldis` |
| [`PrimalExample.lean`](Papers/arxiv_2103_06613/PrimalExample.lean) | Section 3 (`ex:p`, Figure `fig:p`) | `lastIdx`, `primalExConstraints`, `isConvexBody_primalExConstraints`, `cppFeasible_primalExConstraints_eq_convexHull`, `mocpUpperImage_primalExConstraints_eq`, `primalExOuter`, `isPrimalBensonResult_primalEx`, `dropLast_primalExOuter_inter_zeroSumHyperplane`, `hausdorffDist_primalEx`, `ex_p` |
| [`DualAlgorithm.lean`](Papers/arxiv_2103_06613/DualAlgorithm.lean) | Section 4 (`alg:dual`, `prop:dual`, `prop:douter`, `prop:dual2`, `Huas:dual`) | `initialDualOuter`, `mem_initialDualOuter_iff`, `DualStep`, `IsDualBensonResult`, `lowerImage_subset_dualOuter_of_isDualBensonResult`, `dualOuter_sub_single_last_subset_lowerImage`, `prop_dual`, `pInner_subset_upperImage`, `prop_douter`, `prop_dual2`, `hausdorffDist_dual_cpp` |
| [`DualExamples.lean`](Papers/arxiv_2103_06613/DualExamples.lean) | Section 4 (unnumbered `MOCP` example `L578-603`, `exam:dual`, Figure `fig_d`) | `dualExVec`, `dualExExtra`, `dualTightnessExample`, `dualTightnessExample_shifted`, `cppDualExConstraint`, `exam_dual` |

## Standing Dimension Assumptions

- The convex projection results (`ex_p1`, `prop_primaldis`, `hausdorffDist_dual_cpp`, `exam_dual`) carry the paper's standing hypothesis $1 \le q$ for the ambient dimension of the convex body $Y \subseteq \mathbb{R}^q$, and `ex_p` carries $2 \le q$ as stated in the paper.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_06613'
lake exe axioms --module 'Papers.arxiv_2103_06613'
```
