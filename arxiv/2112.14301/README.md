# On Uniform Ensemble Controllability of Diagonalizable Linear Ensemble Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wei Miao, Gong Cheng, and Jr-Shin Li, *On Uniform Ensemble Controllability of Diagonalizable Linear Ensemble Systems* (`arXiv:2112.14301v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Uniform Ensemble Controllability of Diagonalizable Linear Ensemble Systems*
- **Author(s)**: Wei Miao, Gong Cheng, Jr-Shin Li
- **Copyright**: Copyright © 2021 Wei Miao, Gong Cheng, Jr-Shin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14301 (`arXiv:2112.14301v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, theorems, lemmas, corollaries, illustrative examples, and appendix results of `arXiv:2112.14301v1`, proved unconditionally under standard Lean axioms:

- **Uniform ensemble controllability and piecewise-constant steering**: Continuous-time linear ensemble dynamics $\dot{X}(t, \beta) = A(\beta) X(t, \beta) + B(\beta) u(t)$ on $C(K, \mathbb{R}^n)$ over a compact parameter space $K$, equivalence between uniform ensemble controllability and density of the Krylov reachable span $\mathcal{L} = \mathrm{span}_{\mathbb{R}}\{A^k b_j\}$, norm-invariance of uniform ensemble controllability, and necessity of finite subensemble Kalman controllability (`PaperLib.Optimization.Control.Controllability.PiecewiseConstant`).
- **Nachbin–Prolla Stone–Weierstrass theorem for modules**: Equivalence modulo a continuous-function family, subalgebra modules, seminorm and uniform localizability, Prolla's Stone–Weierstrass theorem for real modules (`Theorem 3.4`), self-adjoint complex-to-real module reduction (`Lemma 3.6`), and the complex module Stone–Weierstrass theorem (`Corollary 3.7`) (`PaperLib.Topology.ContinuousMap.ModuleStoneWeierstrass`).
- **Real Jordan canonical form and unitary complexification**: Two-by-two rotation-dilation blocks, $(r + 2l) \times (r + 2l)$ real Jordan forms, explicit unitary complex diagonalization $P^{-1} A P$, and Horn–Johnson real Jordan similarity (`PaperLib.LinearAlgebra.Matrix.RealJordan`).
- **Main uniform ensemble controllability theorem and applications**: Reduction of uniform ensemble controllability for $A^*$-invariant real Jordan R-ensembles with finite-to-one eigenvalues to finite-dimensional subensemble controllability on every spectral fiber $\gamma^{-1}(\eta)$ (`Theorem 3.8`), the full-row-rank criterion on the ensemble controllability matrix $G(\eta)$, continuous similarity reduction to real Jordan form, all four Section 3 examples (`Examples 3.9–3.12`), and both Appendix results (`Example A.1` and `Lemma A.2` in full $n$-dimensional generality).

## Module Map

| Paper Reference | Formalized Declarations | Lean Module |
|:--- |:--- |:--- |
| Section 2, Definition 2.1 & Eq. (2.1) | `Dynamics.IsUniformlyEnsembleControllable`, `Dynamics.ensembleTrajectory`, `Dynamics.isUniformlyEnsembleControllable_iff_linearEquiv_norm` | `PaperLib.Optimization.Control.Controllability.PiecewiseConstant` |
| Section 2, Eqs. (2.2)–(2.3) | `scalarSeparationMatrix` | `Papers.arxiv_2112_14301.Definitions` |
| Section 2, Eq. (2.4) | `diagonalInducedDrift`, `diagonalInducedInput` | `Papers.arxiv_2112_14301.Definitions` |
| Section 3, Definitions 3.1–3.3 | `ContinuousMap.EquivMod`, `ContinuousMap.equivClassMod`, `ContinuousMap.IsSubalgebraModule`, `ContinuousMap.IsLocalizableBy`, `ContinuousMap.IsNormLocalizableBy` | `PaperLib.Topology.ContinuousMap.ModuleStoneWeierstrass` |
| Section 3, Theorem 3.4, Remark 3.5, Lemma 3.6, Corollary 3.7 | `module_stoneWeierstrass_real`, `complex_module_iff_realPart`, `module_stoneWeierstrass_complex` | `Papers.arxiv_2112_14301.Definitions` |
| Section 3, Eqs. (3.1)–(3.3) | `realJordanDrift`, `realJordanAdjointDrift`, `IsAdjointInvariantReachableSpan`, `complexSpectrumUnion`, `eigenvalueFiber`, `IsFiniteToOneEigenvalues`, `eigenvalueFiberCard`, `ensembleSubDrift`, `ensembleSubInput`, `ensembleControllabilityMatrix`, `isControllable_subensemble_iff_rank_eq` | `Papers.arxiv_2112_14301.Definitions` |
| Section 3, Theorem 3.8 & Rank / Similarity Corollaries | `complexifyEnsembleState`, `flattenComplexState`, `eigenvalueGen`, `selfAdjointSpectralSubalgebra`, `uniformlyEnsembleControllable_iff_forall_isControllable_subensemble`, `uniformlyEnsembleControllable_iff_forall_rank_ensembleControllabilityMatrix`, `uniformlyEnsembleControllable_iff_of_realJordanSimilarity` | `Papers.arxiv_2112_14301.MainTheorem` |
| Section 3, Example 3.9 | `isAdjointInvariantReachableSpan_rr`, `uniformlyEnsembleControllable_rr_iff` | `Papers.arxiv_2112_14301.Examples` |
| Section 3, Example 3.10 | `isAdjointInvariantReachableSpan_purelyImaginary_rc`, `uniformlyEnsembleControllable_purelyImaginary_rc_iff` | `Papers.arxiv_2112_14301.Examples` |
| Section 3, Example 3.11 | `example311Drift`, `example311Input`, `isAdjointInvariantReachableSpan_example311`, `uniformlyEnsembleControllable_example311_iff`, `uniformlyEnsembleControllable_example311_unitInterval` | `Papers.arxiv_2112_14301.Examples` |
| Section 3, Example 3.12 | `example312Drift`, `example312Input`, `example312_star_exp_localizable_and_notMem_closure`, `not_isUniformlyEnsembleControllable_example312` | `Papers.arxiv_2112_14301.Examples` |
| Appendix, Example A.1 | `motivatingExample2Drift`, `motivatingExample2Input`, `complexStateEquiv`, `motivatingExample2ComplexTrajectory_apply`, `motivatingExample2_complex_equiv`, `not_exists_complex_control_range_motivatingExample2`, `not_exists_complex_control_field_motivatingExample2`, `not_exists_complex_control_set_motivatingExample2`, `motivatingExample2_unitInterval_obstruction`, `not_exists_complex_control_set_motivatingExample2_unitInterval` | `Papers.arxiv_2112_14301.Appendix` |
| Appendix, Lemma A.2 & 1D Rank Criterion | `isControllable_subensemble_iff_diagonalInduced`, `isControllable_diagonalInduced_one_iff_rank_eq`, `forall_isControllable_diagonalInduced_one_iff_rank_eq`, `forall_isControllable_subensemble_one_iff_rank_eq` | `Papers.arxiv_2112_14301.Appendix` |

## Formalization Notes

The formalization faithfully captures the mathematical content of the paper while making several implicit conventions explicit and smoothing minor typographical slips in the source preprint:

- **Stone–Weierstrass for modules (Theorem 3.4 and Corollary 3.7)**:
  - *Compact domain `X`*: In `module_stoneWeierstrass_real` and `module_stoneWeierstrass_complex`, the domain `X` is equipped with `[CompactSpace X]`, making explicit the compactness assumption from Definition 3.3 and unifying the paper's `X` and `K` domain notation.
  - *Locally convex codomain `V`*: `module_stoneWeierstrass_real` and `module_stoneWeierstrass_complex` formalize the codomain `V` as a general locally convex topological vector space (`[AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]`, and additionally `[Module ℂ V] [ContinuousSMul ℂ V]` in the complex case) with seminorm localizability `IsLocalizableBy`, matching Theorem 3.4 and Corollary 3.7 directly.
  - *Unital vs. non-unital subalgebras*: `module_stoneWeierstrass_real` and `module_stoneWeierstrass_complex` are stated using unital subalgebra wrappers (`Subalgebra ℝ C(X, ℝ)` and `Subalgebra ℝ C(X, ℂ)`), which is mathematically equivalent for vector subspaces `W` since adjoining constants preserves both `IsSubalgebraModule` and `EquivMod`. In contrast, the proof of Theorem 3.8 (`Papers/arxiv_2112_14301/MainTheorem.lean`) directly uses the non-unital subalgebra `selfAdjointSpectralSubalgebra` (`NonUnitalSubalgebra`) via `PaperLib`'s non-unital variant.
  - *Generality*: `complex_module_iff_realPart` (Lemma 3.6) holds for any topological complex vector space `V` without Hausdorffness on `X` or local convexity on `V`, and `module_stoneWeierstrass_complex` (Corollary 3.7) generalizes `A` and `W` from $\mathbb{C}$-subalgebras and $\mathbb{C}$-subspaces to $\mathbb{R}$-subalgebras and $\mathbb{R}$-submodules.
- **Main uniform ensemble controllability theorem (Theorem 3.8)**:
  - `uniformlyEnsembleControllable_iff_forall_isControllable_subensemble` generalizes the compact parameter set $K \subset \mathbb{R}$ to any compact Hausdorff space `K` and the input index `[1:m]` to any `Fintype m`, under the paper's standing finite-to-one eigenvalue hypothesis `IsFiniteToOneEigenvalues` and $A^*$-invariance hypothesis `IsAdjointInvariantReachableSpan`.
  - In the paper's proof, the coordinate projection from an equivalence class $[(\beta, j)]_{\mathcal{C}}$ to $\gamma^{-1}(\eta)$ is described as a 1-to-1 correspondence, whereas it is in general surjective; the formalization establishes exact fiber matching across all spectral coordinates without assuming injectivity of the projection.
- **Appendix Example A.1 (`Papers/arxiv_2112_14301/Appendix.lean`)**:
  - The C-ensemble non-equivalence is formalized both in the paper's function-space set-equality form $S_1 \neq S_2 \subset C(K, \mathbb{C})$ for any $K \subseteq \mathbb{R}$ with at least two points (`not_exists_complex_control_set_motivatingExample2`), and in pointwise range-set / complex-linear actuation forms (`not_exists_complex_control_range_motivatingExample2` for $0 \in K$ and `not_exists_complex_control_field_motivatingExample2` for $\exists \beta \in K,\, \beta \neq 1$), all instantiated on $K = [0, 1]$ (`not_exists_complex_control_set_motivatingExample2_unitInterval` and `motivatingExample2_unitInterval_obstruction`).
- **Appendix Lemma A.2 (`Papers/arxiv_2112_14301/Appendix.lean`)**:
  - `isControllable_subensemble_iff_diagonalInduced` is proved in full $n$-dimensional generality via a real Popov–Belevitch–Hautus characterization for diagonal matrices (whereas the paper only sketched $n = 2$ under simplifying assumptions).
  - The formalization resolves minor typographical slips in Eqs. (A.3)–(A.4) of the preprint: the stray factor $p$ in $\mathcal{D}_A(\gamma^{-1}(\eta)) Y(t, \eta) p$, the omitted input term $u(t)$ in Eq. (A.4), and writing $C(K, \mathbb{R}^{n\kappa(\eta)})$ and $C(K, \mathbb{R}^N)$ for the finite-dimensional state spaces $\mathbb{R}^{n\kappa(\eta)}$ and $\mathbb{R}^N$.
