# Robust Explanations for Private Support Vector Machines (`arXiv:2102.03785v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, propositions, algorithms,
and proofs in *"Robust Explanations for Private Support Vector Machines"* by Rami Mochaourab,
Sugandh Sinha, Stanley Greenstein, and Panagiotis Papapetrou (`arXiv:2102.03785v2`).

## Formalization Notes

The notes below record mathematical discrepancies and explicit boundary/regularity guards
identified in the compiled LaTeX source `paper.tex` of Rami Mochaourab, Sugandh Sinha, Stanley
Greenstein, and Panagiotis Papapetrou, *"Robust Explanations for Private Support Vector Machines"*
(`arXiv:2102.03785v2`), together with the public standard-Lean-axioms counterexamples in
`Papers/arxiv_2102_03785/Counterexamples.lean` and the adjusted formulations formalized in
`Papers/arxiv_2102_03785/Counterfactual.lean` and `Papers/arxiv_2102_03785/Bisection.lean`.

### 1. Coordinatewise i.i.d. Laplace (Eq. (9)) vs. Multivariate Laplace (Eq. (13))

- **Location**: Section 3.1, Eq. (13) (`paper.tex:240-244`, `arXiv:2102.03785v2`).
- **Source statement**: Starting from $\boldsymbol{\xi} = \tilde{\boldsymbol{w}} - \boldsymbol{\mu}$
  where $\mu_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Lap}(0, \lambda)$ (Eq. (9)), the text
  asserts that $\boldsymbol{\xi} \sim \mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$
  (Eq. (13)), where $\mathrm{mvLap}(\boldsymbol{l}, \boldsymbol{\Sigma})$ is the elliptically
  symmetric multivariate Laplace distribution with mean $\boldsymbol{l}$ and covariance matrix
  $\boldsymbol{\Sigma}$ (Kotz, Kozubowski, and Podgórski 2001, Chapter 5).
- **Note**: The two distributions have the same mean $\tilde{\boldsymbol{w}}$ and the same
  covariance matrix $2\lambda^2 \boldsymbol{I}$, and coincide identically in dimension $F = 1$
  (`Papers.arxiv_2102_03785.mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one`). However,
  for $F \ge 2$ and every $\lambda > 0$, the product of independent 1D Laplace distributions has
  characteristic function $\prod_{j=1}^F \frac{\exp(i \tilde{w}_j t_j)}{1 + \lambda^2 t_j^2}$,
  which is not radially symmetric in $\|\boldsymbol{t}\|$ (its level sets are $\ell_1$-like rather
  than elliptical), whereas $\mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$
  has characteristic function
  $\frac{\exp(i \tilde{\boldsymbol{w}}^\top \boldsymbol{t})}{1 + \lambda^2 \|\boldsymbol{t}\|^2}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2102_03785.not_isEllipticallySymmetric_laplaceEuclideanMeasure_fin_two`: for
    any $\tilde{\boldsymbol{w}} \in \mathbb{R}^2$ and $\lambda > 0$,
    `InformationTheory.laplaceEuclideanMeasure wTilde lam` is not elliptically symmetric.
  - `Papers.arxiv_2102_03785.laplaceEuclideanMeasure_ne_mvLaplaceIsoMeasure_fin_two`: for any
    $\tilde{\boldsymbol{w}} \in \mathbb{R}^2$ and $\lambda > 0$,
    `InformationTheory.laplaceEuclideanMeasure wTilde lam ≠ mvLaplaceIsoMeasure wTilde lam`.
- **Treatment in the formalization**: Following the paper's subsequent Section 3.1 analysis
  (which explicitly invokes the elliptical symmetry of $\mathrm{mvLap}(\tilde{\boldsymbol{w}},
  2\lambda^2 \boldsymbol{I})$ in `paper.tex:265`), `Counterfactual.lean` models $\boldsymbol{\xi}$
  directly by `Papers.arxiv_2102_03785.mvLaplaceIsoMeasure` built on the canonical
  `ProbabilityTheory.multivariateAsymmetricLaplaceMeasure` carrier with exact mean
  $\tilde{\boldsymbol{w}}$ and exact covariance matrix $2\lambda^2 \boldsymbol{I}$.

### 2. Spurious $\sqrt{2}$ Factor and $p = 1$ Endpoint in Proposition 1 (Eqs. (16)–(19))

- **Location**: Section 3.1, Proposition 1, Eqs. (15)–(16) (`paper.tex:250-264`), and downstream
  Eqs. (17)–(19) (`paper.tex:274-290`, `arXiv:2102.03785v2`).
- **Source statement**: For $\boldsymbol{\xi} \sim \mathrm{mvLap}(\tilde{\boldsymbol{w}},
  2\lambda^2 \boldsymbol{I})$ and $p \in [1/2, 1]$, Proposition 1 claims that the chance-constrained
  problem (15) with constraint $\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0] \ge p$ is
  equivalent to problem (16) with deterministic constraint
  $y' \phi(\boldsymbol{x})^\top \tilde{\boldsymbol{w}} -
  \lambda \sqrt{2} \ln(2(1-p)) \|\phi(\boldsymbol{x})\| \le 0$.
- **Note**:
  1. **Endpoint $p = 1$**: At $p = 1$, $\ln(2(1-p)) = \ln 0$ is undefined; moreover, for any
     $\lambda > 0$, $y' \in \{-1, 1\}$, and $\phi(\boldsymbol{x}) \ne 0$, the half-space
     probability $\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0]$ is strictly less than
     $1$ (`Papers.arxiv_2102_03785.not_isRobustProbFeasible_one_of_ne_zero`).
  2. **Spurious $\sqrt{2}$ factor**: Under
     $\boldsymbol{\xi} \sim \mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$
     (exact covariance $2\lambda^2 \boldsymbol{I}$,
     `Papers.arxiv_2102_03785.covMatrix_mvLaplaceIsoMeasure`), every 1D linear projection
     $\langle \boldsymbol{v}, \boldsymbol{\xi} \rangle$ has 1D Laplace law
     $\mathrm{Lap}(\langle \boldsymbol{v}, \tilde{\boldsymbol{w}} \rangle,
     \lambda \|\boldsymbol{v}\|)$ with scale parameter $b = \lambda \|\boldsymbol{v}\|$ and
     variance $2 b^2 = 2\lambda^2 \|\boldsymbol{v}\|^2$
     (`Papers.arxiv_2102_03785.map_inner_mvLaplaceIsoMeasure`). For $Y \sim \mathrm{Lap}(m, b)$
     and $p \in [1/2, 1)$, $\Pr[Y \le 0] \ge p \iff m - b \ln(2(1-p)) \le 0$
     (`Papers.arxiv_2102_03785.laplaceMeasure_Iic_zero_ge_iff`). Substituting
     $b = \lambda \|\phi(\boldsymbol{x})\|$ gives the exact deterministic equivalent without
     $\sqrt{2}$. The paper's extra $\sqrt{2}$ appears to arise from combining the standard
     deviation $\sqrt{\boldsymbol{a}^\top (2\lambda^2 \boldsymbol{I})\boldsymbol{a}} =
     \lambda \sqrt{2}\|\boldsymbol{a}\|$ with the unstandardized $\mathrm{Lap}(0, 1)$ quantile
     $-\ln(2(1-p))$ (which has variance $2$, rather than unit variance).
- **Formal counterexamples**:
  - `Papers.arxiv_2102_03785.counterexample_prop1_literal_constraint_fin_one`: in $L = F = 1$
    with $\phi = \mathrm{id}$, $\tilde{w} = 4/5$, $\lambda = 1$, $p = 3/4$, $y' = 1$, and
    $x = -1$ (where Eq. (9) and Eq. (13) coincide identically), the chance constraint Eq. (15b)
    holds, whereas the literal Eq. (16b) inequality with $\lambda\sqrt{2}$ fails strictly.
  - `Papers.arxiv_2102_03785.counterexample_prop1_literal_optimization_fin_two`: in $L = F = 2$
    with linear SVM $\phi = \mathrm{id}$, convex Euclidean distance
    $d(\boldsymbol{x}, \boldsymbol{x}') = \|\boldsymbol{x} - \boldsymbol{x}'\|$,
    $\tilde{\boldsymbol{w}} = (9/10, 0)$, $\boldsymbol{x}' = (1/10, 1)$ with
    $y' = h(\boldsymbol{x}', \tilde{\boldsymbol{w}}) = 1$, $\lambda = 1$, and $p = 3/4$,
    $\boldsymbol{x}^* = \boldsymbol{0}$ is the unique optimal solution of the literal Eq. (16)
    minimization problem, yet fails to be optimal for the chance-constrained problem Eq. (15)
    (witnessed by $\boldsymbol{x}_1 = (-1/4, 1/8)$).
- **Formalization**: Restricting to $p \in [1/2, 1)$ and replacing $\lambda \sqrt{2}$ by $\lambda$
  yields the exact equivalence
  $$\Pr[y' f_\phi(\boldsymbol{x}, \boldsymbol{\xi}) \le 0] \ge p
    \iff y' \phi(\boldsymbol{x})^\top \tilde{\boldsymbol{w}} -
    \lambda \ln(2(1-p)) \|\phi(\boldsymbol{x})\| \le 0$$
  (`Papers.arxiv_2102_03785.isRobustProbFeasible_iff_robustConstraintFun_nonpos`,
  `Papers.arxiv_2102_03785.isRobustCounterfactualExplanation_iff`), and all downstream results
  — the linear SVM SOCP reformulation Eq. (17) (`linearRobustConstraint_iff_norm_le`,
  `linearRobustConstraint_iff_mem_secondOrderCone`), boundary roots Eq. (18)
  (`IsRobustBoundaryRoot`, `isRobustProbFeasible_of_isRoot`), prototype confidence Eq. (19)
  (`IsConfidentPrototype`, `robustConstraintFun_nonpos_iff_isConfidentPrototype`), and Algorithm 1
  bisection guarantees (`Bisection.lean`) — are proved for this sharp amended form. Moreover,
  `Papers.arxiv_2102_03785.isRobustProbFeasible_of_paperLiteralRobustConstraintFun_nonpos`
  proves that the paper's literal Eq. (16b) inequality remains a sound (strictly more conservative)
  sufficient condition for the chance constraint Eq. (15b).

### 3. Decision-Boundary Tie-Breaking in Eq. (12b) (Section 3)

- **Location**: Section 3 remark following Definition 1 (`paper.tex:233`, Eq. (12b),
  `arXiv:2102.03785v2`).
- **Source statement**: The remark states that for binary classification, the counterfactual
  constraint $y' f_\phi(\boldsymbol{x}, \boldsymbol{w}) \le 0$ (Eq. (12b)) is equivalent to
  $h_\phi(\boldsymbol{x}, \boldsymbol{w}) \ne y'$.
- **Note**: Under the paper's sign convention in Eq. (4) ($\mathrm{sign}[a] = 1$ for $a \ge 0$
  and $-1$ for $a < 0$), if $f_\phi(\boldsymbol{x}, \boldsymbol{w}) = 0$ and $y' = 1$, then
  $y' f_\phi(\boldsymbol{x}, \boldsymbol{w}) = 0 \le 0$ holds whereas
  $h_\phi(\boldsymbol{x}, \boldsymbol{w}) = \mathrm{sign}[0] = 1 = y'$, so the converse
  implication fails on the decision boundary.
- **Formalization**: `Counterfactual.lean` proves the unconditional one-way implication
  $h_\phi(\boldsymbol{x}, \boldsymbol{w}) \ne y' \implies y' f_\phi(\boldsymbol{x}, \boldsymbol{w}) \le 0$
  (`Papers.arxiv_2102_03785.mem_counterfactualFeasibleSet_of_svmClassify_ne`) and the exact
  equivalence off the decision boundary under the explicit guard `svmScore φ x w ≠ 0`
  (`Papers.arxiv_2102_03785.mem_counterfactualFeasibleSet_iff_svmClassify_ne`).

### 4. Regularity and Feasibility Guards for Algorithm 1 (Section 3.1)

- **Location**: Section 3.1, Eqs. (18)–(19) and Algorithm 1 (`paper.tex:281-315`,
  `arXiv:2102.03785v2`).
- **Note**: To apply the Intermediate Value Theorem and maintain the strict sign-bracketing
  invariant of bisection, `Bisection.lean` makes explicit the regularity and boundary assumptions
  that are implicit in the text:
  - continuity of the feature map (`Continuous φ`) for `continuous_robustConstraintFun` and root
    existence near the bisection midpoint (`exists_root_near_bisectionMidpoint`);
  - strict same-class margin $0 < y' f_\phi(\boldsymbol{x}', \tilde{\boldsymbol{w}})$ for
    $g(\boldsymbol{x}') > 0$ (`robustConstraintFun_pos_of_sameClass`) and strict prototype
    inequality $g(\boldsymbol{z}_{-y'}) < 0$ (`IsStrictConfidentPrototype`,
    `robustConstraintFun_neg_iff_isStrictConfidentPrototype`) to preserve
    `bisectionIter_sign_invariant`;
  - probabilistic feasibility of the upper-bound iterate $\boldsymbol{x}^{ub}$
    (`isRobustProbFeasible_bisectionIter_ub`), since Algorithm 1 outputs the final midpoint
    $\boldsymbol{x} = (\boldsymbol{x}^{ub} + \boldsymbol{x}^{lb})/2$, which is within
    $\varepsilon/2$ of a root but need not satisfy $g(\boldsymbol{x}) \le 0$ itself when
    $g(\boldsymbol{x}) > 0$.

## Source & Attribution

- **Title**: *Robust Explanations for Private Support Vector Machines*
- **Author(s)**: Rami Mochaourab, Sugandh Sinha, Stanley Greenstein, Panagiotis Papapetrou
- **Copyright**: Copyright © 2021 Rami Mochaourab, Sugandh Sinha, Stanley Greenstein, Panagiotis Papapetrou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03785 (`arXiv:2102.03785v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical statements in Sections 2 and 3 of `arXiv:2102.03785v2` are formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2102_03785`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Optimization.hingeLoss`, `Optimization.svmScore`, `Optimization.svmPrimalObj`,
`InformationTheory.IsDifferentiallyPrivate`, `InformationTheory.laplaceEuclideanMeasure`,
`ProbabilityTheory.multivariateAsymmetricLaplaceMeasure`, `ProbabilityTheory.IsEllipticallySymmetric`,
and `ProperCone.secondOrderCone`).

Two minor source discrepancies in `paper.tex` (`arXiv:2102.03785v2`) are documented in
`## Formalization Notes` with public counterexamples in
`Papers/arxiv_2102_03785/Counterexamples.lean` and adjusted formulations proved in
`Counterfactual.lean` and `Bisection.lean`:
1. The i.i.d. coordinate Laplace law (Eq. (9)) coincides with the isotropic multivariate Laplace
   law $\mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2\boldsymbol{I})$ (Eq. (13)) for $F = 1$
   (`mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one`), but for $F \ge 2$ and $\lambda > 0$
   it is not elliptically symmetric and differs from Eq. (13)
   (`not_isEllipticallySymmetric_laplaceEuclideanMeasure_fin_two`,
   `laplaceEuclideanMeasure_ne_mvLaplaceIsoMeasure_fin_two`).
2. Under $\mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2\boldsymbol{I})$ with covariance
   matrix $2\lambda^2\boldsymbol{I}$, Proposition 1 (`paper.tex:250-264`, Eq. (16b)) and
   downstream Eqs. (17)–(19) carry a spurious factor of $\sqrt{2}$ and omit the upper restriction
   $p < 1$. Removing $\sqrt{2}$ yields the exact deterministic equivalent for $p \in [1/2, 1)$
   (`isRobustProbFeasible_iff_robustConstraintFun_nonpos`, `isRobustCounterfactualExplanation_iff`),
   while the paper's literal Eq. (16b) constraint remains a conservative sufficient condition
   (`isRobustProbFeasible_of_paperLiteralRobustConstraintFun_nonpos`).

Section 4 (*Experimental Results*) consists of empirical plots and CVXPY experiments on the UCI
Breast Cancer Wisconsin dataset; the analytical properties illustrated in Section 4 (monotonicity
of the robust feasible set in the privacy noise scale $\lambda$ and confidence level $p$,
reduction to the non-robust explanation at $p = 1/2$, and containment of Algorithm 1 explanations
on the line segment between the instance and the selected prototype) are formalized and proved in
`Counterfactual.lean` and `Bisection.lean`.

## Section-to-Module Mapping

| Source Section / Item (`arXiv:2102.03785v2`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2.1: Dataset and SVM Classification (Eq. (1)–(6)) | `Papers/arxiv_2102_03785/Preliminaries.lean` | `IsBinaryLabel`, `hingePart`, `svmScore`, `svmPrimalObj`, `IsPrimalOptimal`, `convexOn_svmPrimalObj`, `half_norm_sub_sq_le_svmPrimalObj_sub`, `existsUnique_isPrimalOptimal`, `svmSign`, `svmClassify`, `svmDualObj`, `svmDualKernelObj`, `IsDualFeasible`, `IsDualOptimal`, `continuous_svmDualObj`, `exists_isDualOptimal`, `svmWeightsOfDual`, `norm_sq_svmWeightsOfDual`, `svmDualObj_le_svmPrimalObj`, `svmDualObj_eq_svmPrimalObj_of_isDualOptimal`, `isPrimalOptimal_svmWeightsOfDual_of_isDualOptimal`, `eq_svmWeightsOfDual_of_isPrimalOptimal_of_isDualOptimal` |
| Section 2.2: Privacy-Preserving Mechanism for SVM (Eq. (7)–(11)) | `Papers/arxiv_2102_03785/Preliminaries.lean` | `SvmDataset`, `IsSvmDifferentiallyPrivate`, `isSvmDifferentiallyPrivate_iff`, `privateSvmMechanism`, `l1_le_sqrt_mul_l2`, `norm_sub_le_of_isPrimalOptimal_adjacent`, `isSvmDifferentiallyPrivate_privateSvm`, `IsUsefulMechanism`, `abs_svmScore_sub_le_of_coord_bound`, `sSup_image_abs_svmScore_sub_le_iff`, `isUsefulMechanism_laplaceEuclideanMeasure` |
| Section 3: Counterfactual Explanation (Definition 1, Eq. (12a)–(12b)) | `Papers/arxiv_2102_03785/Counterfactual.lean` | `counterfactualFeasibleSet`, `IsCounterfactualExplanation`, `mem_counterfactualFeasibleSet_of_svmClassify_ne`, `mem_counterfactualFeasibleSet_iff_svmClassify_ne` |
| Section 3.1: Multivariate Laplace Uncertainty & Amended Proposition 1 (Eq. (13)–(16)) | `Papers/arxiv_2102_03785/Counterfactual.lean` | `mvLaplaceIsoMeasure`, `charFun_mvLaplaceIsoMeasure`, `integral_id_mvLaplaceIsoMeasure`, `covMatrix_mvLaplaceIsoMeasure`, `isSphericallySymmetric_mvLaplaceIsoMeasure_zero`, `isEllipticalWith_mvLaplaceIsoMeasure`, `isEllipticallySymmetric_mvLaplaceIsoMeasure`, `map_inner_mvLaplaceIsoMeasure`, `mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one`, `IsRobustProbFeasible`, `robustConstraintFun`, `paperLiteralRobustConstraintFun`, `robustConstraintFun_le_paperLiteralRobustConstraintFun`, `robustDeterministicFeasibleSet`, `isRobustProbFeasible_iff_robustConstraintFun_nonpos`, `isRobustProbFeasible_of_paperLiteralRobustConstraintFun_nonpos`, `IsRobustCounterfactualExplanation`, `IsDeterministicRobustExplanation`, `isRobustCounterfactualExplanation_iff`, `robustConstraintFun_half`, `robustDeterministicFeasibleSet_half`, `not_isRobustProbFeasible_one_of_ne_zero`, `robustDeterministicFeasibleSet_anti_lam`, `robustDeterministicFeasibleSet_anti_prob` |
| Section 3.1: Repaired Linear SVM SOCP Reformulation (Eq. (17)) | `Papers/arxiv_2102_03785/Counterfactual.lean` | `linearRobustConstraint_iff_norm_le`, `linearRobustConstraint_iff_mem_secondOrderCone`, `convex_robustDeterministicFeasibleSet_id` |
| Formalization notes Counterexamples (Eq. (9) vs. Eq. (13), Literal Proposition 1) | `Papers/arxiv_2102_03785/Counterexamples.lean` | `not_isEllipticallySymmetric_laplaceEuclideanMeasure_fin_two`, `laplaceEuclideanMeasure_ne_mvLaplaceIsoMeasure_fin_two`, `counterexample_prop1_literal_constraint_fin_one`, `counterexample_prop1_literal_optimization_fin_two` |
| Section 3.1: Repaired Prototype Confidence & Algorithm 1 Bisection Method (Eq. (18)–(19), Alg. 1) | `Papers/arxiv_2102_03785/Bisection.lean` | `IsRobustBoundaryRoot`, `isRobustProbFeasible_of_isRoot`, `robustConstraintFun_pos_of_sameClass`, `IsConfidentPrototype`, `IsStrictConfidentPrototype`, `robustConstraintFun_nonpos_iff_isConfidentPrototype`, `robustConstraintFun_neg_iff_isStrictConfidentPrototype`, `bisectionInit`, `bisectionPairMidpoint`, `bisectionStep`, `bisectionIter`, `bisectionMidpoint`, `bisectionIter_sign_invariant`, `isRobustProbFeasible_bisectionIter_ub`, `bisectionIter_mem_segment`, `bisectionMidpoint_mem_segment`, `bisectionStep_norm_sub`, `bisectionIter_norm_sub`, `exists_bisectionIter_norm_sub_le`, `continuous_robustConstraintFun`, `exists_root_near_bisectionMidpoint`, `witness_robust_explanation_fin_two` |
