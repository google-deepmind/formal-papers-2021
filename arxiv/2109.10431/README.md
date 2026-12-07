# Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing Values (`arXiv:2109.10431v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, proofs, MIA decision tree model, and Mixed Integer Linear Programming (MILP) formulation from Haewon Jeong, Hao Wang, and Flavio P. Calmon, *"Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing Values"* (`arXiv:2109.10431v2`).

## Formalization Notes

**Paper**: Haewon Jeong, Hao Wang, and Flavio P. Calmon, *"Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing Values"*, `arXiv:2109.10431v2` (2021), https://arxiv.org/abs/2109.10431.

The notes below record three typographical and statement discrepancies encountered in the compiled LaTeX source of `arXiv:2109.10431v2`, together with their compiling Lean 4 counterexamples and amended formulations under standard Lean axioms.

---

### 1. Typographical `=` in Inline Definition of 0-1 Loss (`main.tex`, line 381)

- **Compiled location**: Section 2 (`main.tex`, line 381).
- **Statement in `arXiv:2109.10431v2`**: The inline prose introduces 0-1 classification loss as $\ell_{0\text{-}1}(\hat{y}, y) = \mathbb{I}[\hat{y} = y]$, whereas Appendix A.3 (`Proofs.tex`, line 127), Appendix A.4 (`Proofs.tex`, lines 134–141), and Appendix B (`optimization.tex`, lines 44–47, `\eqref{eq:ft_loss}`) evaluate $\ell_{0\text{-}1}$ as standard misclassification loss $\mathbf{1}[\hat{y} \neq y]$.
- **Counterexample**: `Papers.arxiv_2109_10431.literal_eq_indicator_refutes_appendix_a4` (`Papers/arxiv_2109_10431/TaskAgnosticImputation.lean`) verifies that under the literal equality indicator $\tilde{\ell}(\hat{y}, y) = \mathbf{1}[\hat{y} = y]$, the threshold classifier $h(x_1, x_2) = \mathbf{1}[x_1 \ge 1] \in \mathcal{H}_1$ achieves $\mathsf{Disc}(h \circ f_{\mathrm{imp}}) = 0$ and $L(h \circ f_{\mathrm{imp}}) = 0$ for every valid imputation $f_{\mathrm{imp}}$ on the Appendix A.4 distribution, contradicting the Appendix A.4 claim that the fairness-constrained minimum risk over $\mathcal{H}_1$ equals $1.0$.
- **Formalized statement**: `Papers.arxiv_2109_10431.zeroOneLoss` (`Papers/arxiv_2109_10431/Framework.lean`) defines $\ell_{0\text{-}1}(\hat{y}, y) = \mathbf{1}[\hat{y} \neq y]$, under which Theorem 2 tightness (`thm2_tightness`) and Theorem 3 (`isLeast_fair_popRisk_thresholdClass1`, `thm3_no_universal_conformal_imputation`) hold as stated.

---

### 2. Omitted Upper Bound in Logical OR Linearization (`optimization.tex`, line 110, `\eqref{eq:branch_const6}`)

- **Compiled location**: Appendix B, Program 1 (`optimization.tex`, line 110, `\eqref{eq:branch_const6}`).
- **Statement in `arXiv:2109.10431v2`**: Line 31 of `optimization.tex` specifies the logical relation $w_{i, v} = w_{i, v}^{(1)} \lor w_{i, v}^{(2)}$ for left-branch routing at node $v$. In Program 1, `\eqref{eq:branch_const6}` imposes only the two lower bounds $w_{i, v} \ge w_{i, v}^{(1)}$ and $w_{i, v} \ge w_{i, v}^{(2)}$, omitting the upper bound $w_{i, v} \le w_{i, v}^{(1)} + w_{i, v}^{(2)}$.
- **Counterexample**: `Papers.arxiv_2109_10431.verbatim_branch_const6_allows_spurious_left` (`Papers/arxiv_2109_10431/MIPFormulation.lean`) constructs a balanced 2-sample observed dataset (`spuriousLeftDataset`) and an assignment (`spuriousLeftAssignment`) satisfying the entire `VerbatimProgram1Constraints` system in which $x_{0, 0} = 5 > 0 = q_0$ and $w_{0, 0}^{(1)} = w_{0, 0}^{(2)} = 0$, yet $w_{0, 0} = 1$ and $z_{0, 1} = 1$ route sample $0$ to the left leaf while the extracted MIA decision tree routes sample $0$ to the right leaf (`routedLeaf = 2`).
- **Formalized statement**: `Papers.arxiv_2109_10431.RepairedBranchOrConstraint` (`Papers/arxiv_2109_10431/MIPFormulation.lean`) adjoins $w_{i, v} \le w_{i, v}^{(1)} + w_{i, v}^{(2)}$, under which `Papers.arxiv_2109_10431.repaired_mip_routing_eq` (`Papers/arxiv_2109_10431/MIPCorrectness.lean`) proves exact equivalence between $w_{i, v}, z_{i, \ell}$ and MIA tree routing.

---

### 3. Coefficient and Sign Discrepancies in Majority-Rule Leaf Constraints (`optimization.tex`, lines 112–113, `\eqref{eq:leaf_const1}`–`\eqref{eq:leaf_const2}`)

- **Compiled location**: Appendix B, Program 1 (`optimization.tex`, lines 112–113, `\eqref{eq:leaf_const1}`–`\eqref{eq:leaf_const2}`).
- **Statement in `arXiv:2109.10431v2`**: Lines 36–41 of `optimization.tex` define the leaf prediction $u_\ell \in \{0, 1\}$ by majority vote, $u_\ell = 1 \iff \sum_{i \in [n]} y_i z_{i, \ell} \ge \sum_{i \in [n]} (1 - y_i) z_{i, \ell}$, equivalently $\sum_{i \in [n]} (2 y_i - 1) z_{i, \ell} \ge 0$. In Program 1, `\eqref{eq:leaf_const1}`–`\eqref{eq:leaf_const2}` write $\sum_{i \in [n]} 2(y_i - 1) z_{i, \ell}$ on the left-hand side and $+M(1 - u_\ell) - \varepsilon(1 - u_\ell)$ on the right-hand side of `\eqref{eq:leaf_const2}`:
  $$\sum_{i \in [n]} 2(y_i - 1) z_{i, \ell} \le M u_\ell - \varepsilon(1 - u_\ell), \qquad \sum_{i \in [n]} 2(y_i - 1) z_{i, \ell} \ge M(1 - u_\ell) - \varepsilon(1 - u_\ell).$$
- **Counterexample**: `Papers.arxiv_2109_10431.verbatim_program1_infeasible_of_neg_sample` and `Papers.arxiv_2109_10431.verbatim_leaf_const_infeasible` (`Papers/arxiv_2109_10431/MIPFormulation.lean`) prove that on any dataset containing at least one sample with $y_{i_0} = 0$ (and concretely on `balancedFourPointDataset`, where both sensitive groups and all four $(s, y) \in \{0, 1\}^2$ cells are nonempty), for every tree depth, every $M > 0$, and every $\varepsilon \in \mathbb{R}$, no assignment satisfies `VerbatimProgram1Constraints`. Routing sample $i_0$ to its unique leaf $\ell_0$ gives $\sum_i 2(y_i - 1) z_{i, \ell_0} \le -2$, which contradicts `\eqref{eq:leaf_const2}` when $u_{\ell_0} = 1$ ($-2 \ge 0$) and contradicts $M - \varepsilon \le \sum_i 2(y_i - 1) z_{i, \ell_0} \le -\varepsilon$ when $u_{\ell_0} = 0$ because $M > 0$.
- **Formalized statement**: `Papers.arxiv_2109_10431.RepairedMajorityConstraints` (`Papers/arxiv_2109_10431/MIPFormulation.lean`) replaces $2(y_i - 1)$ with $2 y_i - 1$ and replaces the lower bound in `\eqref{eq:leaf_const2}` with $-M(1 - u_\ell)$:
  $$-M(1 - u_\ell) \le \sum_{i \in [n]} (2 y_i - 1) z_{i, \ell} \le M u_\ell - \varepsilon(1 - u_\ell),$$
  under which `Papers.arxiv_2109_10431.repaired_mip_majority_rule` (`Papers/arxiv_2109_10431/MIPCorrectness.lean`) and `Papers.arxiv_2109_10431.exists_mipAssignment_of_miaTree` (`Papers/arxiv_2109_10431/MIPCompleteness.lean`) establish exact majority-vote soundness and completeness.

## Source & Attribution

- **Title**: *Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing Values*
- **Author(s)**: Haewon Jeong, Hao Wang, Flavio P. Calmon
- **Copyright**: Copyright © 2021 Haewon Jeong, Hao Wang, Flavio P. Calmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10431 (`arXiv:2109.10431v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations live inside `namespace Papers.arxiv_2109_10431` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or open-conjecture hypotheses.
- Every formalizable mathematical definition, lemma, theorem, remark corollary, proof, worked example (Figure 1), and optimization program in Sections 2–4, Appendix A (`Proofs.tex`), and Appendix B (`optimization.tex`) of `arXiv:2109.10431v2` is formalized on canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.Measure`, `ProbabilityTheory.cond`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.CondIndepFun`, `ProbabilityTheory.variance`, `ProbabilityTheory.probTvDist`, and `BinaryDecisionTree.QueryDecisionTree`).
- Three typographical/statement discrepancies in `arXiv:2109.10431v2` (the inline `=` for `\neq` in $\ell_{0\text{-}1}$ at `main.tex:381`, the omitted upper bound in `\eqref{eq:branch_const6}` at `optimization.tex:110`, and the coefficient/sign typos in `\eqref{eq:leaf_const1}`–`\eqref{eq:leaf_const2}` at `optimization.tex:112–113`) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.
- Section 5 (`main.tex`, lines 618–668) and Appendix C (`experiment.tex`) report empirical benchmark evaluations and hyperparameter tables on COMPAS, Adult, and HSLS and contain no additional mathematical statements.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2109_10431/Framework.lean` | Section 2, Section 3.1 (Def. 1), Section 3.3 (Def. 2) | `zeroOneLoss`, `sqLoss`, `popRisk`, `empRisk`, `groupRisk`, `discRisk`, `observeFeature`, `IsMCAR`, `IsMAR`, `isMAR_iff_condIndepFun`, `IsMNAR`, `IsGroupMCAR`, `IsGroupMAR`, `IsValidImputation`, `groupImpRisk`, `impDiscRisk`, `IsConformalImputation`, `isConformalImputation_iff_of_isLeast` |
| `Papers/arxiv_2109_10431/MissingPatterns.lean` | Section 2, Lemma 1 & Appendix A.1 | `exists_groupMCAR_not_popMCAR`, `exists_popMCAR_not_groupMCAR`, `lemma1_missing_pattern` |
| `Papers/arxiv_2109_10431/BiasedImputation.lean` | Section 3.1, Theorem 1, Remark 1 & Appendix A.2 | `pMs`, `groupMean`, `groupVar`, `optImpConst`, `optMeanImp`, `groupwiseMeanImp`, `optMeanImp_le_all_valid`, `eq_optMeanImp_iff_of_isValid`, `thm1_dec_disc_imp`, `thm1_dec_disc_imp_of_minimizer`, `impDiscRisk_optMeanImp_eq_zero_of_balanced_equal_var`, `impDiscRisk_groupwiseMeanImp_eq_abs_var_sub`, `exists_nondegenerate_thm1_witness` |
| `Papers/arxiv_2109_10431/ImputationMismatch.lean` | Section 3.2, Theorem 2 & Appendix A.3 | `abs_integral_sub_integral_le_mul_probTvDist_of_nonneg`, `imputedGroupLaw`, `groupMissingProb`, `groupRisk_observeFeature_decomp`, `groupRisk_observeFeature_eq_of_indep`, `thm2_disc_dif_imp`, `thm2_tightness` |
| `Papers/arxiv_2109_10431/TaskAgnosticImputation.lean` | Section 3.3, Theorem 3 & Appendix A.4 | `thresholdClass1`, `thresholdClass2`, `witnessImp`, `isLeast_fair_popRisk_thresholdClass1`, `not_isConformalImputation_thresholdClass1`, `isConformalImputation_witnessImp_thresholdClass2`, `literal_eq_indicator_refutes_appendix_a4`, `thm3_no_universal_conformal_imputation` |
| `Papers/arxiv_2109_10431/FairMIPTree.lean` | Section 4, Figure 1 & `\eqref{eq:objective}` | `IsOneHotVec`, `oneHotFeature`, `MIATree`, `MIATree.toQueryDecisionTree`, `MIATree.routedLeaf_eq_iff_subLeaves`, `FairMIPForest`, `FairMIPForest.predictForest`, `IncompleteDataset`, `FairnessMetric`, `empZeroOneLoss`, `empFairnessReg`, `fairMIPObjective`, `fig1Tree`, `fig1Tree_routedLeaf`, `fig1Tree_predict` |
| `Papers/arxiv_2109_10431/MIPFormulation.lean` | Appendix B (`optimization.tex`), Program 1 | `Dataset`, `MIPAssignment`, `VerbatimProgram1Constraints`, `RepairedCoreConstraints`, `RepairedProgram1Constraints`, `FprFairnessConstraints`, `FnrFairnessConstraints`, `EqualizedOddsConstraints`, `ExactMetricFairnessConstraints`, `verbatim_branch_const6_allows_spurious_left`, `verbatim_program1_infeasible_of_neg_sample`, `verbatim_leaf_const_infeasible`, `exists_repaired_program1_feasible` |
| `Papers/arxiv_2109_10431/MIPCorrectness.lean` | Appendix B (`optimization.tex`), Soundness | `repaired_mip_routing_eq`, `repaired_mip_majority_rule`, `MIATree.IsMajorityLabeled`, `toMIATree_isMajorityLabeled`, `repaired_mip_leaf_loss_eq`, `repaired_mip_total_loss_eq`, `HasPosMetricDenoms`, `repaired_mip_loss_and_fairness_bounds`, `repaired_mip_fairness_eps_bound` |
| `Papers/arxiv_2109_10431/MIPCompleteness.lean` | Appendix B (`optimization.tex`), Completeness | `AccuracyFairnessConstraints.mono_eps`, `mipAssignmentOfMIATree`, `toMIATree_mipAssignmentOfMIATree`, `exists_mipAssignment_of_miaTree`, `exists_nondegenerate_mia_completeness_witness` |
