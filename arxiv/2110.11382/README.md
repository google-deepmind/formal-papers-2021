# Efficient and Robust Mixed-Integer Optimization Methods for Training Binarized Deep Neural Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, reformulations, algorithmic invariants, and robustness certificates in Jannis Kurtz and Bubacarr Bah, *Efficient and Robust Mixed-Integer Optimization Methods for Training Binarized Deep Neural Networks* (`arXiv:2110.11382v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Strict-Inequality Big-$M$ Boundary Case in Lemma 1 (Equations (5)–(11))

- **Location**: `main_paper.tex`, Section 2.1, Lemma 1, Equations (6) and (8).
- **Statement in source**: Lemma 1 states that for $W^k \in [-1, 1]^{d_k \times d_{k-1}}$ and $\lambda_k \in [-1, 1]$, the binary step activation equations are equivalent to the strict/non-strict Big-$M$ inequalities
  $$W^1 x^i < M_1 u^{i,1} + \mathbf{1}\lambda_1, \qquad W^1 x^i \ge M_1(u^{i,1} - \mathbf{1}) + \mathbf{1}\lambda_1,$$
  $$W^k u^{i,k-1} < M_k u^{i,k} + \mathbf{1}\lambda_k, \qquad W^k u^{i,k-1} \ge M_k(u^{i,k} - \mathbf{1}) + \mathbf{1}\lambda_k,$$
  with constants $M_1 := d_0 r + 1$ and $M_k := d_{k-1} + 1$.
- **Note**: Because the upper-bound inequalities are strict ($<$), when $u^{i,k}_j = 1$ the constraint requires $(w^k_j)^\top h^{k-1} - \lambda_k < M_k$. However, for $W^k \in [-1, 1]^{d_k \times d_{k-1}}$ and $\lambda_k = -1 \in [-1, 1]$, the left-hand side can attain $M_k$:
  - In hidden/output layers ($k \ge 2$), taking $u^{i,k-1} = \mathbf{1}$, $W^k = \mathbf{1}_{d_k \times d_{k-1}}$, and $\lambda_k = -1$ gives $(w^k_j)^\top u^{i,k-1} = d_{k-1} = M_k + \lambda_k$, so $u^{i,k}_j = \sigma^k(d_{k-1}) = 1$, yet $d_{k-1} < d_{k-1}$ fails.
  - In the first layer ($k = 1$), taking $d_0 = 1, r = 1, x^i = (1), W^1 = (1), \lambda_1 = -1$ gives $M_1 = 2$ and $(w^1_1)^\top x^i = 1 = M_1 + \lambda_1$, so $u^{i,1}_1 = 1$, yet $1 < 1$ fails.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2110_11382.lem1_unguarded_bigM_counterexample` in [`Errata.lean`](Papers/arxiv_2110_11382/Errata.lean) constructs an explicit 2-layer classification BDNN ($K = 2$, $d = (1, 1, 2)$, $m = 1$, $r = 1$) satisfying all standing hypotheses of Lemma 1 while violating Equations (6) and (8) for $M_1 = d_0 r + 1$ and $M_2 = d_1 + 1$.
  - `Papers.arxiv_2110_11382.minlp_formulation_equiv` in [`MINLPFormulation.lean`](Papers/arxiv_2110_11382/MINLPFormulation.lean) proves the equivalence over the full closed box $[-1, 1]$ whenever $M_1 > d_0 r + 1$ and $M_k > d_{k-1} + 1$ (e.g., $M_1 = d_0 r + 2$, $M_k = d_{k-1} + 2$).
  - `Papers.arxiv_2110_11382.minlp_formulation_strictBox_equiv` in [`MINLPFormulation.lean`](Papers/arxiv_2110_11382/MINLPFormulation.lean) proves that with the paper's exact constants $M_1 = d_0 r + 1$ and $M_k = d_{k-1} + 1$, equivalence holds by rescaling into the open unit box $(-1, 1)$ via $(\beta_k + 1)^{-1}$.

### 2. General Discrete Multi-Interval Activation Big-$M$ Formulation (Section 2.1)

- **Location**: `main_paper.tex`, Section 2.1, discrete multi-interval activation extension.
- **Note**: The source text sketches the Big-$M$ constraints for piecewise-constant activations on pairwise disjoint intervals $[\underline{\lambda}_k^v, \overline{\lambda}_k^v]$ using a single symbol $\lambda_k^v$ and without explicitly writing the binary constraints $u^{i,k,v} \in \{0, 1\}$ or the one-hot partition-of-unity constraint $\sum_{v \in V} u^{i,k,v} = 1$ (without which $u^{i,k,v} = 0$ for all $v$ would be spuriously feasible).
- **Repair in Lean**: `IsDiscreteIntervalBigM` and `discreteIntervalAct_iff_exists_bigM` in [`MINLPFormulation.lean`](Papers/arxiv_2110_11382/MINLPFormulation.lean) include distinct lower/upper interval endpoints `lo` and `hi`, explicit binary constraints `IsBinary (u v)`, and `∑ v, u v = 1`, yielding an exact equivalence with `discreteIntervalAct`.

### 3. Layer-Parity Fixation Scope $V_{\text{fix}}^1 / V_{\text{fix}}^2$ in Local Search (Section 2.2, Algorithm 1)

- **Location**: `main_paper.tex`, Section 2.2, subproblems `(H1)` and `(H2)` and Algorithm 1.
- **Note**: In the source text defining $V_{\text{fix}}^1$ and $V_{\text{fix}}^2$, the condition $k \neq K$ was applied to $\{W^k, \lambda_k, u^{i,k}\}$, which would leave $(W^K, \lambda_K)$ unfixed in `(H1)` when $K$ is even (or in `(H2)` when $K$ is odd) and create bilinear products $W^K u^{i,K-1}$ in the last layer, contradicting the preceding paragraph and the claim that `(H1)` and `(H2)` are linear mixed-integer problems.
- **Repair in Lean**: `FixedInH1` and `FixedInH2` in [`LocalSearch.lean`](Papers/arxiv_2110_11382/LocalSearch.lean) fix $(W^k, \lambda_k)$ for all $k \in [K]$ of the fixed parity (including $k = K$), while fixing $u^{i,k}$ for $k \in [K - 1]$ of the fixed parity and keeping $u^{i,K}$ free. This makes both `(H1)` and `(H2)` genuinely bilinear-free (`h1_bilinear_free`, `h2_bilinear_free`).

## Source & Attribution

- **Title**: *Efficient and Robust Mixed-Integer Optimization Methods for Training Binarized Deep Neural Networks*
- **Author(s)**: Jannis Kurtz, Bubacarr Bah
- **Copyright**: Copyright © 2021 Jannis Kurtz, Bubacarr Bah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11382v2 (`arXiv:2110.11382v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2110_11382.lean`](Papers/arxiv_2110_11382/): Root umbrella exporting all modules below.
- [`Defs.lean`](Papers/arxiv_2110_11382/Defs.lean): Binary step activation functions (`stepAct`), binary vectors (`IsBinaryVec`), unit-box and ternary parameter domains (`IsUnitBoxParams`, `IsTernaryParams`), multi-layer forward evaluation (`bdnnLayerOut`, `bdnnEval`), and empirical classification and regression loss functions (`empiricalClassificationLoss`, `regressionSquaredLoss`, `bdnnEmpiricalRisk`).
- [`MINLPFormulation.lean`](Papers/arxiv_2110_11382/MINLPFormulation.lean): Layer-wise positive rescaling (`exists_strictUnitBox_rescaling`, `exists_unitBox_rescaling`), MINLP equivalence (`minlp_formulation_equiv`, `minlp_formulation_strictBox_equiv` for Lemma 1), McCormick bilinear-binary MILP linearization (`isMcCormickCell_iff_eq_mul`, `isMINLPFeasible_iff_exists_milpLinearized`), and discrete multi-interval activation formulations (`discreteIntervalAct_iff_exists_bigM`).
- [`LocalSearch.lean`](Papers/arxiv_2110_11382/LocalSearch.lean): Alternating odd/even layer-fixation subproblems `(H1)` and `(H2)` (`IsH1Feasible`, `IsH2Feasible`), uniqueness of activations for fixed network parameters (`unique_activations_of_fixed_params`), bilinear-freeness (`h1_bilinear_free`, `h2_bilinear_free`), objective monotonicity (`IsAlternatingUpdate.objective_le`), and finite termination in at most $2^{m \cdot d_K}$ strictly improving steps (`localSearch_finite_termination`).
- [`DataSplitting.lean`](Papers/arxiv_2110_11382/DataSplitting.lean): Cluster-reduced MINLP (`IsReducedMINLPFeasible`, Equation (12)), universal feasibility for arbitrary partitions via zero parameters (`reducedMINLP_always_feasible`), cluster-wise activation consistency (`reducedMINLP_layerOut_eq`, `reducedMINLP_same_activation_in_cluster`), singleton-partition equivalence (`reducedMINLP_singleton_equiv`), and the $T$-epoch iterative data-splitting algorithm (`runDataSplitting`, Algorithm 2).
- [`RobustBDNN.lean`](Papers/arxiv_2110_11382/RobustBDNN.lean): Norm-bounded uncertainty balls (`uncertaintyBall`), dual norms (`dualNorm`, including $\ell_\infty$/$\ell_1$ duality `dualNorm_linftySeminorm_eq`), worst-case linear reformulations over norm balls (`sup_dotProduct_uncertaintyBall_eq`, `inf_dotProduct_uncertaintyBall_eq`), first-layer-to-network invariance propagation (`firstLayer_invariant_implies_bdnn_invariant`), and certified adversarial invariance of feasible solutions to the robust BDNN formulation (`robustMINLP_certifies_layerOut`, `robustMINLP_certifies_bdnnEval`, Equation (13)).
- [`Errata.lean`](Papers/arxiv_2110_11382/Errata.lean): Compiling counterexample (`lem1_unguarded_bigM_counterexample`) for the unguarded strict-inequality Big-$M$ boundary case at $\lambda_k = -1$ in Lemma 1, together with a concrete 2-layer classification witness (`joint_nonvacuity_witness`) jointly satisfying all formalized models.

## Scope

All mathematical definitions, reformulations, algorithmic termination and invariance properties, and robustness certificates in Sections 2 and 3 of `arXiv:2110.11382v2` are formalized and proved unconditionally under standard Lean axioms. Section 4 reports empirical runtime and classification accuracy benchmarks using external numerical solvers (Gurobi and Keras) on synthetic and UCI datasets and contains no formal mathematical theorems.
