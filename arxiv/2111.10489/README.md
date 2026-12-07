# Modeling Design and Control Problems Involving Neural Network Surrogates (`arXiv:2111.10489v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical optimization formulations, structural properties, and stationarity theory in Dominic Yang, Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and Control Problems Involving Neural Network Surrogates* (`arXiv:2111.10489v1`), carried out inside `namespace Papers.arxiv_2111_10489` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Statement Discrepancies and Repaired Characterizations (`arXiv:2111.10489v1`)

This section records three statement discrepancies identified during the formalization of Dominic Yang, Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and Control Problems Involving Neural Network Surrogates* (`arXiv:2111.10489v1`, compiled TeX sources in the source archive), together with explicit counterexamples and exact repaired characterizations formalized in `Papers/arxiv_2111_10489/`.

---

### Note 1: Clarke Jacobian Convex-Hull Identity (``, `embedded.tex`, lines 134–156)

### Source Claim (`arXiv:2111.10489v1`)
Proposition `` states that at any input $x^*$ where every activation region $R(I^+(x^*) \cup M)$ for $M \subseteq I^0(x^*)$ is nonempty (which is established later under the zero-neuron hyperplane general-position hypothesis of Propositions `` and ``), the Clarke generalized Jacobian $\partial_C \mathrm{DNN}(x^*)$ coincides with the set of column-scaled matrix products
$$S(x^*) := \left\{ \hat{W}^1 \cdots \hat{W}^L \;\middle|\; \hat{W}^\ell = W^\ell \mathrm{diag}(\kappa^\ell),\; \kappa^\ell_j = 1 \text{ on } I^+_\ell,\; \kappa^\ell_j \in [0,1] \text{ on } I^0_\ell,\; \kappa^\ell_j = 0 \text{ on } I^-_\ell \right\}.$$

### Statement Discrepancy and Counterexample (`L = 2`)
By definition, $\partial_C \mathrm{DNN}(x^*) = \mathrm{conv}(\partial_B \mathrm{DNN}(x^*))$. Under general position (or whenever every activation region $R(I^+(x^*) \cup M)$ for $M \subseteq I^0(x^*)$ is nonempty), $\partial_B \mathrm{DNN}(x^*)$ equals the set $V(x^*)$ of binary-mask vertex Jacobians ($\kappa^\ell_j \in \{0, 1\}$ on $I^0_\ell$). While $\mathrm{conv}(V(x^*)) = \mathrm{conv}(S(x^*))$ holds in all depths, the map $\kappa \mapsto \hat{W}^1 \cdots \hat{W}^L$ is multilinear rather than affine when $L \ge 2$, so $S(x^*)$ is nonconvex in general.

Specifically, take $L = 2$ with widths $(2, 2, 2)$, $W^0 = I_2$, $b^0 = (0, 0)$, $W^1 = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$, $b^1 = (1, -1)$, and $x^* = (0, 1)$ (`counterexampleTwoLayerNet`, `counterexampleTwoLayerX`). Then $I^+(x^*) = \{(0,1), (1,0)\}$, $I^0(x^*) = \{(0,0), (1,1)\}$, and the two zero-neuron hyperplane normals $(1, 0)$ and $(0, 1)$ are linearly independent. For $\alpha = \kappa^0_0 \in [0,1]$ and $\beta = \kappa^1_1 \in [0,1]$, every element of $S(x^*)$ has the form
$$\hat{W}^0 \hat{W}^1 = \begin{pmatrix} \alpha & -\alpha\beta \\ 0 & \beta \end{pmatrix}.$$
The midpoint $\frac{1}{2}\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} + \frac{1}{2}\begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1/2 & 0 \\ 0 & 1/2 \end{pmatrix}$ belongs to $\partial_C \mathrm{DNN}(x^*) = \mathrm{conv}(S(x^*))$, yet no $\alpha, \beta \in [0, 1]$ satisfy $\alpha = 1/2$, $\beta = 1/2$, and $-\alpha\beta = 0$.

### Formalized Resolution (`PropConvexHull.lean`)
- **General depth $L$ (`clarkeJacobian_eq_convexHull_admissibleJacobianCLMs`)**: Proves the exact identity $\partial_C \mathrm{DNN}(x^*) = \mathrm{conv}(S(x^*))$ whenever every $R(I^+(x^*) \cup M)$ is nonempty (and under general position in `clarkeJacobian_eq_convexHull_admissibleJacobianCLMs_of_isInGeneralPosition`).
- **Depth $L = 1$ (`clarkeJacobian_eq_admissibleJacobianCLMs_one_layer`)**: Proves that $S(x^*)$ is convex when $L = 1$, so $\partial_C \mathrm{DNN}(x^*) = S(x^*)$ holds literally in the single-hidden-layer case.
- **Depth $L = 2$ counterexample (`exists_propConvexHull_counterexample`)**: Formally verifies that $S(x^*) \subsetneq \partial_C \mathrm{DNN}(x^*)$ on `(counterexampleTwoLayerNet, counterexampleTwoLayerX)`.

---

### Note 2: Converse of the Embedded Stationarity Theorem (`embedded.tex`, lines 222–237)

### Source Claim (`arXiv:2111.10489v1`)
The Embedded Stationarity Theorem (`embedded.tex`, line 223) literally states that under general position, $x^*$ is a Clarke stationary point of the embedded problem (`0 \in \partial_C \mathcal{L}(\cdot, \mu^*)(x^*)` with $\mu^* \ge 0$, $\mu^{*\top} c^* = 0$) *if* there exist admissible column scalings $\hat{W}^1, \dots, \hat{W}^L$ such that
$$\nabla_x f^* + \nabla_x c^* \mu^* + \hat{W}^1 \cdots \hat{W}^L (\nabla_y f^* + \nabla_y c^* \mu^*) = 0,$$
while its proof (`embedded.tex`, line 235) and its downstream invocation in the proof of `` (`formulation.tex`, lines 298–299) assert the converse ("only if") representation for every Clarke stationary point.

### Statement Discrepancy and Counterexample (`L = 2`)
The sufficiency ("if") direction holds at arbitrary depth because $S(x^*) \subseteq \mathrm{conv}(S(x^*)) = \partial_C \mathrm{DNN}(x^*)$. The necessity ("only if") direction holds for $L = 1$ (since $S(x^*)$ is convex), but fails for $L \ge 2$ because $0 \in \partial_C \mathcal{L}(\cdot, \mu^*)(x^*)$ only guarantees the existence of an operator $J \in \mathrm{conv}(S(x^*))$ satisfying $\nabla_x \mathcal{L}^* + J^* (\nabla_y \mathcal{L}^*) = 0$.

Using the same 2-layer network `(counterexampleTwoLayerNet, counterexampleTwoLayerX)` with smooth convex linear objective $f(x, y) = -\frac{1}{2}x_0 - \frac{3}{2}x_1 + y_0 + 3y_1$, inactive constraint $c(x, y) = -1$, and convex compact domain $X = \overline{B}(0, 2)$, all problem assumptions hold, $x^*$ is strictly interior feasible, general position holds, and $\nabla_y f^* = (1, 3) > 0$. With $\mu^* = 0$ and $J = \begin{pmatrix} 1/2 & 0 \\ 0 & 1/2 \end{pmatrix} \in \mathrm{conv}(S(x^*))$, we have $\nabla_x f^* + J \nabla_y f^* = (-1/2, -3/2) + (1/2, 3/2) = (0, 0)$, so $x^*$ is embedded Clarke stationary. However, for any single admissible scaling $(\alpha, \beta) \in [0, 1]^2$,
$$\nabla_x f^* + \hat{W}^0 \hat{W}^1 \nabla_y f^* = \begin{pmatrix} -1/2 + \alpha - 3\alpha\beta \\ -3/2 + 3\beta \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \end{pmatrix}$$
forces $\beta = 1/2$ and hence $\alpha = -1 \notin [0, 1]$.

### Formalized Resolution (`EmbeddedStationarity.lean`)
- **Sufficiency for arbitrary depth (`isEmbeddedClarkeStationary_of_isEmbeddedFactoredStationary`)**: Proves that factored embedded stationarity implies embedded Clarke stationarity for all $L$.
- **Convex-hull characterization (`isEmbeddedClarkeStationary_iff_exists_convexHull`)**: Replaces $S(x^*)$ by $\mathrm{conv}(S(x^*))$ to obtain an exact equivalence for all $L$.
- **Depth $L = 1$ equivalence (`isEmbeddedClarkeStationary_iff_factored_one_layer`)**: Proves the exact factored equivalence when $L = 1$.
- **Depth $L = 2$ counterexample (`exists_embeddedClarkeStationary_not_factored_counterexample`)**: Formally verifies the counterexample above.

---

### Note 3: Converse of `` (`formulation.tex`, lines 291–301)

### Source Claim (`arXiv:2111.10489v1`)
Theorem `` states that under the general-position assumptions of Proposition ``, $x^*$ is a Clarke stationary point of the embedded formulation if and only if $(x^{0,*}, x^{1,*}, \dots, x^{L,*})$ (with $x^{\ell,*}$ equal to the layer-$\ell$ activations) is a strongly stationary point of the MPCC formulation `\eqref{eq:OptiMultiMPCC}`.

### Statement Discrepancies and Counterexamples (`L = 1` and `L = 2`)
The forward implication (MPCC strong stationarity implies embedded Clarke stationarity) holds at arbitrary depth via Proposition ``. The converse fails for two independent reasons:

1. **Failure already at depth $L = 1$ (biactive multiplier sign condition)**: At a biactive neuron $0 = x^{\ell,*}_j = (W^{\ell\top} x^{\ell-1,*} + b^\ell)_j$, MPCC strong stationarity (`\eqref{eq:biactiveMulti}`) requires **both** complementarity multipliers $\nu^{\ell,*}_{1j} \ge 0$ and $\nu^{\ell,*}_{2j} \ge 0$. At the output layer $\ell = L$, the KKT condition `\eqref{eq:KKTx3}` reads $\nu^{L,*}_1 + \nu^{L,*}_2 = \nabla_{x^L} \mathcal{L}^*$, which forces $(\nabla_{x^L} \mathcal{L}^*)_j \ge 0$ on every biactive output neuron. In contrast, embedded Clarke stationarity imposes no sign restriction on $(\nabla_{x^L} \mathcal{L}^*)_j$. For $L = 1$, $W^0 = (1)$, $b^0 = (0)$, $x^* = 0$, $f(x, y) = \frac{1}{2}x_0 - y_0$, $c(x, y) = -1$, and $X = \overline{B}(0, 1)$, general position holds and $x^* = 0$ is embedded Clarke stationary with $\mu^* = 0$ and $\kappa^0_0 = 1/2$, yet $(\nabla_y f^*)_0 = -1 < 0$ makes $\nu^0_1, \nu^0_2 \ge 0$ impossible.
2. **Failure at depth $L \ge 2$ even when $\nabla_y f^* > 0$**: By Proposition ``, every MPCC strongly stationary point satisfies factored embedded stationarity (`IsEmbeddedFactoredStationary`). On the 2-layer counterexample from Note 2 (where $\nabla_y f^* = (1, 3) > 0$, so the depth-1 sign obstruction does not occur), embedded Clarke stationarity holds while factored embedded stationarity—and hence MPCC strong stationarity—fails.

### Formalized Resolution (`ComplementarityStationarity.lean`)
- **Forward direction (`isEmbeddedClarkeStationary_of_isMPCCStronglyStationary`)**: Proves that MPCC strong stationarity implies embedded Clarke stationarity for arbitrary depth $L + 1$.
- **Depth $L = 1$ and $L = 2$ counterexamples**: Formalized in `exists_mpccStrongStationarity_oneLayer_counterexample` and `exists_mpccStrongStationarity_twoLayer_counterexample`.
- **Exact repaired characterizations**:
  - For $L = 1$ under general position (`isMPCCStronglyStationary_oneLayer_iff`): MPCC strong stationarity is equivalent to embedded Clarke stationarity together with $(\nabla_y \mathcal{L}^*)_j \ge 0$ for every zero-preactivation neuron $j$.
  - For arbitrary depth $L + 1$ (`isMPCCStronglyStationary_iff_factored_nonneg`): MPCC strong stationarity is equivalent to factored embedded stationarity with an admissible scaling $\kappa$ whose backward-propagated sensitivity vector `backwardGrad net κ (∇_y L^*)` is nonnegative on every zero-preactivation neuron $(\ell, j)$.

## Source & Attribution

- **Title**: *Modeling Design and Control Problems Involving Neural Network Surrogates*
- **Author(s)**: Dominic Yang, Prasanna Balaprakash, Sven Leyffer
- **Copyright & Government Notice**: Copyright © 2021 Dominic Yang, Prasanna Balaprakash, Sven Leyffer (retained under CC BY 4.0). Per the source manuscript (`main.tex`), the submitted manuscript was created by UChicago Argonne, LLC, Operator of Argonne National Laboratory ("Argonne"), operated under Contract No. DE-AC02-06CH11357, and the U.S. Government retains a paid-up nonexclusive, irrevocable worldwide license in the article.
- **Source**: https://arxiv.org/abs/2111.10489v1 (`arXiv:2111.10489v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors, Argonne National Laboratory, or copyright holders is implied.

## Summary of Scope

- **Formalized version**: `arXiv:2111.10489v1` (compiled LaTeX tree rooted at `main.tex`: `preamble.tex`, `intro.tex`, `modeling.tex`, `embedded.tex`, `formulation.tex`, `numerics.tex`, `conclusions.tex`).
- **Axiom footprint**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization scope**:
  - Formalizes all analytical definitions, theorems, propositions, lemmas, algorithms, and counterexamples across Sections 1–4 (`intro.tex`, `modeling.tex`, `embedded.tex`, `formulation.tex`), including the three statement discrepancies and repaired characterizations documented in [Formalization Notes](#formalization-notes) and summarized below.
  - Section 5 (`numerics.tex`) reports empirical CPLEX, Ipopt, and Bonmin solver benchmarks, which are non-theorem experimental data outside formal proof scope.
  - In Section 2.1, `warmstartEngineControl` (``) computes the feasible control sequence `(f_t, r_t, c_0)` from the training data slice; lifted hidden-layer activations for MIP/MPCC solvers are supplied by the Section 4 equivalence theorems (`exists_isMIPFeasible_of_isEmbeddedFeasible`, `exists_isMPCCFeasible_iff_isEmbeddedFeasible`).
  - In Section 2.2, `AdversarialOilWell.lean` formalizes the confident adversarial attack feasibility sets and exact softmax-to-logit linearization (`IsAdversarialSoftmaxFeasible ↔ IsAdversarialLogitFeasible` for `\eqref{eq:adversarialAttack2}`), rather than wrapping the generic norm-minimization objective or argmax classifier `\eqref{eq:adversarialAttack}` separately.
- **Source statement discrepancies documented & formalized** (see [Formalization Notes](#formalization-notes) for full details and counterexample witnesses):
  1. **`` (`embedded.tex`, lines 134–156)**: For a single hidden layer (`L = 1`), the Clarke generalized Jacobian $\partial_C \mathrm{DNN}(x)$ equals the set $S$ of admissible factored Jacobians (`clarkeJacobian_eq_admissibleJacobianCLMs_one_layer`). For depth $L \ge 2$, $\partial_C \mathrm{DNN}(x)$ equals $\mathrm{conv}(S)$ (`clarkeJacobian_eq_convexHull_admissibleJacobianCLMs`) rather than $S$ itself, even when all zero-neuron hyperplanes are in general position (`exists_propConvexHull_counterexample`).
  2. **Embedded Stationarity Theorem (`embedded.tex`, lines 222–237)**: The forward direction (factored stationarity implies Clarke stationarity) holds for all depths $L$ (`isEmbeddedClarkeStationary_of_isEmbeddedFactoredStationary`), and the converse holds for $L = 1$ (`isEmbeddedClarkeStationary_iff_factored_one_layer`), whereas for $L \ge 2$ Clarke stationarity corresponds to an element of $\mathrm{conv}(S)$ (`isEmbeddedClarkeStationary_iff_exists_convexHull`) and fails to imply a single factored product $\hat{W}^1 \cdots \hat{W}^L$, even under general position, interior feasibility, and strictly positive output gradient $\nabla_y f^* > 0$ (`exists_embeddedClarkeStationary_not_factored_counterexample`).
  3. **`` (`formulation.tex`, lines 291–301)**: MPCC strong stationarity implies embedded Clarke stationarity at all depths (`isEmbeddedClarkeStationary_of_isMPCCStronglyStationary`), whereas the converse fails already at $L = 1$ when a biactive output neuron has $(\nabla_y \mathcal{L}^*)_j < 0$ (`exists_mpccStrongStationarity_oneLayer_counterexample`) and fails at $L \ge 2$ even when $\nabla_y f^* > 0$ (`exists_mpccStrongStationarity_twoLayer_counterexample`). Exact characterizations hold upon adjoining nonnegativity of the backward-propagated gradient on all zero-preactivation neurons (`isMPCCStronglyStationary_oneLayer_iff` and `isMPCCStronglyStationary_iff_factored_nonneg`).

## Module Inventory

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`FeedforwardNet.lean`](Papers/arxiv_2111_10489/FeedforwardNet.lean) | §1 (``, ``, ``) | `FeedforwardNet`, `FeedforwardNet.eval`, `FeedforwardNet.evalEuclidean`, `FeedforwardNet.preAct`, global Lipschitz continuity, `TauCeti.Neuromanifold.MLPSpec` realization bridge, `IsEmbeddedFeasible`, `SatisfiesGeneralAssumption`, `isCompact_embeddedFeasible`, `exists_isMinOn_embeddedFeasible` |
| [`HyperplaneGeneralPosition.lean`](Papers/arxiv_2111_10489/HyperplaneGeneralPosition.lean) | §3.2 (``) | `hyperplaneSet`, `hyperplaneSubspace`, `IsCentralArrangement`, `IsInGeneralPosition`, linear-independence equivalence, planar `ℝ²` properties, and general-position preservation under linear combinations (Lemma 1) |
| [`HyperplaneSignRegions.lean`](Papers/arxiv_2111_10489/HyperplaneSignRegions.lean) | §3.2 (``, ``) | `signRegion`, openness, convexity, pairwise disjointness, ball-localized nonemptiness, and $2^{\lvert\iota\rvert}$ region cardinality for general-position central hyperplane arrangements |
| [`SwishEmbedded.lean`](Papers/arxiv_2111_10489/SwishEmbedded.lean) | §3.1 (``) | `swish`, linear case `swish_zero_beta`, uniform `1/β` convergence bound `abs_swish_sub_relu_le`, `tendstoUniformly_swish_relu`, `contDiff_swish`, and $C^2$ regularity `contDiff_embedded_swish_of_generalAssumption` under `SatisfiesGeneralAssumption` |
| [`EngineDesign.lean`](Papers/arxiv_2111_10489/EngineDesign.lean) | §2.1 (``, ``) | `EngineControlBounds`, `evalEngineOut`, `IsEngineDesignFeasible`, `IsEngineHullFeasible`, `engineEmissionsObj`, `warmstartEngineControl`, hull/design feasibility, per-step optimality, and `exists_concrete_engine_warmstart_witness` |
| [`AdversarialOilWell.lean`](Papers/arxiv_2111_10489/AdversarialOilWell.lean) | §2.2–§2.3 (``, ``) | `softmax_div_ge_iff_ge_add_log`, `IsAdversarialSoftmaxFeasible`, `IsAdversarialLogitFeasible`, `isAdversarialSoftmaxFeasible_iff_logit`, `OilWellPhase`, `OilWellNetwork`, `oilWellTotalOilObjective`, `IsOilWellFeasible` |
| [`MixedIntegerFormulation.lean`](Papers/arxiv_2111_10489/MixedIntegerFormulation.lean) | §4.1 (``, ``, ``, ``) | `IsReLUBigM`, `isReLUBigM_iff_isReluBigMNeuron`, `IsMIPFeasible`, `exists_isMIPFeasible_iff_isEmbeddedFeasible`, `IsMIPRelaxedFeasible`, `convex_isMIPRelaxedFeasible`, `exists_concrete_mip_witness` |
| [`ClarkeJacobian.lean`](Papers/arxiv_2111_10489/ClarkeJacobian.lean) | §3.2 (``, ``, ``) | `activeNeurons`, `zeroNeurons`, `inactiveNeurons`, `patternEval`, `scaledJacobian`, `scaledJacobianCLM`, `activationRegion`, `IsZeroNeuronHyperplanesGeneralPosition`, `isInGeneralPosition_pattern_of_active`, `nonempty_activationRegion_of_isInGeneralPosition` |
| [`BouligandJacobian.lean`](Papers/arxiv_2111_10489/BouligandJacobian.lean) | §3.2 (``, ``) | `IsAdmissibleScaling`, `admissibleJacobianCLMs`, `vertexJacobianCLMs`, `nonempty_ball_inter_activationRegion_of_nonempty`, `bouligandJacobian_evalEuclidean_eq_vertexJacobianCLMs` |
| [`PropConvexHull.lean`](Papers/arxiv_2111_10489/PropConvexHull.lean) | §3.2 (``) | `clarkeJacobian_eq_convexHull_admissibleJacobianCLMs`, `clarkeJacobian_eq_admissibleJacobianCLMs_one_layer`, `exists_propConvexHull_counterexample`, `exists_twoLayer_cancellation_counterexample`, `exists_oneLayer_threeNeuron_counterexample` |
| [`EmbeddedStationarity.lean`](Papers/arxiv_2111_10489/EmbeddedStationarity.lean) | §3.2 (Embedded Stationarity Theorem) | `embeddedLagrangian`, `IsEmbeddedClarkeStationary`, `IsEmbeddedFactoredStationary`, `isEmbeddedClarkeStationary_iff_exists_convexHull`, `isEmbeddedClarkeStationary_iff_factored_one_layer`, `exists_embeddedClarkeStationary_not_factored_counterexample` |
| [`ComplementarityStationarity.lean`](Papers/arxiv_2111_10489/ComplementarityStationarity.lean) | §4.2 (``, ``, ``, ``, ``, ``) | `IsReLUCC`, `layerReLUCC_iff_isNCPSolution`, `IsMPCCFeasible`, `IsMPCCNLPFeasible`, `IsMPCCStronglyStationary`, `isEmbeddedFactoredStationary_of_isMPCCStronglyStationary`, `isEmbeddedClarkeStationary_of_isMPCCStronglyStationary`, `exists_concrete_mpccStrongStationarity_twoLayer_witness`, `L = 1` & `L = 2` counterexamples, and exact repairs |
