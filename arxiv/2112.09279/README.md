# Robust Upper Bounds for Adversarial Training (`arXiv:2112.09279v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the convex/concave conjugate duality framework, multi-layer ReLU saddle reductions, closed-form $L_1$ robust upper bounds (RUB), approximate robust upper bound (aRUB) loss reductions, and convolutional MaxPool--ReLU conjugate formulas from Dimitris Bertsimas, Xavier Boix, Kimberly Villalobos Carballo, and Dick den Hertog, *Robust Upper Bounds for Adversarial Training* (`arXiv:2112.09279v2`).

## Source & Attribution

- **Title**: *Robust Upper Bounds for Adversarial Training*
- **Author(s)**: Dimitris Bertsimas, Xavier Boix, Kimberly Villalobos Carballo, and Dick den Hertog
- **Copyright**: Copyright © 2021 Dimitris Bertsimas, Xavier Boix, Kimberly Villalobos Carballo, and Dick den Hertog (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09279 (`arXiv:2112.09279v2`); arXiv cs.LG (2021; revised 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from `arXiv:2112.09279v2`, translating and formalizing the paper's definitions, theorems, proofs, and statement repairs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, repaired statement, and counterexample in this formalization is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and uses zero external axioms.
- **Mathematical coverage**: Formalizes the complete analytical and algebraic theory of `arXiv:2112.09279v2` across Sections 3--5 and Appendices A, B, and D:
  - Feed-forward $L$-layer ReLU neural networks (bridged directly to `TauCeti.Neuromanifold.MLPSpec`), class margin vectors $\mathbf{c}_k = \mathbf{e}_k - \mathbf{e}_y$, translation-invariant coordinatewise monotone loss reductions (Section 3, Assumptions 3.1--3.2, Eqs. (3)--(4), and Lemma 1, Eqs. (5)--(6)), and cross-entropy log-sum-exp upper bounds (Eqs. (11) and (27)).
  - Exact $L_p$--$L_q$ dual norm linear maximization $\sup_{\|\boldsymbol{\delta}\|_p \le \rho} \mathbf{c}^\top \boldsymbol{\delta} = \rho \|\mathbf{c}\|_q$ for conjugate exponents $p, q \in [1, \infty]$ and $\rho \ge 0$ (Eq. (23)), together with Fast Gradient Sign Method (FGSM) attainment and empirical first-order maximization (Eq. (7)).
  - Exact local affine and Jacobian linear approximation (`eventually_networkOutput_eq_linearApprox`, Section 4, Eq. (8)) whenever hidden-layer pre-activations are nonzero.
  - Composite convex biconjugate identity (Lemma 2), composite concave weak duality and convex-image strong duality (Lemma 3, repaired), and closed-form coordinatewise ReLU convex and concave conjugates (Lemma 4).
  - Two-layer exact saddle decomposition (Theorem 5), $L_p$ dual-norm saddle reformulation and linear-approximation recovery (Corollary 6 and Eq. (21)), and closed-form $L_1$ Robust Upper Bound (Theorem 7) with certified classification and empirical RUB cross-entropy bounds (Eq. (27)).
  - Multi-layer ($L \ge 2$) saddle decomposition (Theorem 8, repaired to $\le$), $L_p$ dual-norm reformulation (Corollary 9, repaired to $\le$), backtracking box-supremum identity (Lemma 12), closed-form $L_1$ dual propagation upper bound (Theorem 11), zero-radius nominal recovery, and dataset-level robust empirical loss upper bounds.
  - Convolutional MaxPool--ReLU convex and concave conjugates over pairwise-disjoint pooling windows (Appendix D, Lemma 13, repaired), together with Lean counterexamples for the three source statement discrepancies documented in [Formalization Notes](#formalization-notes) and non-vacuity witnesses on concrete ReLU networks and 2D MaxPool--ReLU layers.
- **Experimental evaluations and heuristic first-order expressions**: Empirical training experiments, dataset evaluations, and numerical accuracy tables/plots (Section 6, Figures 1--3, Tables 1--7, and Appendix C) are experimental benchmarks rather than mathematical theorems. The heuristic first-order approximation in Section 4 ($\lessapprox$ in Eq. (10)) does not yield a global upper bound for large $\rho$; its exact algebraic expressions (`arubMarginApprox`, `arubCrossEntropyLoss`, `arubEmpiricalCrossEntropyLoss`), exact $L_p$--$L_q$ first-order maximization (`sSup_firstOrderNetworkMargin_lpBall_eq`), and exact small-perturbation linear identity (`eventually_networkOutput_eq_linearApprox`) are formalized.

## Paper-to-Module Mapping

| Source Section / Result (`arXiv:2112.09279v2`) | Lean Module | Main Declarations (`Papers.arxiv_2112_09279` / `VariationalAnalysis`) |
| :--- | :--- | :--- |
| Section 3 (Eqs. (1)--(2)): ReLU MLP, splittings, empirical risk | `Papers.arxiv_2112_09279.Defs` | `reluScalar`, `reluVec`, `posPartMatrix`, `negPartMatrix`, `hadamard`, `unitBox`, `signGate`, `reluMLPSpec`, `preActivation`, `networkOutput`, `continuous_networkOutput`, `nominalEmpiricalLoss`, `robustEmpiricalLoss` |
| Section 3 (Assumptions 3.1--3.2, Eqs. (3)--(4), Lemma 1, Eqs. (5)--(6)) & Section 4 (Eqs. (7)--(11), Eq. (23)) | `Papers.arxiv_2112_09279.LossBounds` | `lpNorm`, `lpBall`, `sSup_dotProduct_lpBall`, `sSup_dotProduct_lpBall_one`, `fgsmPerturbation`, `empiricalLinearApprox_lpBall_eq`, `classContrast`, `sSup_loss_le_of_transInvariant_monotone`, `sInf_sSup_loss_le_of_transInvariant_monotone`, `crossEntropyLoss`, `sSup_crossEntropyLoss_le_of_isCompact`, `networkJacobian`, `fderiv_networkOutput_eq_mulVec_networkJacobian`, `arubMarginApprox`, `sSup_firstOrderNetworkMargin_lpBall_eq`, `arubCrossEntropyLoss`, `arubEmpiricalCrossEntropyLoss` |
| Reusable concave conjugate & composite convex/concave duality | `PaperLib.Optimization.VariationalAnalysis.ConcaveConjugate` | `VariationalAnalysis.erealConcaveConjugate`, `VariationalAnalysis.erealConcaveConjugate_innerₗ_erealConcaveConjugate_innerₗ`, `VariationalAnalysis.iSup_add_eq_iSup_sub_fenchelConjugate`, `VariationalAnalysis.iSup_le_iInf_sub_erealConcaveConjugate`, `VariationalAnalysis.iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_convex`, `VariationalAnalysis.iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_affine`, `VariationalAnalysis.exists_strict_lt_erealConcaveConjugate_nonconvex_image` |
| Section 5 & Appendix A (Appendices A.2--A.4): Lemmas 2, 3 (repaired), 4(a), 4(b) | `Papers.arxiv_2112_09279.ConjugateLemmas` | `lemma1_convex_comp`, `lemma2_concave_weak`, `lemma2_concave_eq_of_convex`, `lemma2_concave_eq_affine`, `reluLinearConvex`, `lemma3a_relu_conj`, `reluAffineConcave`, `lemma3b_relu_concaveConj`, `ereal_iSup_reluDiff_le_unitBox`, `ereal_iSup_reluDiff_eq_unitBox_of_convex`, `sSup_reluDiff_le_unitBox`, `sSup_reluDiff_eq_unitBox_of_convex` |
| Section 5: Theorem 5 (Eqs. (12)--(13)), Corollary 6 (Eqs. (19)--(20)), Eq. (21), Theorem 7 (Eq. (24)), Eq. (27) | `Papers.arxiv_2112_09279.TwoLayerRUB` | `twoLayerP`, `twoLayerQ`, `theorem1_twoLayer_decomposition_ereal`, `theorem1_twoLayer_decomposition`, `theorem1_twoLayer_decomposition_le`, `corollary1DualObj`, `corollary1_twoLayer_lp`, `twoLayer_linear_approx_recovery`, `twoLayerG1`, `twoLayerG2`, `theorem2_twoLayer_l1_ub`, `twoLayer_certified_class_of_rub_neg`, `twoLayerRubSampleLoss`, `twoLayerRubEmpiricalLoss`, `robustEmpiricalLoss_le_twoLayerRubEmpiricalLoss` |
| Appendix B: Theorem 8 (repaired, Eq. (40)), Corollary 9 (repaired), Definition 10, Theorem 11, Lemma 12 | `Papers.arxiv_2112_09279.MultiLayerRUB` | `GateTuple`, `multiUnitBox`, `dualWeightP`, `dualWeightQ`, `biasSumR`, `iteratedBoxSaddle`, `theorem3InnerObj`, `theorem3_multilayer_decomposition`, `corollary2DualObj`, `corollary2_multilayer_lp`, `propNetG`, `propNetGFinal`, `lemma4_solving_supremum`, `theorem4_multilayer_l1_ub`, `nominalSignGate`, `sSup_crossEntropyLoss_le_multilayerRub` |
| Section 4 (Eq. (8)) local linear exactness & Appendix B empirical RUB certification | `Papers.arxiv_2112_09279.Certification` | `eventually_networkOutput_eq_add_clm`, `differentiableAt_networkOutput_of_preActivation_ne_zero`, `eventually_networkOutput_eq_linearApprox`, `propNetG_zero_radius`, `propNetGFinal_zero_radius`, `multilayerRubSampleLoss`, `multilayerRubEmpiricalLoss`, `multilayerRubEmpiricalLoss_zero_radius`, `robustEmpiricalLoss_le_multilayerRubEmpiricalLoss`, `multilayer_certified_class_of_rub_neg` |
| Appendix D: Lemma 13(a)--13(b) (repaired MaxPool--ReLU conjugates) | `Papers.arxiv_2112_09279.ConvolutionalConjugate` | `maxPool2d`, `maxPool2d_reluVec_eq`, `frobInner2d`, `maxPoolReluConvex`, `maxPoolReluConcave`, `lemma5a_maxPoolRelu_conj`, `lemma5b_maxPoolRelu_concaveConj`, `lemma5a_maxPoolRelu_conj_of_cover`, `lemma5b_maxPoolRelu_concaveConj_of_cover`, `singletonWindow`, `lemma5a_singletonWindow_eq`, `lemma5b_singletonWindow_eq` |
| Source discrepancy counterexamples & non-vacuity witnesses | `Papers.arxiv_2112_09279.Witnesses` | `lemma2_nonconvex_counterexample`, `theorem3_threeLayer_counterexample`, `corollary2_threeLayer_counterexample`, `lemma5a_counterexample`, `lemma5b_counterexample`, `lemma5b_index_mismatch_witness`, `twoLayer_rub_nonvacuous_witness`, `threeLayer_rub_nonvacuous_witness`, `maxPoolRelu_nonvacuous_witness` |

## Formalization Notes

This section records the three mathematical statement discrepancies identified in the compiled LaTeX source of `arXiv:2112.09279v2`, together with verified Lean 4 counterexamples on genuine Euclidean/ReLU carriers and the repaired formal statements proved in `Papers.arxiv_2112_09279` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*Identifier convention*: All prose, section, equation, and statement numbers in this README follow the compiled numbering of `arXiv:2112.09279v2` (Lemmas 1--4, 12--13; Theorems 5, 7, 8, 11; Corollaries 6, 9). Some Lean declaration names (such as `lemma1_convex_comp`, `lemma2_concave_weak`, `lemma3a_relu_conj`, `theorem1_twoLayer_decomposition`, `theorem3_multilayer_decomposition`, and `lemma5a_maxPoolRelu_conj`) retain the earlier `v1` numbering as internal identifiers; the Paper-to-Module Mapping table above gives the exact correspondence.

---

### 1. Lemma 3 (Section 5; Appendix A.3): Missing Image Convexity for Strong Duality

#### Source Statement
Lemma 3 (`arXiv:2112.09279v2`, Section 5) states that if $g : A \to B$ is concave and closed and $\mathbf{z} : \mathcal{U} \to A$ satisfies $g(\mathbf{z}(\boldsymbol{\delta})) < \infty$ for all $\boldsymbol{\delta} \in \mathcal{U}$, then
\[
  \sup_{\boldsymbol{\delta} \in \mathcal{U}} g(\mathbf{z}(\boldsymbol{\delta}))
  = \inf_{\mathbf{v} \in \mathrm{dom}(g_\star)} \sup_{\boldsymbol{\delta} \in \mathcal{U}}
    \bigl(\mathbf{z}(\boldsymbol{\delta})^\top \mathbf{v} - g_\star(\mathbf{v})\bigr).
\]

#### Discrepancy Analysis
In Appendix A.3, the proof sets $\mathcal{Z} = \{\mathbf{z}(\boldsymbol{\delta}) : \boldsymbol{\delta} \in \mathcal{U}\}$ and applies Fenchel's duality theorem to the difference of $g$ and the indicator function $\gamma(\cdot \mid \mathcal{Z})$. However, $\gamma(\cdot \mid \mathcal{Z})$ is convex only when the image $\mathcal{Z} = \mathbf{z}(\mathcal{U})$ is convex (alongside a Fenchel qualification condition such as $\mathrm{dom}(g) = A$ and $\mathcal{Z} \neq \emptyset$). When $\mathbf{z}(\mathcal{U})$ is nonconvex, only the weak-duality inequality $\le$ holds in general; the right-hand side equals $\sup_{\mathbf{z} \in \overline{\mathrm{conv}}(\mathbf{z}(\mathcal{U}))} g(\mathbf{z})$, which can strictly exceed $\sup_{\boldsymbol{\delta} \in \mathcal{U}} g(\mathbf{z}(\boldsymbol{\delta}))$ even when $\mathcal{U}$ is a compact interval, $\mathbf{z}$ is a one-layer ReLU map, and $g$ is smooth, finite everywhere, and strictly concave.

#### Lean Counterexample (`Papers.arxiv_2112_09279.lemma2_nonconvex_counterexample`)
Let $A = \mathbb{R}^2$, $\mathcal{U} = [-1, 1] \subseteq \mathbb{R}$, $g(z_1, z_2) = -(z_1 - 1)^2 - (z_2 - 1)^2$, and $\mathbf{z}(\delta) = (\max(0, \delta), \max(0, -\delta))$.
- For every $\delta \in [-1, 1]$, one coordinate of $\mathbf{z}(\delta)$ is $0$ and the other is $|\delta| \in [0, 1]$, so $g(\mathbf{z}(\delta)) = -(|\delta| - 1)^2 - 1 \le -1$ (attaining $-1$ at $\delta = \pm 1$), hence $\sup_{\delta \in [-1, 1]} g(\mathbf{z}(\delta)) = -1$.
- Because $\frac{1}{2}\mathbf{z}(1) + \frac{1}{2}\mathbf{z}(-1) = (\frac{1}{2}, \frac{1}{2})$ and $g(\frac{1}{2}, \frac{1}{2}) = -\frac{1}{2}$, every $\mathbf{v} = (v_1, v_2) \in \mathrm{dom}(g_\star)$ satisfies $g_\star(\mathbf{v}) \le \frac{1}{2}(v_1 + v_2) + \frac{1}{2}$ and $\sup_{\delta \in [-1, 1]} \mathbf{z}(\delta)^\top \mathbf{v} \ge \frac{1}{2}(v_1 + v_2)$, so the right-hand side equals $-\frac{1}{2} > -1$ (attained at $\mathbf{v} = (1, 1)$, where $g_\star(1, 1) = \frac{3}{2}$ and $\sup_{\delta \in [-1, 1]} \mathbf{z}(\delta)^\top (1, 1) = 1$).

#### Repaired Formulations
1. **Unconditional weak duality** (`Papers.arxiv_2112_09279.lemma2_concave_weak`): For arbitrary $\mathbf{z} : \mathcal{U} \to G$, $\sup_{\boldsymbol{\delta} \in \mathcal{U}} g(\mathbf{z}(\boldsymbol{\delta})) \le \inf_{\mathbf{v} \in \mathrm{dom}(g_\star)} \sup_{\boldsymbol{\delta} \in \mathcal{U}} (\langle \mathbf{z}(\boldsymbol{\delta}), \mathbf{v} \rangle - g_\star(\mathbf{v}))$.
2. **Convex-image strong duality** (`Papers.arxiv_2112_09279.lemma2_concave_eq_of_convex` and `Papers.arxiv_2112_09279.lemma2_concave_eq_affine`): Equality holds whenever $g : G \to \mathbb{R}$ is continuous and concave and $\mathbf{z}(\mathcal{U})$ is nonempty and convex (in particular, when $\mathcal{U}$ is nonempty convex and $\mathbf{z}$ is affine, which suffices for the two-layer results Theorem 5, Corollary 6, and Theorem 7).

---

### 2. Theorem 8 (Appendix B, Eq. (40)) and Corollary 9 (Appendix B): False Equality for $L \ge 3$ Layers

#### Source Statement
Appendix B (`arXiv:2112.09279v2`) states Theorem 8 (Eq. (40)) and Corollary 9 with equality ($=$) for all $2 \le l \le L$ in an $L$-layer ReLU neural network:
\[
  \sup_{\boldsymbol{\delta} \in \mathcal{U}} \mathbf{c}_k^\top \mathbf{z}^L(\theta, \mathbf{x} + \boldsymbol{\delta})
  = \sup_{\mathbf{s}_L} \inf_{\mathbf{t}_L} \dots \sup_{\mathbf{s}_l} \inf_{\mathbf{t}_l} \sup_{\boldsymbol{\delta} \in \mathcal{U}}
    \Bigl((\mathbf{p}_l - \mathbf{q}_l)^\top \mathbf{z}^{l-1}(\theta, \mathbf{x} + \boldsymbol{\delta})
      + \sum_{\ell = l}^{L-1} (\mathbf{p}_{\ell+1} - \mathbf{q}_{\ell+1})^\top \mathbf{b}^\ell + \mathbf{c}_k^\top \mathbf{b}^L\Bigr),
\]
and analogously in Corollary 9 when $\mathcal{U} = \{\boldsymbol{\delta} : \|\boldsymbol{\delta}\|_p \le \rho\}$. (Minor index notation slips also appear in Appendix B where $\mathbf{z}^\ell$ or $\mathbf{z}^{\ell-1}$ is written on the left-hand side in place of $\mathbf{z}^L$, and $\mathbf{W}^2$ in place of $\mathbf{W}^L$ in Definition 10; the intended $L$-layer indices are clear from context.)

#### Discrepancy Analysis
In the two-layer case ($L = 2$, Theorem 5 and Corollary 6), $\mathbf{z}^1(\theta, \mathbf{x} + \boldsymbol{\delta}) = \mathbf{W}^1(\mathbf{x} + \boldsymbol{\delta}) + \mathbf{b}^1$ is affine in $\boldsymbol{\delta}$, so $\mathbf{z}^1(\theta, \mathbf{x} + \mathcal{U})$ is convex whenever $\mathcal{U}$ is convex and Lemma 3 gives equality. For $L \ge 3$, however, $\mathbf{z}^{l-1}(\theta, \mathbf{x} + \boldsymbol{\delta})$ passes through at least one ReLU nonlinearity, so $\mathbf{z}^{l-1}(\theta, \mathbf{x} + \mathcal{U})$ is generally nonconvex even when $\mathcal{U} = [-\rho, \rho]$ is an interval. Consequently, applying Lemma 3 at layer $l \ge 3$ yields an inequality ($\le$) rather than an equality. Note that Theorem 11 only uses the $\le$ direction.

#### Lean Counterexamples (`Papers.arxiv_2112_09279.theorem3_threeLayer_counterexample`, `Papers.arxiv_2112_09279.corollary2_threeLayer_counterexample`)
Consider the $3$-layer ReLU network ($L = 3$, $M = 1$, $r_1 = 2$, $r_2 = 2$, $K = 2$) at $\mathbf{x} = 0$, $y = 2$, $k = 1$ ($\mathbf{c}_1 = (1, -1)^\top$), $\rho = 1$, $\mathcal{U} = [-1, 1]$, with
\[
  \mathbf{W}^1 = \begin{pmatrix} 1 \\ -1 \end{pmatrix}, \quad \mathbf{b}^1 = \begin{pmatrix} 0 \\ 0 \end{pmatrix}, \qquad
  \mathbf{W}^2 = \begin{pmatrix} -2 & 0 \\ 0 & -2 \end{pmatrix}, \quad \mathbf{b}^2 = \begin{pmatrix} 1 \\ 1 \end{pmatrix}, \qquad
  \mathbf{W}^3 = \begin{pmatrix} -1 & -1 \\ 0 & 0 \end{pmatrix}, \quad \mathbf{b}^3 = \begin{pmatrix} 0 \\ 0 \end{pmatrix}.
\]
- For every $\delta \in [-1, 1]$, $\mathbf{z}^2(\delta) = (1 - 2\max(0, \delta),\, 1 - 2\max(0, -\delta))^\top$ satisfies $\max(z^2_1(\delta), z^2_2(\delta)) = 1$, so $\mathbf{c}_1^\top \mathbf{z}^3(\delta) = -\max(0, z^2_1(\delta)) - \max(0, z^2_2(\delta)) \le -1$, attaining $-1$ at $\delta = 1$. Thus the left-hand side of Theorem 8 and Corollary 9 equals $-1$.
- On the dual side, $\mathbf{p}_3(\mathbf{s}_3, \mathbf{t}_3) = (0, 0)^\top$ and $\mathbf{q}_3(\mathbf{s}_3, \mathbf{t}_3) = (t_{3,1}, t_{3,2})^\top$. For $l = 3$, since $\mathbf{t}_3 \in [0, 1]^2$, the inner supremum over $\delta \in [-1, 1]$ of $-t_{3,1} z^2_1(\delta) - t_{3,2} z^2_2(\delta)$ equals $|t_{3,1} - t_{3,2}| \ge 0$, so the $l = 3$ right-hand side is $\sup_{\mathbf{s}_3 \in [0, 1]^2} \inf_{\mathbf{t}_3 \in [0, 1]^2} |t_{3,1} - t_{3,2}| = 0 \neq -1$. Likewise, for $l = 2$ (Theorem 8 and Corollary 9 with $p = 1, q = \infty$), $\mathbf{p}_2(\mathbf{s}, \mathbf{t}) = (2 t_{3,1} s_{2,1}, 2 t_{3,2} s_{2,2})^\top$, $\mathbf{q}_2(\mathbf{s}, \mathbf{t}) = (0, 0)^\top$, and $R_2(\mathbf{s}, \mathbf{t}) = -(t_{3,1} + t_{3,2})$, so the inner objective equals $2|t_{3,1} s_{2,1} - t_{3,2} s_{2,2}| - (t_{3,1} + t_{3,2})$. For any $\mathbf{t}_3 \in [0, 1]^2$, choosing $\mathbf{s}_2 \in \{(1, 0)^\top, (0, 1)^\top\}$ (specifically $(1, 0)^\top$ when $t_{3,2} \le t_{3,1}$ and $(0, 1)^\top$ otherwise) yields $|t_{3,1} - t_{3,2}| \ge 0$, proving that the $l = 2$ right-hand side is $\ge 0$ (and in fact equals $0 \neq -1$, attained at $\mathbf{t}_3 = (0, 0)^\top$).

#### Repaired Formulations
`Papers.arxiv_2112_09279.theorem3_multilayer_decomposition` and `Papers.arxiv_2112_09279.corollary2_multilayer_lp` replace $=$ with $\le$ for all $2 \le l \le L$ (while preserving exact equality for $L = 2$ in `theorem3_twoLayer_eq` and `corollary2_twoLayer_eq`), leaving Theorem 11 (`Papers.arxiv_2112_09279.theorem4_multilayer_l1_ub`) intact.

---

### 3. Lemma 13 (Appendix D): Missing Nonnegativity/Upper-Bound Constraints, Disjointness, and Index Mismatch in MaxPool--ReLU Conjugates

#### Source Statement
Lemma 13 (`arXiv:2112.09279v2`, Appendix D) defines $MP(\mathbf{x})_{cd} = \max_{i \in I_{cd}} x_i$ for $\mathbf{x} \in \mathbb{R}^{A \times B}$, $\mathbf{u} \in \mathbb{R}^{A \times B}$, and nonnegative $\mathbf{p}, \mathbf{q} \in \mathbb{R}^{C \times D}$, and claims for $f(\mathbf{x}) = \mathbf{p} \circledast MP[\mathbf{x}]^+$ and $g(\mathbf{x}) = \mathbf{x} \circledast \mathbf{u} - \mathbf{q} \circledast MP[\mathbf{x}]^+$:
1. $f^\star(\mathbf{z}) = 0$ if $0 \le \sum_{i \in I_{cd}} z_i \le p_{cd}$ for all $c \in [C], d \in [D]$, and $\infty$ otherwise;
2. $g_\star(\mathbf{z}) = 0$ if $u_{cd} - q_{cd} \le \sum_{i \in I_{cd}} z_i \le u_{cd}$ for all $c \in [C], d \in [D]$, and $-\infty$ otherwise.

#### Discrepancy Analysis
1. **Missing per-coordinate sign/dominance bounds**: Even for a single $1 \times 2$ pooling window $I_{0,0} = \{(0, 0), (0, 1)\}$ on $\mathbb{R}^{1 \times 2}$ with $p_{0,0} = 1$, constraining only the window sum $\sum_{i \in I_{cd}} z_i \in [0, p_{cd}]$ permits opposing signs within $I_{cd}$ (such as $\mathbf{z} = (2, -1)$), which sends $\mathbf{z}^\top \mathbf{x} - \mathbf{p} \circledast MP[\mathbf{x}]^+ \to +\infty$ along rays where one coordinate grows positively while another stays $0$ or negative. The exact characterization requires $z_i \ge 0$ for every $i \in I_{cd}$ in addition to $\sum_{i \in I_{cd}} z_i \le p_{cd}$ (and symmetrically $z_i \le u_i$ for every $i \in I_{cd}$ in part (b)).
2. **Disjointness and uncovered coordinates**: The block-separable formula requires the pooling windows $\{I_{cd}\}$ to be pairwise disjoint, and any coordinate $i \notin \bigcup_{c,d} I_{cd}$ must satisfy $z_i = 0$ in part (a) (respectively $z_i = u_i$ in part (b)).
3. **Index mismatch in part (b)**: Since $\mathbf{u} \in \mathbb{R}^{A \times B}$ is indexed over the input grid $i \in [A] \times [B]$ rather than the pooled grid $(c, d) \in [C] \times [D]$, the window lower bound on $\sum_{i \in I_{cd}} z_i$ is $\sum_{i \in I_{cd}} u_i - q_{cd}$ (with the upper bound $\sum_{i \in I_{cd}} z_i \le \sum_{i \in I_{cd}} u_i$ automatically implied by $\forall i \in I_{cd},\; z_i \le u_i$).

#### Lean Counterexamples (`Papers.arxiv_2112_09279.lemma5a_counterexample`, `Papers.arxiv_2112_09279.lemma5b_counterexample`, `Papers.arxiv_2112_09279.lemma5b_index_mismatch_witness`)
On $\mathbb{R}^{1 \times 2}$ ($A = 1, B = 2, C = 1, D = 1$) with the single pooling window $I_{0,0} = \{(0, 0), (0, 1)\}$:
- For $p_{0,0} = 1$ and $\mathbf{z} = (2, -1)$, we have $0 \le z_{0,0} + z_{0,1} = 1 \le 1$, yet evaluating along $\mathbf{x} = (t, 0)$ ($t \ge 0$) gives $MP[\mathbf{x}]^+_{0,0} = \max(\max(0, t), \max(0, 0)) = t$ and $\mathbf{z}^\top \mathbf{x} - f(\mathbf{x}) = 2t - t = t \to +\infty$, so $f^\star(\mathbf{z}) = +\infty \neq 0$ (`lemma5a_counterexample`).
- Symmetrically, for $\mathbf{u} = (0, 0)$, $q_{0,0} = 1$, and $\mathbf{z} = (-2, 1)$, we have $-1 \le z_{0,0} + z_{0,1} = -1 \le 0$, yet along $\mathbf{x} = (t, 0)$ ($t \ge 0$) we have $\mathbf{z}^\top \mathbf{x} - g(\mathbf{x}) = -2t + t = -t \to -\infty$, so $g_\star(\mathbf{z}) = -\infty \neq 0$ (`lemma5b_counterexample`).
- For the index mismatch with $\mathbf{u} = (1, 1)$ and $q_{0,0} = 1$: $\mathbf{z}_1 = (1, \frac{1}{2})$ satisfies $g_\star(\mathbf{z}_1) = 0$ even though $z_{1,0,0} + z_{1,0,1} = \frac{3}{2} > 1$, while $\mathbf{z}_2 = (\frac{1}{4}, \frac{1}{4})$ satisfies $0 \le z_{2,i} \le 1$ and $0 \le z_{2,0,0} + z_{2,0,1} = \frac{1}{2} \le 1$ yet yields $g_\star(\mathbf{z}_2) = -\infty \neq 0$ because $\frac{1}{2} < \sum_{i \in I_{0,0}} u_i - q_{0,0} = 1$ (`lemma5b_index_mismatch_witness`).

#### Repaired Formulations
`Papers.arxiv_2112_09279.lemma5a_maxPoolRelu_conj` and `Papers.arxiv_2112_09279.lemma5b_maxPoolRelu_concaveConj` establish the exact necessary and sufficient characterization for pairwise-disjoint nonempty pooling windows $\{I_{cd}\}$:
- $f^\star(\mathbf{z}) = 0$ iff $\bigl(\forall c, d,\; (\forall i \in I_{cd},\; 0 \le z_i) \land \sum_{i \in I_{cd}} z_i \le p_{cd}\bigr) \land \bigl(\forall i \notin \bigcup_{c,d} I_{cd},\; z_i = 0\bigr)$ (and $+\infty$ otherwise);
- $g_\star(\mathbf{z}) = 0$ iff $\bigl(\forall c, d,\; (\forall i \in I_{cd},\; z_i \le u_i) \land \sum_{i \in I_{cd}} u_i - q_{cd} \le \sum_{i \in I_{cd}} z_i\bigr) \land \bigl(\forall i \notin \bigcup_{c,d} I_{cd},\; z_i = u_i\bigr)$ (and $-\infty$ otherwise).
