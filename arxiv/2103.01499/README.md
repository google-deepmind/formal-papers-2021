# Formalization of `arXiv:2103.01499v3` (ICLR 2022)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Demystifying Batch Normalization in ReLU Networks: Equivalent Convex Optimization Models and Implicit Regularization* (`arXiv:2103.01499v3`, ICLR 2022) by Tolga Ergen, Arda Sahiner, Batu Ozturkler, John Pauly, Morteza Mardani, and Mert Pilanci.

All definitions, intermediate constructions, and theorems are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2103_01499` with zero `sorry`s and zero external axiomatized theorems.

## Formalization Notes

The notes below record statement discrepancies and specification clarifications identified between the compiled LaTeX source (`iclr2022_conference.tex`, `arXiv:2103.01499v3`, ICLR 2022) and the formalized results in `Papers/arxiv-2103.01499/`. Each discrepancy is paired with a formal counterexample theorem and an amended statement proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2103_01499`.

### 1. Theorem 3.1: CNN Primal and Convex Program Objectives, Dimensions, and Width Guard

- **Source location**: `iclr2022_conference.tex:547` (Eq. (14)), `562` and Appendix D.1 `1529` (Eq. (16)), and surrounding text at `488, 562, 568`.
- **Note**:
  1. Equation (14) (`547`) writes the CNN training data-fit term as `(1/2) ‖∑_j ∑_k (BN^C(X_k z_j))_+ w_j - y‖_2` without the square `^2` on the residual norm. Without squaring, weak duality `p_{2c}^* ≥ d_{2c}^*` with respect to the quadratic dual in Eq. (15) (`555`) fails.
  2. Equation (16) (`562` and Appendix D.1 `1529`) writes `(1/2) ‖∑_i ∑_k D_{ik} U'_{Mk} (q_i - q'_i)‖`, omitting both `- y` and the square `^2`, and writes `q_i, q'_i ∈ ℝ^{h+1}` (`562`) instead of `ℝ^{r_c+1}`. The surrounding variable-count summaries likewise write `2 P r` (`488`) instead of `2 P (r + 1)` and `2 r_c P_c` (`568`) instead of `2 (r_c + 1) P_c`.
  3. As in Theorem 2.2, strong duality and Carathéodory compression require `n + 1 ≤ m₁` hidden filters (omitted in the informal statement).
- **Formal counterexamples & repair (`Papers/arxiv-2103.01499/CNNConvexProgram.lean`)**:
  - `cnn_primal_unsquared_dual_counterexample` proves at `n = K = h = 1`, `X₀ = [1]`, `y = [4]`, `β = 1` that the literal unsquared primal objective `cnnLiteralUnsquaredPrimalObj` attains `2` at `0` (so `cnnLiteralUnsquaredPrimalVal ≤ 2`), whereas `v = [1]` is dual-feasible with `scalarDualObj y v = 7 / 2` (`cnnLiteralUnsquaredPrimalVal < cnnDualVal`).
  - `cnn_convex_literal_counterexample` proves at `n = K = h = 1`, `X₀ = [1]`, `y = [1]`, `β = 1` that `cnnLiteralConvexObj` is nonnegative and attains minimum `0` at `(0, 0)`, strictly below `cnnScaledVal = 1 / 2`.
  - `cnnPrimalObj`, `cnnConvexProgramObj` (over `Fin (r + 1)` with squared residual `‖... - y‖ ^ 2`), `cnn_convexProgram_strongDuality`, `cnn_convexProgram_eq`, and `cnn_convexProgram_canonical` formalize the repaired squared statements under `n + 1 ≤ m₁`.

### 2. Remark 3.1: CNN Hyperplane Arrangement Bound

- **Source location**: `iclr2022_conference.tex:572` (Remark 3.1) and commented display at `573–575`.
- **Note**: Line `572` states the upper bound `P_c ≤ 2 r_c (e(n - 1)/r_c)^{r_c}`, using `n - 1` instead of `n K - 1` (the stacked patch matrix `M ∈ ℝ^{n K × h}` has `n K` rows, as reflected in the commented-out display at lines `573–575`).
- **Formal counterexample & repair (`Papers/arxiv-2103.01499/HyperplaneArrangements.lean`, `CNNConvexProgram.lean`)**:
  - `cnn_complexity_unrepaired_counterexample` proves at `n = 2, K = 2, h = 2, r_c = 2` (`2 ≤ n`, patches `(1, 0), (1, 1), (0, 1), (-1, 1)` in general position) that `M = stackPatches cnnComplexityCounterexamplePatches` has `M.rank = 2` and `(strictArrangements M).card = 8`, strictly exceeding the literal `n - 1` bound `2 * 2 * (e * (2 - 1) / 2)^2 = e^2 < 8`.
  - `card_strictArrangements_cnn_le_exp_bound` and `cnn_augmentedU_arrangement_bound` prove the sharp `n * K - 1` bounds (and `r + 1 ≤ n * K` for `U'_M`).

### 3. Theorem 4.2: Deep Vector Closed-Form Solution Refers to Scaled Objective

- **Source location**: `iclr2022_conference.tex:613` (Theorem 4.2) and Appendix F.2 (`1650–1668`).
- **Note**: Theorem 4.2 (`613`) states that the closed-form parameters solve the unscaled objective in Eq. (3) (`407`, which penalizes `(β/2) ‖W^{(L-1)}‖_F^2`), whereas its proof in Appendix F.2 (`1650–1668`) follows Theorem 2.4, which applies to the unit-BN scaled formulation in Eq. (10) / Eq. (4) (`508` / `415`) after eliminating penultimate-layer weight decay via positive scaling invariance.
- **Formal counterexamples & repair (`Papers/arxiv-2103.01499/ClosedFormVector.lean`)**:
  - `deep_vector_closedform_unscaled_counterexample` proves at `n = d = C = 1`, `X = I₁`, `Y = I₁`, `β = 1/2` that the closed-form parameter tuple `θStar` satisfies all standing hypotheses and has unscaled primal objective `deepVectorPrimalObj = 11 / 16`, whereas scaling `W^{(L-1)}` by `1 / 2` preserves the forward map and unit-BN constraint and lowers the unscaled objective to `1 / 2 < 11 / 16` (with optimal value `deepVectorPrimalVal = 3 / 8 < 11 / 16`).
  - `deepVector_closedForm_optimality` proves optimality of `closedFormVectorDeepParams` for `deepVectorScaledObj` and equality `deepVectorPrimalVal = deepVectorScaledVal = deepVectorDualVal`.

### 4. Theorem 5.1: Implicit Regularization Gradient Identity Without Hidden Weight Decay

- **Source location**: `iclr2022_conference.tex:679–684` (Theorem 5.1) and Appendix E.2 (`1553–1590`).
- **Note**: The main statement of Theorem 5.1 (`680`) pairs Eq. (9) (`501`, which includes hidden weight decay `(β/2) ‖W^{(1)}‖_F^2`) with the whitened objective in Lemma 5.1 (`670`, which omits hidden weight decay). However, Appendix E.2 (`1555–1572`) explicitly drops the `(β/2) ‖W^{(1)}‖_F^2` gradient term when computing `∇_{W_j^{(1)}}`. When hidden weight decay `β > 0` is present in the objective, transforming the gradient to `q`-space produces an extra nonzero drift term `+ β • q_j`. (Additionally, line `1587` in Appendix E.2 swaps `Δ_{v2b,j}^{(k)}` and `Δ_{v2,j}^{(k)}` relative to line `682`, and line `1396` in Appendix C.4 omits `1/√n` in the bias term.)
- **Formal counterexamples & repair (`Papers/arxiv-2103.01499/ImplicitRegularization.lean`)**:
  - `thm_implicit_reg_reg_grad` proves the exact identity with weight decay: `Σ Vᵀ ∇_{W_j^{(1)}} = Σ² Δ_{v2b} + β • q_j`.
  - `implicit_reg_weight_decay_counterexample` proves at `n = 2, d = 1, C = 1, β = 1`, `X = [1; -1]`, `Y = 0`, `W^{(1)} = [1]`, `γ = 1, α = 0, w^{(2)} = [1]` that `Σ Vᵀ Δ_{v2,reg} ≠ Σ² Δ_{v2b}` (`q₀ ≠ 0`).
  - `thm_implicit_reg`, `thm_implicit_reg_non_hidden_grads`, and `thm_implicit_reg_non_hidden_gdStep` formalize the exact identity `Δ_{v2} = Σ² Δ_{v2b}` and matching non-hidden GD updates under `twoLayerVectorNoHiddenRegObj` / `whitenedVectorObj`.

### 5. Section 5.2: Singular-Value Truncation Cutoff Indicator

- **Source location**: `iclr2022_conference.tex:709–710` (Section 5.2, Eq. (20)).
- **Note**: Line `709` defines `\mathcal{T}_k(Σ)_{ii} := σ_i \mathbbm{1}\{i ≥ k\}` while line `710` states that `\mathcal{T}_k` retains the top `k ≤ r` singular values (ordered in descending order as at `653`). With descending singular values, `i ≥ k` retains the smallest singular values rather than the top `k`.
- **Formal counterexample & repair (`Papers/arxiv-2103.01499/ImplicitRegularization.lean`)**:
  - `svdTruncate_literal_typo_counterexample` proves on `A = diag(2, 1)` (`Antitone D.s`) at `k = 1` that 0-based `k ≤ i` keeps the smallest singular value (squared Frobenius error `4 > 1`), while 1-based `k ≤ i + 1` keeps both singular values (`rank = 2 > 1`).
  - `singularCutoff` and `svdTruncate` use `i.val < k`; for descending (`Antitone D.s`) compact SVDs, `isPosCompactSVD_singularValues_eq`, `svdTruncate_error_sq_eq_truncatedSVD`, `svdTruncate_isLeast_frobenius_error`, `exists_orderedPosCompactSVD_truncatedSVD_eq`, and `svdTruncate_isOrderedThinSVD_error_sq` prove equivalence with canonical `Matrix.truncatedSVD` and Mirsky–Eckart–Young optimal rank-`k` Frobenius error.

### 6. Theorem G.1: BN-After-ReLU Convex Program Cone Constraint, Slice Index, and Width Guard

- **Source location**: `iclr2022_conference.tex:1691–1697, 1738–1739` (Theorem G.1).
- **Note**: Lines `1693–1694` and `1738–1739` express the conic feasibility constraint using the pseudoinverse slice `(2 D_i - I_n) X V_i Σ_i^{-1} s_{i,1:r_i-1} ≥ 0` (and line `1697` describes `s_{i,1:r_i-1}` as all entries of `s_i ∈ ℝ^{r_i+1}` except the last one, instead of `s_{i,1:r_i}`). Because the compact SVD `(U_i, Σ_i, V_i)` of the centered active-block matrix `(I_n - (1/n) 𝟏 𝟏ᵀ) D_i X` annihilates components of `w` in the nullspace `ker((I_n - (1/n) 𝟏 𝟏ᵀ) D_i X)` (including constant shifts on `S` and components supported on `Sᶜ`), `V_i Σ_i^{-1} q_i` can fail `(2 D_i - I_n) X (V_i Σ_i^{-1} q_i) ≥ 0` even when `q_i = Σ_i V_iᵀ w` for a valid vector `w` in the sign cone `(2 D_i - I_n) X w ≥ 0`. Strong duality and Carathéodory compression also require `n + 1 ≤ m₁` hidden neurons.
- **Formal counterexample & repair (`Papers/arxiv-2103.01499/BNAfterReLUConvexProgram.lean`)**:
  - `bnafter_cone_counterexample` exhibits the invertible `3 × 3` matrix `X = ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]]`, `S = {0} ∈ strictArrangements X`, and `w = [1, -1, -2]` satisfying `InSignCone {0} (X w)` such that for every positive compact SVD `D_S` of `centerMat (signDiag {0} * X)`, `q = Σ_S V_Sᵀ w ≠ 0` violates the pseudoinverse inequality, and `q' = 0` is in fact the sole vector satisfying `(2 D_S - I_3) X V_S Σ_S⁻¹ q' ∈ InSignCone {0}`.
  - `BNAfterCone` replaces the pseudoinverse inequality by the exact forward-image cone `∃ w, InSignCone S (X w) ∧ initVec s = (Σ_S V_Sᵀ) w` (with `initVec` projecting `ℝ^{r_S+1} → ℝ^{r_S}`), yielding the repaired strong duality and convex program equivalences `bnAfter_convexProgram_strongDuality`, `bnAfter_convexProgram_eq`, `bnAfter_convexProgram_weakArrangements_eq`, and `bnAfter_convexProgram_strictArrangements_eq` under `n + 1 ≤ m₁`, jointly inhabited at a non-degenerate witness in `bnafter_joint_domain_witness`.

### 7. Appendix B.1: Arbitrary Convex Loss Dual Objective and Constraint

- **Source location**: `iclr2022_conference.tex:1051–1068` (Appendix B.1, general-loss primal and dual displays at `1055, 1061`).
- **Note**: The dual display at line `1061` contains three discrepancies relative to the general-loss primal (`1055`) and Eq. (5) (`422`): (i) it maximizes `-L^*(v)` with `L^*(v) = max_z z^T v - L(z, y)` (`1067`) rather than `-L^*(-v)`, (ii) it omits the ReLU activation inside the dual constraint `|v^T BN(A^{(L-2)} w^{(1)})| ≤ β`, and (iii) it writes `w^{(1)}` in place of `w^{(L-1)}`.
- **Formal counterexample & repair (`Papers/arxiv-2103.01499/ScalingAndDuality.lean`)**:
  - `generalLossDual_literal_counterexample` proves both failures on squared loss `(1/2) ‖z - y‖²`: (i) at `n = 1, y = [1], v = [1]`, `-L^*(v) = -3 / 2` whereas `generalLossDualObj` evaluates `-L^*(-v) = 1 / 2`; and (ii) at `n = 3, d = 1, X = [1; -1; 0], y = [1, 1, -2], β = 1 / 2`, `v = -y` satisfies the un-ReLU'd constraint `|v^T BN(X w)| ≤ 1 / 2` for every `(w, γ, α)` on `γ² + α² = 1` and attains literal dual objective `-L^*(v) = 3`, strictly above `deepGeneralLossScaledVal < 3` (violating weak duality).
  - `generalLossDualObj`, `generalLossDualVal`, `generalLossDualObj_le_scaledObj`, and `generalLossDualVal_le_scaledVal` formalize Fenchel weak duality for `-L^*(-v)` over `IsDeepScalarDualFeasible`.

### 8. Theorem 2.2: Whitened `U'` Hyperplane Arrangements and Carathéodory Width Guard

- **Source location**: `iclr2022_conference.tex:464–487` (Section 2.2 and Theorem 2.2, Eq. (8)).
- **Note**: Section 2.2 defines the hyperplane arrangements `{D_i}_{i=1}^P` using raw input features `X w`, whereas Theorem 2.2 (`469–479`, Eq. (8)) applies `D_i` to the whitened augmented matrix `U' = [U, 𝟏/√n]`. Because centering and whitening alter the hyperplane arrangement structure, using `strictArrangements X` in Eq. (8) fails to match the BN network class in general. In addition, exact primal attainment of the convex program requires hidden width `n + 1 ≤ m₁` via Carathéodory's theorem.
- **Formal counterexample & repair (`Papers/arxiv-2103.01499/ScalarConvexProgram.lean`)**:
  - `scalar_convex_raw_X_arrangement_counterexample` exhibits `n = 3, d = 1, m₁ = 1`, `X = [1; 2; 3]`, `y = [1, 0, 0]`, `β = 1/100`, where every convex combination over `strictArrangements X` has objective `≥ 1/12`, whereas a single BN neuron achieves `√2 / 100 < 1/12`.
  - `twoLayerScalar_convexProgram_strongDuality`, `twoLayerScalar_convexProgram_eq`, and `twoLayerScalar_convexProgram_canonical` formalize Theorem 2.2 over `strictArrangements (augmentedU D.U)` with explicit width guard `n + 1 ≤ m₁`.

### 9. Theorem 2.3: Vector Convex Program Whitened `U'` Arrangements and Carathéodory Width Guard

- **Source location**: `iclr2022_conference.tex:516–523` (Theorem 2.3, Eq. (12)).
- **Note**: As in Theorem 2.2, Theorem 2.3 (`516–523`, Eq. (12)) requires hyperplane arrangements `strictArrangements (augmentedU D.U)` of the whitened augmented matrix `U' = [U, 𝟏/√n]` rather than raw-`X` arrangements, together with the Carathéodory width condition `n * C + 1 ≤ m₁` in `ℝ^{n × C}` to reconstruct a primal witness from the constrained nuclear-norm solution.
- **Formalization (`Papers/arxiv-2103.01499/VectorConvexProgram.lean`)**:
  - `twoLayerVector_convexProgram_strongDuality`, `twoLayerVector_convexProgram_eq`, and `twoLayerVector_convexProgram_canonical` formalize Theorem 2.3 over `strictArrangements (augmentedU D.U)` with `constrainedNuclearNorm` and `n * C + 1 ≤ m₁`.

## Source & Attribution

- **Title**: *Demystifying Batch Normalization in ReLU Networks: Equivalent Convex Optimization Models and Implicit Regularization*
- **Author(s)**: Tolga Ergen, Arda Sahiner, Batu Ozturkler, John Pauly, Morteza Mardani, Mert Pilanci
- **Copyright**: Copyright © 2022 Tolga Ergen, Arda Sahiner, Batu Ozturkler, John Pauly, Morteza Mardani, Mert Pilanci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.01499 (`arXiv:2103.01499v3`, ICLR 2022); arXiv cs.LG (2021; v3 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers every compiled mathematical definition, lemma, proposition, theorem, corollary, and remark in `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022):

- **Scaling & Duality (`sec:effective_reg`, `lemma:scaling_overview`, `lemma:scaling_twolayer_vector`, `sec:arbitrary_loss`)**: Positive scaling invariance eliminates weight decay on prefix/hidden linear layers and reduces penultimate-layer weight decay to unit-circle `ℓ₁` / `ℓ_{1,2}` constraints, yielding weak duality and arbitrary convex loss Fenchel-conjugate dual bounds.
- **High-Dimensional Closed-Form Optimality (`theo:twolayer_closedform`, `lemma:twolayer_dual`, `theo:deep_closedform`, `theo:twolayer_vector_closedform`, `theo:deep_vector_closedform`)**: Explicit closed-form dual and primal solutions and strong duality (`p* = d*`) under full row rank (`n ≤ d` or overparameterized `rank(A^{(L-2)}) = n`), including one-hot multi-class vector outputs.
- **Hyperplane Arrangements & Exact Convex Programs (`theo:twolayer_convexprogram`, `theo:twolayer_vector_convexprogram`, `theo:cnn_convexprgoram`, `rem:cnn_complexity`)**: Exact finite-dimensional group-lasso and constrained nuclear-norm convex programs over whitened augmented features `U' = [U, 𝟏/√n]` (`U'ᵀ U' = I_{r+1}`), Cover–Winder hyperplane arrangement bounds, Carathéodory compression (`m₁ ≥ n + 1`, `m₁ ≥ nC + 1`), and patch-stacked convolutional architectures.
- **Implicit Regularization & Explicit SVD Truncation (`lem:equivalent_whitening`, `thm:implicit_reg`, `rem:implicit_gd_path`, `eq:window_fn`)**: Exact equivalence between standard BN training and whitened weight-normalized training, exact gradient-space relation `Δ_{v2} = Σ² Δ_{v2b}` explaining directional amplification of larger singular directions, and low-rank singular-value truncation.
- **BN After ReLU (`sec:bn_after_relu`: `theo:twolayer_bnafter_closedform`, `theo:twolayer_bnafter_convexprogram`)**: Scaling equivalence, high-dimensional single-neuron closed-form solution, and the repaired exact conic convex program for post-activation Batch Normalization (`BN((X w_j)_+)`).

Empirical image-classification plots and benchmark evaluations (Section 6 / CIFAR-10 and CIFAR-100 experiments, Figures 1–10 in the main text and Appendix A) are experimental evaluations rather than theorem statements and are not formalized. Eight statement discrepancies verified in `iclr2022_conference.tex` (together with the parallel Theorem 2.3 specification note) are amended in the main theorems and documented with formal counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2103.01499.lean` — Umbrella module re-exporting all 13 modules below.
- `Papers/arxiv-2103.01499/Defs.lean` — Euclidean centering (`centeringMatrix`, `centerVec`, `centerMat`), ReLU (`reluVec`, `reluMat`), full-batch BN (`batchNormVec`, `batchNormMat`, `closedFormBNParams`), positive compact SVD right-inverse lemma (`isPosCompactSVD_mul_V_inv_diag` over canonical `Matrix.CompactSVD` / `Matrix.IsPosCompactSVD`), and whitened features `augmentedU`.
- `Papers/arxiv-2103.01499/NetworkDefs.lean` — Arbitrary-depth (`PrefixBNStack`, `DeepScalarParams`, `DeepVectorParams`) and two-layer (`TwoLayerScalarParams`, `TwoLayerVectorParams`) network architectures, primal/scaled/dual objectives and optimal values, and `IsOneHotMatrix`.
- `Papers/arxiv-2103.01499/ScalingAndDuality.lean` — Multi-layer scaling invariances, effective regularization (`deepScalarPrimalVal_eq_effReg`, `deepScalar_scaling_equivalence`, `deepVector_scaling_equivalence`), weak duality (`deepScalarDualVal_le_scaledVal`, `deepVectorDualVal_le_scaledVal`), Fenchel duality for arbitrary convex losses (`generalLossDualVal_le_scaledVal`, `generalLossDual_literal_counterexample`), and general conic group-lasso strong duality (`exists_groupLassoObj_strong_duality`).
- `Papers/arxiv-2103.01499/HyperplaneArrangements.lean` — Sign cones (`InSignCone`), `strictArrangements`, `weakArrangements`, `HasNonzeroRows`, Cover–Winder combinatorial and exponential chamber bounds, stacked CNN patch arrangements (`stackPatches`, `card_strictArrangements_cnn_le_exp_bound`), and the CNN complexity counterexample (`cnn_complexity_unrepaired_counterexample`).
- `Papers/arxiv-2103.01499/WhitenedEquivalence.lean` — Whitened weight-normalized parameterization (`WhitenedVectorParams`), objective without hidden-layer weight decay (`twoLayerVectorNoHiddenRegObj`), and global equivalence (`twoLayerVector_whitened_equivalence`).
- `Papers/arxiv-2103.01499/ClosedFormScalar.lean` — Dual closed form (`deepScalarDualVal_eq_closedForm`) and overparameterized closed-form primal optimality (`twoLayerScalar_closedForm_optimality`, `deepScalar_closedForm_optimality`, `deepScalar_strong_duality`).
- `Papers/arxiv-2103.01499/ClosedFormVector.lean` — Vector-output one-hot closed-form optimality (`twoLayerVector_closedForm_optimality`, repaired `deepVector_closedForm_optimality`) and unscaled-objective counterexample (`deep_vector_closedform_unscaled_counterexample`).
- `Papers/arxiv-2103.01499/ScalarConvexProgram.lean` — Exact two-layer scalar convex program equivalence (`twoLayerScalar_convexProgram_strongDuality`, `twoLayerScalar_convexProgram_eq`, `twoLayerScalar_convexProgram_canonical`), whitened feature properties (`augmentedU_properties`), and raw-`X` arrangement counterexample (`scalar_convex_raw_X_arrangement_counterexample`).
- `Papers/arxiv-2103.01499/VectorConvexProgram.lean` — Constrained nuclear norm (`constrainedNuclearNorm`), compact convex-body strong duality, Carathéodory compression (`m₁ ≥ nC + 1`), exact equivalence (`twoLayerVector_convexProgram_strongDuality`, `twoLayerVector_convexProgram_eq`, `twoLayerVector_convexProgram_canonical`), and whitening/nuclear-norm comparison (`twoLayerVector_remark_whitening_and_nuclear`).
- `Papers/arxiv-2103.01499/CNNConvexProgram.lean` — Two-layer scalar CNN scaling (`cnn_scaling_equivalence`), weak duality (`cnnDualVal_le_scaledVal`), exact convex program (`cnn_convexProgram_strongDuality`, `cnn_convexProgram_eq`, `cnn_convexProgram_canonical`), chamber bound (`cnn_augmentedU_arrangement_bound`), and literal-objective counterexamples (`cnn_convex_literal_counterexample`, `cnn_primal_unsquared_dual_counterexample`).
- `Papers/arxiv-2103.01499/ImplicitRegularization.lean` — Gradient descent update comparisons (`thm_implicit_reg`, `thm_implicit_reg_non_hidden_grads`, `thm_implicit_reg_non_hidden_gdStep`), weight-decay drift characterization (`thm_implicit_reg_reg_grad`, `implicit_reg_weight_decay_counterexample`), and explicit ordered SVD truncation (`singularCutoff`, `svdTruncate`, `svdTruncate_error_sq_eq_truncatedSVD`, `svdTruncate_isLeast_frobenius_error`, `exists_orderedPosCompactSVD_truncatedSVD_eq`, `svdTruncate_literal_typo_counterexample`).
- `Papers/arxiv-2103.01499/BNAfterReLUClosedForm.lean` — BN-after-ReLU scaling (`bnAfter_scaling_equivalence`), weak duality (`bnAfterDualVal_le_scaledVal`), and high-dimensional closed-form optimality (`bnAfter_closedForm_optimality`).
- `Papers/arxiv-2103.01499/BNAfterReLUConvexProgram.lean` — Closedness of polyhedral cone linear images (`isClosed_linearImage_halfspaceInter`), forward-image cone `BNAfterCone`, repaired exact convex program (`bnAfter_convexProgram_strongDuality`, `bnAfter_convexProgram_eq`, `bnAfter_convexProgram_weakArrangements_eq`, `bnAfter_convexProgram_strictArrangements_eq`), invertible `3 × 3` pseudoinverse-cone counterexample (`bnafter_cone_counterexample`), and joint domain witness (`bnafter_joint_domain_witness`).

## Source-to-Lean Correspondence

| Paper Item (`iclr2022_conference.tex`) | Lean Declaration(s) in `Papers.arxiv_2103_01499` |
|:--- |:--- |
| Preliminaries, BN operator (`eq:bn_def`, `369–398`) | `centerVec`, `centerMat`, `reluVec`, `batchNormVec`, `batchNormMat`, `augmentedU` (`Defs.lean`) |
| Lemma 1.1 / `lemma:scaling_overview` (`411–417`, `1075–1123`) | `deepScalarPrimalVal_eq_effReg`, `deepScalar_scaling_equivalence`, `twoLayerScalar_scaling_equivalence` (`ScalingAndDuality.lean`) |
| Dual problem (`eq:dual_overview`, `eq:twolayer_dual`, `419–440`, `1128–1150`) | `deepScalarDualVal_le_scaledVal`, `deepScalarDualVal_le_primalVal`, `twoLayerScalarDualVal_le_scaledVal` (`ScalingAndDuality.lean`) |
| Theorem 2.1 / `theo:twolayer_closedform`, `lemma:twolayer_dual` (`447–458`, `1177–1277`) | `deepScalarDualVal_eq_closedForm`, `twoLayerScalarDualVal_eq_closedForm`, `twoLayerScalar_closedForm_optimality` (`ClosedFormScalar.lean`) |
| Hyperplane arrangements (`464–466`, `1154–1167`) | `InSignCone`, `strictArrangements`, `weakArrangements`, `card_strictArrangements_le_sum_choose`, `card_strictArrangements_le_exp_bound` (`HyperplaneArrangements.lean`) |
| Theorem 2.2 / `theo:twolayer_convexprogram` (`469–479`, `1284–1385`) | `twoLayerScalar_convexProgram_strongDuality`, `twoLayerScalar_convexProgram_eq`, `twoLayerScalar_convexProgram_canonical` (`ScalarConvexProgram.lean`) |
| Remark 2.1 (`489–491`) | `augmentedU_transpose_mul_self` (`Defs.lean`), `augmentedU_properties`, `scalar_convex_raw_X_arrangement_counterexample` (`ScalarConvexProgram.lean`) |
| Lemma 2.1 / `lemma:scaling_twolayer_vector` (`504–510`, `1390–1410`) | `deepVector_scaling_equivalence`, `twoLayerVector_scaling_equivalence`, `deepVectorDualVal_le_scaledVal` (`ScalingAndDuality.lean`) |
| Theorem 2.3 / `theo:twolayer_vector_convexprogram` (`516–523`, `1416–1445`) | `constrainedNuclearNorm`, `twoLayerVector_convexProgram_strongDuality`, `twoLayerVector_convexProgram_eq`, `twoLayerVector_convexProgram_canonical` (`VectorConvexProgram.lean`) |
| Remark 2.2 (`524–526`) | `twoLayerVector_remark_whitening_and_nuclear`, `nuclearNorm_le_constrainedNuclearNorm` (`VectorConvexProgram.lean`) |
| Theorem 2.4 / `theo:twolayer_vector_closedform` (`529–539`, `1450–1504`) | `twoLayerVector_closedForm_optimality` (`ClosedFormVector.lean`) |
| CNN scaling & dual (`eq:cnn_primal`, `eq:cnn_dual`, `545–555`) | `cnnBNVec_eq_block_batchNormVec_stackPatches`, `cnn_scaling_equivalence`, `cnnDualVal_le_scaledVal` (`CNNConvexProgram.lean`) |
| Theorem 3.1 / `theo:cnn_convexprgoram` (`557–567`, `1513–1534`) | `cnn_convexProgram_strongDuality`, `cnn_convexProgram_eq`, `cnn_convexProgram_canonical` (`CNNConvexProgram.lean`) |
| Remark 3.1 / `rem:cnn_complexity` (`570–576`) | `card_strictArrangements_cnn_le_exp_bound` (`HyperplaneArrangements.lean`), `cnn_augmentedU_arrangement_bound` (`CNNConvexProgram.lean`) |
| Theorem 4.1 / `theo:deep_closedform` (`587–599`, `1595–1643`) | `deepScalar_closedForm_optimality`, `deepScalar_strong_duality` (`ClosedFormScalar.lean`) |
| Theorem 4.2 / `theo:deep_vector_closedform` (`611–622`, `1649–1668`) | `deepVector_closedForm_optimality` (`ClosedFormVector.lean`) |
| Lemma 5.1 / `lem:equivalent_whitening` (`666–673`, `1538–1551`) | `twoLayerVector_whitened_equivalence` (`WhitenedEquivalence.lean`) |
| Theorem 5.1 / `thm:implicit_reg` (`678–683`, `1552–1590`) | `thm_implicit_reg`, `thm_implicit_reg_non_hidden_grads`, `thm_implicit_reg_non_hidden_gdStep`, `thm_implicit_reg_reg_grad` (`ImplicitRegularization.lean`) |
| Explicit SVD truncation (`eq:window_fn`, `705–710`) | `singularCutoff`, `svdTruncate`, `isPosCompactSVD_singularValues_eq`, `svdTruncate_error_sq_eq_truncatedSVD`, `svdTruncate_isLeast_frobenius_error`, `exists_orderedPosCompactSVD_truncatedSVD_eq` (`ImplicitRegularization.lean`) |
| Arbitrary convex loss extension (`sec:arbitrary_loss`, `1051–1068`) | `generalLossDualObj`, `generalLossDualVal`, `generalLossDualObj_le_scaledObj`, `generalLossDualVal_le_scaledVal`, `generalLossDual_literal_counterexample` (`ScalingAndDuality.lean`) |
| Theorem G.1 / `theo:twolayer_bnafter_convexprogram` (`1687–1697`, `1732–1741`) | `BNAfterCone`, `bnAfter_convexProgram_strongDuality`, `bnAfter_convexProgram_eq`, `bnAfter_convexProgram_weakArrangements_eq`, `bnAfter_convexProgram_strictArrangements_eq` (`BNAfterReLUConvexProgram.lean`) |
| Theorem G.2 / `theo:twolayer_bnafter_closedform` (`1698–1706`, `1717–1728`) | `bnAfter_scaling_equivalence`, `bnAfterDualVal_le_scaledVal`, `bnAfter_closedForm_optimality` (`BNAfterReLUClosedForm.lean`) |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_01499'
lake exe axioms --module 'Papers.arxiv_2103_01499'
```
