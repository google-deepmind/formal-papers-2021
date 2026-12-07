# `arXiv:2101.04807v2`: Sparse Sampling Kaczmarz–Motzkin Method with Linear Convergence

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Ziyang Yuan, Hui Zhang, and Hongxia Wang, *"Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence"* (`arXiv:2101.04807v2`, `docsiamart.tex`).

## Source & Attribution

- **Title**: *Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence*
- **Author(s)**: Ziyang Yuan, Hui Zhang, Hongxia Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.04807 (`arXiv:2101.04807v2`); DOI: https://doi.org/10.1002/mma.7990; arXiv math.NA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Canonical Carriers

All definitions live strictly inside `namespace Papers.arxiv_2101_04807` and build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Hilbert & Euclidean spaces**: `EuclideanSpace ℝ (Fin d)` / `WithLp 2 (Fin d → ℝ)` (and arbitrary `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]` in `Preliminaries` and `Algorithm`), `Matrix (Fin m) (Fin n) ℝ`, `Matrix.toEuclideanLin`, `InnerProductSpace.hyperplane` (`PaperLib.Optimization.StripeProjection.Basic`), Mathlib's `Pi` `ℓ_∞` norm `‖·‖` on `Fin m → ℝ`, and `Matrix.maxRowL1Norm` (`PaperLib.Analysis.Matrix.OperatorNormSchur`).
- **Convex analysis & non-smooth optimization** (`PaperLib.Optimization.*`, `PaperLib.Analysis.Convex.*`, `PaperLib.Statistics.HighDimensional.SoftThresholding`, `PaperLib.Analysis.InnerProductSpace.SmallestSingularValue`): `Optimization.hilbertSubdiff`, `StrongConvexOn`, `TauCeti.fenchelConjugate`, `TauCeti.HasLipschitzGrad`, `Optimization.subgradBregmanDiv`, `Optimization.metricProj`, `EuclideanSpace.softThreshold`, `TauCeti.isConvexPolyhedron_halfspaceInter`, `TauCeti.mem_active_cone_of_forall_inner_le_zero`, `TauCeti.exists_linearIndependent_nonneg_sum_eq`, `ContinuousLinearMap.smallestNonzeroSingularValue`.
- **Discrete Markov chains & probability** (`PaperLib.Probability.ProbabilityMassFunction.*`): finitely supported measures `(· →₀ ℝ)` with `Finsupp.IsProbMeasure`, `Finsupp.IsProbMeasure.toPMF` (`PMF`), and `ProbabilityTheory.IsProbDist`.

### Files in `Papers/arxiv_2101_04807/`

1. `Preliminaries.lean`: Section 2 — Hilbert subdifferentials (including singleton gradient identity for differentiable convex functions), strong convexity characterizations, Rockafellar–Wets conjugate smoothness, Bregman distance, Schöpfer–Lorenz strong-convexity inequalities, existence/uniqueness and Euclidean reduction of Bregman projections, repaired 4-way TFAE characterization (``), plus non-vacuity and counterexample witnesses.
2. `Algorithm.lean`: Section 3 — augmented Basis Pursuit objective, `IsBpSolution` uniqueness and nonvanishing, exact line search Lemma `` (`\eqref{BIN}`), inexact Bregman step `\eqref{backbone}`, greedy row selection, subset sampling probabilities `\eqref{probability}` (`1 / \binom{m}{\beta}` uniform reduction), single-step updates (`SskmStepKind`, `sskmRowStep`), and SSKM Markov chain distributions (`sskmTransitionDist`, `sskmStateDist`, `sskmStatePMF`, `distExpect`).
3. `SubmatrixSingularValue.lean`: Column submatrix operators `colSubmatrixOp`, Schöpfer–Lorenz constant `submatrixSmallestNonzeroSingularValue` ($\tilde{\sigma}_{\min}(\mathbf{A})$), nonzero coordinate floor `absMinNonzero` ($|\mathbf{x}|_{\min}$), proof that $\tilde{\sigma}_{\min}(\mathbf{A}) \le \sigma_{\min}^+(\mathbf{A})$ with equality on full-column-rank matrices.
4. `ErrorBound.lean`: Section 4.1 — dual KKT multiplier existence via polyhedral Farkas/Carathéodory active cones, repaired global Bregman error bound Lemma `` (`\eqref{error}`), and $\lambda = 0$ Remark `\eqref{eq}`.
5. `Convergence.lean`: Section 4.2 noiseless convergence & Section 3.1/Table 1 reductions — double-counting subset combinatorics, dynamic ratio `gammaRatio` ($\gamma_k \in [1, \beta_k]$ with extremal characterizations), contraction factor `sskmContractionFactor`, tower and deterministic-bound (`supportGammaSup`, worst-case $\beta_k$) linear convergence in Bregman distance and Euclidean error norm (``), and RK/SRK/Motzkin limits ($\beta_k = 1$, $\beta_k = m$, and $\lambda = 0$ `\eqref{lin}`).
6. `NoisyConvergence.lean`: Section 4.2 noisy convergence (``) — single-step noisy Bregman bounds for exact and inexact updates, exact rate without Young degradation at $\beta_k = 1$, general $1 \le \beta_k \le m$ Young-degraded linear convergence with geometric tails and linear $\delta$ bias in the exact-step penalty (`noisyStepAddErr`), and the joint intended-domain non-vacuity witness `convergence_finThree_witness`.
7. `Errata.lean`: Compiling standard-Lean-axioms counterexamples for literal source formulations in Algorithm ``, Table 1, Lemma ``, and Theorem `` (Notes 2–5 and 10–14 below; Note 1 is in `Preliminaries.lean`).
8. `ErrataMain.lean`: Compiling standard-Lean-axioms counterexamples for literal source formulations in Theorem `` and its Remark (Notes 6–9 below).
9. `Papers/arxiv_2101_04807.lean`: Umbrella export module.

Note: Section 5 of `docsiamart.tex` (`lines 614–850`, Figures 1–5 and Tables 2–3) consists of MATLAB empirical simulations and benchmark plots rather than mathematical claims and is outside formal proof scope.

## Source Correspondence Table

| Source item (`docsiamart.tex`, `arXiv:2101.04807v2`) | Lean module & declarations (`Papers.arxiv_2101_04807.*`) |
| :--- | :--- |
| Sec. 2.1 (`lines 238–244`): subdifferential & $\alpha$-strong convexity | `Preliminaries`: `hilbertSubdiff_nonempty`, `hilbertSubdiff_eq_singleton_gradient`, `strongConvexOn_add_inner_add_sq_le`, `strongConvexOn_iff_forall_mem_hilbertSubdiff(_finiteDimensional)` |
| Sec. 2.1 (`lines 247–252`): Fenchel conjugate & Rockafellar–Wets Thm | `Preliminaries`: `fenchelConj`, `inner_sub_le_fenchelConj`, `fenchelConj_conjugate_smoothness(_finiteDimensional)`, `hasLipschitzGrad_fenchelConj(_finiteDimensional)`, `mem_hilbertSubdiff_iff_eq_gradient_fenchelConj(_finiteDimensional)` |
| Sec. 2.2 (`lines 256–260`): Def ``, differentiable subdiff & Euclidean norm | `Preliminaries`: `bregmanDist`, `bregmanDist_apply`, `hilbertSubdiff_eq_singleton_gradient`, `bregmanDist_half_norm_sq`, `bregmanDist_norm_sq` |
| Sec. 2.2 (`lines 263–268`): Bregman strong convexity Lemma | `Preliminaries`: `bregmanDist_strongConvex_ineq`, `bregmanDist_eq_zero_iff` |
| Sec. 2.3 (`lines 278–282`): Def `` & metric proj | `Preliminaries`: `existsUnique_isMinOn_bregmanDist(_finiteDimensional)`, `bregmanProj`, `eq_bregmanProj_iff(_finiteDimensional)`, `bregmanProj_eq_metricProj_half_norm_sq` |
| Sec. 2.3 (`lines 284–295`): Lemma `` (repaired) | `Preliminaries`: `bregmanProj_tfae(_finiteDimensional)`, `eq_bregmanProj_iff_exists_inner_nonneg(_finiteDimensional)`, `eq_bregmanProj_iff_exists_bregmanDist_le(_finiteDimensional)`, `lemma_inequality_errata_witnesses` |
| Sec. 3 (`lines 320–328`): Problem `\eqref{basispursuit1}` | `Algorithm`: `bpObjective`, `IsBpSolution`, `existsUnique_isBpSolution`, `isBpSolution_ne_zero` |
| Sec. 3 (`lines 332–401`): Alg ``, `\eqref{probability}`, $\beta_k = 1, m$ limits | `Algorithm`: `greedyRowIndex`, `sskmSubsetProb`, `sskmSubsetProb_eq_one_div_choose`, `isProbDist_sskmSubsetProb`, `sskmSamplingDist`, `sskmRowStep`, `sskmTransitionDist`, `sskmStateDist`, `sskmStatePMF`; `Convergence`: `sskmSubsetProb_one`, `distExpect_sskmTransitionDist_one`, `sskmTransitionDist_self` |
| Sec. 3.2 (`lines 404–415`) & `\eqref{backbone}` (`lines 515–520`): Lemma ``, exact & inexact steps | `Algorithm`: `exists_isMinOn_exactStepsize`, `hyperplane_bregmanProj_of_isMinOn_exactStepsize(_finiteDimensional)`, `exactStepsize_spec`, `bregmanDist_inexactStep_le(_finiteDimensional)`, `bregmanDist_inexactStep_bpObjective_le`, `bregmanDist_sskmRowStep_le` |
| Sec. 4.1 (`lines 216, 442–447`): $\tilde{\sigma}_{\min}(\mathbf{A})$, $\lvert\hat{\mathbf{x}}\rvert_{\min}$, Lemma `` (repaired) | `SubmatrixSingularValue`: `submatrixSmallestNonzeroSingularValue`, `absMinNonzero`, `submatrixSmallestNonzeroSingularValue_le_singVal`, `submatrixSmallestNonzeroSingularValue_eq_of_injective`; `ErrorBound`: `exists_transpose_mem_hilbertSubdiff_of_isBpSolution`, `bregmanDist_bpObjective_le_errorBound_of_xHat`, `bregmanDist_bpObjective_le_errorBound` |
| Sec. 4.1 (`lines 471–474`): Remark `\eqref{eq}` ($\lambda = 0$) | `ErrorBound`: `bregmanDist_bpObjective_zero_le_of_injective`, `bregmanDist_bpObjective_zero_le_of_mem_range_transpose` |
| Sec. 4.2 (`lines 476–502`), `\eqref{lin}` (`line 182`), Table 1 (`lines 221, 225, 229`): Thm ``, `\eqref{a1}`, `\eqref{A2}`, Remark $\gamma_k$, RK/SRK specializations | `Convergence`: `gammaRatio`, `one_le_gammaRatio`, `gammaRatio_le`, `gammaRatio_eq_one_of_unique_nonzero_residual`, `gammaRatio_eq_beta_of_const_residual`, `sskmContractionFactor`, `sskmContractionFactor_gamma_eq_one`, `conditional_bregmanDist_sskmTransitionDist_le`, `sskmStateDist_bregmanDist_expect_succ_le`, `sskmStateDist_bregmanDist_expect_succ_le_of_gammaBound`, `supportGammaSup`, `sskmStateDist_bregmanDist_expect_succ_le_supportGammaSup`, `sskmStateDist_bregmanDist_expect_succ_le_worstCase`, `sskmStateDist_bregmanDist_expect_le_prod`, `sskmStateDist_norm_sub_expect_le`, `sskmStateDist_bregmanDist_expect_le_srk`, `sskmStateDist_norm_sq_expect_le_rk` |
| Sec. 4.2 (`lines 544–613`): Thm `` & Remark | `NoisyConvergence`: `bregmanDist_sskmRowStep_noisy_inexact_le`, `bregmanDist_sskmRowStep_noisy_exact_le`, `noisyStepAddErr`, `conditional_noisy_bregmanDist_le_of_beta_eq_one`, `sskmStateDist_noisy_bregmanDist_expect_le_of_beta_eq_one`, `sskmStateDist_noisy_norm_expect_le_of_beta_eq_one`, `conditional_noisy_bregmanDist_le`, `sskmStateDist_noisy_bregmanDist_expect_le`, `sskmStateDist_noisy_norm_expect_le` |

## Joint Intended-Domain Non-Vacuity Witnesses

Beyond module-level benchmarks (`bregmanProj_half_norm_sq_hyperplane_witness`, `basisPursuit_l1_bregmanProj_witness`, `sskm_algorithm_finTwo_witness`, `errorbound_finTwo_witness`), `NoisyConvergence.lean` provides `Papers.arxiv_2101_04807.convergence_finThree_witness`:

- On the non-diagonal underdetermined $2 \times 3$ unit-row matrix $A = \begin{pmatrix}3/5 & 4/5 & 0 \\ 3/5 & 0 & 4/5\end{pmatrix}$, sparse Basis Pursuit solution $\hat{x} = (1, 0, 1)$, clean RHS $b = (3/5, 7/5)$, $\lambda = 1$, sampling parameter $\beta_k = 2$, and noisy RHS $b^{\delta} = (7/10, 7/5)$ ($\delta = 1/10$), **all** hypotheses and conclusions of both the noiseless (``) and noisy (``, inexact and exact) convergence theorems hold simultaneously with $1 < \gamma_0 = \frac{58}{49} < 2$ and strict contraction $0 \le q_0 < 1$.

## Formalization Notes

The following fourteen compiled statements in `docsiamart.tex` (`arXiv:2101.04807v2`) require minor repairs when formalized literally under all standing and local hypotheses of the paper. In each case, a compiling Lean 4 counterexample under standard Lean axioms and the corresponding repaired Lean theorem(s) are included in the formalization. (In addition, two Section 3 standing hypotheses—$\mathbf{b} \ne \mathbf{0}$ from `line 328` in Lemma ``, and unit row normalization $\|\mathbf{a}_i\|_2 = 1$ from `line 355` in the inexact stepsize $t_k = \langle \mathbf{a}_{i_k}, \mathbf{x}_k \rangle - b_{i_k}$ on `line 384`—are carried explicitly in `bregmanDist_bpObjective_le_errorBound` and `sskmRowStep_inexact_of_norm_eq_one`, while `sskmRowStep` divides by $\|\mathbf{a}_i\|_2^2$ for unnormalized generality.)

### Note 1 — Lemma `` (`docsiamart.tex:284–295`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: The statement asks for "some $\mathbf{z}^*$" without requiring $\mathbf{z}^* \in \partial f(\mathbf{z})$, and omits the $\forall \mathbf{y} \in \mathbf{C}$ quantifier on the Bregman inequality (`line 293`). Without $\mathbf{z}^* \in \partial f(\mathbf{z})$, choosing $\mathbf{z}^* = \mathbf{x}^*$ satisfies both conditions identically for non-projections (e.g., $f(t) = \tfrac{1}{2}t^2$, $C = [1, \infty)$, $x = x^* = 0$, $z = 2$, $z^* = 0 \notin \partial f(2)$ gives $\Pi_C^0(0) = 1 \ne 2$). Under $\exists \mathbf{y} \in \mathbf{C}$, $y = z = 2$ trivially satisfies both inequalities; under $\forall \mathbf{y} \in \mathbb{R}^n$, the true projection $z = 1, z^* = 1$ fails at $y = 0$.
- **Lean disproof**: `Papers.arxiv_2101_04807.lemma_inequality_errata_witnesses` (`Preliminaries.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.bregmanProj_tfae`, `bregmanProj_tfae_finiteDimensional`, `eq_bregmanProj_iff_exists_inner_nonneg`, `eq_bregmanProj_iff_exists_bregmanDist_le`, `exists_admissible_subgrad_bregmanProj`, and their `*_finiteDimensional` counterparts (`Preliminaries.lean`).

### Note 2 — Section 3 Step 1 (`docsiamart.tex:338`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: The probability distribution codomain is written $p_k : \binom{[m]}{\beta_k} \to [0, 1)$, excluding $1$. When $\beta_k = m$ (e.g., $m = 1, \beta_k = 1, A = [[1]], b = ![1]$), $p_k([m]) = 1 \notin [0, 1)$. The codomain is $[0, 1]$.
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_algorithm_codomain_one_witness` (`Errata.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.isProbDist_sskmSubsetProb`, `isProbMeasure_sskmSamplingDist`, and `sskmSubsetProb_self` (`Algorithm.lean`, `Convergence.lean`).

### Note 3 — Algorithm `` (`docsiamart.tex:377`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Under unit row normalization (`line 355`), Eq. `\eqref{probability}` simplifies to the uniform probability $1 / \binom{m}{\beta_k}$ on $\beta_k$-subsets, whereas line 377 writes $p_{\mathbf{x}}(\tau_k) = \frac{1}{m}$. For $m = 4, \beta_k = 2$, $\binom{4}{2} = 6$, so weight $1/4$ per subset sums to $3/2 \ne 1$ while Eq. `\eqref{probability}` gives $1/6 \ne 1/4$.
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_algorithm_uniform_prob_witness` (`Errata.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.sskmSubsetProb` and `sskmSubsetProb_eq_one_div_choose` (`Algorithm.lean`).

### Note 4 — Table 1 & Lemma `` (`docsiamart.tex:216, 443`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Table 1 (`line 216`) describes $\tilde{\sigma}_{\min}(\mathbf{A})$ as the smallest nonzero singular value $\sigma_{\min}^+(\mathbf{A})$ rather than the Schöpfer–Lorenz column-submatrix minimum $\tilde{\sigma}_{\min}(\mathbf{A}) := \min\{\sigma_{\min}^+(\mathbf{A}_J) : \mathbf{A}_J \ne 0\}$. On the orthonormal-row $2 \times 3$ matrix $A = \frac{1}{19}\begin{pmatrix}17 & 6 & 6 \\ 6 & 1 & -18\end{pmatrix}$, $\sigma_{\min}^+(A) = 1$ while $\tilde{\sigma}_{\min}(A) \le \frac{1}{19} < 1$, and taking $b = (\frac{1163}{570}, \frac{406}{570})$, $\hat{x} = (\frac{67}{30}, \frac{4}{30}, 0)$, $\lambda = 1$, $y = (\frac{88}{30}, \frac{61}{30})$ violates `\eqref{error}` with $\sigma_{\min}^+(A)$.
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_errorbound_singVal_witness` (`Errata.lean`).
- **Repaired definitions & theorems**: `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue` and `submatrixSmallestNonzeroSingularValue_le_singVal` (`SubmatrixSingularValue.lean`); `bregmanDist_bpObjective_le_errorBound` (`ErrorBound.lean`).

### Note 5 — Table 1 (`docsiamart.tex:216, 221, 225, 229`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Table 1 states the RK, SRK, and SSKM contraction bounds for $\mathbb{E}[\|\mathbf{e}_k\|_2^2] = \mathbb{E}[\|\mathbf{A}\mathbf{x}_k - \mathbf{b}\|_2^2]$ rather than $\mathbb{E}[\|\mathbf{x}_k - \hat{\mathbf{x}}\|_2^2]$ (for RK, `\eqref{lin}`) or $\mathbb{E}[D_f^{\mathbf{x}_k^*}(\mathbf{x}_k, \hat{\mathbf{x}})]$ (for SRK/SSKM). On $A = [[1]]$, $b = ![2]$, $\lambda = 10$, $\beta_k = 1$, $\hat{x} = (2)$, one step from $(0, 0)$ yields $x_1 = S_{10}(2) = (0)$, so $\mathbb{E}[\|e_1\|_2^2] = 4 > \frac{21}{22} \cdot 4 = q_0 \|e_0\|_2^2$. Even for RK ($\lambda = 0$), on the unit-row $3 \times 2$ matrix with rows $(1, 0), (1, 0), (3/5, 4/5)$ and $\hat{x} = (-1, 3)$, $b = (-1, -1, 9/5)$, one step from $0$ gives $\mathbb{E}[\|e_1\|_2^2] = \frac{12608}{1875} > \frac{131}{25} = \|e_0\|_2^2 \ge (1 - \sigma_{\min}^+(\mathbf{A})^2 / 3)\|e_0\|_2^2$.
- **Lean disproofs**: `Papers.arxiv_2101_04807.erratum_table1_residual_norm_witness` and `Papers.arxiv_2101_04807.erratum_table1_rk_residual_norm_witness` (`Errata.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.sskmStateDist_norm_sq_expect_le_rk`, `sskmStateDist_bregmanDist_expect_le_srk`, and `sskmStateDist_bregmanDist_expect_le_prod` (`Convergence.lean`).

### Note 6 — Theorem ``, `\eqref{A2}` (`docsiamart.tex:493`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Line 493 writes $\sqrt{2\lambda\|\hat{\mathbf{x}}\|_1^2 + \|\hat{\mathbf{x}}\|_2^2}$ with a squared $\ell_1$-norm instead of linear $2\lambda\|\hat{\mathbf{x}}\|_1$ (matching $D_f^{\mathbf{x}_0^*}(\mathbf{x}_0, \hat{\mathbf{x}}) = \lambda\|\hat{\mathbf{x}}\|_1 + \frac{1}{2}\|\hat{\mathbf{x}}\|_2^2$ on line 539). On $A = [[1]]$, $b = ![1/20]$, $\lambda = 1/20$, $\beta = 1$, $x_1 = 0$, $\hat{x} = (1/20)$, the squared-$\ell_1$ expression is strictly smaller than $\mathbb{E}[\|x_1 - \hat{x}\|_2] = 1/20$.
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_main_A2_sq_l1_witness` (`ErrataMain.lean`).
- **Repaired theorem**: `Papers.arxiv_2101_04807.sskmStateDist_norm_sub_expect_le` (`Convergence.lean`).

### Note 7 — Theorem ``, `\eqref{A2}` & Table 1 (`docsiamart.tex:229, 493`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Lines 229 and 493 write the product over $i = 0, \dots, k$ with fixed subscript $k$ ($\prod_{i=0}^k q_k^{1/2}$) rather than the running index $i$ ($\prod_{i=0}^k q_i^{1/2}$). On $A = I_3$, $b = ![2, 2, 2]$, $\lambda = 0$, $\beta = 3$, step 0 has $q_0 = 2/3$ and step 1 has $q_1 = 1/2$, yielding $\|x_2 - \hat{x}\|_2 = 2 > \sqrt{q_1}^2 \|\hat{x}\|_2 = \sqrt{3}$.
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_main_A2_const_qk_witness` (`ErrataMain.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_le_prod` and `sskmStateDist_norm_sub_expect_le` (`Convergence.lean`).

### Note 8 — Remark after Theorem `` (`docsiamart.tex:499–500`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Evaluating $q_k$ at $\gamma_k = 1$ drops the factor $\beta_k / m$ in lines 499–500. When $\gamma_0 = 1$ and $\beta_0 = 1 < m$, the factorless rate fails for both $\lambda = 0$ ($A = I_2, b = ![2, 0]$ gives $0 < 1 = \mathbb{E}[D_1]$) and $\lambda = 1$ ($A = I_3, b = ![9, 0, 0]$ gives $\frac{117}{4} < \frac{199}{6} = \mathbb{E}[D_1]$).
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_main_remark_missing_beta_div_m_witness` (`ErrataMain.lean`).
- **Repaired theorem**: `Papers.arxiv_2101_04807.sskmContractionFactor_gamma_eq_one` (`Convergence.lean`).

### Note 9 — Theorem ``, `\eqref{a1}` (`docsiamart.tex:489`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Conditioning on $\mathbf{x}_k$ yields $\mathbb{E}[D_{k+1} \mid \mathbf{x}_k] \le q_k(\gamma_k(\mathbf{x}_k)) D_k$, hence $\mathbb{E}[D_{k+1}] \le \mathbb{E}[q_k(\gamma_k(\mathbf{x}_k)) D_k]$. For $k \ge 1$ and $2 \le \beta_k < m$, $\gamma_k(\mathbf{x}_k)$ and $q_k(\gamma_k(\mathbf{x}_k))$ are non-constant random variables on the step-$k$ support (e.g., $A = I_3$, $b = ![2, 3, 4]$, $\lambda = 0$, $\beta = 2$ yields $\gamma_1 \in \{10/9, 13/11\}$ and $q_1 \in \{2/5, 17/39\}$, with $q_1(\text{st}_1)\mathbb{E}[D_1] = \frac{46}{15} < \frac{29}{9} = \mathbb{E}[D_2]$), so pulling $q_k$ outside $\mathbb{E}[\cdot]$ requires a deterministic upper bound $\Gamma_k \ge \gamma_k(\mathbf{x}_k)$ on non-converged support points (or $\beta_k = 1$).
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_main_a1_random_qk_witness` (`ErrataMain.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_succ_le`, `sskmStateDist_bregmanDist_expect_succ_le_of_gammaBound`, `sskmStateDist_bregmanDist_expect_succ_le_supportGammaSup`, `sskmStateDist_bregmanDist_expect_succ_le_worstCase`, and `sskmStateDist_bregmanDist_expect_le_srk` (`Convergence.lean`).

### Note 10 — Theorem ``, inexact bound (`docsiamart.tex:547, 592–597`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Unrolling $E_{k+1} \le q_k E_k + \frac{1}{2}\delta^2$ produces the geometric tail $\sum_{i=0}^k (\prod_{j=i+1}^k q_j)\frac{1}{2}\delta^2$ (not $\frac{1}{2}\sum_{i=0}^k q_i \delta^2$), and multiplying by $2$ before taking $\sqrt{2 E_{k+1}}$ cancels the $\frac{1}{2}$. At $k = 0$ on $A = [[1]]$, $b = ![1]$, $b^\delta = ![101]$, $\lambda = 1$, $\delta = 100$, the literal bound is strictly less than $\mathbb{E}[\|x_1 - \hat{x}\|_2] = 99$.
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_noiseT_inexact_bound_witness` (`Errata.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.sskmStateDist_noisy_norm_expect_le_of_beta_eq_one` and `sskmStateDist_noisy_norm_expect_le` (`NoisyConvergence.lean`).

### Note 11 — Theorem ``, exact bound (`docsiamart.tex:549, 609`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: The exact-step subgradient perturbation (`line 603`) contributes $2\lambda\|\mathbf{A}\|_{1,2}\delta$ linearly in $\delta$ (or $4\lambda\|\mathbf{A}\|_{1,2}\delta$ after multiplying by $2$), rather than multiplying by $\delta^2$, alongside the geometric tail and factor-of-$2$ corrections from Note 10. On $A = [[1]]$, $b = ![2]$, $b^\delta = ![102]$, $\lambda = 1/100$, $\delta = 100$ at $k = 0$, the literal bound is strictly below $\mathbb{E}[\|x_1 - \hat{x}\|_2] = 100$.
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_noiseT_exact_bound_witness` (`Errata.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.bregmanDist_sskmRowStep_noisy_exact_le`, `sskmStateDist_noisy_norm_expect_le_of_beta_eq_one`, and `sskmStateDist_noisy_norm_expect_le` (`NoisyConvergence.lean`).

### Note 12 — Proof of Theorem ``, exact step (`docsiamart.tex:599`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Line 599 states $\langle \mathbf{x}_{k+1}, \mathbf{a}_{i_k}\rangle = b_{i_k}$, whereas the noisy exact step projects onto the noisy hyperplane $H(\mathbf{a}_{i_k}, b_{i_k}^\delta)$, giving $\langle \mathbf{x}_{k+1}, \mathbf{a}_{i_k}\rangle = b_{i_k}^\delta \ne b_{i_k}$ whenever $b_{i_k}^\delta \ne b_{i_k}$ (e.g., $A = [[1]], b = ![2], b^\delta = ![3], \lambda = 1$ gives $3 \ne 2$). Line 602 already substitutes the noisy value $b_{i_k}^\delta$.
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_noiseT_exact_step_hyperplane_witness` (`Errata.lean`).
- **Repaired theorem**: `Papers.arxiv_2101_04807.bregmanDist_sskmRowStep_noisy_exact_le` (`NoisyConvergence.lean`).

### Note 13 — Theorem ``, $\beta_k \ge 2$ (`docsiamart.tex:544–550, 584`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: For $\beta_k \ge 2$, the noisy algorithm selects $i_k = \arg\max_{i \in \tau_k}(\langle \mathbf{a}_i, \mathbf{x}_k\rangle - b_i^\delta)^2$ using $\mathbf{b}^\delta$ rather than $\mathbf{b}$. Noise on a clean-satisfied row can hijack greedy selection: on $A = I_2$, $b = ![4, 0]$, $b^\delta = ![4, 10]$, $\lambda = 1/10$, $\beta = 2$, the literal RHS is $\frac{11}{21} \cdot \frac{42}{5} + 50 = 54.4$, whereas noisy greedy selection deterministically picks row 1 and yields $\mathbb{E}[D_1] \ge \frac{11401}{200} = 57.005 > 54.4$; furthermore, for $\lambda = 0$ on the same $A, b, b^\delta$, $q_0 = 0$ so even the geometric-tail-corrected norm RHS is $0 + 10 = 10 < \sqrt{116} = \mathbb{E}[\|x_1 - \hat{x}\|_2]$.
- **Lean disproofs**: `Papers.arxiv_2101_04807.erratum_noiseT_beta_ge_two_mismatch_witness` and `Papers.arxiv_2101_04807.erratum_noiseT_beta_ge_two_norm_witness` (`Errata.lean`).
- **Repaired theorems**: Exact rate without Young degradation at $\beta_k = 1$ (`conditional_noisy_bregmanDist_le_of_beta_eq_one`, `sskmStateDist_noisy_bregmanDist_expect_le_of_beta_eq_one`, `sskmStateDist_noisy_norm_expect_le_of_beta_eq_one`) and Young-degraded rate for general $1 \le \beta_k \le m$ with slack $\varepsilon \in (0, 1)$ (`conditional_noisy_bregmanDist_le`, `sskmStateDist_noisy_bregmanDist_expect_le`, `sskmStateDist_noisy_norm_expect_le`) in `NoisyConvergence.lean`.

### Note 14 — Remark after Theorem `` (`docsiamart.tex:613`, `arXiv:2101.04807v2`)
- **Divergence & counterexample**: Dividing the exact-step squared coefficient $\frac{1 + 4\lambda\|\mathbf{A}\|_{1,2}}{2}\delta^2$ (`line 549`) by the inexact-step coefficient $\frac{\delta^2}{2}$ (`line 547`) cancels $\frac{1}{2}$ and gives $1 + 4\lambda\|\mathbf{A}\|_{1,2}$ rather than $\frac{1 + 4\lambda\|\mathbf{A}\|_{1,2}}{2}$. For $A = [[1]], \lambda = 1/4, \delta = 1$, $\frac{1 + 4\lambda\|A\|_{1,2}}{2} = 1$, whereas $c_{\mathrm{exact}}/c_{\mathrm{inexact}} = 2$ and $\sqrt{c_{\mathrm{exact}}}/\sqrt{c_{\mathrm{inexact}}} = \sqrt{2} \ne 1$. Under the repaired linear-in-$\delta$ bound, the additive exact-to-inexact ratio is $1 + \frac{4\lambda\|\mathbf{A}\|_{1,2}}{\delta}$ (or $1 + \frac{4\lambda\|\mathbf{A}\|_{1,2}}{(1 + 4(1-\varepsilon)/\varepsilon)\delta}$ for $\beta_k \ge 2$).
- **Lean disproof**: `Papers.arxiv_2101_04807.erratum_noiseT_remark_ratio_witness` (`Errata.lean`).
- **Repaired theorems**: `Papers.arxiv_2101_04807.sskmStateDist_noisy_norm_expect_le_of_beta_eq_one` and `sskmStateDist_noisy_norm_expect_le` (`NoisyConvergence.lean`).
