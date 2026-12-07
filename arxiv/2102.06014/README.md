# `arxiv-2102.06014`: Full Waveform Inversion Using Extended and Simultaneous Sources

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system, standard Lean axioms `[propext, Classical.choice, Quot.sound]`) formalization of:

> Sagi Buchatsky and Eran Treister, *Full waveform inversion using extended and simultaneous sources*, arXiv:2102.06014v2 (`main.tex`).

All definitions and theorems live in namespace `Papers.arxiv_2102_06014` directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix, normed calculus, and measure-theoretic probability carriers, with zero `sorry`s.

## Formalization Notes

All source deviations verified against `main.tex`. Every formal mathematical discrepancy below follows exact source location, mathematical explanation, compiling Lean counterexample satisfying all remaining hypotheses, and sharp repaired formalization. Zero ad-hoc repair hypotheses are added to rescue any broken source statement; valid specializations (such as real-valued inputs or unit noise covariances) are formalized alongside the repaired general theorems.

### 1. Mathematical Formalization Notes

#### Note 1: Missing squared exponent on `‖A x_i‖₂` in simultaneous-sources Frobenius identity (``)

1. **Source location**: `main.tex`, Section 2.5 (``), line 243:
   `$\frac{1}{p} \sum_{i=1}^{p}{\|\bfA \bfx_{i}\|_{2}} = \frac{1}{p}\|\bfA\bfX\|_{F}^{2}$`.
2. **Counterexample explanation**: Omitting the square `²` on `‖A x_i‖₂` equates a degree-`1` sum of Euclidean column norms with a degree-`2` squared Frobenius norm. For any matrix with `‖A x_i‖₂ ∉ {0, 1}`, the equality fails: taking `1 × 1` matrices `A = [[2]]` and `X = [[1]]` (a valid Rademacher matrix with entries in `{-1, 1}` and `p = 1`), the literal LHS evaluates to `2`, whereas the RHS evaluates to `4 = ‖A X‖_F²`.
3. **Compiling Lean counterexample**: `Papers.arxiv_2102_06014.line243_norm_not_sq_counterexample` in `Papers/arxiv_2102_06014/SimultaneousSources.lean` (proves `∀ i j, X i j = 1 ∨ X i j = -1`, `2 ≠ 4`, and `(1 : ℝ)⁻¹ * ∑ ... ‖A x_i‖₂ ≠ (1 : ℝ)⁻¹ * ‖A * X‖ ^ 2`).
4. **Sharp amended theorems**: `Papers.arxiv_2102_06014.avg_col_norm_sq_mul_eq_avg_frobenius_norm_sq`, `Papers.arxiv_2102_06014.frobenius_norm_sq_mul_eq_sum_col_normSq`, and `Papers.arxiv_2102_06014.avg_frobenius_norm_sq_mul_eq_re_hutchinsonMatrixEst` in `Papers/arxiv_2102_06014/SimultaneousSources.lean`, restoring `‖A x_i‖₂²` unconditionally for all real matrices `A` and `X`.

---

#### Note 2: Omitted `q_s`, frequency index `j`, factor `2`, covariance weights `Σ_{sj}^{-1}`, and Hermitian adjoints (``, ``, ``)

1. **Source location**: `main.tex`, Section 3.1.1:
   - `` (line 318): `$\nabla_{\bfm}\Phi(\bfm^{(k)}) = \sum_{s,j} \bfJ_{sj}(\bfm^{(k)})^{\top}\bfP( \bfP^{\top} \bfu_{sj}(\bfm^{(k)}) - \bfd_{sj}^{\obs}) + \alpha \nabla_{\bfm} R (\bfm^{(k)})$`
   - `` (line 324): `$\bfH = \sum_{s,j} \bfJ_{sj}(\bfm^{(k)})^{\top} \bfP \bfP^{\top} \bfJ_{sj}(\bfm^{(k)}) + \alpha \nabla^{2} R(\bfm^{(k)})$`
   - `` (line 331): `$\bfJ_{sj}(\bfm) = -\omega^2 \mathcal{H}(\bfm,\omega_j)^{-1} \, \mbox{diag}(\mathcal{H}(\bfm,\omega_j)^{-1}\bfz_s)$`
2. **Counterexample explanation**:
   - Line 331 writes `\omega^2` without subscript `j` and writes `\bfz_s` instead of `\bfq_s + \bfz_s` (despite line 313 defining `\bfu_{sj}(\bfm) = \mathcal{H}(\bfm,\omega_j)^{-1}(\bfq_s+\bfz_s)`). On `1 × 1` data with `L = 0`, `ω = 1`, `m = 1`, baseline source `q = 1`, and zero extension `z = 0`, the literal expression evaluates to `0`, whereas the true sensitivity Jacobian of `fwiState` is `-1 ≠ 0`.
   - Differentiating the `ℂ`-valued weighted quadratic misfit `‖Pᵀ u_{sj}(m) - d^{obs}_{sj}‖²_{Σ_{sj}^{-1}}` (whose definition omits `1/2`) over real model parameters `m : N → ℝ` also yields factor `2`, inverse covariance weight `Σ_{sj}^{-1}` (`W s j`), and real-part Hermitian adjoint `Re (Jᴴ P W ...)` in `fwiMisfitGrad`, and substituting `\bfu_{sj}(\bfm + \delta\bfm) \approx \bfu_{sj}(\bfm) + \bfJ_{sj}(\bfm)\delta\bfm` (``) into `fwiMisfit + α * R` yields the consistent Gauss–Newton Hessian `fwiGaussNewtonHessian = 2 • ∑_{j,s} Re (Jᴴ P W Pᵀ J) + α • HR` (matching `quadSmoothRegHessian = 2 • Opᵀ * Op`). Literal `` omits this factor `2` on the misfit sum (as well as `Σ_{sj}^{-1}` and Hermitian conjugation), which halves the data-misfit curvature relative to `α • HR` when `HR = ∇²R` (`2 • Opᵀ * Op`) and produces a non-optimal linearized step.
3. **Compiling Lean counterexamples**: `Papers.arxiv_2102_06014.fwi_sens_literal_counterexample_fin_one` and `Papers.arxiv_2102_06014.fwi_hessian_literal_counterexample_fin_one` in `Papers/arxiv_2102_06014/Helmholtz.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2102_06014.fwiJacobian`, `Papers.arxiv_2102_06014.hasFDerivAt_fwiState`, `Papers.arxiv_2102_06014.fwiMisfitGrad`, `Papers.arxiv_2102_06014.hasFDerivAt_fwiMisfit`, `Papers.arxiv_2102_06014.fwiLinearizedMisfit`, `Papers.arxiv_2102_06014.fwiLinearizedMisfit_eq`, `Papers.arxiv_2102_06014.fwiLinearizedMisfit_add_quadReg_eq`, and `Papers.arxiv_2102_06014.fwiGaussNewtonHessian`, together with real unit-covariance specializations `Papers.arxiv_2102_06014.fwiMisfitGrad_unitCov_ofReal` and `Papers.arxiv_2102_06014.fwiGaussNewtonHessian_eq_unitCov_ofReal` in `Papers/arxiv_2102_06014/Helmholtz.lean`.

---

#### Note 3: Missing `1/2` factor on `β₂` and "symmetric" vs Hermitian over `ℂ` in `Z₂` normal equations (``, line 340)

1. **Source location**: `main.tex`, Section 3.1.2:
   - Line 340: describes the `Z₂` normal matrix as `"symmetric and positive definite"`.
   - `` (line 342): `$\bfZ_2 = \left(\sum_j (\bfT_j\bfZ_1)^*\Sigma_j^{-1} (\bfT_j\bfZ_1) + \beta_2 \bfI\right)^{-1} \sum_j(\bfT_j\bfZ_1)^*\Sigma_j^{-1}\bfR_j$`.
2. **Counterexample explanation**:
   - In `` (line 271), the Frobenius penalty on `Z₂` carries coefficient `β₂ / 2`. Differentiating `(β₂ / 2) ‖Z₂‖_F²` together with the data misfit yields normal matrix `∑_j (T_j Z₁)ᴴ Σ_j⁻¹ (T_j Z₁) + (β₂ / 2) I`, rather than `+ β₂ I`. On `1 × 1` data with `T = 1`, `Σ⁻¹ = 1`, `Z₁ = 1`, `R = 1`, `β₂ = 2`, `β₁ = 0`, `α = 0`, the literal formula produces `z2Literal = 1/3` (objective `5/9`), whereas the true unique minimizer `z2ExactOpt = 1/2` achieves `1/2 < 5/9`.
   - Furthermore, because `Z₁` and `T_j` are complex-valued (line 266), `∑_j (T_j Z₁)ᴴ Σ_j⁻¹ (T_j Z₁) + (β₂ / 2) I` is Hermitian (`Aᴴ = A`) and positive definite, not complex symmetric (`Aᵀ = A`). Taking `T = 1`, `Σ⁻¹ = 1`, `β₂ = 2`, and `Z₁ = [1, i]` gives off-diagonal entries `(0, 1) = i ≠ -i = (1, 0)`.
3. **Compiling Lean counterexamples**: `Papers.arxiv_2102_06014.eqSolutionZ2_literal_counterexample_fin_one` and `Papers.arxiv_2102_06014.z2NormalMat_not_isSymm_witness` in `Papers/arxiv_2102_06014/LowRankExtended.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2102_06014.z2NormalMat`, `Papers.arxiv_2102_06014.z2ExactOpt`, `Papers.arxiv_2102_06014.z2NormalMat_isHermitian`, `Papers.arxiv_2102_06014.z2NormalMat_posDef`, `Papers.arxiv_2102_06014.z2NormalMat_real_isSymm` (valid real specialization), `Papers.arxiv_2102_06014.phiLowRankExtSrc_sub_eq_z2`, and `Papers.arxiv_2102_06014.isGlobalMin_z2_iff_eq_z2ExactOpt` in `Papers/arxiv_2102_06014/LowRankExtended.lean`.

---

#### Note 4: Transpose vs conjugate transpose in Kronecker vectorization and `I ⊗ Σ_j^{-1}` weight (``, line 367)

1. **Source location**: `main.tex`, Section 3.1.3:
   - `` (line 355): `$\sum_{j=1}^{n_f} \|(\bfZ_2^* \otimes \bfT_j)\vecsf(\bfZ_1) - \vecsf(\bfR_j)\|_{\Sigma_j^{-1}}^2 + \beta_1 \|\vecsf(\bfZ_1)\|_1$`.
   - Line 367: `$(\bfZ_2^* \otimes \bfT_j)^* \vecsf(\bfR) = (\bfZ_2 \otimes \bfT_j^*) \vecsf(\bfR) = \vecsf(\bfT_j^* \bfR \bfZ_2^*)$`.
2. **Counterexample explanation**: Column-stacking vectorization satisfies `vec(A B C) = (Cᵀ ⊗ A) vec(B)` over `ℂ` without conjugating `C`: thus `vec(T_j Z₁ Z₂) = (Z₂ᵀ ⊗ T_j) vec(Z₁)`, not `(Z₂* ⊗ T_j) vec(Z₁)`, and the metric on `vec(R_j) ∈ ℂ^{n_s n_r}` is `I_{n_s} ⊗ Σ_j^{-1}` rather than `Σ_j^{-1}`. Consequently, the adjoint operator is `(Z₂ᵀ ⊗ T_j)* = (Z₂ᵀ)* ⊗ T_j*` (i.e., entrywise complex conjugate `Z₂ᴴᵀ = \overline{Z₂}` tensored with `T_j*`), sending `vec(R)` to `vec(T_j* R Z₂*)`, whereas `(Z₂ ⊗ T_j*) vec(R) = vec(T_j* R Z₂ᵀ)`. On `1 × 1` complex data `T = 1`, `Z₁ = 1`, `R = 1`, `Z₂ = i`, the literal expressions yield `-i ≠ i` (for ``) and `i ≠ -i` (for line 367).
3. **Compiling Lean counterexamples**: `Papers.arxiv_2102_06014.eqProblemZ1V2_literal_counterexample_fin_one` and `Papers.arxiv_2102_06014.line367_literal_counterexample_fin_one` in `Papers/arxiv_2102_06014/LowRankExtended.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2102_06014.vec_z1Op`, `Papers.arxiv_2102_06014.weightedMatNormSq_eq_weightedVecNormSq_vec`, `Papers.arxiv_2102_06014.problemZ1Obj_eq_vec`, `Papers.arxiv_2102_06014.conjTranspose_transpose_kronecker`, and `Papers.arxiv_2102_06014.z1AdjointOp_vec` in `Papers/arxiv_2102_06014/LowRankExtended.lean`, together with `Papers.arxiv_2102_06014.z1EvalOp_vec`, `Papers.arxiv_2102_06014.z1AdjointEvalOp_vec`, and `Papers.arxiv_2102_06014.irlsObj_eq_vec` in `Papers/arxiv_2102_06014/IRLS.lean`.

---

#### Note 5: IRLS quadratic surrogate matches the `ℓ₁` *gradient* while converging to half the `ℓ₁` *value* (``)

1. **Source location**: `main.tex`, Section 3.1.3, equation `` (lines 358–361):
   `$\|\vecsf(\bfZ_1)\|_1 \rightarrow \frac{1}{2}\|\vecsf(\bfZ_1)\|_{\bfW}^2, \quad \bfW = \mbox{diag}\{(|\vecsf(\bfZ_1)| + \varepsilon)^{-1}\}$`.
2. **Counterexample explanation**: Because the factor `1/2` cancels the exponent `2` upon differentiation, the IRLS surrogate `(1/2) ‖vec(Z)‖²_{W(Z₁)}` evaluated at `Z = Z₁` matches the smooth-locus gradient of `‖Z‖₁` in `Matrix N nEs ℂ →L[ℝ] ℝ` as `ε → 0⁺` (`tendsto_fderiv_irlsSmoothNorm_eq_fderiv_complexEntryL1Norm`). However, as an objective functional its *value* is `(1/2) ∑ |Z₁_{ik}|² / (|Z₁_{ik}| + ε)`, which converges to `(1/2) ‖Z₁‖₁` rather than `‖Z₁‖₁` (exact AM–GM majorization requires adding `(1/2) ∑ (|Z₁_{ik}| + ε)`). On `1 × 1` `Z₁ = [[1]]`, `irlsSmoothNorm ε Z₁ Z₁ = 1 / (2(1 + ε)) → 1/2 ≠ 1 = ‖Z₁‖₁`.
3. **Compiling Lean witness**: `Papers.arxiv_2102_06014.irlsSmoothNorm_value_half_witness_fin_one` in `Papers/arxiv_2102_06014/IRLS.lean`.
4. **Sharp repaired / exact theorems**: `Papers.arxiv_2102_06014.tendsto_irlsSmoothNorm_self`, `Papers.arxiv_2102_06014.tendsto_irlsSmoothNormDeriv`, `Papers.arxiv_2102_06014.tendsto_fderiv_irlsSmoothNorm_eq_fderiv_complexEntryL1Norm`, `Papers.arxiv_2102_06014.tendsto_fderiv_irlsObj_eq_fderiv_problemZ1Obj`, `Papers.arxiv_2102_06014.problemZ1Obj_le_irlsObj_add`, and `Papers.arxiv_2102_06014.problemZ1Obj_irlsOpt_le_add_eps` in `Papers/arxiv_2102_06014/IRLS.lean`.

---

#### Note 6: Missing `p` scaling factor on `β₁` in combined extended–simultaneous `Z₁` subproblem (Section 4.1, line 431)

1. **Source location**: `main.tex`, Section 4.1 (``), line 431:
   `"The solution for $\bfZ_1$ remains the same as the minimization of \eqref{eq:problem_Z1}, only with $\hat\bfZ_2$ and $\hat\bfR_j$ given above instead of $\bfZ_2$ and $\bfR_j$, respectively."`
2. **Counterexample explanation**: In `` (lines 418–420), the misfit term carries factor `1/p`, whereas `β₁ ‖Z₁‖₁` does not. Holding `Ẑ₂ = Z₂ X` fixed, minimizing `phiLowRankExtSimSrcHat` in `Z₁` therefore minimizes `(1/p) * ∑_j ‖T_j Z₁ Ẑ₂ - R̂_j‖²_{Σ_j⁻¹} + β₁ ‖Z₁‖₁ = (1/p) * problemZ1Obj T Σ⁻¹ R̂ (p * β₁) Z₁ Ẑ₂`, which has effective `ℓ₁` weight `p * β₁` instead of `β₁`. On non-degenerate `2 × 2` data with `n_es = 1 < n_s = 2`, `p = 2`, discrete Laplacian `L`, `Q = I`, `m = [1, 1] > 0`, `β₁ = 1 > 0`, `β₂ = 100 = 100 β₁`, `α = 1 > 0`, `Reg(m') = ‖m'‖₂² / 2`, Rademacher probe `X = [[1, 1], [1, -1]]`, `dObs = H⁻¹ + (101/2) 11ᵀ`, and exact stateless iterate `Ẑ₂ = zHat2ExactOpt ... Z₁Prev X = [2, 0]`, solving literal unscaled `problemZ1Obj` with weight `β₁ = 1` returns `Z₁Lit = [201/2, 201/2]ᵀ` (combined objective value `1209/4`), whereas `Z₁Opt = [100, 100]ᵀ` achieves `302 = 1208/4 < 1209/4`.
3. **Compiling Lean counterexample**: `Papers.arxiv_2102_06014.line431_unscaled_z1_counterexample_fin_two` in `Papers/arxiv_2102_06014/CombinedInversion.lean`.
4. **Sharp amended theorems**: `Papers.arxiv_2102_06014.phiLowRankExtSimSrcHat_eq_problemZ1Obj_add`, `Papers.arxiv_2102_06014.exists_isGlobalMin_phiLowRankExtSimSrcHat_z1`, and `Papers.arxiv_2102_06014.combined_alm_step_le` / `Papers.arxiv_2102_06014.combined_alm_step_le_of_z2` in `Papers/arxiv_2102_06014/CombinedInversion.lean` (repaired cleanly for all `[Nonempty p]` without adding extra assumptions).

---

### 2. Typographical and Prose Notes (No Repair Hypothesis Added)

* **Line 378 (``)**: Prints `"$r_1=0.3$, $r_1=0.5$, and $\gamma=1.5$"`, duplicating the symbol `r_1` where `r_2 = 0.5` is intended. `RegularizationAndCosts.lean` formalizes `betaUpdate` for arbitrary parameters `(r₁ r₂ γ β₁ β₂ : ℝ)` and proves default bounds at `r₁ = 0.3`, `r₂ = 0.5`, `γ = 1.5` (`betaUpdate_default_lt`, `betaUpdate_default_mem_Icc`, `betaUpdate_default_gt`).
* **Lines 385, 392, 404, 437, 441 (``, ``, ``, ``, ``)**: Omit outer parentheses around the summand after `\sum_{frequencies}` although both linear-solver setup and forward substitutions/wavefield storage scale with the number of active frequencies `nf` (matching `` at line 399 and the benchmark cost tables ``, ``). `costGN`, `memGN`, `costZ1ES`, `memZ1ES`, `costGNSS`, `memGNSS` in `RegularizationAndCosts.lean` factor `nf` over both terms cleanly.
* **Line 524 (``)**: Prose states `"The final misfit value is 1,961, which is more than half the value of the standard FWI"` (where Standard FWI final misfit on lines 518–519 is `6,957` on line 519); numerically `1,961 < 6,957 / 2` (it is *less than* half—equivalently, more than a 50% reduction).

## Source & Attribution

- **Title**: *Full waveform inversion using extended and simultaneous sources*
- **Author(s)**: Sagi Buchatsky and Eran Treister
- **Source**: [https://arxiv.org/abs/2102.06014](https://arxiv.org/abs/2102.06014) (latest arXiv record: [`arXiv:2102.06014v2`](https://arxiv.org/abs/2102.06014v2), 2021-07-02)
- **Copyright**: Copyright © 2021 Sagi Buchatsky and Eran Treister (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2102_06014.lean` and `Papers/arxiv_2102_06014/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Umbrella & Module Dependency DAG

* Root umbrella: [`Papers/arxiv_2102_06014.lean`](Papers/arxiv_2102_06014/) (`Papers.arxiv_2102_06014`, publicly imports `CombinedInversion` and `IRLS`, transitively re-exporting all seven submodules)
* Submodules (7 files):
  1. [`Helmholtz.lean`](Papers/arxiv_2102_06014/Helmholtz.lean) — Discrete acoustic Helmholtz operator, noisy observation expectation, FWI state/Jacobian sensitivity calculus, misfit gradient, linearized misfit expansion, Gauss–Newton Hessian positivity, and Armijo descent.
  2. [`SimultaneousSources.lean`](Papers/arxiv_2102_06014/SimultaneousSources.lean) — Rademacher & Gaussian probing matrices, multi-vector Hutchinson trace estimation, deterministic Frobenius/Hermitian trace bridges, unbiasedness & `1 / |p|` variance bounds.
  3. [`RegularizationAndCosts.lean`](Papers/arxiv_2102_06014/RegularizationAndCosts.lean) — Quadratic smoothing regularizers (spline Laplacian & finite-difference diffusion), adaptive penalty updates (`betaUpdate`), GN/ES/GN-SS cost and memory models, frequency continuation windows, benchmark numerical table orderings.
  4. [`Formulations.lean`](Papers/arxiv_2102_06014/Formulations.lean) — Imports `Helmholtz`: constrained (`phiConstrained`), reduced (`phiReduced`), penalized (`phiPenalized`), extended-source (`phiExtSrc`), and split simultaneous-source (`phiReducedSplit`) optimization formulations, PDE elimination equivalence, relaxation bounds, and closed-form split data minimization.
  5. [`LowRankExtended.lean`](Papers/arxiv_2102_06014/LowRankExtended.lean) — Imports `Helmholtz`, `RegularizationAndCosts`: low-rank sparse extended-source objective (`phiLowRankExtSrc`), transfer/residual decomposition, rank bounds, closed-form `Z₂` SPD global minimization, LASSO subproblem `Z₁` minimizer existence, repaired complex Kronecker vectorization/adjoints, and alternating minimization (ALM) cycle monotonicity.
  6. [`IRLS.lean`](Papers/arxiv_2102_06014/IRLS.lean) — Imports `LowRankExtended`: IRLS diagonal weight matrix and smooth quadratic surrogate, smooth gradient & `ε → 0⁺` operator-norm Fréchet limit vs `1 / 2` objective limit, matrix-free operators & adjoints, SPD IRLS normal equations, left preconditioning, `O(ε)` majorization bound, and ALM cycle bridge.
  7. [`CombinedInversion.lean`](Papers/arxiv_2102_06014/CombinedInversion.lean) — Imports `Formulations`, `LowRankExtended`, `SimultaneousSources`: joint low-rank extended and simultaneous-sources objective (`phiLowRankExtSimSrc`), unbiasedness & `1 / |p|` variance via `combinedGram`, stateless `Ẑ₂ = Z₂ X` global optimality, full-column-rank `Z₂` optimality equivalence, combined ALM monotonicity, and balanced cost/memory scaling.

## Shared Infrastructure Reused (`PaperLib` / `PaperLib/` & `TauCeti/`)

* `PaperLib.Probability.Concentration.HansonWright.ComplexHutchinson` (plus transitive `TauCeti.Probability.Rademacher`): `complexQuadForm`, `hutchinsonMatrixEst`, `reQuadFormReal`, `IsRealGaussianMatrix`, `IsRealGaussianVector`, `integrable_complexQuadForm`, `integral_re_hutchinsonMatrixEst_gaussian_eq_re_trace`, `variance_re_hutchinsonMatrixEst_gaussian`, `variance_re_hutchinsonMatrixEst_gaussian_le`, and `TauCeti.Probability.rademacherMeasure`.
* `PaperLib.Analysis.Matrix.SparsityNorm`: `Matrix.entryL1Norm`, `Matrix.entryL1Norm_def`, `Matrix.entryL1Norm_nonneg`, `Matrix.entryL1Norm_eq_zero_iff`, `Matrix.continuous_entryL1Norm`.
* `PaperLib.Optimization.FirstOrder.WolfeLineSearch`: `Optimization.SatisfiesArmijo`, `Optimization.satisfiesArmijo_iff_of_hasDerivAt`.
* `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian`: `Matrix.dirichletLaplacian1D`, `Matrix.posDef_dirichletLaplacian1D`, `Matrix.diffBidiagMatrix`, `Matrix.diffBidiagMatrix_mul_transpose`, `Matrix.poissonTridiag`, `Matrix.posDef_poissonTridiag`.
* `TauCeti.Analysis.Matrix.Frobenius`: `Matrix.frobenius_norm_sq_eq_sum_normSq`, `Matrix.offDiagPart`, `Matrix.sum_sq_offDiagPart_le`.

## Source Correspondence Table (`main.tex`)

| Paper Item | Source Label / Lines | Lean Module | Key Declarations (`Papers.arxiv_2102_06014.*`) |
|:--- |:--- |:--- |:--- |
| Acoustic Helmholtz forward PDE | `` (L160–164) | `Helmholtz.lean` | `helmholtzOp`, `helmholtzOp_zero_freq`, `helmholtzOp_mulVec`, `helmholtzOp_add_model` |
| Noisy receiver observations | `` (L170–173) | `Helmholtz.lean` | `integral_dObs_eq`, `integral_dObs_eq_fwiState` |
| Constrained FWI minimization | `` (L176–184) | `Formulations.lean` | `isBoxFeasible`, `isPDEFeasible`, `phiConstrained` |
| Frequency continuation window | `` (L189–203) | `RegularizationAndCosts.lean` | `freqWindow`, `card_freqWindow_eq`, `card_freqWindow_le`, `freqWindow_window_mono` |
| Reduced FWI & PDE elimination | `` (L211–220) | `Formulations.lean` | `phiReduced`, `phiConstrained_eq_phiReduced_of_isPDEFeasible`, `phiConstrained_isMin_iff_phiReduced_isMin`, `hasFDerivAt_phiReduced`, `exists_armijo_phiReduced` |
| Penalized FWI relaxation | `` (L222–227) | `Formulations.lean` | `pdeResidualSq`, `phiPenalized`, `phiPenalized_min_le_phiReduced_min`, `pdeResidualSq_le_div_beta` |
| Full-rank extended sources | `` (L228–237) | `Formulations.lean` | `phiExtSrc`, `phiExtSrc_mono_beta`, `phiExtSrc_at_q_eq_phiReduced`, `phiReduced_eq_phiExtSrc_offset` |
| Hutchinson trace estimation | `` (L238–244) | `SimultaneousSources.lean` | `IsRademacherMatrix`, `integral_hutchinsonMatrixEst_rademacher_eq_trace`, `integral_sum_sq_mulVec_rademacher`, `integral_sum_sq_mulVec_gaussian`, `avg_col_norm_sq_mul_eq_avg_frobenius_norm_sq`, `line243_norm_not_sq_counterexample` |
| Split data misfit formulation | `` (L249–254) | `Formulations.lean` | `phiReducedSplit`, `splitDataOpt`, `isMin_phiReducedSplit_dHat_iff`, `phiReducedSplit_at_predicted_eq` |
| Simultaneous-source data misfit | `` (L256–261) | `SimultaneousSources.lean`, `Formulations.lean` | `sum_splitDataResidual_eq_weightedMatNormSq` (`Formulations.lean`), `avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst`, `integral_simultaneous_weighted_trace_*`, `variance_simultaneous_weighted_trace_*` (`SimultaneousSources.lean`) |
| Low-rank sparse extended sources | `` (L263–274) | `LowRankExtended.lean` | `phiLowRankExtSrc`, `phiLowRankExtSrc_eq_frobenius`, `phiLowRankExtSrc_zero_*`, `rank_mul_lt_card_S` |
| ALM + frequency continuation | `` (L276–304) | `LowRankExtended.lean`, `IRLS.lean` | `alm_cycle_le`, `exists_alm_cycle_armijo`, `alm_cycle_le_of_irlsOpt` |
| Sensitivity, GN gradient & Hessian | ``–`` (L308–333) | `Helmholtz.lean` | `fwiState`, `fwiJacobian`, `hasFDerivAt_fwiState`, `fwiMisfitGrad`, `fwiLinearizedMisfit`, `fwiLinearizedMisfit_eq`, `fwiLinearizedMisfit_add_quadReg_eq`, `fwiGaussNewtonHessian`, `fwiGaussNewtonHessian_posDef`, `exists_armijo_fwi_gaussNewton`, `fwi_sens_literal_counterexample_fin_one`, `fwi_hessian_literal_counterexample_fin_one` |
| Residual & `Z₂` SPD closed-form | ``, `` (L335–345) | `LowRankExtended.lean` | `fwiTransfer`, `fwiResidual`, `z2NormalMat`, `z2ExactOpt`, `z2NormalMat_posDef`, `isGlobalMin_z2_iff_eq_z2ExactOpt`, `eqSolutionZ2_literal_counterexample_fin_one`, `z2NormalMat_not_isSymm_witness` |
| `Z₁` LASSO & Kronecker adjoints | ``–`` (L346–368) | `LowRankExtended.lean`, `IRLS.lean` | `problemZ1Obj`, `exists_isGlobalMin_problemZ1Obj`, `vec_z1Op`, `problemZ1Obj_eq_vec`, `z1AdjointOp_vec`, `z1EvalOp`, `z1AdjointEvalOp`, `z1EvalOp_frobenius_adjoint`, `eqProblemZ1V2_literal_counterexample_fin_one`, `line367_literal_counterexample_fin_one` |
| IRLS smoothing & normal equations | `` (L358–370) | `IRLS.lean` | `irlsWeightMat`, `irlsSmoothNorm`, `tendsto_irlsSmoothNorm_self`, `tendsto_fderiv_irlsSmoothNorm_eq_fderiv_complexEntryL1Norm`, `irlsObj`, `irlsNormalMat`, `irlsOpt`, `isGlobalMin_irlsObj_iff_eq_irlsOpt`, `precondIrlsNormalMat_eq`, `problemZ1Obj_irlsOpt_le_add_eps`, `irlsSmoothNorm_value_half_witness_fin_one` |
| Adaptive regularization update | `` (L372–378) | `RegularizationAndCosts.lean` | `betaUpdate`, `betaUpdate_ratio_invariant`, `betaUpdate_pos`, `betaUpdate_default_*` |
| Computational & memory cost models | ``–`` (L380–443) | `RegularizationAndCosts.lean`, `CombinedInversion.lean` | `costGN`, `memGN`, `costZ1ES`, `memZ1ES`, `costGNSS`, `memGNSS`, `costZ1ES_add_costGNSS_lt_costGN`, `combined_balanced_cost_and_mem` |
| Combined extended + simultaneous | `` (``, L410–432) | `CombinedInversion.lean` | `phiLowRankExtSimSrc`, `combinedGram`, `integral_phiLowRankExtSimSrc_*`, `variance_phiLowRankExtSimSrc_*`, `phiLowRankExtSimSrcHat`, `zHat2ExactOpt`, `isGlobalMin_zHat2_iff_eq`, `isGlobalMin_z2_simSrc_iff_of_exists_leftInverse`, `combined_alm_step_le`, `line431_unscaled_z1_counterexample_fin_two` |
| Spline & diffusion regularizers | ``, `` (L456–470) | `RegularizationAndCosts.lean` | `quadSmoothReg`, `splineReg`, `diffusionReg`, `strictConvexOn_quadSmoothReg`, `hasGradientAt_quadSmoothReg`, `posDef_quadSmoothRegHessian`, `posDef_splineRegHessian_dirichletLaplacian1D`, `posDef_diffusionRegHessian_diffBidiag` |
| Benchmark computational cost tables | ``, `` (L541–639) | `RegularizationAndCosts.lean` | `marmousiCost_*`, `segSaltCost_*`, `marmousiCost_order`, `segSaltCost_order` |
