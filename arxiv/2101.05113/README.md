# Beyond Procrustes: Balancing-Free Gradient Descent for Asymmetric Low-Rank Matrix Sensing (`arXiv:2101.05113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cong Ma, Yuanxin Li, and Yuejie Chi, *"Beyond Procrustes: Balancing-Free Gradient Descent for Asymmetric Low-Rank Matrix Sensing"* (`arXiv:2101.05113v1`, DOI `10.1109/TSP.2021.3051425`).

## Source & Attribution

- **Title**: *Beyond Procrustes: Balancing-Free Gradient Descent for Asymmetric Low-Rank Matrix Sensing*
- **Author(s)**: Cong Ma, Yuanxin Li, Yuejie Chi
- **Copyright**: Copyright © 2021 Cong Ma, Yuanxin Li, Yuejie Chi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05113 (`arXiv:2101.05113v1`); DOI: https://doi.org/10.1109/TSP.2021.3051425; arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All compiled definitions, lemmas, algorithms, and convergence theorems of `arXiv:2101.05113v1` (`results.tex`, `analysis.tex`, and `appendix.tex`) are formalized inside `namespace Papers.arxiv_2101_05113`:
  - Compact rank-$r$ SVD ground truth `GroundTruthSVD`, balanced ground-truth factors $X_\star, Y_\star$, stacked factors `stackFactors`, orthogonal alignment distance `orthAlignDist`, and invertible alignment distance `Matrix.invertibleAlignDist`.
  - Existence and near-rotation stability of the optimal invertible alignment matrix (`alignment_near_rotation`) and its first-order optimality condition (`alignment_first_order`), proved via the reusable `PaperLib.Analysis.Matrix.InvertibleAlignment` theory.
  - Gradient dominance (`gradient_dominance_left`, `gradient_dominance_right`), smoothness (`smoothness_left`, `smoothness_right`), the RIP-perturbed two-stepsize local convergence analysis, and local linear convergence for warm-up asymmetric matrix factorization (`matrix_factorization_convergence`).
  - Low-rank RIP near-orthogonality and operator-product bounds (`rip_distance_inner`, `rip_distance_trace`, `rip_distance_mul`), exact Fréchet derivatives and Frobenius gradients (`sensingLoss_hasFDerivAt`, `mfLoss_hasFDerivAt`, and factorwise variants), initial spectral-norm step-size equivalence (`init_spectralNorm_sq_bounds`, `init_stepSize_bounds`), and local linear convergence for asymmetric low-rank matrix sensing (`matrix_sensing_alignment_stable`, `matrix_sensing_convergence`).
  - Projected gradient descent (PGD) contraction, balanced Procrustes alignment bounds, global convergence from spectral initialization, and hybrid PGD-to-GD global convergence (`pgdFactors_frobenius_contraction`, `pgdFactors_orthAlignDist_le`, `spectralInitUnscaled_global_convergence`, `hybrid_pgd_gd_global_convergence`), together with an explicit rectangular rank-`2` joint non-vacuity witness (`joint_nonvacuity_witness`).
- **Section 2.3 Statement Discrepancies**: Two literal formulas in Section 2.3 of `arXiv:2101.05113v1` (`results.tex:96,165,173,188`) do not hold as written under the paper's unnormalized RIP convention (`(1 - δ) ‖M‖_F² ≤ ‖𝒜(M)‖₂² ≤ (1 + δ) ‖M‖_F²`). Both literal formulas are formally refuted under standard Lean axioms (`pgd_paper_eq_nine_false_of_scaled_init`, `hybrid_pgd_bound_vacuous_tau_zero`) and repaired (`spectralInitUnscaled`, `pgdFactors`, `spectralInitUnscaled_global_convergence`, `hybrid_pgd_gd_global_convergence`). See [Formalization Notes](#formalization-notes).
- **Non-theorem Illustrations & Literature Remarks**:
  - The prior-work balancing regularizer (`eq:balancing_term`, `intro.tex:47`), the scalar landscape illustration (`fig:landscape_illustration`, `intro.tex:81-94`), and the empirical $1000 \times 1000$ rank-$10$ matrix completion plot (`fig:rectangularMC`, `intro.tex:127-135`) are motivational and empirical illustrations in Section 1 rather than mathematical claims proved in the paper.
  - The Gaussian RIP sample-complexity remark (`m ≳ (n₁ + n₂) r / δ_r²`, `results.tex:121-125,182,186`, citing Recht et al. 2010) is cited background for random measurement ensembles; all main theorems in the paper and this formalization take the deterministic RIP hypothesis (`Matrix.IsMatrixRIP`) directly.

## Module Structure

### Paper Modules (`Papers/arxiv_2101_05113/`)

| Module | Contents |
| :--- | :--- |
| [arxiv-2101.05113.lean](Papers/arxiv_2101_05113/) | Umbrella module exporting `.Defs`, `.Factorization`, `.Main`, `.Initialization`. |
| [Defs.lean](Papers/arxiv_2101_05113/Defs.lean) | `GroundTruthSVD`, `stackFactors`, `orthAlignDist`, `exists_best_rotation`, alignment specializations, `sensingLoss`, `spectralInit`, `sensingGDStep`/`sensingGDIter`, `sensingNormGDStep`/`sensingNormGDIter`, `mfLoss`, `mfGDStep`/`mfGDIter`. |
| [Factorization.lean](Papers/arxiv_2101_05113/Factorization.lean) | `isOptimalAlignment_symm`, `gradient_dominance_left`/`right`, `smoothness_left`/`right`, `sensingTwoStepGDStep`/`Iter`, `rip_two_step_gd_convergence`, `matrix_factorization_convergence_of`, `matrix_factorization_convergence`. |
| [Main.lean](Papers/arxiv_2101_05113/Main.lean) | `rip_distance_inner`/`trace`/`mul`, `frobeniusInnerCLM`, Fréchet/Frobenius gradients of `sensingLoss` and `mfLoss`, `init_spectralNorm_sq_bounds`, `init_stepSize_bounds`, `matrix_sensing_alignment_stable`, `matrix_sensing_convergence_of`, `matrix_sensing_convergence`. |
| [Initialization.lean](Papers/arxiv_2101_05113/Initialization.lean) | Literal `paperPGDFactors` and Section 2.3 disproofs (`pgd_paper_eq_nine_false_of_scaled_init`, `hybrid_pgd_bound_vacuous_tau_zero`), repaired `spectralInitUnscaled` and `pgdFactors`, `pgdFactors_frobenius_contraction`, `pgdFactors_orthAlignDist_le`, `spectralInitUnscaled_global_convergence`, `hybrid_pgd_gd_global_convergence`, `joint_nonvacuity_witness`. |

### Supporting Library Modules (`PaperLib/`)

| Module | Shared Theory |
| :--- | :--- |
| `PaperLib.Analysis.Matrix.CompactSVD` | Compact and ordered thin SVD (`CompactSVD`, `IsCompactSVD`, `canonicalThinSVD`). |
| `PaperLib.Analysis.InnerProductSpace.SmallestSingularValue` | Smallest nonzero singular value and variational bounds. |
| `PaperLib.Analysis.Matrix.SingularSubspacePerturbation` | Matrix spectral norms, singular values, and Frobenius-spectral bounds. |
| `PaperLib.Analysis.Matrix.InvertibleAlignment` | Optimal invertible alignment existence, near-rotation stability, and first-order optimality (`Matrix.IsOptimalAlignment`, `Matrix.invertibleAlignDist`). |
| `PaperLib.Statistics.HighDimensional.MatrixRIP` | Deterministic rank-$r$ Restricted Isometry Property (`Matrix.IsMatrixRIP`, `Matrix.matrixRIPOp`, `Matrix.matrixRIPAdjoint`) and near-orthogonality bounds. |
| `PaperLib.Analysis.Matrix.BalancedProcrustes` | Balanced rank-$r$ factor projection (`Matrix.balancedFactors`) and Tu–Boczar–Simchowitz–Soltanolkotabi–Recht balanced Procrustes inequality (`Matrix.balanced_procrustes_factor_le`, `Matrix.pgd_rip_balancedFactors_contraction`). |

## Source Correspondence

| Source Item (`arXiv:2101.05113v1`) | Lean Declarations (`Papers.arxiv_2101_05113`) | Status |
| :--- | :--- | :--- |
| Balanced ground-truth factors (`results.tex:18-23`, `eq:ground_truth`) | `GroundTruthSVD`, `GroundTruthSVD.Xstar`, `GroundTruthSVD.Ystar`, `sigmaMax`, `sigmaMin`, `kappa` | Formalized |
| Invertible alignment distance (`results.tex:32-46`) | `Matrix.invertibleAlignDist`, `stackFactors`, `orthAlignDist`, `invertibleAlignDist_le_orthAlignDist` | Formalized |
| Sensing loss & gradient updates (`results.tex:52-67,98-103`, `eq:sensing`, `eq:squared_loss_sensing`, `subeq:gd_sensing`) | `sensingLoss`, `sensingGDStep`, `sensingGDIter`, `sensingLoss_hasGradientAt_left`, `sensingLoss_hasGradientAt_right` | Formalized |
| Rank-$r$ RIP definition (`results.tex:112-119`) | `Matrix.IsMatrixRIP`, `Matrix.matrixRIPOp`, `Matrix.matrixRIPAdjoint` | Formalized |
| Optimal alignment definition & existence (`analysis.tex:13-49`, `appendix.tex:2-65`, `lemma:alignment-near-rotation`) | `Matrix.IsOptimalAlignment`, `alignment_near_rotation` | Formalized |
| Alignment first-order optimality (`analysis.tex:53-60`, `appendix.tex:67-93`, `lemma:alignment`) | `alignment_first_order`, `isOptimalAlignment_symm` | Formalized |
| Matrix factorization setup & local convergence (`analysis.tex:73-101`, `eq:loss-mf`, `eq:gd-update`, `thm:matrix_factorization`) | `mfLoss`, `mfGDStep`, `mfGDIter`, `mfLoss_hasGradientAt_left`, `mfLoss_hasGradientAt_right`, `matrix_factorization_convergence` | Formalized |
| Gradient dominance (`analysis.tex:105-123`, `appendix.tex:95-120`, `lemma:gradient-dominance`) | `gradient_dominance_left`, `gradient_dominance_right` | Formalized |
| Smoothness (`analysis.tex:125-140`, `appendix.tex:121-157`, `lemma:smoothness`) | `smoothness_left`, `smoothness_right` | Formalized |
| Step-size equivalence (`analysis.tex:337` footnote) | `init_spectralNorm_sq_bounds`, `init_stepSize_bounds` | Formalized |
| Low-rank RIP near-orthogonality (`analysis.tex:351-366`, `lemma_rip_distance`) | `rip_distance_inner`, `rip_distance_trace`, `rip_distance_mul` | Formalized |
| Matrix sensing local convergence (`results.tex:129-144`, `analysis.tex:332-451`, `thm:matrix_sensing`) | `matrix_sensing_alignment_stable`, `matrix_sensing_convergence_of`, `matrix_sensing_convergence` | Formalized |
| Spectral initialization & PGD (`results.tex:94-96,159-181`, `alg:matrix_sensing`, `eq:PGD`) | `paperPGDFactors` (disproof: `pgd_paper_eq_nine_false_of_scaled_init`); repaired: `spectralInitUnscaled`, `pgdFactors`, `pgdFactors_orthAlignDist_le`, `spectralInitUnscaled_global_convergence` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Hybrid PGD-to-GD global convergence (`results.tex:185-191`) | `hybrid_pgd_bound_vacuous_tau_zero` (disproof); repaired: `hybrid_pgd_gd_global_convergence_of`, `hybrid_pgd_gd_global_convergence` | Repaired (see [Formalization Notes](#formalization-notes)) |

## Verification

All checks run under Lean `v4.36.0` with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2101_05113'
```

## Formalization Notes

All references below are to the compiled LaTeX source of `arXiv:2101.05113v1` (*"Beyond Procrustes: Balancing-Free Gradient Descent for Asymmetric Low-Rank Matrix Sensing"*, Cong Ma, Yuanxin Li, and Yuejie Chi). Two literal formulas in Section 2.3 (`results.tex`) require minor alignment repairs when formalized under the paper's stated RIP normalization; both literal discrepancies are documented with compiling counterexamples and repaired theorems in `Papers/arxiv_2101_05113/Initialization.lean` under standard Lean axioms.

### 1. Extraneous `1/m` Factor in Spectral Initialization and PGD (`results.tex:96, 165, 173`)

### Source location

- `results.tex:96` (`alg:matrix_sensing`): defines the spectral initialization surrogate matrix as $K = \frac{1}{m}\mathcal{A}^*(y) = \frac{1}{m}\sum_{i=1}^m y_i A_i$.
- `results.tex:165`: writes the rank-$r$ projected gradient descent (PGD) update as
  $$M_{\tau+1} = \mathcal{P}_r\!\left(M_\tau - \frac{1}{m}\sum_{i=1}^m (\langle A_i, M_\tau \rangle - y_i) A_i\right).$$
- `results.tex:173` (`eq:PGD`): states that the balanced factors $\widetilde{Z}_\tau$ of $M_\tau$ satisfy
  $$\min_{R \in \mathcal{O}^{r \times r}} \|\widetilde{Z}_\tau R - Z_\star\|_{\mathrm{F}} \le c_2 (2\delta_{4r})^\tau \frac{\|M_\star\|_{\mathrm{F}}}{\sigma_{\min}^{1/2}}.$$

### Explanation of discrepancy

By `results.tex:114-119`, the sensing operator $\mathcal{A}$ satisfies the rank-$r$ RIP condition
$$(1 - \delta_r)\|M\|_{\mathrm{F}}^2 \le \|\mathcal{A}(M)\|_2^2 \le (1 + \delta_r)\|M\|_{\mathrm{F}}^2,$$
which already normalizes $\mathcal{A}^*\mathcal{A}$ around the identity operator $\mathcal{I}$ (for instance, in the Gaussian design $A_{i,jk} \sim \mathcal{N}(0, 1/m)$ noted at `results.tex:123`, the $1/\sqrt{m}$ factor is absorbed into each $A_i$). Because `results.tex:100-101` (`subeq:gd_sensing`) uses $\mathcal{A}^*(\mathcal{A}(X_t Y_t^\top) - y)$ without $1/m$, retaining $1/m$ in `alg:matrix_sensing` and the PGD step shifts the surrogate and PGD fixed point away from $M_\star$ whenever $m \neq 1$, even when $\delta_{4r} = 0$.

### Counterexample (`Papers.arxiv_2101_05113.pgd_paper_eq_nine_false_of_scaled_init`)

In [Initialization.lean](Papers/arxiv_2101_05113/Initialization.lean), `Papers.arxiv_2101_05113.pgd_paper_eq_nine_false_of_scaled_init` constructs:

- $n_1 = n_2 = r = 1$, $m = 2$, ground truth $M_\star = [1]$ (`unitGroundTruthOne : GroundTruthSVD 1 1 1`), and
- sensing matrices $A_0 = A_1 = \frac{1}{\sqrt{2}} \cdot [1]$, so $\|\mathcal{A}(M)\|_2^2 = \|M\|_{\mathrm{F}}^2$ identically and `Matrix.IsMatrixRIP A (4 * 1) 0` holds with $\delta_{4r} = 0$.

Under the literal $1/m$-scaled sequence `paperPGDFactors`, $Z_\tau.1 \, Z_\tau.2^\top = (1 - 2^{-\tau}) [1] \neq M_\star$ for all $\tau \ge 1$, so:

1. For every $\tau \ge 1$ and every $c_2 \in \mathbb{R}$, the literal `eq:PGD` upper bound evaluates to $0 < \mathrm{orthAlignDist}(\widetilde{Z}_\tau, Z_\star)$.
2. At $\tau = 1$, the literal initialization `spectralInit` has $Z_0.1 \, Z_0.2^\top = \frac{1}{2}[1]$, giving $\mathrm{orthAlignDist}(Z_0, Z_\star) > \frac{1}{5} \ge c_0 \kappa^{-3/2} \sigma_{\min}^{1/2}$ for every $0 < c_0 \le \frac{1}{5}$.

### Formal repair

Omitting the extraneous $1/m$ factor (`spectralInitUnscaled` and `pgdFactors`, using $\mathcal{A}^*(y)$ and unit step $M_\tau - \mathcal{A}^*(\mathcal{A}(M_\tau) - y)$) restores exact alignment with the paper's RIP normalization:

- `pgdFactors_frobenius_contraction`: $\|M_\tau - M_\star\|_{\mathrm{F}} \le (2\delta_{4r})^\tau \|M_\star\|_{\mathrm{F}}$.
- `pgdFactors_orthAlignDist_le`: restores `eq:PGD` with explicit constant $c_2 = 2\sqrt{2}$.
- `spectralInitUnscaled_global_convergence_of` and `spectralInitUnscaled_global_convergence`: prove global linear convergence from one-step unscaled spectral initialization.

### 2. Missing `+ 1` Offset in the Hybrid PGD Iteration Lower Bound (`results.tex:188`)

### Source location

- `results.tex:188`: specifies running at least
  $$\tau \ge c_1 \log\!\left(\kappa^{3/2}\frac{\|M_\star\|_{\mathrm{F}}}{\sigma_{\min}}\right) \Big/ \log(\delta_c^{-1})$$
  iterations of PGD from $M_0 = 0$ before switching to unregularized gradient descent.

### Explanation of discrepancy

When $r = 1$, $\sigma_{\max} = \sigma_{\min} = \|M_\star\|_{\mathrm{F}}$, so $\kappa = 1$ and $\kappa^{3/2} \|M_\star\|_{\mathrm{F}} / \sigma_{\min} = 1$. Since $\log(1) = 0$, the literal lower bound in `results.tex:188` admits $\tau = 0$, which leaves PGD at its zero initialization $Z_0 = (0, 0)$. Because $(0, 0)$ is a stationary fixed point of unregularized gradient descent (`sensingGDIter`), the iterates never reach $Z_\star$.

### Counterexample (`Papers.arxiv_2101_05113.hybrid_pgd_bound_vacuous_tau_zero`)

In [Initialization.lean](Papers/arxiv_2101_05113/Initialization.lean), `Papers.arxiv_2101_05113.hybrid_pgd_bound_vacuous_tau_zero` constructs $n_1 = n_2 = r = 1$, $m = 1$, $M_\star = [1]$, and $A_0 = [1]$ (`Matrix.IsMatrixRIP A (4 * 1) 0`), and proves that for every $c_1 > 0$ and every $0 < \delta_c < 1$:

1. $\tau = 0$ satisfies $c_1 \log(\kappa^{3/2} \|M_\star\|_{\mathrm{F}} / \sigma_{\min}) / \log(\delta_c^{-1}) \le 0$;
2. $Z_0 = \mathrm{pgdFactors}\dots 0 = (0, 0)$, with $\mathrm{orthAlignDist}(Z_0, Z_\star) = \sqrt{2} > c_0 \kappa^{-3/2} \sigma_{\min}^{1/2}$ for all $c_0 \le 1$;
3. $\mathrm{sensingGDIter}$ initialized at $(0, 0)$ satisfies $(X_t, Y_t) = (0, 0)$ and `invertibleAlignDist 0 Xstar 0 Ystar = √2` for every step size $\eta \in \mathbb{R}$ and every $t \in \mathbb{N}$.

### Formal repair

Adding $+ 1$ to the iteration lower bound,
$$\tau \ge 1 + c_1 \log\!\left(\kappa^{3/2}\frac{\|M_\star\|_{\mathrm{F}}}{\sigma_{\min}}\right) \Big/ \log(\delta_c^{-1}),$$
ensures at least one PGD step is taken even when $r = 1$. In [Initialization.lean](Papers/arxiv_2101_05113/Initialization.lean), `hybrid_pgd_gd_global_convergence_of` (with $\delta_c = 10^{-9}$, $c_1 = 2$, $\eta = 1/120$) and `hybrid_pgd_gd_global_convergence` establish global linear convergence under this shifted threshold, and `joint_nonvacuity_witness` demonstrates joint satisfiability at $n_1 = 3, n_2 = 2, r = 2, \sigma = [4, 1], \kappa = 4, \delta = 10^{-10}, \tau = 2$.
