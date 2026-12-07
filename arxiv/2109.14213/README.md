# On the One-sided Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Zehao Dou and Yuanzhi Li, *On the One-sided Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization*, `arXiv:2109.14213v1`, strictly isolated inside `namespace Papers.arxiv_2109_14213` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms.

## Source & Attribution

- **Title**: *On the One-sided Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization*
- **Author(s)**: Zehao Dou, Yuanzhi Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.14213 (`arXiv:2109.14213v1`); arXiv cs.LG (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source text**: `arXiv:2109.14213v1` (English; compiled root `main.tex` including `abstract.tex`, `introduction.tex`, and `background.tex`, through `\end{document}` at line 1210).
- **Formalized scope**: All 32 core items (3 assumptions, 5 algorithms, 5 main theorems and their corollaries, 19 appendix lemmas including Appendix D.3 dual/noise estimates) plus the SEG batch-schedule remark are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Appendix proof adjustments & counterexamples**: Four intermediate appendix lemmas in `arXiv:2109.14213v1` have minor algebraic or inequality-direction slips (`lemma-amsgrad-2`/`lemma-amsgrad-drd-1`, `lemma-amsgrad-4`/`lemma-amsgrad-drd-3`, `lemma-proj`, and `lemma-aeg-3`/`lemma-aeg-oneside-3`). All four are witnessed by concrete finite-dimensional counterexamples in [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) and proved in sharp repaired form in the corresponding proof modules; all five main theorems (`thm-amsgradeg`, `thm-amsgradegDRD`, `thm-seg`, `thm-aeg`, `thm-aeg-oneside`) hold unconditionally with their exact published constants. Full details appear in [`## Formalization Notes`](#formalization-notes) below.
- **Empirical figures**: Figures `fig:intro1`, `fig:intro2`, `fig:experiment-2`, `fig:experiment-1`, `fig:experiment-fashion-1`, `fig:experiment-4`, and `fig:experiment-3` illustrate TensorFlow training experiments on MNIST, Fashion-MNIST, and CIFAR-10 and contain no mathematical definitions or theorem statements.

## Canonical Upstream Carriers

- `PaperLib.Optimization.FirstOrder.AdaptiveStepsize`: `Optimization.sum_inv_succ_le_log`, `Optimization.sum_range_div_add_partialSum_le_log`
- `PaperLib.Optimization.GameTheory.VariationalInequality`: `GameTheory.hilbertProjection`, `GameTheory.inner_hilbertProjection_le_zero`, `GameTheory.lipschitzWith_one_hilbertProjection`, `GameTheory.hilbertProjection_eq_self`
- `PaperLib.Optimization.Minimax.SaddleOperator`: `EuclideanSpace ℝ (Fin d)`, `WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))`, `GameTheory.planarSkew`
- `PaperLib.Probability.StochasticApproximation.MartingaleDifference`: `MeasureTheory.Filtration`, `ProbabilityTheory.condExp`, `MeasureTheory.IsMartingaleDifference`, `IsMartingaleDifference.integral_inner_left_eq_zero`

## Module Map

- [`Papers/arxiv_2109_14213.lean`](Papers/arxiv_2109_14213/) — root export module importing all 13 submodules.
- [`Basic.lean`](Papers/arxiv_2109_14213/Basic.lean) — diagonal inner products and norms, standard/one-sided MVI (`IsStandardMVI`, `IsOneSidedMVI`), unconstrained vanishing (`isStandardMVI_eq_zero_at_sol`, `isOneSidedMVI_fst_eq_zero_at_sol`), stochastic oracle structures (`UnboundedBatchOracleEval`, `BatchOracleEval`), and discrete sum bounds.
- [`SEG.lean`](Papers/arxiv_2109_14213/SEG.lean) — constrained MVI, projection lemmas (`lemma_proj_*`), batch SEG execution (`SEGRun`, `segTrajectoryZ`, `segTrajectoryZHat`), per-step descent (`lemma_seg`), convergence theorems (`thm_seg_constrained`, `thm_seg_unconstrained`), sample-complexity remarks (`remark_seg_const_batch`, `remark_seg_linear_batch`), and non-vacuity witness (`exists_nontrivial_segRun_planarSkew`).
- [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean) — Algorithm 1 recursions (`amsgradMom`, `amsgradVel`, `amsgradH`, `amsgradEGIter`, `amsgradEGShadow`, deterministic variants) and Appendix A lemmas (`lemma_amsgrad_1`–`5`, with repaired `lemma_amsgrad_2` and `lemma_amsgrad_4`).
- [`AMSGradEGPointwise.lean`](Papers/arxiv_2109_14213/AMSGradEGPointwise.lean) — excess-momentum recursion (`primal_excess_mom_sum_le`) and sharp pointwise weighted Young estimates (`primal_good_step_pointwise`, `primal_bad_step_pointwise`).
- [`AMSGradEGMeas.lean`](Papers/arxiv_2109_14213/AMSGradEGMeas.lean) — filtration measurability, integrability, oracle cross-term cancellation, and Appendix A telescoping integral bounds (`amsgrad_primal_meas`).
- [`AMSGradEGPrimal.lean`](Papers/arxiv_2109_14213/AMSGradEGPrimal.lean) — abstract primal-block stochastic convergence bound (`amsgrad_primal_block_bound`) shared by AMSGrad-EG and AMSGrad-EG-DRD.
- [`AMSGradEG.lean`](Papers/arxiv_2109_14213/AMSGradEG.lean) — Main Theorem 1 (`thm_amsgradeg`), uniform-draw, geometric decay (`thm_amsgradeg_geom_decay`), harmonic decay (`thm_amsgradeg_harmonic_decay`), deterministic specialization (`thm_amsgradeg_deterministic`), and non-vacuity witness (`exists_nontrivial_amsgradEG`).
- [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean) — Algorithm 2 recursions (`amsgradDrdHX`, `amsgradDrdHY`, `amsgradEGDrdIter`, `amsgradEGDrdShadow`, deterministic variants) and Appendix B lemmas (`lemma_amsgrad_drd_1`–`4`, `amsgrad_drd_dual_sum`).
- [`AMSGradEGDRD.lean`](Papers/arxiv_2109_14213/AMSGradEGDRD.lean) — Main Theorem 2 (`thm_amsgradeg_drd`), uniform-draw, geometric/harmonic decay, deterministic specialization, and non-monotone witness (`exists_nontrivial_amsgradEG_drd`).
- [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean) — Algorithm 4 (`aegCumNormPre`, `aegCumNormPost`, `aegWeightH`, `aegWeightS`), Appendix D.2 lemmas (`lemma_aeg_one`, `lemma_aeg_two`, `lemma_aeg_three_repaired`, `lemma_aeg_four`, `sum_integral_aeg_noise_le`), and Theorem D.2 (`thm_aeg`, `thm_aeg_sqrt_rate`).
- [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean) — Algorithm 5 (`aegDrdWeightA`–`D`), Appendix D.3 lemmas (`lemma_aeg_oneside_one`, `lemma_aeg_oneside_two`, `lemma_aeg_oneside_three_repaired`, `lemma_aeg_oneside_four`, `lemma_aeg_oneside_dual_sum`, `sum_integral_aeg_drd_noise_le`), and Theorem D.3 (`thm_aeg_oneside`, `thm_aeg_oneside_sqrt_rate`).
- [`AEGWitness.lean`](Papers/arxiv_2109_14213/AEGWitness.lean) — verbatim Lemma D.7 (`lemma_aeg_five`) under Assumption 1(3) and non-vacuity witnesses `exists_nontrivial_aeg` and `exists_nontrivial_aeg_oneside`.
- [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) — finite-dimensional counterexamples (`counterexample_lemma_amsgrad_2`, `counterexample_lemma_amsgrad_4`, `counterexample_lemma_proj_ge`, `counterexample_lemma_aeg_3`).

## Formalized Source Correspondence

### Assumptions and Algorithms

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Assumption 1 (`assumption-1`, `93-99`) | `BatchOracleEval`, `isStandardMVI_eq_zero_at_sol`, trajectory norm hypotheses (`hz_bdd`, `hzStar`) | [`Basic.lean`](Papers/arxiv_2109_14213/Basic.lean) |
| Assumption 2 (`assumption-mvi`, `101-105`) | `IsStandardMVI`, `IsStandardMVIOn` | [`Basic.lean`](Papers/arxiv_2109_14213/Basic.lean), [`SEG.lean`](Papers/arxiv_2109_14213/SEG.lean) |
| Assumption 3 (`assumption-3`, `187-190`) | `IsOneSidedMVI` | [`Basic.lean`](Papers/arxiv_2109_14213/Basic.lean) |
| Algorithm 1 (`alg-amsgradeg`, `110-128`) | `amsgradMom`, `amsgradVel`, `amsgradH`, `amsgradHhat`, `amsgradEGIter`, `amsgradEGShadow`, `amsgradEGDetIter`, `amsgradEGDetShadow` | [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean) |
| Algorithm 2 (`alg-amsgrad-DRD`, `193-212`) | `amsgradDrdHX`, `amsgradDrdHhatX`, `amsgradDrdHY`, `amsgradDrdHhatY`, `amsgradEGDrdIter`, `amsgradEGDrdShadow`, `amsgradEGDrdDetIter`, `amsgradEGDrdDetShadow` | [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean) |
| Algorithm 3 (`alg-seg+batch`, `632-645`) | `SEGRun`, `segTrajectoryZ`, `segTrajectoryZHat`, `segRun_segTrajectory` | [`SEG.lean`](Papers/arxiv_2109_14213/SEG.lean) |
| Algorithm 4 (`alg-aeg`, `650-665`) | `aegCumNormPre`, `aegCumNormPost`, `aegWeightH`, `aegWeightS` | [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean) |
| Algorithm 5 (`alg-aeg-dwd`, `719-735`) | `aegDrdCumNormPreX`, `aegDrdCumNormPostX`, `aegDrdCumNormPreY`, `aegDrdCumNormPostY`, `aegDrdWeightA`, `aegDrdWeightB`, `aegDrdWeightC`, `aegDrdWeightD` | [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean) |

### Main Theorems, Corollaries, Remarks, and Non-Vacuity Witnesses

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem (`thm-amsgradeg`, `132-151`) | `thm_amsgradeg`, `thm_amsgradeg_uniform_draw`, `thm_amsgradeg_geom_decay`, `thm_amsgradeg_harmonic_decay`, `thm_amsgradeg_deterministic`, `exists_nontrivial_amsgradEG` | [`AMSGradEG.lean`](Papers/arxiv_2109_14213/AMSGradEG.lean) |
| Theorem (`thm-amsgradegDRD`, `215-230`) | `thm_amsgradeg_drd`, `thm_amsgradeg_drd_uniform_draw`, `thm_amsgradeg_drd_geom_decay`, `thm_amsgradeg_drd_harmonic_decay`, `thm_amsgradeg_drd_deterministic`, `exists_nontrivial_amsgradEG_drd` | [`AMSGradEGDRD.lean`](Papers/arxiv_2109_14213/AMSGradEGDRD.lean) |
| Theorem (`thm-seg`, `674-692`) | `thm_seg_constrained`, `thm_seg_constrained_of_pos`, `thm_seg_constrained_const_init`, `thm_seg_unconstrained`, `thm_seg_unconstrained_const_init`, `exists_nontrivial_segRun_planarSkew` | [`SEG.lean`](Papers/arxiv_2109_14213/SEG.lean) |
| Remark (`693-695`) | `remark_seg_const_batch`, `remark_seg_linear_batch` | [`SEG.lean`](Papers/arxiv_2109_14213/SEG.lean) |
| Theorem (`thm-aeg`, `698-715`) | `thm_aeg`, `thm_aeg_sqrt_rate`, `exists_nontrivial_aeg` | [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean), [`AEGWitness.lean`](Papers/arxiv_2109_14213/AEGWitness.lean) |
| Theorem (`thm-aeg-oneside`, `738-756`) | `thm_aeg_oneside`, `thm_aeg_oneside_sqrt_rate`, `exists_nontrivial_aeg_oneside` | [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean), [`AEGWitness.lean`](Papers/arxiv_2109_14213/AEGWitness.lean) |

### Appendix Lemmas

| Source Item (`main.tex`) | Lean Declaration(s) | Module | Status |
| :--- | :--- | :--- | :--- |
| Lemma A.1 (`lemma-amsgrad-1`, `322-337`) | `lemma_amsgrad_1` | [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean) | Exact |
| Lemma A.2 (`lemma-amsgrad-2`, `339-370`) | `lemma_amsgrad_2_eq`, `lemma_amsgrad_2`, `counterexample_lemma_amsgrad_2` | [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean), [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) | Repaired (Note #1) |
| Lemma A.3 (`lemma-amsgrad-3`, `372-409`) | `lemma_amsgrad_3` | [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean) | Exact |
| Lemma A.4 (`lemma-amsgrad-4`, `447-461`) | `lemma_amsgrad_4_of_dist`, `lemma_amsgrad_4`, `counterexample_lemma_amsgrad_4` | [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean), [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) | Repaired (Note #2) |
| Lemma A.5 (`lemma-amsgrad-5`, `468-486`) | `lemma_amsgrad_5` | [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean) | Exact |
| Lemma B.1 (`lemma-amsgrad-drd-1`, `524-527`) | `lemma_amsgrad_drd_1` | [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean) | Repaired (Note #1) |
| Lemma B.2 (`lemma-amsgrad-drd-2`, `529-539`) | `lemma_amsgrad_drd_2` | [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean) | Exact |
| Lemma B.3 (`lemma-amsgrad-drd-3`, `573-576`) | `lemma_amsgrad_drd_3` | [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean) | Repaired (Note #2) |
| Lemma B.4 (`lemma-amsgrad-drd-4`, `577-579`) | `lemma_amsgrad_drd_4` | [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean) | Exact |
| Dual step sum (`580-584`) | `amsgrad_drd_dual_step_norm_sq`, `amsgrad_drd_dual_sum` | [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean) | Exact |
| Lemma D.1 (`lemma-proj`, `771-775`) | `lemma_proj_inner_le_zero`, `lemma_proj_dist_sq_le`, `lemma_proj_nonexpansive`, `counterexample_lemma_proj_ge` | [`SEG.lean`](Papers/arxiv_2109_14213/SEG.lean), [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) | Repaired (Note #3) |
| Lemma D.2 (`lemma-seg`, `777-838`) | `lemma_seg_step`, `lemma_seg`, `segGradMapNorm_sq_le` | [`SEG.lean`](Papers/arxiv_2109_14213/SEG.lean) | Exact |
| Lemma D.3 (`lemma-aeg-1`, `884-912`) | `lemma_aeg_one` | [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean) | Exact |
| Lemma D.4 (`lemma-aeg-2`, `917-946`) | `lemma_aeg_two` | [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean) | Exact |
| Lemma D.5 (`lemma-aeg-3`, `979-992`) | `lemma_aeg_three_repaired`, `counterexample_lemma_aeg_3` | [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean), [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) | Repaired (Note #4) |
| Lemma D.6 (`lemma-aeg-4`, `993-1011`) | `lemma_aeg_four` | [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean) | Exact |
| Lemma D.7 (`lemma-aeg-5`, `1012-1014`) | `lemma_aeg_five`, `sum_integral_aeg_noise_le` | [`AEGWitness.lean`](Papers/arxiv_2109_14213/AEGWitness.lean), [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean) | Exact (`lemma_aeg_five`) + `‖·‖_∞`-free bound |
| Lemma D.8 (`lemma-aeg-oneside-1`, `1049-1074`) | `lemma_aeg_oneside_one` | [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean) | Exact |
| Lemma D.9 (`lemma-aeg-oneside-2`, `1085-1115`) | `lemma_aeg_oneside_two` | [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean) | Exact |
| Appendix D.3 noise/shift (`1155-1158`) | `sum_integral_aeg_drd_noise_le`, `lemma_aeg_oneside_four` | [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean) | Exact |
| Lemma D.10 (`lemma-aeg-oneside-3`, `1161-1174`) | `lemma_aeg_oneside_three_repaired` | [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean) | Repaired (Note #4) |
| Appendix D.3 dual decay sum (`1179-1187`) | `lemma_aeg_oneside_dual_sum` | [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean) | Repaired (Note #4, `6 → 9` trace bound) |

## Formalization Notes

All five main convergence theorems of `arXiv:2109.14213v1` (Theorem 3.1 / ``, Theorem 3.2 / ``, Theorem D.1 / ``, Theorem D.2 / ``, and Theorem D.3 / ``) hold unconditionally as stated and are proved in full in this formalization under standard Lean axioms. In the appendix proof steps, four intermediate lemmas contain minor algebraic or inequality-direction slips, documented below with concrete finite-dimensional counterexamples in [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) and sharp repaired statements in the corresponding proof modules.

### 1. Lemma A.2 (``, `main.tex:339-343`) and Lemma B.1 (``, `main.tex:524-527`)

- **Compiled source statement** (`arXiv:2109.14213v1`, `main.tex:339-343`):
  $$\|z_t - z^*\|_{\hat{H}_t}^2 \leqslant \|z_{t-1} - z^*\|_{\hat{H}_t}^2 - \|z_{t-1} - \hat{z}_t\|_{\hat{H}_t}^2 + \|\hat{z}_t - z_t\|_{\hat{H}_t}^2 + 2\langle \eta\hat{\varepsilon}_t, \hat{z}_t - z^*\rangle + 8\eta\beta_{1t} G D.$$
- **Source discrepancy**: Step `(a)` of the proof (`main.tex:366`) bounds $\|\hat{z}_t - z^*\|_2 \leqslant 2D$. However, Assumption 1(4) (`main.tex:99`) bounds $\|z_k\|_2 \leqslant D$ on the main iterates $z_k$ (and $\|z^*\|_2 \leqslant D$), whereas the extrapolated point $\hat{z}_t = z_{t-1} + \eta H_t^{-1} m_t$ satisfies $\|\hat{z}_t - z^*\|_2 \leqslant 2D + \eta G / \delta$. When $D < \eta G / \delta$, the $+ 8 \eta \beta_{1t} G D$ bound can fail on individual steps (the same applies to the primal block in Lemma B.1).
- **Lean counterexample**: `Papers.arxiv_2109_14213.counterexample_lemma_amsgrad_2` in [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) constructs a $d = 1, t = 1$ AMSGrad-EG instance on a two-point fair-coin space (`Bool`) with $V = 0$, $z^* = z_0 = 0$, $L = 1/3$, $\delta = 1$, $\eta = 1 \leqslant \delta / (3L)$, $G = 1$, $\beta_{1,1} = 1/10$, $\beta_2 = 0$, $D = 9/200$, and unbiased evaluations $g_0(\mathrm{true}) = 1$, $g_0(\mathrm{false}) = -1$, $\hat{g}_1 = 0$, satisfying $\|g\|_\infty \leqslant \delta$, $\|g\|_2 \leqslant G$, $\|z_0\|_2 \leqslant D$, and $\|z_1(\omega)\|_2 = 9/200 \leqslant D$ for all $\omega$, while on $\omega = \mathrm{true}$ the left-hand side equals $81/20000$ and the stated right-hand side equals $-819/20000$.
- **Sharp repair**: Replacing $2D$ with $2D + \eta G / \delta$ yields $+ 4 \eta \beta_{1t} G (2D + \eta G / \delta)$ (proved in [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean) and [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean)); moreover, decomposing $\hat{z}_t - z^* = (z_t - z^*) + (\hat{z}_t - z_t)$ in the proof of Theorems 3.1 and 3.2 preserves the exact $48 G D (\delta + G) / (N \eta) \sum_{t=1}^N \beta_{1t}$ constant in both main theorems without requiring $\|\hat{z}_t\|_2 \leqslant D$.

### 2. Lemma A.4 (``, `main.tex:447-450`) and Lemma B.3 (``, `main.tex:573-576`)

- **Compiled source statement** (`arXiv:2109.14213v1`, `main.tex:447-450`):
  $$\sum_{t=1}^N \left[\|z_{t-1} - z^*\|_{\hat{H}_t}^2 - \|z_t - z^*\|_{\hat{H}_t}^2\right] \leqslant d D^2 (\delta + G).$$
- **Source discrepancy**: In `main.tex:457`, each coordinate difference $(z_{t,i} - z^*_i)^2$ is bounded by $D^2$ rather than $(\|z_t\|_2 + \|z^*\|_2)^2 \leqslant (2D)^2 = 4D^2$ under Assumption 1(4) (`main.tex:99`, $\|z_k\|_2 \leqslant D$ for trajectory iterates and $z^*$), omitting a factor of $4$ (and similarly in Lemma B.3 for $\|x_t - x^*\|_2 \leqslant 2D$).
- **Lean counterexample**: `Papers.arxiv_2109_14213.counterexample_lemma_amsgrad_4` in [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) constructs a deterministic $d = 1, N = 1$ AMSGrad-EG run ($\sigma = 0$, globally clamped $V(z) = \max(-2, \min(2, 1 - z))$, $L = 1$, $z^* = 1$, $z_0 = -1$, $D = 1$, $G = 2$, $\delta = 3$, $\eta = 1 = \delta / (3L)$, $\beta_{1,1} = \beta_2 = 0$) satisfying $\|V(u)\|_2 \leqslant G$ and $\|V(u)\|_\infty \leqslant \delta$ globally on $\mathbb{R}^1$ with $\|z^*\|_2 = \|z_0\|_2 = 1 \leqslant D$ and $\|z_1\|_2 = 17/25 \leqslant D$, where $\|z_0 - z^*\|_{\hat{H}_1}^2 - \|z_1 - z^*\|_{\hat{H}_1}^2 = 736/125 = 5.888 > 5 = d D^2 (\delta + G)$.
- **Sharp repair**: Replacing $D^2$ by $4D^2$ yields $\leqslant 4 d D^2 (\delta + G)$ (proved via `sum_telescoping_diagNormSq_le` in [`AMSGradEGBase.lean`](Papers/arxiv_2109_14213/AMSGradEGBase.lean) and [`AMSGradEGDRDBase.lean`](Papers/arxiv_2109_14213/AMSGradEGDRDBase.lean)); refined weighted Young parameters preserve the exact $6 d D^2 (\delta + G)^2 / (N \eta^2)$ coefficient in Theorems 3.1 and 3.2.

### 3. Lemma D.1(1) (``, `main.tex:771-775`)

- **Compiled source statement** (`arXiv:2109.14213v1`, `main.tex:772`):
  $$\|x - \Pi_{\mathcal{Z}}(x)\|^2 + \|\Pi_{\mathcal{Z}}(x) - z\|^2 \geqslant \|x - z\|^2 \quad \text{for all } x \in \mathbb{R}^d,\ z \in \mathcal{Z}.$$
- **Source discrepancy**: The inequality sign is reversed ($\geqslant$ is written in place of $\leqslant$). The variational inequality $\langle \Pi_{\mathcal{Z}}(x) - x, z - \Pi_{\mathcal{Z}}(x)\rangle \geqslant 0$ implies $\|x - z\|^2 = \|x - \Pi_{\mathcal{Z}}(x)\|^2 + \|\Pi_{\mathcal{Z}}(x) - z\|^2 + 2\langle x - \Pi_{\mathcal{Z}}(x), \Pi_{\mathcal{Z}}(x) - z\rangle \geqslant \|x - \Pi_{\mathcal{Z}}(x)\|^2 + \|\Pi_{\mathcal{Z}}(x) - z\|^2$, which is the $\leqslant$ direction used in `main.tex:789`.
- **Lean counterexample**: `Papers.arxiv_2109_14213.counterexample_lemma_proj_ge` in [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) exhibits $\mathcal{Z} = (-\infty, 0] \subseteq \mathbb{R}^1$, $x = 2$, $\Pi_{\mathcal{Z}}(x) = 0$, and $z = -1 \in \mathcal{Z}$, where $\|x - \Pi_{\mathcal{Z}}(x)\|^2 + \|\Pi_{\mathcal{Z}}(x) - z\|^2 = 5 < 9 = \|x - z\|^2$.
- **Sharp repair**: `lemma_proj_dist_sq_le` in [`SEG.lean`](Papers/arxiv_2109_14213/SEG.lean) proves $\|x - \Pi_{\mathcal{Z}}(x)\|^2 + \|\Pi_{\mathcal{Z}}(x) - z\|^2 \leqslant \|x - z\|^2$ for every nonempty complete convex set $\mathcal{Z}$ in a real Hilbert space.

### 4. Lemma D.5 (``, `main.tex:979-981`) and Lemma D.10 (``, `main.tex:1161-1163`)

- **Compiled source statement** (`arXiv:2109.14213v1`, `main.tex:979-981`):
  $$\sum_{k=1}^N \left(\|z_{k-1} - z^*\|_{S_{k-1}}^2 - \|z_k - z^*\|_{S_{k-1}}^2\right) \leqslant 2 d D^2 \delta N^\alpha.$$
- **Source discrepancy**: In `main.tex:988` (and `main.tex:1170` for Lemma D.10), $\mathrm{tr}(S_{N-1})$ is bounded by $2 d \delta N^\alpha$, omitting the $\delta I$ summand in $S_{N-1} = \delta I + \mathrm{diag}(\hat{s}_{N-1})$, whose trace upper bound under $\hat{s}_{N-1,i} \leqslant 2 \delta N^\alpha$ is $d \delta + 2 d \delta N^\alpha \leqslant 3 d \delta N^\alpha$ (for $N \geqslant 1, \alpha \geqslant 0$).
- **Lean counterexample**: `Papers.arxiv_2109_14213.counterexample_lemma_aeg_3` in [`Errata.lean`](Papers/arxiv_2109_14213/Errata.lean) constructs an $11$-step deterministic AEG trajectory in dimension $d = 1$ ($\sigma = 0$, $\alpha = 0$, globally clamped $V(z) = \max(-1, \min(1, -(13/20)z))$, $L = 13/20$, $z^* = 0$, $z_0 = 1$, $D = 1$, $\delta = 1$, $\eta = 5/13 = \delta / (4L)$, $G = 2$) satisfying $\|V(u)\|_2 \leqslant G$ and $\|V(u)\|_\infty \leqslant \delta$ globally on $\mathbb{R}^1$, agreeing with $-(13/20)z$ on all visited iterates and shadow iterates, with $\|z_k - z^*\|_2 \leqslant 1 = D$ and $\hat{s}_{k,0} \leqslant 2 = 2\delta (k+1)^\alpha$ for all $0 \leqslant k < 11$, while $\sum_{k=0}^{10} (\|z_k - z^*\|_{S_k}^2 - \|z_{k+1} - z^*\|_{S_k}^2) > 2 = 2 d D^2 \delta N^\alpha$.
- **Sharp repair**: Replacing $2 d D^2 \delta N^\alpha$ by $3 d D^2 \delta N^\alpha$ (proved in [`AEG.lean`](Papers/arxiv_2109_14213/AEG.lean) and [`AEGDRD.lean`](Papers/arxiv_2109_14213/AEGDRD.lean), with the corresponding $6 \to 9$ factor in `lemma_aeg_oneside_dual_sum`) preserves the exact $16 d D^2 \delta / (\eta^2 N^{1-\alpha})$ leading constant in Theorems D.2 and D.3.
