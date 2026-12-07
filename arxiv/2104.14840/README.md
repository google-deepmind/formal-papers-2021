# A Novel Convergence Analysis for Algorithms of the Adam Family and Beyond

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, and convergence theorems
in Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, *"A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond"*, `arXiv:2104.14840v7` (Feb 24, 2022).

## Scope

- **Formalized version**: `arXiv:2104.14840v7` (Feb 24, 2022, `main.tex`).
  (Note: the arXiv record was later updated on 2025-04-04 under the title *"Unified Convergence
  Analysis for Adaptive Optimization with Moving Average Estimator"*; this formalization tracks
  the staged `v4` source verbatim.)
- **Coverage**: All formalizable definitions, assumptions, algorithms, lemmas, theorems, and
  complexity remarks in Sections 3–5 and Appendices A–J of `arXiv:2104.14840v7` are formalized on
  canonical Euclidean and probability carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory`,
  `ProbabilityTheory`, `TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`,
  `Optimization.metricProj`). Section 6 (empirical neural-network training plots) is excluded as
  non-theorem experimental evaluation.
- **Non-vacuity & errata**: Every main convergence theorem is accompanied by a concrete 2D
  intended-domain witness jointly inhabiting all hypotheses and conclusions. Discrepancies in the
  printed `arXiv:2104.14840v7` statements are documented in [Formalization Notes](#formalization-notes), each paired
  with a compiling counterexample and its repaired theorem.

## Module Structure

All declarations live in `namespace Papers.arxiv_2104_14840` and are exported via
`Papers/arxiv-2104.14840.lean`:

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Preliminaries` | Sec. 3, App. A | Definitions 1–3 ($\epsilon$-stationary, $\mu$-PL, dual-side $\mu$-PL), SEMA update, Lemma 1 (`lem:sema_mengdi`), SHB equivalence |
| `DualSidePL` | Sec. 5, App. F–G | Smooth PL quadratic growth, concave PL argmax geometry, Lemma 9 (`lem:nouiheld`), Danskin gradient identity, strongly concave argmax Lipschitz stability |
| `AdamFamily` | Sec. 4, App. B | Assumptions 1–2 (`ass:1`, `ass:2`), Table 2 adaptive scalings, Algorithm 1 (ASA, `alg:adam`), coordinate-sampling remark, Lemma 2 (`lem:3`) |
| `AdamConvergenceConst` | Sec. 4, App. C | Theorem 1 (`thm:2`): constant-schedule convergence of Algorithm 1 (gradient norm, $\epsilon$-stationarity, SEMA variance) |
| `AdamConvergence` | Sec. 4, App. D | Theorem 2 (`thm:SHB_decrease`): decreasing-schedule convergence, Section 4 erratum counterexample, 2D intended-domain witness |
| `AdamPL` | Sec. 4, App. E | Algorithm 2 (`alg:adam_PL`), Theorem 3 (`thm:min_PL`), $\widetilde{O}(1 / (\mu^2 \epsilon))$ complexity scaling, erratum counterexample, 2D witness |
| `MinMaxSteps` | Sec. 5, App. F–G | Assumption 3 (`ass:3`), Algorithm 3 (PDSM/PDAda, `alg:pdadam`), Lemmas 3–8 & 10 (`lem:005`, `lem:var_x`, `lem:03`, `lem:03_withoutSC`) |
| `MinMaxPDAda` | Sec. 5, App. F–G | Theorem 4 (`thm:PDAda`) under strong concavity and under dual-side PL, $O(1/\epsilon^4)$ complexity, errata counterexamples, 2D witnesses |
| `BilevelHypergrad` | App. H | Spectral/Neumann inverse bounds, Lemma 11 (`lem:sbo_lip_y`), hypergradient formula & $L_F$ smoothness, Lemma 12 (`lem:sbo_1`), Lemma 14 (`lem:ghadimi_h_to_g`), Neumann indexing counterexample, witness |
| `BilevelSMB` | App. H | Assumption 5 (`ass:5`), Algorithm 4 (SMB, `alg:smb`), Lemma 13 (`lem:sbo_y_recursion`), Lemma 15 (`lem:sbo_var_1`), Theorem 5 (`thm:5`), $\widetilde{O}(1/\epsilon^4)$ oracle complexity |
| `BilevelSMBWitness` | App. H | Four Appendix H errata counterexamples (sign, step size, missing $C_{fy}^2$, missing $\mathbb{E}[\delta_{y,0}]$) and 2D intended-domain witness for Theorem 5 |
| `BilevelSBMASteps` | App. I | Frobenius-norm matrix carriers, operator-norm ball projection, SBMA sequence (`eqn:sbo_proj`), Lemma 16 (`lem:sbo_var_1_proj`), projected SEMA variance recursions |
| `BilevelSBMA` | App. I | Theorem 6 (`thm:6`): projected SEMA convergence for stochastic bilevel optimization |
| `BilevelSBMAWitness` | App. I | Three Appendix I errata counterexamples (swapped Lemma 16 coefficients, $V_{t+1}$ projection radius, Theorem 6 missing $1/\epsilon^2$) and 2D witness for Theorem 6 |
| `AucFormulation` | App. J | Min-max formulation of AUC maximization (`sec:app_auc_formulation`) and concrete finite-distribution witness |

## Source & Attribution

- **Title (staged `v4` source)**: *A Novel Convergence Analysis for Algorithms of the Adam Family and Beyond* (later arXiv metadata title: *Unified Convergence Analysis for Adaptive Optimization with Moving Average Estimator*)
- **Author(s)**: Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, Tianbao Yang
- **Copyright**: Copyright © 2022–2025 Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, Tianbao Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14840 (`arXiv:2104.14840v7`, Feb 24, 2022; arXiv math.OC)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Source Notes & Errata (`arXiv:2104.14840v7`)

All references below cite compiled statements in `arXiv:2104.14840v7` (Feb 24, 2022,
`main.tex`, titled *"A Novel Convergence Analysis for Algorithms of
the Adam Family and Beyond"* by Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang). Each
item documents a discrepancy between the printed statement and the standing assumptions, paired
with a compiling Lean 4 counterexample on genuine Euclidean/probability carriers and the repaired
formalized theorem in `namespace Papers.arxiv_2104_14840`.

---

### 1. Theorem 1 (`thm:2`, Section 4, lines 573–579): Affine Variance Parameter `c` in Constant Schedule

- **Discrepancy**: Assumption 1 (`ass:1`, line 477) allows an affine variance bound
  $\mathbb{E}\|\mathcal{O}_F(\mathbf{x}) - \nabla F(\mathbf{x})\|^2 \le \sigma^2 (1 + c\|\nabla F(\mathbf{x})\|^2)$
  with $c > 0$, whereas Theorem 1 (`thm:2`, line 574) specifies $\gamma$, $\eta$, and $T$
  independently of $c$ (unlike Theorem 2, line 586, which explicitly includes $c$ in the step-size
  denominator). For large $c > 0$, the constant-schedule hypotheses independent of $c$ do not imply
  $\frac{1}{T+1}\sum_{t=0}^{T}\mathbb{E}\|\nabla F(\mathbf{x}_t)\|^2 \le \epsilon^2$.
- **Counterexample**: `Papers.arxiv_2104_14840.exists_thm1_unbounded_c_counterexample`
  (`Papers/arxiv-2104.14840/AdamConvergence.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.asa_const_convergence_grad`,
  `Papers.arxiv_2104_14840.asa_const_isEpsStationary`, and
  `Papers.arxiv_2104_14840.asa_const_convergence_var`
  (`Papers/arxiv-2104.14840/AdamConvergenceConst.lean`), which incorporate $c$ into the step-size
  condition (recovering the exact printed Theorem 1 bounds as $c \to 0^+$).

---

### 2. Theorem 3 (`thm:min_PL`, Section 4, lines 612–622): Second Stage-Length Branch `T_k`

- **Discrepancy**: Theorem 3 (line 615) writes the second branch of the inner stage length as
  $T_k = \max\{\frac{48 c_u}{\mu \gamma_k c_l}, \frac{1}{6 \mu \eta_k c_l}\}$, with $1/6$ in the
  numerator instead of the factor needed from the Appendix E telescoping bound. On the anisotropic
  noiseless quadratic $F(\mathbf{x}) = \frac{1}{2}(x_0^2 + 1000 x_1^2)$ ($\mu = 1$, $L_F = 1000$,
  $c_l = c_u = 1$, $\gamma_k = 1/100$), setting $\eta_k = \min\{\frac{\gamma_k \sqrt{c_l}}{2 L_F \sqrt{c_u^3}}, \frac{1}{\sqrt{2} L_F c_u}\} = 1 / 200000$
  and $T_k = \lceil \max\{\frac{48 c_u}{\mu \gamma_k c_l}, \frac{1}{6 \mu \eta_k c_l}\} \rceil = 33334$
  by exact equality leaves the average suboptimality gap strictly above $\epsilon_k / 2 = 1/4$.
- **Counterexample**: `Papers.arxiv_2104_14840.exists_thm3_small_Tk_counterexample`
  (`Papers/arxiv-2104.14840/AdamPL.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.asa_pl_single_stage_halving`,
  `Papers.arxiv_2104_14840.doubleLoop_pl_stage_decay`, and
  `Papers.arxiv_2104_14840.doubleLoop_pl_convergence`
  (`Papers/arxiv-2104.14840/AdamPL.lean`), using the repaired horizon bound derived from the
  Appendix E proof.

---

### 3. Lemma 5 (`lem:03_1`, Section 5, lines 742–750): Dual Step-Size Condition `η_y ≤ λ`

- **Discrepancy**: In the main-text analysis sketch, Lemma 5 (`lem:03_1`, line 743) states the
  dual step-size condition as $\eta_y \le \lambda$, whereas the full Appendix F statement Lemma 8
  (`lem:03`, line 1119) states the required condition $\eta_y \le \lambda / L_f^2$. With
  $f(\mathbf{x}, \mathbf{y}) = -\|\mathbf{y}\|^2$ ($\lambda = L_f = 2$, $\sigma = 0$), setting
  $\eta_y = 2 \le \lambda$ violates the dual tracking contraction inequality ($9 > -1$).
- **Counterexample**: `Papers.arxiv_2104_14840.exists_lem03_1_large_eta_y_counterexample`
  (`Papers/arxiv-2104.14840/MinMaxPDAda.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.integral_pdada_dual_sc_step_le`
  (`Papers/arxiv-2104.14840/MinMaxSteps.lean`), using $\eta_y \le \lambda / L_f^2$ as in Lemma 8.

---

### 4. Theorem 4 (`thm:PDAda`, Section 5, lines 691–702): Missing Initial Dual Error `E[δ_{y,0}]` in `T`

- **Discrepancy**: The iteration lower bound in Theorem 4 (line 692) omits the initial dual
  tracking error factor $\mathbb{E}[\delta_{y,0}] = \mathbb{E}\|\mathbf{y}_0 - \mathbf{y}^*(\mathbf{x}_0)\|^2$
  from the third branch $\frac{200 c_u L_f^2}{c_l \eta_y \lambda \epsilon^2}$ (and omits $1/\epsilon^2$
  from the second branch $\frac{10 c_u \mathbb{E}[\Delta_{x,0}]}{\gamma c_l}$). Choosing a
  sufficiently large initial dual error $\mathbf{y}_0$ satisfies all printed hypotheses while
  violating both conclusions of Theorem 4.
- **Counterexample**: `Papers.arxiv_2104_14840.exists_thm4_missing_delta_y0_counterexample`
  (`Papers/arxiv-2104.14840/MinMaxPDAda.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.pdada_stronglyConcave_convergence` and
  `Papers.arxiv_2104_14840.pdada_dualSidePL_convergence`
  (`Papers/arxiv-2104.14840/MinMaxPDAda.lean`).

---

### 5. Algorithm 4 (`alg:smb`, Appendix H, lines 1604, 1609) & Lemma 14 (`lem:ghadimi_h_to_g`, lines 1707–1713): Indexing of Randomized Neumann Series

- **Discrepancy**: Algorithm 4 (lines 1604, 1609) and Appendix I (`eqn:sbo_proj`, line 2055) sample
  $p$ uniformly from $\{1, \ldots, k_t\}$, which omits the $p = 0$ empty-product term $I$ from the
  Neumann series $\sum_{j=0}^{k_t - 1} (I - \frac{1}{C_{gyy}} \nabla_{yy}^2 g)^j$. For
  $\nabla_{yy}^2 g = I$ and $C_{gyy} = \lambda = 1$, every one-indexed term vanishes identically,
  leaving $\|\mathbb{E}[h_{t+1}] - (\nabla_{yy}^2 g)^{-1}\| = 1 > 0 = \frac{1}{\lambda}(1 - \lambda/C_{gyy})^{k_t}$,
  contradicting Lemma 14 (line 1709). Uniform sampling over $\{0, \ldots, k_t - 1\}$ (as in Lemma
  3.2 of Ghadimi & Wang 2018) restores the identity.
- **Counterexample**: `Papers.arxiv_2104_14840.exists_neumann_one_indexed_counterexample`
  (`Papers/arxiv-2104.14840/BilevelHypergrad.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.integral_neumannInvEst_eq_neumannPartialSum`,
  `Papers.arxiv_2104_14840.opNorm_integral_neumannInvEst_sub_inv_le`, and
  `Papers.arxiv_2104_14840.opNorm_integral_neumannInvEst_sub_inv_le_of_iIndepFun`
  (`Papers/arxiv-2104.14840/BilevelHypergrad.lean`).

---

### 6. Algorithm 4 (`alg:smb`, line 1617) & Lemma 13 (`lem:sbo_y_recursion`, lines 1694–1702): Lower-Level Update Sign and Step-Size Condition

- **Discrepancy**: For the strongly convex lower-level minimization problem $\min_{\mathbf{y} \in \mathcal{Y}} g(\mathbf{x}, \mathbf{y})$:
  1. Algorithm 4 (line 1617), Lemma 13 (line 1695), and Appendix I (`eqn:sbo_proj`, line 2052) write
     a gradient ascent step $\mathbf{y}_{t+1} = \Pi_{\mathcal{Y}}[\mathbf{y}_t + \eta_y \mathcal{O}_{gy}(\mathbf{x}_t, \mathbf{y}_t)]$
     rather than gradient descent $\Pi_{\mathcal{Y}}[\mathbf{y}_t - \eta_y \mathcal{O}_{gy}(\mathbf{x}_t, \mathbf{y}_t)]$.
  2. Lemma 13 (line 1695) writes the step-size bound as $\eta_y \le \lambda$ rather than
     $\eta_y \le \lambda / L_{gy}^2$.
- **Counterexamples**: `Papers.arxiv_2104_14840.exists_sbo_y_sign_counterexample` and
  `Papers.arxiv_2104_14840.exists_sbo_y_stepsize_counterexample`
  (`Papers/arxiv-2104.14840/BilevelSMBWitness.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.integral_sbo_y_recursion_le`
  (`Papers/arxiv-2104.14840/BilevelSMB.lean`).

---

### 7. Lemma 15 (`lem:sbo_var_1`, Appendix H, lines 1734–1745) & Theorem 5 (`thm:5`, line 1655): Omitted `C_{fy}^2` Factor in Neumann Bias Term

- **Discrepancy**: In Lemma 15 (line 1739), the Neumann truncation bias term is printed as
  $8 \gamma C_{gxy}^2 \frac{1}{\lambda^2}(1 - \frac{\lambda}{C_{gyy}})^{2 k_t}$, omitting the
  factor $C_{fy}^2$ coming from $\|\nabla_y f(\mathbf{x}_t, \mathbf{y}_t)\|^2 \le C_{fy}^2$ (and
  correspondingly inside the logarithm of the $k_t$ lower bound in Theorem 5, line 1655). When
  $C_{fy} > 1$, the printed inequality fails.
- **Counterexample**: `Papers.arxiv_2104_14840.exists_sbo_var_missing_Cfy_counterexample`
  (`Papers/arxiv-2104.14840/BilevelSMBWitness.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.integral_smb_var_step_le` and
  `Papers.arxiv_2104_14840.smb_convergence` (`Papers/arxiv-2104.14840/BilevelSMB.lean`).

---

### 8. Theorem 5 (`thm:5`, Appendix H, lines 1652–1660): Missing Initial Lower-Level Error `E[δ_{y,0}]` in `T`

- **Discrepancy**: The third branch of the iteration lower bound in Theorem 5 (line 1656) is printed
  as $\frac{320 C_0}{\eta_y \lambda \epsilon^2}$, omitting the initial lower-level tracking error
  $\mathbb{E}[\delta_{y,0}] = \mathbb{E}\|\mathbf{y}_0 - \mathbf{y}^*(\mathbf{x}_0)\|^2$. Choosing
  a sufficiently large initial error $\mathbf{y}_0$ satisfies all printed hypotheses while violating
  both conclusions of Theorem 5.
- **Counterexample**: `Papers.arxiv_2104_14840.exists_thm5_missing_delta_y0_counterexample`
  (`Papers/arxiv-2104.14840/BilevelSMBWitness.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.smb_convergence`
  (`Papers/arxiv-2104.14840/BilevelSMB.lean`).

---

### 9. Appendix I, SBMA Projection Radius (`eqn:sbo_proj`, lines 2036, 2048, 2055)

- **Discrepancy**: The SBMA projection for $V_{t+1}$ is written as $\Pi_{L_{gxy}}$ (lines 2036,
  2048) and described as projecting the largest singular/eigenvalue to $1 / L_{gxy}$ (line 2055),
  where $L_{gxy}$ is the Lipschitz constant of $\nabla_{xy}^2 g$ rather than the operator-norm
  bound $C_{gxy}$ (`ass:5_proj`, line 2021). For the smooth lower-level objective
  $g(x, y) = \frac{1}{2}\|y\|^2 + (x_0 + \arctan x_0) y_0$ on $\mathbb{R}$, the cross-Hessian
  $\nabla_{xy}^2 g(x, y) = (1 + (1 + x_0^2)^{-1}) I$ has strictly positive Lipschitz constant
  $L_{gxy} = 1 > 0$ and operator-norm bound $C_{gxy} = 2$, so $\nabla_{xy}^2 g(0, 0) = 2 I$ lies in
  the $C_{gxy}$-ball (radius $2$) but outside both the $L_{gxy}$-ball (radius $1$) and the
  $(1 / L_{gxy})$-ball (radius $1$).
- **Counterexample**: `Papers.arxiv_2104_14840.exists_sbma_proj_radius_counterexample`
  (`Papers/arxiv-2104.14840/BilevelSBMAWitness.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.sbmaSeq`
  (`Papers/arxiv-2104.14840/BilevelSBMASteps.lean`) and `Papers.arxiv_2104_14840.sbma_convergence`
  (`Papers/arxiv-2104.14840/BilevelSBMA.lean`), projecting $V_{t+1}$ onto the operator-norm ball
  of radius $C_{gxy}$.

---

### 10. Appendix I, Lemma 16 (`lem:sbo_var_1_proj`, lines 2101–2109): Cyclically Permuted Variance Coefficients

- **Discrepancy**: In the statement of Lemma 16 (lines 2105–2108), the constants
  $C_2 = \frac{6 C_{fy}^2}{\lambda^2}$, $C_3 = 6 C_{gxy}^2 C_{fy}^2$, and
  $C_4 = \frac{6 C_{gxy}^2}{\lambda^2}$ are attached respectively to
  $\|\mathbf{v}_{t+1} - \nabla_y f\|^2$, $\|V_{t+1} - \nabla_{xy}^2 g\|^2$, and
  $\|H_{t+1} - (\nabla_{yy}^2 g)^{-1}\|^2$. In the proof (lines 2141–2148), the pairing is
  $6 C_{gxy}^2 / \lambda^2$ on $\mathbf{v}_{t+1}$, $6 C_{fy}^2 / \lambda^2$ on $V_{t+1}$, and
  $6 C_{gxy}^2 C_{fy}^2$ on $H_{t+1}$. The statement's cyclic permutation fails whenever
  $C_{gxy} \neq C_{fy}$.
- **Counterexample**: `Papers.arxiv_2104_14840.exists_sbma_swapped_coeff_counterexample`
  (`Papers/arxiv-2104.14840/BilevelSBMAWitness.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.sbma_var_decomp_le` and
  `Papers.arxiv_2104_14840.sbma_var_decomp_paper_le`
  (`Papers/arxiv-2104.14840/BilevelSBMASteps.lean`).

---

### 11. Appendix I, Theorem 6 (`thm:6`, lines 2057–2088): Missing `1 / ε²` Factor in Horizon Bound

- **Discrepancy**: In Theorem 6 (line 2067), the first branch of the iteration lower bound is
  written as $T \ge 20 \Delta_F / \eta_x$, omitting the factor $1 / \epsilon^2$ (similarly, the
  second branch writes $\eta_y \tau \lambda$ with an undefined $\tau$ instead of $\eta_y \lambda \epsilon^2$,
  and includes an extra $1/T$ factor on $\mathbb{E}[\Delta_{fx,0}]$). Executing `sbmaSeq` on the
  noiseless 2D bilevel quadratic $f(\mathbf{x}, \mathbf{y}) = \frac{1}{2}\|\mathbf{x}\|^2$,
  $g(\mathbf{x}, \mathbf{y}) = \frac{1}{2}\|\mathbf{y}\|^2$ starting at
  $\mathbf{x}_0 = \mathbf{u}_0 = \frac{1}{10}\mathbf{e}_0$ ($\Delta_F = 1/200$, all five initial
  tracking errors identically zero) with $\epsilon = 1/20$, $k = 2048$, $\gamma = 10^{-12}$,
  $\eta_y = 5 \times 10^{-7}$, $\eta_x = 10^{-14}$, and $T = 10^{13} = 20 \Delta_F / \eta_x$
  satisfies all Assumption 5, oracle, step-size, $k$, and printed $T$ bounds while leaving
  $\|\nabla F(\mathbf{x}_t)\| \ge 9/100 > \epsilon$ for every $t \le T$.
- **Counterexample**: `Papers.arxiv_2104_14840.exists_sbma_thm6_missing_eps_counterexample`
  (`Papers/arxiv-2104.14840/BilevelSBMAWitness.lean`).
- **Repaired formalization**: `Papers.arxiv_2104_14840.sbma_convergence`
  (`Papers/arxiv-2104.14840/BilevelSBMA.lean`).

---

### Lean Formalization Conventions & Adjustments

The following implementation details clarify tacit conventions or constant tightenings in the
formalized Lean 4 statements relative to the `arXiv:2104.14840v7` prose:

- **Constant-schedule SEMA variance tightening (`asa_const_convergence_var`)**: Appendix C
  (`lines 931–932`) bounds `(c_l / (2 * c_u)) * ‖v_{t+1}‖^2` by
  `(1 / 2) * Δ_t + (1 / 2) * ‖∇F(x_t)‖^2`, omitting the factor of `2` from
  `‖v_{t+1}‖^2 ≤ 2 * Δ_t + 2 * ‖∇F(x_t)‖^2`. `asa_const_convergence_var` tightens the constant
  factors on `γ` (`c_l / (16 * c_u * σ^2 * c)`) and `η` (`γ √c_l / (4 L_F √(c_u^3))` and
  `1 / (2 L_F c_u)`) by `2` to establish both `≤ ε^2` (gradient) and `≤ 2 * ε^2` (variance).
- **Decreasing-schedule admissibility (`asa_decreasing_*`)**: `asa_decreasing_weighted_grad_sq_le`,
  `asa_decreasing_avg_grad_sq_le`, `asa_decreasing_avg_var_le`, and
  `asa_decreasing_convergence_of_horizon` explicitly include Assumption 2 (`IsStochasticAdaptiveBound`)
  and `γ₀ ≤ √(c_l / c_u)` (ensuring `γ_t ≤ 1` and `η_t ≤ c_l / (2 L_F c_u^2)` for Lemma 2), and
  handle the Appendix D (`line 943`) `γ_t` vs `γ_{t+1}` index shift via
  `integral_asa_sema_step_le_sharp`.
- **WLOG `μ ≤ 1` in Double-Loop PL (`doubleLoop_pl_convergence`)**: `asa_pl_single_stage_halving`,
  `asa_pl_single_stage_halving_prod`, `doubleLoop_pl_stage_decay`, and `doubleLoop_pl_convergence`
  explicitly assume `hμ_le : μ ≤ 1` (Appendix E, `line 1014`). General `μ > 0` versions without
  `μ ≤ 1` are provided via `isPolyakLojasiewicz_min_one`,
  `asa_pl_single_stage_halving_general_mu`, and `doubleLoop_pl_convergence_general_mu` using
  `min μ 1`.
- **Algorithm 1 & 2 output velocity `v_{τ+1}`**: Algorithm 1 (`alg:adam`, `line 537`) returns
  `(x_τ, v_τ)` and Algorithm 2 (`alg:adam_PL`, `line 604`) omits `v_{k+1}` from the stage output;
  the formalization pairs `x_τ` with `v_{τ+1}` (`doubleLoopState`,
  `asa_pl_single_stage_halving_prod`) so the output velocity matches
  `Δ_τ = ‖v_{τ+1} - ∇F(x_τ)‖^2`.
- **Primal tracking error `Δ_{x,t}` in Theorem 4 (`thm:PDAda`)**: Theorem 4 defines
  `Δ_{x,t} = ‖v_{t+1} - ∇_x f(x_t, y_t)‖^2` in Section 5 (`line 687`), whereas the Appendix F/G
  proofs (`lem:005`, `lem:var_x`, `thm:PDAda`) track `‖v_{t+1} - ∇_x f(x_t, y*(x_t))‖^2`; the
  formalization follows the Appendix F/G definition.
- **Assumption 2 (`ass:2`), Table 2 (`tab:2`), and Lemma 2 (`lem:3`) conventions**: Assumption 2
  writes `0 < c_l < c_u` and `c_l ≤ ‖s_{t,i}‖ ≤ c_u`; the formalization uses `0 < c_l ≤ c_u`
  (covering SHB `c_l = c_u = 1` and AdaBound `c_l ≤ c_u`) and un-normed coordinate bounds
  `c_l ≤ s_{t,i} ≤ c_u` (required by Lemma 2, which also tacitly assumes `0 ≤ η_t`). Table 2
  (`lines 498–506`) writes AdaBound's clipped second moment at `u_t` instead of `u_{t+1}`
  (formalized at `t + 1`) and tacitly assumes initial bounds (`0 ≤ u_0, u'_0 ≤ G^2`, `‖v_0‖ ≤ G`),
  `0 ≤ β'_t ≤ 1`, `0 ≤ G`, and `0 < G_0`.
- **Bilevel hypergradient smoothness constant (`bilevelLF`)**: Appendix H (`line 1744`,
  `lines 1777–1789`) writes `L_F := C_0 (1 + L_y^2)` without the square root because `‖e_t‖` is
  bounded by a squared difference; `bilevelLF` takes the square root `√(bilevelC0 ... * (1 + L_y^2))`.
