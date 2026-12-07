# `arXiv:2111.00344` — Convergence and Semi-convergence of a Class of Constrained Block Iterative Methods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Mahdi Mirzapour, Andrzej Cegielski, Tommy Elfving, *Convergence and Semi-convergence of a Class of Constrained Block Iterative Methods*, `Final-black.tex` (`arXiv:2111.00344`).

Every discrepancy below is a repairable gap or typo in the compiled source text: each entry has both a concrete counterexample/witness theorem and a sharp amended theorem proved under standard Lean axioms inside `Papers/arxiv_2111_00344/`.

1. **Almost cyclic control condition (`Final-black.tex:728`, `arXiv:2111.00344`)**
   - *Source statement*: A sequence $\{i_k\}_{k=0}^\infty \subseteq I = \{1, \dots, p\}$ is called an almost cyclic control if there exists $s \ge p$ such that $\{i_{k+1}, \dots, i_{k+s}\} \subseteq I$ for all $k \ge 0$.
   - *Discrepancy*: Because $i_k \in I$ already holds, the inclusion $\subseteq I$ imposes no window-coverage requirement; the constant sequence $i_k \equiv 1$ satisfies the literal definition and all remaining hypotheses of Theorem 2.1 (`t-1`, `Final-black.tex:732-738`) and Theorem 2.3 (`t-2`, `Final-black.tex:814-820`) while keeping $x^k = x^0 \notin \Omega$ stationary.
   - *Counterexample*: `Papers.arxiv_2111_00344.exists_not_tendsto_of_isAlmostCyclicControlLiteral` (`BlockSFPConvergence.lean`).
   - *Repair*: Replace $\subseteq I$ by $= I$ (`Papers.arxiv_2111_00344.IsAlmostCyclicControl`), under which both weak convergence (`Papers.arxiv_2111_00344.blockSFPSeq_tendsto_toWeakSpace_of_isAlmostCyclicControl`) and polyhedral linear convergence (`Papers.arxiv_2111_00344.blockSFPSeq_linear_convergence`) hold.

2. **Remark on `C = ran(Aᵀ)` pseudo-inverse solution (`Final-black.tex:296-297`, `arXiv:2111.00344`)**
   - *Source statement*: "with $C$ the rangespace of $A^T$ the unique fixed point of $U$ is the pseudo-inverse solution."
   - *Discrepancy*: For a general symmetric positive definite weight $M \neq I$ and inconsistent right-hand side $b \notin \mathrm{ran}(A)$, the unique fixed point of $U$ on $C = \mathrm{ran}(A^T)$ is the $M$-weighted minimum-norm least-squares solution $(M^{1/2} A)^+(M^{1/2} b)$, which differs from the unweighted Moore–Penrose solution $A^+ b$ (for example, $M = \mathrm{diag}(1, 3)$, $A = [1; 1]$, $b = (0, 2)^T$ gives $3/2 \neq 1 = A^+ b$).
   - *Witness*: `Papers.arxiv_2111_00344.exists_unique_fixedPoint_psirtOp_ne_moorePenrose` (`PSIRTAndPBIM.lean`).
   - *Repair*: `Papers.arxiv_2111_00344.unique_fixedPoint_psirtOp_of_eq_range_transpose` establishes $(M^{1/2} A)^+(M^{1/2} b)$ in general, while `Papers.arxiv_2111_00344.unique_fixedPoint_psirtOp_eq_moorePenrose_of_one` ($M = I$) and `Papers.arxiv_2111_00344.unique_fixedPoint_psirtOp_eq_moorePenrose_of_consistent` ($b \in \mathrm{ran}(A)$) recover $A^+ b$.

3. **Error-propagation matrix norm identity `q1-form` (`Final-black.tex:1089`, `arXiv:2111.00344`)**
   - *Source statement*: $\|Q_k\| = 1 - \theta_k \underline{\sigma}^2$ assuming $\alpha = \underline{\sigma}^2$.
   - *Discrepancy*: (a) If $\theta_k > 2 / (\|\hat{A}_{[k]}\|^2 + 2\underline{\sigma}^2)$ — which occurs already for $\theta_k = 1 / \|\hat{A}_{[k]}\|^2$ when $A = M = I_1$ and $\underline{\sigma} = 1$ — the most negative eigenvalue gives $\|Q_k\| = 1 > 0 = 1 - \theta_k \underline{\sigma}^2$. (b) When $\ker A_{[k]} = \{0\}$ (injective $A_{[k]}$), even for admissible $\theta_k$ one has strict inequality $\|Q_k\| < 1 - \theta_k \underline{\sigma}^2$ (e.g., $A = M = I_1$, $\theta_k = 1/2$ yields $\|Q_k\| = 0 < 1/2$).
   - *Counterexamples*: `Papers.arxiv_2111_00344.exists_opNorm_errMatrixQ_gt` and `Papers.arxiv_2111_00344.not_opNorm_errMatrixQ_eq_of_injective` (`NoiseErrorBounds.lean`).
   - *Repair*: `Papers.arxiv_2111_00344.opNorm_errMatrixQ_le` proves $\|Q_k\| \le 1 - \theta_k \underline{\sigma}^2$ for $0 \le \theta_k \le 2 / (\|\hat{A}_{[k]}\|^2 + 2\underline{\sigma}^2)$, with equality when $\ker A_{[k]} \neq \{0\}$ (`Papers.arxiv_2111_00344.opNorm_errMatrixQ_eq_of_ker_ne_bot`) and strict inequality when $A_{[k]}$ is injective (`Papers.arxiv_2111_00344.opNorm_errMatrixQ_lt_of_injective`).

4. **Theorem 3.1 (`upper:bound:block`, `Final-black.tex:974-990`, `arXiv:2111.00344`)**
   - *Source statement*: Assumes $\alpha = \underline{\sigma}^2$ without explicitly stating $k \ge 1$, equal initialization $x^0 = \bar{x}^0$ (used in the proof at `Final-black.tex:1048`), or the step-size bound $0 < \theta_j \le 2 / (\|\hat{A}_{[j]}\|^2 + 2\underline{\sigma}^2)$.
   - *Discrepancy*: Without the sharp step-size bound, even $\theta_j = 1 / \|\hat{A}_{[j]}\|^2$ violates the inequality at $k = 2$ ($\|x^2 - \bar{x}^2\| = 2 > 1$); without $x^0 = \bar{x}^0$, the RHS is $0$ while $\|x^1 - \bar{x}^1\| = 1/2 > 0$.
   - *Counterexamples*: `Papers.arxiv_2111_00344.exists_noiseError_upperBound_literal_counterexample` and `Papers.arxiv_2111_00344.exists_noiseError_upperBound_ne_x0_counterexample` (`NoiseErrorBounds.lean`).
   - *Repair*: `Papers.arxiv_2111_00344.noiseError_upperBound_repaired` (arbitrary shared control sequence) and `Papers.arxiv_2111_00344.noiseError_upperBound_cyclic` (cyclic control).

5. **Remark on `UpperNew` $O(\sqrt{k})$ bound (`Final-black.tex:1155, 1158`, `arXiv:2111.00344`)**
   - *Source statement*: States $\Psi^k(\underline{\sigma}, \underline{\eta}_{k-1}) \le \sqrt{\underline{\eta}_{k-1}}\sqrt{k}$ provided $\underline{\sigma} \le 1 / \underline{\eta}_{k-1}$.
   - *Discrepancy*: Substituting $x = \sqrt{\underline{\eta}_{k-1}}\,\underline{\sigma}$ into $(1 - (1 - x^2)^k)/x \le \sqrt{k}$ ($x \in (0, 1]$) requires $\underline{\sigma} \le 1 / \sqrt{\underline{\eta}_{k-1}}$, not $1 / \underline{\eta}_{k-1}$. For $\underline{\eta}_{k-1} = 1/2$, $\underline{\sigma} = 3/2$, $k = 1$, one has $\underline{\sigma} \le 1/\underline{\eta}_{k-1}$ yet $\Psi^1(3/2, 1/2) = 3/4 > 1/\sqrt{2} = \sqrt{\underline{\eta}_{k-1}}\sqrt{1}$.
   - *Counterexample*: `Papers.arxiv_2111_00344.exists_upperNew_literal_counterexample` (`NoiseErrorBounds.lean`).
   - *Repair*: `Papers.arxiv_2111_00344.psiFn_le_sqrt_mul_sqrt_nat` and `Papers.arxiv_2111_00344.noiseError_upperNew_repaired` under $\underline{\sigma} \le 1 / \sqrt{\underline{\eta}_{k-1}}$ (which follows from the repaired step-size bound).

6. **Theorem 3.2 (`thm:dec:relax`, `Final-black.tex:1175-1188, 1197`, `arXiv:2111.00344`)**
   - *Source statement*: Assumes decreasing $\theta_k$ satisfying $0 < \theta_k \le 1 / \|M_t^{1/2} A_t\|^2$ (`lambda:less:sigma`), omitting $k \ge 2$, $x^0 = \bar{x}^0$, and $\bar{\theta}_j \in [\theta_{k-1}, \theta_0]$ (used at `Final-black.tex:1193` for $\gamma_{k-1} \le \theta_0 - \theta_{k-1}$); `Final-black.tex:1197` also writes $\Psi^k(\sigma, \theta_k)$ for $\Psi^k(\sigma, \theta_{k-1})$.
   - *Discrepancy*: The bound `lambda:less:sigma` is too weak when $\|\hat{A}_t\|^2 < 2\underline{\sigma}^2$ (violated at $k = 2$ with $\theta = \bar{\theta} = 1$), and even under repaired step sizes, omitting $\bar{\theta}_j \in [\theta_{k-1}, \theta_0]$ violates the bound (e.g. $\theta = 1/5$, $\bar{\theta} = 2/5$, $\delta b = 0$).
   - *Counterexamples*: `Papers.arxiv_2111_00344.exists_decreasingRelax_literal_counterexample_step` and `Papers.arxiv_2111_00344.exists_decreasingRelax_literal_counterexample_barTheta` (`NoiseErrorBounds.lean`).
   - *Repair*: `Papers.arxiv_2111_00344.noiseError_decreasingRelax_repaired` (`NoiseErrorBounds.lean`).

7. **Section 4 `Γ`-rule gradient norm, indexing, antitonicity, and Lemma 4.1 (Descending Lemma, `Final-black.tex:1309, 1364, 1376, 1398, 1422`, `arXiv:2111.00344`)**
   - *Source statements*: (a) `Final-black.tex:1309` writes $\|A_t M_t b^t\|$ instead of $\|A_t^T M_t b^t\|$. (b) `Final-black.tex:1364` solves for $\theta_{k-1}$ using $\mathcal{Z}_{k,r}$, whereas `Gamma2bar` (`Final-black.tex:1376`) assigns that expression to $\theta_k$ and states `Gamma_upper` (`Final-black.tex:1398`) assuming $\theta_k \le \theta_0$. (c) Lemma 4.1 (Descending Lemma, `Final-black.tex:1422`) claims $0 < \theta_{k+1} < \theta_k$ for all $r \in (1, 2]$ and $k \ge 2$ without requiring $\beta_{\delta b} > 0$, and its proof (`Final-black.tex:1432`) differentiates $\mathcal{Z}_{k,r}$ with respect to $\zeta_k$ holding the discrete exponent $k$ fixed.
   - *Discrepancies*: (a) $A_t M_t b^t$ is dimensionally incompatible for non-square $A_t$; the actual gradient at $x^0 = 0$ is $A_t^T M_t b^t$. (b) For $k \ge 2$ and $\beta_{\delta b} > 0$, $\theta_k \le \theta_0$ holds if and only if $\sqrt{2} \le \mathcal{Z}_{k,r}^2$, which fails at $k = 2, r = 3/2$ (`Papers.arxiv_2111_00344.exists_gammaRule_gt_init`); consequently the unshifted `Gamma2bar` schedule is not globally antitone at $r = 3/2$ and fails the `Gamma_upper` RHS bound at $k = 2, r = 3/2$ (`Papers.arxiv_2111_00344.exists_decreasingRelax_rhs_gt_gammaUpper_unshifted_two`). (c) When $\beta_{\delta b} = 0$, the `Γ`-rule is constant ($\theta_k = \theta_0$ per `Final-black.tex:1391`) and therefore not strictly descending (`Papers.arxiv_2111_00344.not_gammaRule_strictAnti_of_betaDeltaB_zero`).
   - *Repairs*: `Papers.arxiv_2111_00344.regGradStep_zero_norm_le` proves $\|u_t(0, b^t)\| \le \overline{\sigma}\beta_b$; `Papers.arxiv_2111_00344.gammaRule_le_init_iff`, `Papers.arxiv_2111_00344.antitone_gammaRule_iff`, and `Papers.arxiv_2111_00344.antitone_gammaRule_two` characterize antitonicity; `Papers.arxiv_2111_00344.noiseError_gammaRule_upper_shifted` ($k \ge 2$) and `Papers.arxiv_2111_00344.noiseError_gammaRule_upper` ($k \ge 3$) prove `Gamma_upper`; and `Papers.arxiv_2111_00344.gammaRule_strictAnti` proves strict decrease for $k \ge 2$ under $\beta_{\delta b} > 0, \beta_b > 0, \overline{\sigma} > 0, r \ge 1$ using the discrete monotonicity `Papers.arxiv_2111_00344.elfvingZeta_pow_strictMono`.

## Source & Attribution

- **Title**: *Convergence and Semi-convergence of a Class of Constrained Block Iterative Methods*
- **Author(s)**: Mahdi Mirzapour, Andrzej Cegielski, Tommy Elfving
- **Copyright**: Copyright © 2021 Mahdi Mirzapour, Andrzej Cegielski, Tommy Elfving (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00344 (`arXiv:2111.00344v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes all mathematical definitions, propositions, lemmas, theorems, corollaries, and remarks in Sections 1–4 of `Final-black.tex` (`arXiv:2111.00344`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with all declarations placed in `namespace Papers.arxiv_2111_00344` and exported via `Papers/arxiv_2111_00344.lean`.

- **Section 5 (`Numerical Results`) and Section 6 (`Conclusion`)**: Section 5 reports empirical MATLAB (AIR tools `paralleltomo`) tomographic reconstruction experiments, parameter tables, and error plots (`Figures 1–9`, `Tables 1–3`) rather than mathematical theorems; these empirical plots and Section 6 summary prose are not mathematical claims to prove.
- **Source discrepancies**: Seven minor mathematical gaps/typos in the preprint (almost cyclic control `\subseteq I` vs `= I`, `q1-form`, Theorems 3.1 and 3.2 hypotheses, `UpperNew` threshold, Section 4 `Γ`-rule indexing/boundary assumptions, and the weighted Moore–Penrose remark) are formalized with both concrete counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2111_00344/Defs.lean` | Core definitions (`IsCutter`, `IsLinearlyRegularOp`, `IsLinearlyRegularFamily`, `cyclicControl`, `IsAlmostCyclicControl`, `landweberOp`, `linLandweberOp`, `precondLandweberOp`, `blockSFPOp`, `blockSFPSeq`, `weightedLeastSquaresObj`, `constrainedLSOptSet`, `psirtOp`, `psirtSeq`, `pbimStep`, `pbimSeq`, `regGradStep`, `thetaParam`, `pbimRegStep`, `pbimRegSeq`, `errMatrixQ`, `sigmaMin`, `sigmaMax`, `deltaHat`, `betaWeighted`, `gammaMax`, `etaMin`, `etaMax`, `uHatMax`, `psiFn`, `elfvingPoly`, `elfvingZeta`, `psi1Rule`, `psi2Rule`, `psi3Rule`, `gammaB`, `gammaZ`, `gammaRule`, `psi1Upper`, `psi2Upper`, `psi3Upper`, `gammaUpper`). |
| `Papers/arxiv_2111_00344/CuttersAndAveraging.lean` | Cutter/SQNE/weak-regularity/averaged calculus, Landweber and preconditioned Landweber operators (`P_C ∘ T̂_λ` `2/(4-λ)`-averaging Proposition 2.4 and weak convergence), infinite-dimensional Hilbert Hoffman error bound, and uniform polyhedral block-SFP linear regularity. |
| `Papers/arxiv_2111_00344/BlockSFPConvergence.lean` | Weak convergence of block-SFP under almost cyclic control (Theorem 2.1, `t-1`), literal `\subseteq I` control counterexample, cyclic CQ specialization (Corollary 2.2, `e-xk-CQ`), and polyhedral R-linear convergence (Theorem 2.3, `t-2`). |
| `Papers/arxiv_2111_00344/PSIRTAndPBIM.lean` | P-SIRT and P-BIM fixed-point characterizations (Eq. (1.4) `fixP`, Eqs. 420–438), Theorem 1.1 (`Theorem:1`), Remark on injectivity / compactness / Moore–Penrose solutions, and Theorem 1.2 (`main:thm`) norm and polyhedral linear convergence (covering both consistent and inconsistent blocks). |
| `Papers/arxiv_2111_00344/NoiseErrorBounds.lean` | Spectral bound for `Q_k` (`q1-form`), Theorem 3.1 (`upper:bound:block`), general-control and positive-regularization contraction remarks, `UpperNew` `O(√k)` bound, Elfving polynomial `g_{k-1}` root analysis (`max:Psi`), Theorem 3.2 (`thm:dec:relax`), and counterexamples to literal source gaps. |
| `Papers/arxiv_2111_00344/RelaxationRules.lean` | Monotonicity and boundary behavior of `Ψ₁`, `Ψ₂`, `Ψ₃`, and `Γ`, block-weighted norm bounds, `Γ`-rule quadratic design identity, conditional `Gamma_upper` bounds, upper-bound hierarchy (`upper:property`), and Lemma 4.1 (Descending Lemma). |

## Paper-to-Lean Correspondence

| Paper Item (`Final-black.tex`) | Primary Lean Declarations (`Papers.arxiv_2111_00344.*`) |
|---|---|
| Eq. (1.4) (`fixP`, L263) | `fixedPoints_psirtOp_eq_constrainedLSOptSet`, `psirtOp_eq_nearestPointProj_comp_landweber` |
| Theorem 1.1 (`Theorem:1`, L270–284) | `psirtSeq_tendsto`, `psirtSeq_tendsto_of_mem_Ioo` |
| Remark (L292–298) | `existsUnique_fixedPoint_psirtOp_of_injective`, `nonempty_fixedPoints_psirtOp_of_isCompact`, `unique_fixedPoint_psirtOp_of_eq_range_transpose`, `unique_fixedPoint_psirtOp_eq_moorePenrose_of_one`, `unique_fixedPoint_psirtOp_eq_moorePenrose_of_consistent`, `exists_unique_fixedPoint_psirtOp_ne_moorePenrose` |
| Block Fixed Points (L420–438) | `fixedPoints_pbimStep_eq`, `iInter_fixedPoints_pbimStep_eq_iInter_constrainedLSOptSet`, `iInter_fixedPoints_pbimStep_eq_iInter_blocks` |
| Theorem 1.2 (`main:thm`, L443–449, L793–795) | `pbimSeq_tendsto`, `pbimSeq_linear_convergence`, `pbimSeq_eq_blockSFPSeq`, `pbimSeq_tendsto_of_consistent` |
| Theorem 2.1 (`t-1`, L732–738) & control (L728) | `blockSFPSeq_tendsto_toWeakSpace_of_isAlmostCyclicControl`, `exists_not_tendsto_of_isAlmostCyclicControlLiteral` |
| Corollary 2.2 (`e-xk-CQ`, L775–784) | `blockSFPSeq_cq_tendsto_toWeakSpace` |
| Theorem 2.3 (`t-2`, L814–820) | `blockSFPSeq_linear_convergence`, `exists_linearlyRegularFamily_hilbert_polyhedral_inter`, `exists_uniform_isLinearlyRegularOp_blockSFPOp` |
| Proposition 2.4 (`P_C T̂_λ`, L880–897) | `isAveraged_nearestPointProj_comp_krasnoselskiiAvg_precond`, `tendsto_toWeakSpace_iterate_proj_comp_precond`, `fixedPoints_precondLandweberOp` |
| `q1-form` (L1089) | `opNorm_errMatrixQ_le`, `opNorm_errMatrixQ_eq_of_ker_ne_bot`, `opNorm_errMatrixQ_lt_of_injective`, `not_opNorm_errMatrixQ_eq_of_injective`, `exists_opNorm_errMatrixQ_gt` |
| Theorem 3.1 (`upper:bound:block`, L974–990) | `noiseError_upperBound_repaired`, `noiseError_upperBound_cyclic`, `exists_noiseError_upperBound_literal_counterexample`, `exists_noiseError_upperBound_ne_x0_counterexample` |
| Remarks (L1120–1162, `UpperNew`) | `noiseError_upperBound_repaired`, `lipschitzWith_pbimRegStep`, `pbimRegSeq_contraction_convergence`, `noiseError_upperBound_eq_theta`, `psiFn_le_sqrt_mul_sqrt_nat`, `noiseError_upperNew_repaired`, `exists_upperNew_literal_counterexample` |
| Elfving polynomial & `max:Psi` (L1170–1174, L1195–1199) | `existsUnique_elfvingZeta`, `elfvingZeta_strictMono`, `elfvingZeta_pow_strictMono`, `tendsto_elfvingZeta_one`, `psiFn_le_elfving_max`, `exists_psiFn_eq_elfving_max` |
| Theorem 3.2 (`thm:dec:relax`, L1175–1188) | `noiseError_decreasingRelax_repaired`, `exists_decreasingRelax_literal_counterexample_step`, `exists_decreasingRelax_literal_counterexample_barTheta` |
| `Ψ₁`, `Ψ₂`, `Ψ₃` rules (L1238–1260) | `psi1Rule_strictAnti`, `psi2Rule_strictAnti`, `psi3Rule_strictAnti`, `psi1Rule_pos`, `psi2Rule_pos`, `psi3Rule_pos` |
| `Γ`-rule & `Gamma_upper` (L1295–1402) | `deltaHat_le_sigmaMax_mul_betaWeighted`, `regGradStep_zero_norm_le`, `gammaRule_satisfies_design_eq`, `gammaRule_le_init_iff`, `noiseError_gammaRule_upper_shifted`, `noiseError_gammaRule_upper`, `exists_gammaRule_gt_init` |
| `upper:property` (L1414–1418) | `gammaUpper_le_psi3Upper`, `psi2Upper_le_psi1Upper` |
| Lemma 4.1 (Descending Lemma, L1422–1462) | `gammaZ_strictMono`, `gammaRule_strictAnti`, `gammaRule_const_of_betaDeltaB_eq_zero`, `not_gammaRule_strictAnti_of_betaDeltaB_zero` |
