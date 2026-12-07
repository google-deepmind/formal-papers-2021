# Generalized Opinion Dynamics Model for Social Trust Networks in Opinion Maximization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Changxiang He, Jiayuan Zeng, Shuting Liu, Guang Zhang, Xiaofei Qin, Xuedian Zhang, and Lele Liu, *Generalized Opinion Dynamics Model for Social Trust Networks in Opinion Maximization* (`arXiv:2103.05835v1`, 2021-03-09; `icme2021template.tex`).

## Scope & Namespace

- **Mathematical scope**: Every mathematical definition, proposition, theorem, and algorithm in Sections 1–4 of `icme2021template.tex` (`arXiv:2103.05835v1`) is formalized with zero `sorry`s. Section 5 (*Experiments*, `icme2021template.tex:479-712`) presents empirical evaluations on four datasets (Alpha, OTC, WikiElec, WikiRfa) and contains no mathematical theorem statements.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2103_05835` across the four concrete modules in [`Papers/arxiv_2103_05835/`](Papers/arxiv_2103_05835/).
- **Formalization notes**: Formula, notation, and domain discrepancies in the compiled source TeX (`icme2021template.tex`) are documented with formal Lean witness theorems in `## Formalization Notes`.

## Module Overview

1. **[`Model.lean`](Papers/arxiv_2103_05835/Model.lean)** (Section 2):
   - Strict row diagonal dominance (`Matrix.IsStrictlyRowDiagDominant`) and nonsingularity (`strictlyRowDiagDominant_det_ne_zero`, `strictlyRowDiagDominant_isUnit`).
   - Social trust signed directed graphs (`trustDigraph`), signed degree matrix $D$, signed Laplacian $L = D - A$, and the GODM system matrix $\Lambda + (I - \Lambda)L$ (`godmMatrix`), proved strictly row diagonally dominant and invertible for all $0 < \alpha_i \le 1$ (`godmMatrix_isStrictlyRowDiagDominant`, `godmMatrix_isUnit`).
   - Consensus cost function $c(z_i)$ (`godmCost`), characterization of Nash equilibria (`isNashEquilibrium_iff_eq_godmEqOpinion`, `existsUnique_isNashEquilibrium_godmCost`), closed-form equilibrium $z^* = (\Lambda + (I - \Lambda)L)^{-1}\Lambda s$ (`godmEqOpinion`), bounds $z^*_i \in [-1, 1]$ (`godmEqOpinion_mem_Icc`), Friedkin–Johnsen specialization (`godmEqOpinion_friedkinJohnsen`), and signed OMSTN $\alpha_i = 1/2$ specialization (`godmEqOpinion_half_eq_frac_filter`, `godmEqOpinion_half_eq_one_add_signedLaplacian_inv`).
   - PageRank (`rawPageRank`, `normPageRank`), predecessor mean evaluation (`meanEval`), linear and ReLU confidence indices (`linearConfidence`, `linearConfidence_one`, `linearConfidence_zero`, `reluConfidence`), positive intended-domain and boundary discrepancy witnesses (`godm_positive_relu_confidence_witness`, `godmMatrix_discrepancy1_relu_zero_witness`, `linearConfidence_discrepancy_q_swap_witness`), overall opinion $p(z^*)$ (`overallOpinion`), contribution index $g = \mathbf{1}^{\mathrm{T}}(\Lambda + (I - \Lambda)L)^{-1}\Lambda$ (`contribIndex`, `overallOpinion_add_eq_add_dotProduct`), and internal opinion modification feasibility (`IsInternalOpinionFeasible`).

2. **[`GreedyMaximization.lean`](Papers/arxiv_2103_05835/GreedyMaximization.lean)** (Section 3):
   - Signed opinion capacity $u_i = 1 - \operatorname{sgn}(g_i)s_i$ (`signedOpinionCap`) and feasible modification nonemptiness (`exists_isInternalOpinionFeasible_iff`).
   - Algorithm 1 greedy fractional-knapsack opinion modification (`greedyOpinionMod`), threshold complementary slackness (`exists_threshold_greedyOpinionMod`), and global optimality (`contribIndex_dotProduct_le_greedyOpinionMod`, `overallOpinion_add_le_greedyOpinionMod`, `sum_isNashEquilibrium_le_greedyOpinionMod`).
   - Negative-network opinion minimization equivalence (`greedyOpinionMod_neg_le_overallOpinion_add`), the signed exchange inequality (`greedyOpinionMod_exchange_ineq`), and the signed negative-contribution witness (`neg_contribIndex_signed_network_witness`).

3. **[`ADMMFormulation.lean`](Papers/arxiv_2103_05835/ADMMFormulation.lean)** (Section 4.2–4.3):
   - Box-constrained $\ell_1$-penalized reformulation (`opinionBoxLower`, `opinionBoxUpper`, `boxLinearObj`, `l1RegObj`) with properness, epigraphical convexity, and lower semicontinuity.
   - Threshold duality connecting the budgeted problem to the $\ell_1$-penalized problem (`isMinOn_boxLinearObj_add_l1RegObj_of_threshold`, `overallOpinion_le_of_isMinOn_boxLinearObj_add_l1RegObj`).
   - Closed-form $x$-, $z$-, and $u$-updates (`admmXStep`, `admmZStep`, `admmUStep`), variational characterizations (`isAdmmZMin_boxLinearObj_iff_eq_admmXStep`, `isAdmmXMin_l1RegObj_iff_eq_admmZStep`), proximal-operator identifications (`proximalMap_l1RegObj_eq_admmZStep`, `proximalMap_boxLinearObj_eq_admmXStep`), and exact equivalence between the ADMM shadow sequence $x^{k+1} + u^k$ and Douglas–Rachford splitting (`admmShadow_succ_eq_drsStep`).

4. **[`ADMMConvergence.lean`](Papers/arxiv_2103_05835/ADMMConvergence.lean)** (Section 4.3 & Sections 2–4 synthesis):
   - Existence of Douglas–Rachford fixed points and ADMM saddle points for all $s \in [-1, 1]^V$, $\lambda \ge 0$, and $\rho > 0$ (`isAdmmSaddlePoint_of_isFixedPt_drsStep`, `exists_isFixedPt_drsStep_godmADMM`, `exists_isAdmmSaddlePoint_godmADMM`).
   - Full-sequence strong convergence (`Tendsto`) of $(x^k, z^k, u^k)$ to a global minimizer and saddle point (`tendsto_godmADMM`), ergodic $O(1/N)$ convergence rates (`exact_admm_ergodic_rate_godm`), constructive trajectory existence (`godmADMMState`, `exists_godmADMM_traj`), end-to-end equivalence across Sections 2–4 (`godm_greedy_admm_equivalence_and_convergence`), and the joint-hypothesis non-vacuity witness (`godm_admm_nonvacuity_witness`).

## Formalization Notes

The notes below record minor formula, notation, and hypothesis discrepancies identified in the compiled LaTeX source (`icme2021template.tex`, `arXiv:2103.05835v1`, 2021-03-09) during formalization, together with their amended formulations and formal Lean witness theorems in `namespace Papers.arxiv_2103_05835`.

### 1. Confidence Index Domain for Invertibility (`icme2021template.tex:217-231, 306-309`)

- **Compiled source**: Theorem 2.1 (lines 217–221) states that $\Lambda + (I - \Lambda)L$ is invertible for any confidence vector $\alpha$, while its proof (line 230) assumes $0 < \alpha_i < 1$. Later, lines 306–309 define $\alpha_i = \operatorname{ReLU}(q m(i) + (1 - q)r(i)) \in [0, 1]$, which allows $\alpha_i = 0$ (and $\alpha_i = 1$).
- **Note**:
  - When $\alpha_i = 1$ for all $i$, $\Lambda + (I - \Lambda)L = I$, which remains strictly row diagonally dominant and invertible; hence the natural invertibility hypothesis is $0 < \alpha_i \le 1$ (`hα : ∀ i, 0 < α i ∧ α i ≤ 1`).
  - When $\alpha_i = 0$ for all $i$, $\Lambda + (I - \Lambda)L = L$ is the signed Laplacian. For a signed Laplacian $L = D - A$, the $i$-th row sum equals $2\sum_{j : A_{ij} < 0} |A_{ij}|$ (non-zero whenever negative outgoing edges exist), and general signed Laplacians need not be singular; however, $L$ is singular on unsigned or structurally balanced networks. In particular, on the two-node mutually distrusting network $A_{01} = A_{10} = -1$, PageRank gives $r = (1, 1)$ and mean evaluation gives $m = (-1, -1)$, so Eq. (2.5) with $q = 1/2$ yields $\alpha = (0, 0)$ and $L = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ (whose row sums are $2$, and which is singular due to structural balance / identical rows), giving $\det(\Lambda + (I - \Lambda)L) = 0$. Similarly, outside $(0, 1]$, $\alpha = (2, 2)$ on $A_{01} = A_{10} = 1$ yields $\det(\Lambda + (I - \Lambda)L) = 0$.
- **Formalization & witnesses**:
  - `godmMatrix_isStrictlyRowDiagDominant` and `godmMatrix_isUnit` in [`Model.lean`](Papers/arxiv_2103_05835/Model.lean) formalize Theorem 2.1 under the exact sharp hypothesis `∀ i, 0 < α i ∧ α i ≤ 1`.
  - `godmMatrix_discrepancy1_relu_zero_witness` and `godmMatrix_discrepancy1_alpha_two_witness` in [`Model.lean`](Papers/arxiv_2103_05835/Model.lean) verify the two singular boundary instances above.

### 2. Upper Box Bound Sign in the Reformulated Problem (`icme2021template.tex:444`)

- **Compiled source**: Line 444 states the box constraints $a \le x \le b$ with $a_i = -1 - s_i$ and $b_i = -1 + s_i$, alongside $l(x) = -\mathbf{1}^{\mathrm{T}}(\Lambda + (I - \Lambda)L)^{-1}\Lambda$ (omitting the right-hand factor $x$ in $l(x)$).
- **Note**: From the original box constraint $-1 \le s_i + \Delta s_i \le 1$ (line 435), subtracting $s_i$ gives $-1 - s_i \le \Delta s_i \le 1 - s_i$. With the printed $b_i = -1 + s_i$, whenever $s_i < 0$ (for example $s_0 = -1/2 \in [-1, 1]$), one has $b_0 = -3/2 < -1/2 = a_0$, so the feasible interval $[a_0, b_0]$ is empty.
- **Formalization & witness**:
  - `opinionBoxLower s i = -1 - s i`, `opinionBoxUpper s i = 1 - s i`, and `boxLinearObj g s` in [`ADMMFormulation.lean`](Papers/arxiv_2103_05835/ADMMFormulation.lean) use $b_i = 1 - s_i$ and $l(x) = -g \cdot x$.
  - `discrepancy2_printed_upper_bound_witness` in [`ADMMFormulation.lean`](Papers/arxiv_2103_05835/ADMMFormulation.lean) verifies that at $s_0 = -1/2$, $b_{\text{printed},0} = -3/2 < a_0 = -1/2$ and $[a_0, b_{\text{printed},0}] = \emptyset$, whereas $[a_0, 1 - s_0] = [-1/2, 3/2]$.

### 3. Printed $z$-Update and $x$-Update Notation (`icme2021template.tex:460-475`)

- **Compiled source**: Lines 462–467 write $x_i^{k+1}$ using $A_i/\rho$ (where $A_i = -g_i$ is the $i$-th component of the linear objective gradient, distinct from the adjacency matrix $A$) and write the middle branch condition as $z_i^k - u_i^k - A_i/\rho < b_i$ instead of $a_i \le z_i^k - u_i^k - A_i/\rho \le b_i$. Lines 468–473 write the piecewise $z$-update with $z_i^{k+1}$ in place of $x_i^{k+1}$ on the right-hand side (`z_i^{k+1} := z_i^{k+1} - u_i^k - \lambda/\rho` if `z_i^{k+1} - u_i^k > \lambda/\rho`).
- **Note**: Because $z_i^{k+1}$ appears on both sides of the printed piecewise equation, for $\lambda > 0$, $\rho > 0$, and $u_i^k = 0$, the equation $z' = z' - \lambda/\rho$ has no real solution $z' \in \mathbb{R}$. Line 457 gives the intended soft-thresholding step $z^{k+1} := S_{\lambda/\rho}(x^{k+1} + u^k)$.
- **Formalization & witness**:
  - `admmXStep` and `admmZStep` in [`ADMMFormulation.lean`](Papers/arxiv_2103_05835/ADMMFormulation.lean) implement the exact projection $\Pi_{[a, b]}(z^k - u^k + g/\rho)$ and soft thresholding $S_{\lambda/\rho}(x^{k+1} + u^k)$.
  - `discrepancy3_printed_z_update_impossible_witness` in [`ADMMFormulation.lean`](Papers/arxiv_2103_05835/ADMMFormulation.lean) proves that no $z' \in \mathbb{R}$ satisfies $z' = z' - \lambda/\rho$ for $\lambda, \rho > 0$, while $S_{\lambda/\rho}(2\lambda/\rho) = \lambda/\rho$.

### 4. Swapped Endpoint Roles for $q = 1$ and $q = 0$ in Eq. (2.4) (`icme2021template.tex:296-301`)

- **Compiled source**: Eq. (2.4) (line 297) defines $\alpha_i = q m(i) + (1 - q) r(i)$, and lines 300–301 state: *"When $q=1$, the value of $\alpha_i$ is completely determined by the PageRank value, and when $q=0$, the value of $\alpha_i$ is determined by what other people say about it."*
- **Note**: Substituting $q = 1$ into Eq. (2.4) yields $\alpha_i = m(i)$ (the mean evaluation), whereas substituting $q = 0$ yields $\alpha_i = r(i)$ (the PageRank value)—the reverse of the prose description. The paper's subsequent choice $q = 0.5$ weights both terms equally and is unaffected.
- **Formalization & witnesses**:
  - `linearConfidence_one` and `linearConfidence_zero` in [`Model.lean`](Papers/arxiv_2103_05835/Model.lean) prove `linearConfidence 1 m r i = m i` and `linearConfidence 0 m r i = r i`.
  - `linearConfidence_discrepancy_q_swap_witness` in [`Model.lean`](Papers/arxiv_2103_05835/Model.lean) verifies on the two-node mutually distrusting network (`r = (1, 1)`, `m = (-1, -1)`) that `linearConfidence 1 m r = m ≠ r` and `linearConfidence 0 m r = r ≠ m`.

### 5. Minor Typographical Items in Sections 2, 3, and 4.2 (`icme2021template.tex:287, 360-383, 409-417`)

- **Mean evaluation incoming weights (`icme2021template.tex:287`)**: The formula writes $m(i) = \frac{\sum_{j \in N^-(i)} \omega_{ij}}{d_i^-}$ (reversing the subscript order from the outgoing edge convention $\omega_{ij}$ for $(i, j) \in E$ at line 183). `meanEval` in [`Model.lean`](Papers/arxiv_2103_05835/Model.lean) sums the incoming edge weights `A j i` over predecessors $j \in N^-(i)$ and totalizes isolated nodes ($d_i^- = 0$) to $0$.
- **Algorithm 1 zero-contribution and termination guards (`icme2021template.tex:360-368`)**: The pseudocode writes `sign = g_i / |g_i|` and loops `while μ > 0`, leaving implicit that each node is processed at most once, $g_i = 0$ nodes are skipped without consuming budget, and the scan stops once all $g_i \ne 0$ nodes are saturated. `greedyOpinionMod` in [`GreedyMaximization.lean`](Papers/arxiv_2103_05835/GreedyMaximization.lean) formalizes this via `Real.sign` and `Optimization.greedyFractionalKnapsack`.
- **Augmented Lagrangian and general ADMM iteration notation (`icme2021template.tex:409, 415, 417`)**: Line 409 prints $\frac{\rho}{2}\|Ax + By - c\|_2^2$ (writing the dual variable $y$ in place of the primal variable $z$ in $Ax + Bz - c$), line 415 omits the iteration superscripts on $x, z$ in $y^{k+1} := y^k + \rho(Ax + Bz - c)$, and line 417 refers to $c \in \mathbb{R}^p$ rather than $y$ as the dual variable. `ADMM.admmAugLagrangian` and `ADMM.admmDualUpdate` use the standard primal-dual terms $Ax + Bz - c$ and $y^{k+1} = y^k + \rho(Ax^{k+1} + Bz^{k+1} - c)$.
- **Greedy exchange proof on signed networks (`icme2021template.tex:377-383`)**: The proof of Theorem 3.1 (`icme2021template.tex:373-375`) considers adjusting $\Delta s_i$ to $\Delta s_i - v$ when $\Delta s_i > 0$ or $\Delta s_i + v$ when $\Delta s_i < 0$ to obtain a unit-budget marginal benefit $(|g_j| - |g_i|)v \le 0$. On signed networks where $g_i$ and $\Delta s_i$ can be negative (verified by `neg_contribIndex_signed_network_witness` in [`GreedyMaximization.lean`](Papers/arxiv_2103_05835/GreedyMaximization.lean)), moving $\Delta s_i$ toward $0$ decreases $|\Delta s_i|$ by $v$ and reduces $g_i \Delta s_i$ by $|g_i|v$, while moving a target node $j$ in the direction $\operatorname{sgn}(g_j)$ increases $g_j \Delta s_j$ by at most $|g_j|v$ (and by $0$ if $g_j = 0$). Both `greedyOpinionMod_exchange_ineq` and the global fractional-knapsack optimality proof `overallOpinion_add_le_greedyOpinionMod` in [`GreedyMaximization.lean`](Papers/arxiv_2103_05835/GreedyMaximization.lean) formalize this signed exchange argument in full generality.

### 6. Implicit Looplessness Convention in Proposition 2 (`icme2021template.tex:205-210, 233-253`)

- **Compiled source**: The consensus cost function in Eq. (2.2) sums over $j \in N^+(i)$, and Proposition 2 derives the Nash equilibrium first-order condition $c'(z_i^*) = 0$ treating $z_j^*$ ($j \in N^+(i)$) as independent of $z_i^*$, which implicitly assumes the social trust graph has no self-loops ($A_{ii} = 0$, i.e., $i \notin N^+(i)$).
- **Formalization**: `isNashEquilibrium_iff_eq_godmEqOpinion`, `existsUnique_isNashEquilibrium_godmCost`, and `isNashEquilibriumOn_iff_eq_godmEqOpinion` in [`Model.lean`](Papers/arxiv_2103_05835/Model.lean) make this standard convention explicit via `(trustDigraph A).IsLoopless`.

## Source & Attribution

- **Title**: *Generalized Opinion Dynamics Model for Social Trust Networks in Opinion Maximization*
- **Author(s)**: Changxiang He, Jiayuan Zeng, Shuting Liu, Guang Zhang, Xiaofei Qin, Xuedian Zhang, Lele Liu
- **Copyright**: Copyright © 2021 Changxiang He, Jiayuan Zeng, Shuting Liu, Guang Zhang, Xiaofei Qin, Xuedian Zhang, Lele Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05835 (`arXiv:2103.05835v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
