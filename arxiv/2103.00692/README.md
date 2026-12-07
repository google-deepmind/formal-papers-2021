# Network-Level Optimization for Unbalanced Power Distribution System: Approximation and Relaxation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Rahul Ranjan Jha, Anamika Dubey
- **Title**: *Network-Level Optimization for Unbalanced Power Distribution System: Approximation and Relaxation*
- **Preprint**: `arXiv:2103.00692v1` (2021-02-28)
- **URL**: https://arxiv.org/abs/2103.00692v1

## Module Map

- [Papers/arxiv_2103_00692.lean](Papers/arxiv_2103_00692/): top-level umbrella re-exporting all formalization modules.
- [Papers/arxiv_2103_00692/Network.lean](Papers/arxiv_2103_00692/Network.lean): radial three-phase distribution feeder structure (`RadialDistNetwork`), 120-degree phase shift geometry (`nominalPhaseAngle`, `phaseShiftFactor`), branch counting (`card_branch_eq_card_sub_one`), reduced Euclidean decision space (`DistOPFVec`), and `15(n - 1)` branch-flow variable count (`DistOPFIdx.card_branchFlowIdx_threePhase`).
- [Papers/arxiv_2103_00692/BranchFlow.lean](Papers/arxiv_2103_00692/BranchFlow.lean): lifted $6 \times 6$ Hermitian rank-1 PSD matrix (`liftedBranchMatrix`), exact three-phase matrix Branch Flow Model `(1)`–`(4)` (`IsExactMatrixBFM`), Ohm–Kirchhoff circuit equivalence (`isExactMatrixBFM_of_ohmKirchhoff`), exact polar trigonometric and impedance identities, approximate per-phase linear-quadratic BFM `(5)`–`(9)`, CVR load models `(11)`–`(12)`, substation active power objective `(10)`, operational box bounds `(13)`–`(16)`, `ContDiff ℝ 1` smoothness, and compactness of `nlpFeasibleSet`.
- [Papers/arxiv_2103_00692/OhmKirchhoffBridge.lean](Papers/arxiv_2103_00692/OhmKirchhoffBridge.lean): exact analytical bridge (`isNLPFeasible_of_ohmKirchhoff_phaseShift`) deriving the per-phase linear-quadratic BFM `(5)`–`(9)` and NLP feasibility from complex three-phase Ohm–Kirchhoff circuit flows under 120-degree bus phase separation.
- [Papers/arxiv_2103_00692/PSLP.lean](Papers/arxiv_2103_00692/PSLP.lean): Penalty Successive Linear Programming (PSLP, Section IV-A), including first-order Taylor series linearizations `(17)`–`(18)` (`linearizedDiagCurrent_eq_taylor`, `linearizedCrossCurrent_eq_taylor`), the $\ell_1$-penalized LP subproblem `(19)`–`(23)`, Algorithm 1 trust-region radius update (`pslpNextRadius`), subproblem solvability (`exists_isDOPFPSLPSubproblemOptimal`), predicted-reduction nonnegativity (`dopf_pslpPredRed_nonneg`), and trust-region cluster-point stationarity (`dopf_pslp_clusterSet_nonempty_and_stationary`).
- [Papers/arxiv_2103_00692/ISOCP.lean](Papers/arxiv_2103_00692/ISOCP.lean): Iterative Second-Order Cone Programming (ISOCP, Section IV-B), including the rotated second-order cone relaxation `(24)`–`(25)` (`IsSOCPFeasible`, `convex_socpFeasibleSet`, `isCompact_socpFeasibleSet`), feasibility gaps `(26)`–`(27)`, exact and linearized directional constraints `(28)`–`(32)` and `(39)`–`(41)` (`linearizedPowerDirectionalLHS_eq_fderiv`, `linearizedCrossDirectionalLHS_eq_fderiv`), **Lemma 1** (`isocp_lemma1_sandwich`), **Lemma 2** (`isocp_lemma2_sandwich_convergence`, `isocp_lemma2_iterate_convergence`), and **Theorem 1** (`isocp_theorem1_geometric_convergence`).
- [Papers/arxiv_2103_00692/WitnessesAndErrata.lean](Papers/arxiv_2103_00692/WitnessesAndErrata.lean): explicit non-degenerate radial three-phase distribution feeder witnesses (`threePhaseBalancedFeeder`, `threeBusUnbalancedFeeder`) and compiling formal counterexamples for the four source-equation and convexity inaccuracies catalogued in `## Formalization Notes` (Notes 1–4).
- `## Formalization Notes`: mathematical corrections, counterexamples, and explicit formalization hypotheses for `arXiv:2103.00692v1`.

## Scope

- Every theorem and lemma in `Papers/arxiv_2103_00692/` and its supporting `PaperLib/Optimization/TrustRegion/` modules (`ClusterSet.lean`, `PenaltyModel.lean`, `PenaltyTrustRegion.lean`) is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Section V (*Results and Discussions*, numerical experiments on the IEEE 123-bus and modified R3-12.47-2 feeders in Figures 1–4 and Tables I–V) reports empirical simulation benchmarks rather than mathematical claims and is outside the scope of formalization.

## Formalization Notes

The notes below record mathematical inaccuracies and explicit hypothesis clarifications identified in the compiled LaTeX source of Rahul Ranjan Jha and Anamika Dubey, *Network-Level Optimization for Unbalanced Power Distribution System: Approximation and Relaxation* (`arXiv:2103.00692v1`, `2021-02-28`, `main.tex`), together with their amended formulations and formal counterexamples in [WitnessesAndErrata.lean](Papers/arxiv_2103_00692/WitnessesAndErrata.lean).

---

### 1. Bus Index of Distributed Generation in Matrix BFM Power Balance `(2)` (`main.tex:158`)

- **Printed statement**: Equation `(2)` (`main.tex:158`) writes the nodal power balance for branch $(i, j)$ (with $i$ parent and $j$ child) as
  $$\mathrm{diag}(S_{ij} - z_{ij} l_{ij}) - s_{L,j} + s_{DG,i} = \sum_{k : j \to k} \mathrm{diag}(S_{jk}),$$
  evaluating distributed generation $s_{DG,i}$ at the sending bus $i$ rather than the receiving bus $j$.
- **Correction**: By Kirchhoff's current law at receiving bus $j$, $V_j \circ I_{ij}^* - s_{L,j} + s_{DG,j} = \sum_{k : j \to k} V_j \circ I_{jk}^*$, so the DG injection term in `(2)` is $s_{DG,j}$ (matching equations `(5)`–`(6)` at `main.tex:218–219`, which use $p_{DG,j}^p$ and $q_{DG,j}^p$).
- **Formalization**:
  - Amended definition: `Papers.arxiv_2103_00692.IsExactMatrixBFM` and equivalence `Papers.arxiv_2103_00692.isExactMatrixBFM_of_ohmKirchhoff` in [BranchFlow.lean](Papers/arxiv_2103_00692/BranchFlow.lean).
  - Counterexample: `Papers.arxiv_2103_00692.erratum_eq2_sending_bus_dg_counterexample` in [WitnessesAndErrata.lean](Papers/arxiv_2103_00692/WitnessesAndErrata.lean) exhibits an exact Ohm–Kirchhoff flow on `threePhaseBalancedFeeder` with $s_{DG,1} = 1$ and $s_{DG,0} = 0$ where receiving-bus `(2)` holds while literal sending-bus `(2)` (`HasLiteralPaperEq2`) fails with residual $-1 \neq 0$.

---

### 2. Sign of $\sin(\delta_{ij}^{pq})$ in Per-Phase Power Balance `(5)`–`(6)` (`main.tex:218–219`)

- **Printed statement**: Equations `(5)`–`(6)` (`main.tex:218–219`) write the branch loss terms in the per-phase active and reactive power balance equations as
  $$\sum_{q \in \Phi_j} l_{ij}^{pq}\bigl(r_{ij}^{pq}\cos(\delta_{ij}^{pq}) - x_{ij}^{pq}\sin(\delta_{ij}^{pq})\bigr) \quad \text{and} \quad \sum_{q \in \Phi_j} l_{ij}^{pq}\bigl(x_{ij}^{pq}\cos(\delta_{ij}^{pq}) + r_{ij}^{pq}\sin(\delta_{ij}^{pq})\bigr),$$
  with $\delta_{ij}^{pq} = \delta_{ij}^p - \delta_{ij}^q$ (`main.tex:194`).
- **Correction**: From `(2)`, the $(p, p)$ diagonal entry of $z_{ij} l_{ij} = z_{ij} I_{ij} I_{ij}^H$ is $\sum_{q \in \Phi_j} z_{ij}^{pq} I_{ij}^q (I_{ij}^p)^*$. Since $\delta_{ij}^q - \delta_{ij}^p = -\delta_{ij}^{pq}$,
  $$(r_{ij}^{pq} + j x_{ij}^{pq}) e^{-j \delta_{ij}^{pq}} = \bigl(r_{ij}^{pq}\cos(\delta_{ij}^{pq}) + x_{ij}^{pq}\sin(\delta_{ij}^{pq})\bigr) + j\bigl(x_{ij}^{pq}\cos(\delta_{ij}^{pq}) - r_{ij}^{pq}\sin(\delta_{ij}^{pq})\bigr),$$
  so the signs in front of $\sin(\delta_{ij}^{pq})$ in `(5)` and `(6)` are $+x_{ij}^{pq}\sin(\delta_{ij}^{pq})$ and $-r_{ij}^{pq}\sin(\delta_{ij}^{pq})$, respectively.
- **Formalization**:
  - Amended identities and residuals: `Papers.arxiv_2103_00692.polar_diag_impedance_current`, `activeBalanceResidual`, and `reactiveBalanceResidual` in [BranchFlow.lean](Papers/arxiv_2103_00692/BranchFlow.lean), verified by `Papers.arxiv_2103_00692.isNLPFeasible_of_ohmKirchhoff_phaseShift` in [OhmKirchhoffBridge.lean](Papers/arxiv_2103_00692/OhmKirchhoffBridge.lean).
  - Counterexample: `Papers.arxiv_2103_00692.erratum_eq5_eq6_sin_sign_counterexample` in [WitnessesAndErrata.lean](Papers/arxiv_2103_00692/WitnessesAndErrata.lean) exhibits $z_{01}^{01} = j$, $I_{01}^0 = 1$, $I_{01}^1 = -j$ ($\delta_{01}^{01} = \pi/2$), where the true active power loss is $+1$ while the printed formula yields $-1$.

---

### 3. Complex Square $(z_{ij}^{pq})^2$ and Double-Counting Factor of `2` in Per-Phase Voltage Drop `(7)` (`main.tex:223–224`)

- **Printed statement**: Equation `(7)` (`main.tex:223–224`) writes
  $$v_i^p = v_j^p + \sum_{q \in \Phi_j} 2\,\mathbb{Re}\!\left[S_{ij}^{pq}(z_{ij}^{pq})^*\right] - \sum_{q \in \Phi_j} (z_{ij}^{pq})^2 l_{ij}^{qq} - \sum_{q_1, q_2 \in \Phi_j,\, q_1 \neq q_2} 2\,\mathbb{Re}\!\left[z_{ij}^{pq_1} l_{ij}^{q_1 q_2} (\angle \delta_{ij}^{q_1 q_2}) (z_{ij}^{pq_2})^*\right].$$
- **Correction**: Expanding $(z_{ij} l_{ij} z_{ij}^H)_{pp} = \sum_{q_1, q_2 \in \Phi_j} z_{ij}^{pq_1} l_{ij}^{q_1 q_2} e^{j\delta_{ij}^{q_1 q_2}} (z_{ij}^{pq_2})^*$ yields:
  1. For diagonal terms $q_1 = q_2 = q$, $z_{ij}^{pq} l_{ij}^{qq} (z_{ij}^{pq})^* = |z_{ij}^{pq}|^2 l_{ij}^{qq} \in \mathbb{R}$, rather than the complex square $(z_{ij}^{pq})^2 = (r_{ij}^{pq})^2 - (x_{ij}^{pq})^2 + 2j r_{ij}^{pq} x_{ij}^{pq}$ (which is non-real whenever $r_{ij}^{pq} x_{ij}^{pq} \neq 0$).
  2. When summing over all **ordered** pairs $(q_1, q_2) \in \Phi_j^2$ with $q_1 \neq q_2$, each unordered pair $\{q_1, q_2\}$ already appears twice (`(q_1, q_2)` and `(q_2, q_1)`), and both terms have equal real part; multiplying the ordered sum by `2` double-counts the off-diagonal contribution by a factor of `2`.
- **Formalization**:
  - Amended identities and residual: `Papers.arxiv_2103_00692.polar_impedance_current_impedanceH_diag` and `voltageDropResidual` in [BranchFlow.lean](Papers/arxiv_2103_00692/BranchFlow.lean), verified by `Papers.arxiv_2103_00692.isNLPFeasible_of_ohmKirchhoff_phaseShift` in [OhmKirchhoffBridge.lean](Papers/arxiv_2103_00692/OhmKirchhoffBridge.lean).
  - Counterexample: `Papers.arxiv_2103_00692.erratum_eq7_impedance_sq_and_double_count_counterexample` in [WitnessesAndErrata.lean](Papers/arxiv_2103_00692/WitnessesAndErrata.lean) exhibits $z = 1 + j$ with $(z)^2 \cdot 1 = 2j \notin \mathbb{R}$ ($\mathbb{Re}((z)^2) = 0 \neq 2 = |z|^2$), and unit impedances where the ordered double sum with factor `2` equals `4` instead of `2`.

---

### 4. Non-Convexity of $e(x)$ and Failure of Global Taylor Under-Estimation in Section IV-B3 (`main.tex:561–562`)

- **Printed statement**: Section IV-B3 (`main.tex:561–562`) states:
  > *"Notice that since, $e(x^{(k)})$ is a convex quadratic function, the first-order Taylor series approximation will be the global under-estimator of $e(x^{(k)})$. Therefore, upon imposing linearized constraints (39) [sic: (41)], inequality $e(x^{(k)}) \geq \gamma e(x^{(k-1)})$ can be ensured."*
- **Correction**: Each gap component $e_{ij}^{pp}(x) = (P_{ij}^{pp})^2 + (Q_{ij}^{pp})^2 - v_i^p l_{ij}^{pp}$ and $e_{ij}^{pq}(x) = (l_{ij}^{pq})^2 - l_{ij}^{pp} l_{ij}^{qq}$ is an **indefinite** quadratic form (not convex), because the bilinear terms $-v_i^p l_{ij}^{pp}$ and $-l_{ij}^{pp} l_{ij}^{qq}$ have negative eigenvalues along $v_i^p = l_{ij}^{pp}$ and $l_{ij}^{pp} = l_{ij}^{qq}$. Consequently, its first-order Taylor approximation is neither a global under-estimator nor sufficient to enforce the exact directional contraction `(39)` ($e(x^{(k)}) \geq \gamma e(x^{(k-1)})$). Theorem 1 (`main.tex:543–554`) holds when the exact directional contraction `(39)` is satisfied; the linearized constraint `(41)` serves as a tractable local heuristic approximation.
- **Formalization**:
  - Exact Theorem 1 under `(39)`: `Papers.arxiv_2103_00692.isocp_theorem1_geometric_convergence` in [ISOCP.lean](Papers/arxiv_2103_00692/ISOCP.lean).
  - Counterexample: `Papers.arxiv_2103_00692.erratum_isocp_nonconvex_directional_counterexample` in [WitnessesAndErrata.lean](Papers/arxiv_2103_00692/WitnessesAndErrata.lean) proves `¬ ConvexOn ℝ Set.univ (branchPowerGap ...)` and constructs SOCP-feasible iterates $x_0, x_1 = x_0 + \Delta x$ on `zeroLoadBalancedFeeder` with $\gamma = 1/2$ that satisfy the linearized directional constraint `(41)` ($(\gamma - 1) e_{01}^{00}(x_0) = +143/288 \le +143/288 = \nabla e_{01}^{00}(x_0)\,\Delta x$) yet violate the exact directional constraint `(39)` ($e_{01}^{00}(x_1) = -143/256 < -143/288 = \gamma e_{01}^{00}(x_0)$).

---

### 5. PSLP Cluster-Point Stationarity: Ratio-Accepted Trust-Region Steps vs. Algorithm 1 Heuristic (`main.tex:331, 333–363`)

- **Context**: Section IV-A2 (`main.tex:331`) cites the standard two-part PSLP convergence theory (nonnegativity of predicted reduction, so *"the ratio of actual to predicted change is well defined"*, followed by cluster-point stationarity for infinite iterate sequences). However, the pseudocode in Algorithm 1 (`main.tex:333–363`) unconditionally accepts every step $x^{(k+1)} = x^{(k)} + \Delta x^{(k+1)}$ and updates the step bound $s^{(k)}$ to $s^{(k)}/2$ or $2s^{(k)}$ based solely on the sign of the objective difference $\varepsilon^{(k+1)} = f(x^{(k)}) - f(x^{(k+1)})$, without testing the actual-to-predicted $\ell_1$-penalty reduction ratio or rejecting poor steps.
- **Clarification**: Without merit-ratio step acceptance and contraction on rejected steps, unconditional SLP/PSLP steps can oscillate away from stationary points (as formally witnessed in the supporting library by `Optimization.pslp_fin2_no_ratio_oscillation`).
- **Formalization**:
  - `Papers.arxiv_2103_00692.dopf_pslp_clusterSet_nonempty_and_stationary` in [PSLP.lean](Papers/arxiv_2103_00692/PSLP.lean) formalizes the second PSLP convergence theorem under merit-ratio-accepted trust-region iterates (`Optimization.IsTrustRegionPSLPSeq`), while `Papers.arxiv_2103_00692.isCompact_dopfL1Penalty_levelSet` discharges the bounded level-set condition unconditionally from the operational box `(13)`–`(16)`. Algorithm 1's heuristic radius update is also formalized separately as `Papers.arxiv_2103_00692.pslpNextRadius`.

---

### 6. ISOCP Lemma 1: Operational Feasibility of the Realized Power-Flow Solution $u_{\mathrm{Sys}}$ (`main.tex:530–532`)

- **Context**: Lemma 1 (`main.tex:530–532`) proves $f_{\mathrm{SOCP}}^* \le f^* \le f_{\mathrm{Sys}}^*$, where $f_{\mathrm{Sys}}^*$ is the substation active power obtained by applying the SOCP control dispatch $u_{\mathrm{SOCP}}$ to the nonlinear power flow equations, arguing that $f^* \le f_{\mathrm{Sys}}^*$ by optimality of $f^*$ for the NLP problem.
- **Clarification**: Solving the nonlinear power flow equations `(5)`–`(9)` for an inexact SOCP dispatch $u_{\mathrm{SOCP}}$ does not automatically guarantee that the resulting network state $u_{\mathrm{Sys}}$ satisfies the operational voltage and branch-current box bounds `(13)`–`(16)`. If an operational bound is violated, $u_{\mathrm{Sys}}$ lies outside the NLP feasible set and $f_{\mathrm{Sys}}^*$ can fall strictly below $f^*$.
- **Formalization**:
  - `Papers.arxiv_2103_00692.isocp_lemma1_sandwich` in [ISOCP.lean](Papers/arxiv_2103_00692/ISOCP.lean) states the full NLP feasibility assumption explicitly as `huSys : uSys ∈ nlpFeasibleSet net`, proving $f_{\mathrm{SOCP}}^* \le f^* \le f(u_{\mathrm{Sys}})$.

---

### 7. ISOCP Lemma 2: Relaxed-Optimality Upper Bound $f(x^{(k)}) \le f^*$ (`main.tex:539–541`)

- **Context**: Lemma 2 (`main.tex:539–541`) states that $f^*$ is achieved whenever $\lim_{k \to \infty} |e(x^{(k)})| = 0$, appealing to the two-sided Lemma 1 sandwich $f_{\mathrm{SOCP}}^{(k)} \le f^* \le f_{\mathrm{Sys}}^{(k)}$ together with $f_{\mathrm{Sys}}^{(k)} - f_{\mathrm{SOCP}}^{(k)} \to 0$.
- **Clarification**: For a general sequence of SOCP-feasible iterates, $e(x^{(k)}) \to 0$ ensures asymptotic NLP feasibility ($\liminf_{k \to \infty} f(x^{(k)}) \ge f^*$) but does not by itself imply optimality: any suboptimal NLP-feasible sequence already satisfies $e(x^{(k)}) = 0$ identically. Convergence to $f^*$ additionally requires the relaxed-optimality upper bound $f(x^{(k)}) \le f^*$ (which holds when each iterate minimizes $f$ over a relaxation containing an NLP-optimal point).
- **Formalization**:
  - `Papers.arxiv_2103_00692.isocp_lemma2_sandwich_convergence` in [ISOCP.lean](Papers/arxiv_2103_00692/ISOCP.lean) formalizes the two-sided squeeze convergence of $(f_{\mathrm{SOCP}}^{(k)})$ and $(f_{\mathrm{Sys}}^{(k)})$ to $f^*$.
  - `Papers.arxiv_2103_00692.isocp_lemma2_iterate_convergence` in [ISOCP.lean](Papers/arxiv_2103_00692/ISOCP.lean) proves cluster-point optimality and $f(x^{(k)}) \to f^*$ for SOCP-feasible iterates with `isocpGapVec net (x k) → 0` under the explicit relaxed-optimality upper bound `hle : ∀ k, cvrObjective net (x k) ≤ sInf (cvrObjective net '' nlpFeasibleSet net)`.

---

### 8. ISOCP Theorem 1: Nonnegativity $0 \le \gamma < 1$, Multiplicative Form of `(39)`, and Objective Bound (`main.tex:543–554`)

- **Context**: Theorem 1 (`main.tex:543–554`) introduces $\gamma^{(k)} = |e(x^{(k)})| / |e(x^{(k-1)})|$, assumes $\gamma^{(k)} \le \gamma < 1$, rewrites this as `e(x^{(k)}) ≥ γ e(x^{(k-1)})` (`(39)`), iterates to obtain `e(x^{(k)}) ≥ γ^k e(x^{(0)})` (`(40)`), and concludes convergence to $f^*$.
- **Clarification**: Three technical hypotheses are left implicit in the printed statement:
  1. $0 \le \gamma < 1$ is needed so that multiplying the nonpositive gap inequalities by $\gamma$ preserves direction, $\gamma^k \to 0$, and NLP-optimal points ($e(x_{\mathrm{opt}}) = 0$) always satisfy `(39)` (`Papers.arxiv_2103_00692.nlpOptimal_satisfies_exactDirectionalConstraint`).
  2. Stating the contraction directly in the multiplicative form `(39)` ($e_i(x^{(k+1)}) \ge \gamma e_i(x^{(k)})$) avoids $0/0$ singularities in the ratio $\gamma^{(k)}$ whenever any gap component already equals $0$, while agreeing identically with the ratio form whenever $e_i(x^{(k)}) < 0$.
  3. As in Lemma 2, geometric gap decay yields $e(x^{(k)}) \to 0$ and NLP feasibility of all cluster points, while objective convergence $f(x^{(k)}) \to f^*$ additionally uses the relaxed-optimality bound `hle : ∀ k, cvrObjective net (x k) ≤ f*`.
- **Formalization**:
  - `Papers.arxiv_2103_00692.isocp_theorem1_geometric_convergence` in [ISOCP.lean](Papers/arxiv_2103_00692/ISOCP.lean) proves `(40)`, $e(x^{(k)}) \to 0$, $\|e(x^{(k)})\| \to 0$, and nonemptiness, compactness, and NLP feasibility of `Optimization.clusterSet x` under `0 ≤ γ`, `γ < 1`, SOCP feasibility, and `SatisfiesExactDirectionalSteps net γ x`, together with objective convergence to $f^*$ under `hle`.

## Source & Attribution

- **Title**: *Network-Level Optimization for Unbalanced Power Distribution System: Approximation and Relaxation*
- **Authors / Creators**: Rahul Ranjan Jha, Anamika Dubey
- **Copyright Notice**: Copyright © 2021 Rahul Ranjan Jha, Anamika Dubey
- **Source Location & Version**: `arXiv:2103.00692v1` (https://arxiv.org/abs/2103.00692v1)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind in accordance with CC BY 4.0 §5 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This Lean 4 formalization and accompanying documentation constitute an AI-generated adapted work translating the mathematical definitions, statements, and proofs of the source preprint into formal Lean 4 code, including mathematical repairs documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement of this adapted work by the original authors or licensors is implied.
