# Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in Presence of Disturbances and Uncertainties (`arXiv:2107.13216v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and dimensional/notational adjustments identified while formalizing `arXiv:2107.13216v1` (*Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in Presence of Disturbances and Uncertainties*, by Shima Sadat Mousavi, Somayeh Bahrami, and Anastasios Kouvelas, `IEEE_ITS.tex`).

### 1. Strict Inequality in Fact 1 (`IEEE_ITS.tex:210`)

- **Compiled statement**: Fact 1 states that for every matrix $A \in \mathbb{R}^{n \times n}$, $\|A\| < \|A\|_{\mathcal{F}}$.
- **Note**: The inequality is non-strict ($\|A\| \le \|A\|_{\mathcal{F}}$); equality holds at $A = 0$ and on every nonzero rank-one matrix.
- **Formalization & counterexamples**:
  - `not_l2OpNorm_lt_frobNorm_zero` and `not_l2OpNorm_lt_frobNorm_rankOne` (`MatrixPrelims.lean`) disprove the strict inequality at $0$ and at the rank-one matrix $E_{00}$.
  - `l2OpNorm_le_frobNorm` (`MatrixPrelims.lean`) proves the sharp inequality $\|A\| \le \|A\|_{\mathcal{F}}$.

### 2. Matrix Dimensions in Equations `(8)`, `(9)`, and `(11)` (`IEEE_ITS.tex:312, 321, 352`)

- **Compiled statement**: Section II-A writes $B \in \mathbb{R}^{n \times 1}$ (`IEEE_ITS.tex:312`) and $B \in \mathbb{R}^{n \times 2}$ (`IEEE_ITS.tex:321`), and writes $C_k \in \mathbb{R}^{1 \times 2m}$ (`IEEE_ITS.tex:352`).
- **Note**: Since $x \in \mathbb{R}^{2n}$ and $B$ is stacked from $n$ blocks of size $2 \times 1$ or $2 \times 2$, $B$ has $2n$ rows ($B \in \mathbb{R}^{2n \times 1}$ on a ring-road and $B \in \mathbb{R}^{2n \times 2}$ on an open-road). Likewise, $x_k \in \mathbb{R}^{2n}$ and $u = C_k x_k$ appears in $B C_k$ and $D_z C_k$, so $C_k$ has $2n$ columns ($C_k \in \mathbb{R}^{1 \times 2n}$ on a ring-road and $C_k \in \mathbb{R}^{2 \times 2n}$ on an open-road).
- **Formalization**: `inputMatrix` and `OutputFeedbackController` (`TrafficModel.lean`) use the exact state index `Fin n × Fin 2` (`2n` coordinates) and topology-dependent control dimension `ctrlInputDim topo` (`1` for `.ringRoad`, `2` for `.openRoad`).

### 3. Ring-Road Uncontrollable Zero Mode and Strict $H_\infty$ LMI Infeasibility (`Property 2`, `Theorem 1`, LMIs `(29)` & `(33)`, `IEEE_ITS.tex:381, 447, 722, 783`)

- **Compiled statement**: Theorem 1 states that $(A, B)$ is stabilizable for both ring-road and open-road topologies, and Sections IV–V formulate strict $H_\infty$ synthesis LMIs `(29)` and `(33)` for both setups.
- **Note**: On a ring-road ($n \ge 2$), the total spacing conservation vector $\rho = [1, 0, 1, 0, \dots, 1, 0]^T$ spans a 1-dimensional uncontrollable left eigenspace at $\lambda = 0$ (`Property 2`). While all modes with $\mathrm{Re}(\lambda) > 0$ are controllable (so ring-road trajectories remain bounded without exponential instability), $\lambda = 0$ cannot be shifted into the open left half-plane by any static state feedback $A + B K$ or any dynamic output-feedback controller $\bar{A}$. Because strict feasibility of the Bounded Real Lemma LMI `(24)` / `(29)` / `(33)` requires $\bar{A}$ to be Hurwitz stable, strict LMIs `(29)` and `(33)` have no feasible solution on a ring-road.
- **Formalization & counterexamples**:
  - `property2_ringRoad_uncontrollable_zero_subspace`, `ringRoad_not_continuousStabilizable`, and `theorem1_openRoad_continuousStabilizable` (`Stabilizability.lean`) separate the ring-road open-right-half-plane mode controllability from open-road Hurwitz stabilizability.
  - `ringRoad_closedLoop_not_isHurwitzStable` and `nominal_lmi_infeasible_ringRoad` (`NominalHInf.lean`), together with `robust_lmi_infeasible_ringRoad` (`RobustHInf.lean`), prove that strict LMIs `(29)` and `(33)` are infeasible on any ring-road ($n \ge 2$), while `nominal_openRoad_nonvacuity` (`NominalHInf.lean`) and `robust_openRoad_nonvacuity` (`RobustNonvacuity.lean`) construct explicit feasible rational witnesses on an open-road.

### 4. Scaling Guard in Remark 2 (`IEEE_ITS.tex:771`)

- **Compiled statement**: Remark 2 sets $L = \varrho I$, $R = \rho I$, and writes $\|F\| = (\rho \varrho)^{-1} \|\Delta A\|$ with $\rho \varrho = \frac{1}{2}\bigl(\sum_{i,j} (a_{ij,\max} - a_{ij,\min})^2\bigr)^{1/2}$.
- **Note**: Dividing by $\rho \varrho$ requires $\rho \varrho > 0$; in the zero-uncertainty boundary case $a_{ij,\max} = a_{ij,\min}$ for all $i, j$, $\rho \varrho = 0$.
- **Formalization**: `remark2_scaled_uncertainty_bound` (`RobustHInf.lean`) includes the explicit positivity guard `0 < ρ * ϱ`, and `remark2_exists_factorization` (`RobustHInf.lean`) handles the degenerate $a_{\max} = a_{\min}$ case via $F = 0$.

### 5. Block-Column Transposition and Upper-Bound Formulation in Theorem 3 (Eq. `(33)`, `IEEE_ITS.tex:776, 795, 1091`)

- **Compiled statements**:
  1. Theorem 3 (`IEEE_ITS.tex:776`) states that feasibility of `(33)` yields a controller that *"minimizes $\gamma$ in the inequality (23)"*, whereas Remark 3 (`IEEE_ITS.tex:810`) clarifies that $\gamma = \sqrt{\eta}$ is an upper bound $\|T_{zd}\|_\infty < \gamma$ certified by any feasible point.
  2. In `(33)` (`IEEE_ITS.tex:795`) and the Appendix (`IEEE_ITS.tex:1091`), the off-diagonal block $\Gamma_{12}$ is printed as
     $$\Gamma_{12} = \begin{bmatrix} X R^T & 0 & 0 & Y L & 0 \\ 0 & R^T & Y L & 0 & X R^T \\ 0 & 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 & 0 \end{bmatrix},$$
     whereas $\Upsilon_3$ ($\delta = 1$) in the Appendix proof (`IEEE_ITS.tex:1060-1064`) places $X R^T$ in block row 1 / column 4 and $Y L$ in block row 2 / column 5:
     $$\Gamma_{12}^{\mathrm{repaired}} = \begin{bmatrix} X R^T & 0 & 0 & X R^T & 0 \\ 0 & R^T & Y L & 0 & Y L \\ 0 & 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 & 0 \end{bmatrix}.$$
- **Note**: With columns 4 and 5 swapped as printed in `(33)`, the LMI is unsound: it admits feasible solutions for uncertain plants that possess no stabilizing $H_\infty$ controller.
- **Formalization & counterexample**:
  - `written_robust_lmi_counterexample` (`RobustNonvacuity.lean`) exhibits an explicit $2 \times 2$ uncertain plant and feasible witness for the printed LMI `writtenRobustLmiMatrix` at $\gamma = 1/2$, and proves that no full-order dynamic output-feedback controller $K$ stabilizes $A_{\mathcal{N}} + L F R$ with $\|T_{zd}(0)\|_2 < 1/2$ across all admissible $F^T F \preceq I$.
  - `robust_hinf_synthesis` (`RobustHInf.lean`) proves the amended theorem for `robustLmiMatrix` with $\Gamma_{12}^{\mathrm{repaired}}$, establishing closed-loop Hurwitz stability, $\|T_{zd}\|_\infty < \gamma$, and time-domain $L^2$ disturbance attenuation for all admissible uncertainties $F^T F \preceq I$.

### 6. Positive Definiteness of $W_2$ in Appendix Lemma 3 (`IEEE_ITS.tex:1023-1026`)

- **Compiled statement**: Lemma 3 assumes $W_1 = W_1^T \succ 0$ without explicitly stating $W_2 = W_2^T \succ 0$, and asserts that $W_1 + W_3^T W_2^{-1} W_3 \prec 0$ is equivalent to $\begin{bmatrix} W_1 & W_3^T \\ W_3 & -W_2 \end{bmatrix} \prec 0$.
- **Note**: Without $W_2 \succ 0$, the equivalence fails: for $W_1 = [1]$, $W_2 = [-1]$, and $W_3 = [2]$, $W_1 + W_3^T W_2^{-1} W_3 = [-3] \prec 0$, whereas $\begin{bmatrix} 1 & 2 \\ 2 & 1 \end{bmatrix}$ has positive diagonal entry $1$ and is indefinite. Conversely, when $W_2 \succ 0$ and $W_1 = W_1^T$, the equivalence holds without requiring $W_1 \succ 0$.
- **Formalization & counterexample**:
  - `not_schur_negDef_of_posDef_left` (`MatrixPrelims.lean`) formalizes the $1 \times 1$ counterexample above.
  - `schur_negDef_iff` (`MatrixPrelims.lean`) proves the sharp equivalence under $W_1 = W_1^T$ and $W_2 \succ 0$.

## Source & Attribution

- **Title**: *Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in Presence of Disturbances and Uncertainties*
- **Author(s)**: Shima Sadat Mousavi, Somayeh Bahrami, Anastasios Kouvelas
- **Copyright**: Copyright © 2021 Shima Sadat Mousavi, Somayeh Bahrami, Anastasios Kouvelas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.13216 (`arXiv:2107.13216v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, properties, lemmas, remarks, theorems, and proofs in `arXiv:2107.13216v1` (`IEEE_ITS.tex`, Sections II–V and the Appendix) inside `namespace Papers.arxiv_2107_13216`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` and no additional axioms. Numerical time-domain simulation plots in Section VI (Figures 2–7) are outside the analytical theorem scope, while explicit rational witnesses verify joint feasibility of both the nominal LMI `(29)` and the repaired robust LMI `(33)` on open-road mixed-traffic platoons.

## Module Structure

- **`Papers/arxiv_2107_13216/MatrixPrelims.lean`**: Euclidean and Frobenius matrix norm inequalities (`Fact 1` repaired as `‖A‖ ≤ ‖A‖_F`, `Fact 2`), matrix Young inequality (`Lemma 2`), and Schur complement negative-definiteness equivalences (`Lemma 3`, together with a counterexample when `W₂ ≻ 0` is omitted).
- **`Papers/arxiv_2107_13216/BoundedRealLemma.lean`**: Continuous-time Bounded Real Lemma (`brl_hurwitzStable`, `brl_l2OpNorm_transferFunction_lt`, `brl_hInftyNorm_lt`, `brl_timeDomain_l2_gain_le`, `brl_timeDomain_l2_gain_lt`).
- **`Papers/arxiv_2107_13216/TrafficModel.lean`**: Ring-road and open-road linearized mixed-traffic state-space model `(A, B, C, B_d, C_z, D_z)`, dynamic output-feedback interconnection `(A_cl, B_cl, C_cl)`, and Popov–Belevitch–Hautus spectral criteria (`Property 1`).
- **`Papers/arxiv_2107_13216/Stabilizability.lean`**: Zero-eigenvalue left uncontrollable subspace on ring-roads (`Property 2`), zero-eigenvalue controllability on open-roads (`Property 3`), nonsingularity of HDV diagonal blocks (`Lemma 1`), stabilizability (`Theorem 1`), and independence from Wang et al.'s algebraic parameter restriction (`Remark 1`).
- **`Papers/arxiv_2107_13216/Detectability.lean`**: Zero-eigenvalue observability (`Property 4`) and detectability under CAV-only or sparse vehicle state measurements (`Theorem 2`).
- **`Papers/arxiv_2107_13216/NominalHInf.lean`**: Nominal $H_\infty$ dynamic output-feedback synthesis (`Section IV-C`, LMI `(29)` and controller reconstruction `nominal_hinf_synthesis`), ring-road strict-LMI infeasibility (`nominal_lmi_infeasible_ringRoad`), and explicit open-road feasibility (`nominal_openRoad_nonvacuity`).
- **`Papers/arxiv_2107_13216/RobustHInf.lean`**: Norm-bounded parametric uncertainty envelope (`Remark 2`), repaired robust $H_\infty$ synthesis LMI `(33)` (`Theorem 3`, `Remark 3`, `robust_hinf_synthesis`), and ring-road strict-LMI infeasibility (`robust_lmi_infeasible_ringRoad`).
- **`Papers/arxiv_2107_13216/RobustNonvacuity.lean`**: Open-road joint feasibility witness for amended Theorem 3 (`robust_openRoad_nonvacuity`) and an explicit `2 × 2` counterexample disproving the printed column-swapped form of LMI `(33)` (`written_robust_lmi_counterexample`).

## Source Notes & Repairs

See `## Formalization Notes` for detailed formalization notes and repairs corresponding to `arXiv:2107.13216v1`.
