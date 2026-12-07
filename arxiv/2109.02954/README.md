# Stealthy Cyber-Attack Design Using Dynamic Programming (`arXiv:2109.02954v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sribalaji C. Anand** and **André M. H. Teixeira**, *"Stealthy Cyber-Attack Design Using Dynamic Programming"*, 2021 60th IEEE Conference on Decision and Control (CDC), pp. 1365–1370 (`arXiv:2109.02954v1`).

## Source & Attribution

- **Title**: *Stealthy Cyber-Attack Design Using Dynamic Programming*
- **Author(s)**: Sribalaji C. Anand, André M. H. Teixeira
- **Copyright**: Copyright © 2021 Sribalaji C. Anand, André M. H. Teixeira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02954 (`arXiv:2109.02954v1`); DOI: https://doi.org/10.1109/CDC45484.2021.9683451; arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, assumptions, lemmas, theorems, proofs, and Section V structural properties of `arXiv:2109.02954v1` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` matrix, trajectory, pseudoinverse (`Matrix.pinv`), and quadratic-form (`Matrix.inhomogQuad`) carriers. No external `megatheorem` axioms or unproved conjecture hypotheses are used.

The numerical floating-point simulation plots in Figures 2 and 3 (`5_Example.tex:35-58`) are empirical illustrations; Section V's mathematical definitions (`\eqref{power_AB}`, `\eqref{power_C}`, physical constants, controller/detector gains, impulse generator $v^*[k]$) and its structural theorem that $D_p = 0$ and $D_r = 0$ avoid the direct-feedthrough limitation of Lemma 4.4 are formalized in `Papers/arxiv_2109_02954/PowerSystemExample.lean`, alongside exact multi-step closed-loop witnesses with $\gamma^* > 0$.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2109_02954/Defs.lean` | Section II interconnected process ($\mathcal{P}$, `\eqref{P}`), controller ($\mathcal{C}$, `\eqref{C}`), detector ($\mathcal{D}$, `\eqref{D}`), attack injection channels, composite closed-loop system $(A_{cl}, B_{cl}, C_p, D_p, C_r, D_r)$ (`\eqref{system:CL:uncertain}`), finite-horizon $\ell_{2,[0, N_h]}$ energy, Assumption 2.1 (``), signal stacking, lower-triangular block Toeplitz matrices $\mathcal{T}_p, \mathcal{T}_r$, primal problem (`\eqref{opti_oog_primal}`, `\eqref{oog_toep}`), dual SDP (`\eqref{opti_oog_dual}`), and Assumption 4.1 (``). |
| `Papers/arxiv_2109_02954/ImpactAssessment.lean` | Appendix Lemma (``, Yakubovich inhomogeneous $\mathcal{S}$-lemma and weak-Slater counterexample), intermediate reformulations `\eqref{inter_2}`, `\eqref{s5}`, `\eqref{duality_proof_ref_1}`, `\eqref{f1}`, `\eqref{duality_proof_ref_2}`, Theorem 3.1 (``, zero duality gap and dual attainment), and Lemma 3.2 (``, bounded impact iff $\ker(\mathcal{T}_r) \subseteq \ker(\mathcal{T}_p)$). |
| `Papers/arxiv_2109_02954/DynamicProgramming.lean` | Section IV.A Lagrangian weighting matrices $Q, S, R, \Pi$ (`\eqref{lagrange}`), indefinite quadratic horizon cost (`\eqref{indefinite_formulation}`), Generalized Riccati Equation recursion (`\eqref{ricatti}`), feedback gain $K_k$ and nullspace projection $G_k$ on `Matrix.pinv`, and general-$x_0$ Theorem 4.1 (``, `\eqref{attack_DP}`). |
| `Papers/arxiv_2109_02954/ReachableRiccati.lean` | Reachable-subspace GRE admissibility (`IsReachableAdmissibleGRE`) and its exact equivalence with equilibrium cost nonnegativity and the dual LMI, equilibrium Theorem 4.1 (`thm_DP_equilibrium`) under Assumption 2.1 and Assumption 4.1 alone (without `IsAdmissibleGRE`), sufficiency of full-space GRE admissibility (`4_Framework_attack.tex:103`), and non-equilibrium separation counterexample. |
| `Papers/arxiv_2109_02954/BoundedImpactDP.lean` | Section IV.B Lemma 4.3 (``, `\eqref{con_1}`, `\eqref{con_2}`, terminal-step necessity witness) and Lemma 4.4 (``, direct-feedthrough rank deficiency and unbounded impact). |
| `Papers/arxiv_2109_02954/PrimalOptimality.lean` | Closed-loop feedback transition matrices $\mathcal{A}_k = A_{cl} - B_{cl} K_k$, parameterized lower-triangular matrices $\mathcal{T}_{pv}, \mathcal{T}_{rv}$ (`\eqref{toeplitz_rpv}`), Appendix Lemma (``, `\eqref{opti_KKT}`, global KKT conditions for single-constraint QCQP), stationarity identities (`\eqref{KKT_4_s1}`, `\eqref{KKT_4_s2}`), Lemma 4.2 (``) under Assumption 2.1 and Assumption 4.1 alone, and degenerate $\gamma^* = 0$ counterexample. |
| `Papers/arxiv_2109_02954/PowerSystemExample.lean` | Section V (`5_Example.tex`) 3-state power generating system (`\eqref{power_AB}`, `\eqref{power_C}`), parameter and observer setup, impulse generator $v^*[k]$, zero-feedthrough verification $D_p = 0 \wedge D_r = 0$, absence of the Lemma 4.4 limitation, and concrete multi-step closed-loop witnesses (including non-degenerate $X_1 \ne 0$ primal-dual-DP attainment). |
| `Papers/arxiv_2109_02954.lean` | Top-level umbrella module re-exporting all submodules under `namespace Papers.arxiv_2109_02954`. |

## Formalization Notes

### Source Statement Notes and Discrepancies (`arXiv:2109.02954v1`)

This document records statement discrepancies identified while formalizing `arXiv:2109.02954v1` (*Stealthy Cyber-Attack Design Using Dynamic Programming* by Sribalaji C. Anand and André M. H. Teixeira), together with their repaired Lean 4 statements and compiling counterexamples to the unamended formulations.

---

### 1. Strict Slater Regularity and Multiplier Nonnegativity in the $\mathcal{S}$-Lemma (``, `proof.tex:3-5`)

- **Compiled source location**: Appendix, Lemma (``, `proof.tex`, lines 3–5), citing V. A. Yakubovich, *"S-procedure in nonlinear control theory"*, Vestnik Leningrad Univ. Math. 4, pp. 73–93 (1977; cited as 1997), Theorem 2.
- **Source statement**: For quadratic functions $q_a(x)$ and $q_b(x)$, assuming $\exists \bar{x}$ such that $q_a(\bar{x}) \ge 0$, the implication $q_a(x) \ge 0 \implies q_b(x) \ge 0$ holds for all $x$ if and only if $q_b(x) \ge \gamma q_a(x)$ (with the existential quantifier and sign constraint $\gamma \ge 0$ left implicit).
- **Mathematical note**: In Yakubovich's Theorem 2, the regularity condition is the **strict** Slater inequality $\exists \bar{x},\; q_a(\bar{x}) > 0$, and the multiplier satisfies $\gamma \ge 0$. Under the weak inequality $q_a(\bar{x}) \ge 0$, the necessity direction fails: for $q_a(x_0, x_1) = -(x_0^2 + x_1^2)$ and $q_b(x_0, x_1) = -x_0$ on $\mathbb{R}^2$, $\bar{x} = (0, 0)$ satisfies $q_a(0, 0) = 0 \ge 0$ and $q_a(x) \ge 0 \implies x = 0 \implies q_b(x) = 0 \ge 0$, yet for any $\gamma \in \mathbb{R}$, evaluating $\gamma q_a(x) \le q_b(x)$ at $x = (1, 0)$ forces $\gamma \ge 1$, after which evaluating at $x = ((2\gamma)^{-1}, 0)$ yields $-\frac{1}{4\gamma} \le -\frac{1}{2\gamma}$, a contradiction. Note that in the paper's application to Theorem 3.1 (`proof.tex:30`), $q_a(\mathbf{a}) = 1 - \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a}$ satisfies $q_a(0) = 1 > 0$, so the proof of Theorem 3.1 satisfies the strict Slater hypothesis without modification.
- **Lean formalization**:
  - Repaired statement: `Papers.arxiv_2109_02954.yakubovich_s_lemma_iff` (`Papers/arxiv_2109_02954/ImpactAssessment.lean`).
  - Compiling counterexample under weak Slater $q_a(\bar{x}) \ge 0$: `Papers.arxiv_2109_02954.s_lemma_weak_slater_counterexample` (`Papers/arxiv_2109_02954/ImpactAssessment.lean`).

---

### 2. Positivity of Optimal Impact $\gamma^* > 0$ for the Necessity Direction of Lemma 4.2 (``, `4_Framework_attack.tex:57-59` and `proof.tex:91-120`)

- **Compiled source location**: Section IV.A, Lemma (``, `4_Framework_attack.tex`, lines 57–59) and Appendix proof (`proof.tex`, lines 91–120).
- **Source statement**: Let $\gamma^*$ be the optimal value of `\eqref{opti_oog_dual}`. Then any attack vector of the form `\eqref{attack_DP}` ($a^*[k] = -K_k x[k] + G_k v[k]$) is optimal to `\eqref{opti_oog_primal}` if and only if $\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 1$.
- **Mathematical note**: The sufficiency direction ($\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 1 \implies \mathbf{a}^*(\mathbf{v})$ is globally optimal for `\eqref{opti_oog_primal}`) holds for all $\gamma^* \ge 0$, as proved via the Karush–Kuhn–Tucker conditions in `proof.tex:94-120`. For the necessity direction, equation `\eqref{KKT_4_s2}` (`proof.tex:112`) gives $\|\mathcal{T}_{pv} \mathbf{v}\|_2^2 = \gamma^* (\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v})$, so primal optimality ($\|\mathcal{T}_{pv} \mathbf{v}\|_2^2 = \gamma^*$) yields $\gamma^* (\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} - 1) = 0$. When $\gamma^* > 0$ (i.e. $\mathcal{T}_p \ne 0$), this implies $\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 1$. In the degenerate case $\gamma^* = 0$ (when $\mathcal{T}_p = 0$, e.g. $C_p = 0$ and $D_p = 0$), every feasible choice of $\mathbf{v}$ with $\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} \le 1$ (such as $\mathbf{v} = 0$, where $\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 0 \ne 1$) achieves the optimal objective value $0$.
- **Lean formalization**:
  - Unconditional sufficiency for all $\gamma^* \ge 0$: `Papers.arxiv_2109_02954.lemma_primal_attack_of_unit_energy` (`Papers/arxiv_2109_02954/PrimalOptimality.lean`).
  - Full equivalence under $0 < \gamma^*$: `Papers.arxiv_2109_02954.lemma_primal_attack_iff` (`Papers/arxiv_2109_02954/PrimalOptimality.lean`).
  - Compiling counterexample at $\gamma^* = 0$: `Papers.arxiv_2109_02954.lemma_primal_attack_zero_gamma_counterexample` (`Papers/arxiv_2109_02954/PrimalOptimality.lean`).

---

### 3. Terminal Index $k = N_h + 1$ in Lemma 4.3 (``, `4_Framework_attack.tex:78-90`)

- **Compiled source location**: Section IV.B, Lemma (``, `4_Framework_attack.tex`, lines 78–90), referencing the GRE `\eqref{ricatti}` (`4_Framework_attack.tex:44-47`) with terminal condition $X_{N_h + 1} = 0$.
- **Source statement**: There exists a solution to the GRE `\eqref{ricatti}` iff $R + B_{cl}^T X_k B_{cl} \ge 0$ (`\eqref{con_1}`) and $\ker(R + B_{cl}^T X_k B_{cl}) \subseteq \ker(S + A_{cl}^T X_k B_{cl})$ (`\eqref{con_2}`) hold for all $k \in \{1, \dots, N_h\}$.
- **Mathematical note**: Because the backward GRE recursion `\eqref{ricatti}` computes $X_k$ from $X_{k+1}$ for $k = N_h, \dots, 0$ starting from $X_{N_h + 1} = 0$, the admissibility conditions `\eqref{con_1}`–`\eqref{con_2}` must hold for $X_1, \dots, X_{N_h + 1}$ (including the terminal index $k = N_h + 1$, where $R + B_{cl}^T X_{N_h + 1} B_{cl} = R \succeq 0$ and $\ker(R) \subseteq \ker(S)$). Checking only $k \in \{1, \dots, N_h\}$ is insufficient: for the 1-state Lagrangian system $N_h = 1$, $A_{cl} = 0$, $B_{cl} = 1$, $C_p = 0$, $D_p = 1$, $C_r = 4$, $D_r = 0$, $\gamma = 1$ ($Q = [16]$, $S = 0$, $R = [-1]$), admissibility holds at $k = 1$ ($X_1 = [16]$, $R + B_{cl}^T X_1 B_{cl} = [15] \succeq 0$) while failing at $k = 2 = N_h + 1$ ($X_2 = 0$, $R = [-1] \not\succeq 0$), and the horizon-1 cost from $x[0] = 0$ is unbounded below. Note that the paper's own proof of Lemma 4.4 (`proof.tex:124-127`) applies `\eqref{con_1}` at the terminal zero matrix.
- **Lean formalization**:
  - Repaired full-horizon equivalence over $X_1, \dots, X_{N_h + 1}$: `Papers.arxiv_2109_02954.lemma_DP_sol_exist_iff` and `Papers.arxiv_2109_02954.lemma_DP_sol_exist_subhorizon_iff` (`Papers/arxiv_2109_02954/BoundedImpactDP.lean`).
  - Compiling counterexample when omitting $k = N_h + 1$: `Papers.arxiv_2109_02954.lemma_DP_sol_exist_terminal_step_necessary` (`Papers/arxiv_2109_02954/BoundedImpactDP.lean`).

---

### 4. Full-Space vs. Reachable-Subspace GRE Admissibility at $\gamma^*$ (`4_Framework_attack.tex:95`)

- **Compiled source location**: Section IV.B, remark immediately following Lemma 4.3 (`4_Framework_attack.tex`, line 95).
- **Source statement**: *"A consequence of Lemma 4.3 is that, when `\eqref{con_1}` and `\eqref{con_2}` does not hold, the value of `\eqref{lagrange}` (and consequently `\eqref{opti_oog_primal}` due to strong duality) is unbounded."*
- **Mathematical note**: Full-space GRE admissibility `\eqref{con_1}`–`\eqref{con_2}` characterizes boundedness of `\eqref{indefinite_formulation}` over **all** initial states $x[0] \in \mathbb{R}^{n_x}$ (`lemma_DP_sol_exist_subhorizon_iff`), whereas under Assumption 2.1 ($x[0] = 0$), boundedness of `\eqref{lagrange}` and dual LMI feasibility $\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p \succeq 0$ are equivalent to **reachable-subspace** GRE admissibility (`IsReachableAdmissibleGRE`: `\eqref{con_1}` together with $x^T (S + A_{cl}^T X_{k+1} B_{cl}) w = 0$ for every $w \in \ker(R + B_{cl}^T X_{k+1} B_{cl})$ and every state $x$ reachable at step $k$ from $x[0] = 0$). For the 1-state system $A_{cl} = 1$, $B_{cl} = 1$, $C_p = 1$, $D_p = 0$, $C_r = 0$, $D_r = 1$ over horizon $N_h = 1$, Assumption 2.1 and Assumption 4.1 hold with finite optimal impact $\gamma^* = 1 > 0$ (and `IsReachableAdmissibleGRE` holds, so Theorem 4.1 and Lemma 4.2 hold at $x[0] = 0$), yet full-space condition `\eqref{con_2}` fails at $k = 1$ ($R + B_{cl}^T X_1 B_{cl} = 0$ while $S + A_{cl}^T X_1 B_{cl} = -1 \ne 0$).
- **Lean formalization**:
  - Exact equilibrium characterization and equilibrium Theorem 4.1: `Papers.arxiv_2109_02954.isReachableAdmissibleGRE_lagrange_iff_posSemidef` and `Papers.arxiv_2109_02954.thm_DP_equilibrium` (`Papers/arxiv_2109_02954/ReachableRiccati.lean`).
  - Compiling counterexample showing bounded impact ($\gamma^* = 1 > 0$) with full-space `\eqref{con_2}` failing: `Papers.arxiv_2109_02954.thm_DP_nonEquilibrium_counterexample` (`Papers/arxiv_2109_02954/ReachableRiccati.lean`).
