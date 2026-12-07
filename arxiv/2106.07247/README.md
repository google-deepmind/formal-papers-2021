# Age of Information for Multiple-Source Multiple-Server Networks (`arXiv:2106.07247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Age of Information for Multiple-Source Multiple-Server Networks*
- **Author(s)**: Alireza Javani, Marwen Zorgui, Zhiying Wang
- **Copyright**: Copyright © 2021 Alireza Javani, Marwen Zorgui, Zhiying Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07247 (`arXiv:2106.07247v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview and Scope

This directory formalizes the mathematical definitions, algorithms, lemmas, corollaries, examples,
and theorems of `arXiv:2106.07247v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external megatheorems.

The paper analyzes the average Age of Information (AoI) in a status-updating network with $m$
independent information sources, $n$ independent parallel servers operating under a
Last-Come-First-Serve with preemption in service (LCFS) discipline, and a common destination
monitor. Using the Stochastic Hybrid System (SHS) framework of Yates (2018) with virtual server
orderings, fake updates, and fake preemptions, the formalization covers:

1. **System Model and Stochastic Hybrid Systems (Section II)**:
   - Multi-source, multi-server network rate parameters ($\lambda_j^{(i)}$ and $\mu_j$),
     homogeneous and heterogeneous network classifications, instantaneous AoI
     $\Delta(t) = t - u(t)$, useful versus obsolete status updates (Figure 2, receipt order
     $T_1 < T_3 < T_4 < T_2 < T_6 < T_5$), and time-average / ensemble-average AoI with Cesàro
     convergence.
   - Probability-space discrete-state probabilities $\pi_q(t) = P[q(t) = q]$ and state-age
     correlation vectors $\mathbf{v}_q(t) = \mathbb{E}[\mathbf{x}(t)\delta_{q, q(t)}]$ on
     $(\Omega, P)$, linear Stochastic Hybrid Systems (`SHS`), Markov chain global balance and
     self-loop cancellation, Yates's steady-state correlation equations
     $\mathbf{v}_q \sum_{l \in L_q} \lambda(l) = \mathbf{b}_q \pi_q + \sum_{l \in L'_q} \lambda(l) \mathbf{v}_{q_l} A_l$,
     forward SHS first-moment differential equations and asymptotic trajectory convergence, and
     Lemma 1.
   - Running 2-server, 1-source heterogeneous SHS model (Example 1).
2. **Single-Source Homogeneous Networks (Section III-A)**:
   - Reduction to a single discrete state $\mathcal{Q} = \{0\}$ with $2n$ virtual-server arrival
     and service delivery transitions (Figure 3, Table I).
   - Existence, uniqueness, strict positivity, closed-form evaluation, and forward trajectory
     convergence of the steady-state correlation vector $\mathbf{v} = (v_0, v_1, \dots, v_n)$ and
     average AoI (Theorem 1, Eq. (8)):
     $$\Delta = \frac{1}{\mu} \left[
       \frac{1}{n\rho} \sum_{j=1}^{n-1} \prod_{i=1}^j \frac{\rho(n - i + 1)}{i + (n - i)\rho}
       + \frac{1}{n\rho}
       + \frac{1}{n^2} \prod_{i=1}^{n-1} \frac{\rho(n - i + 1)}{i + (n - i)\rho}
     \right], \quad \rho = \frac{\lambda}{\mu},$$
     together with the explicit $n = 1$ specialization (`homoSingleAoI_one`).
3. **Multi-Source Homogeneous Networks (Section III-B)**:
   - Single-state linear SHS `homoMultiSHS` with $3n$ transitions representing Source $1$ arrivals
     (rate $\lambda^{(1)}$), other-source arrivals (rate
     $\overline{\lambda^{(1)}} = \sum_{i' \ne 1} \lambda^{(i')}$), and service completions (rate
     $\mu$).
   - Recursive solution of the $(n + 1)$-variable SHS system and forward trajectory convergence via
     Algorithm 1 and Theorem 2, proving strict positivity $c_i > 0, d_i < 0$ in Part 1,
     $a_i > 0, b_i < 0$ in Part 2 (repaired according to Eq. (37) of the proof; see
     [Formalization Notes](#formalization-notes)), and $v_i > 0$ for all $0 \le i \le n$.
   - Closed-form average AoI for $m$ sources and $n = 2$ servers (Corollary 1):
     $$\Delta_i = \frac{1}{2(\lambda + \mu)} + \frac{\lambda + \mu}{2\mu \lambda^{(i)}},$$
     and global optimality of the square-root-weighted arrival-rate allocation
     ${\lambda^{(i)}}^* = \frac{\lambda \sqrt{w_i}}{\sum_{j=1}^m \sqrt{w_j}}$ minimizing
     $\sum_{i=1}^m w_i \Delta_i$ subject to $\sum_{i=1}^m \lambda^{(i)} = \lambda$ (Theorem 3).
4. **Single-Source Heterogeneous Networks (Section IV and Appendix A)**:
   - Permutation state space $\mathcal{Q} = S_n$ of cardinality $n!$ tracking physical server age
     orderings $x_{q_1} \le x_{q_2} \le \dots \le x_{q_n}$, $j$-increasing coset decompositions,
     odd/even permutations, shift permutations $h_i$ and $g_{j,k}$, tail-sorting operator
     $\mathrm{Incr}_j$, and the column-operation permutation identities of Lemma 7.
   - Explicit Plackett-Luce stationary distribution
     $\pi_q = \prod_{k=1}^{n-1} \frac{\lambda_{q_k}}{\sum_{j=k}^n \lambda_{q_j}}$ and global
     balance (Lemma 2), coordinate reordering equivalence between Yates's SHS balance equations on
     `heteroSHS` and Eq. (51), and $(n+1)! \times (n+1)!$ matrix representation
     $T \mathbf{v} = \boldsymbol{\pi}$ (Lemma 3).
   - Block triangular decomposition into fixed-suffix $T_0$-type subsystems (Algorithm 2, Lemma 4)
     and Claim C1 / Claim C2 / Algorithm 3 recursive forward-backward column/row elimination via
     $T_j, R_j, T_j''$ (Appendix A).
   - Column-sum AoI identity $\sum_q v_q^{(0)} = (\sum_q c_q^{(0)}) / (\sum_{i=1}^n \mu_i)$
     (Lemma 5).
   - Strict positivity and non-negativity of `HeteroSolver` outputs (Lemma 6).
   - General $n$-server heterogeneous steady-state and trajectory AoI (Theorem 4; see
     [Formalization Notes](#formalization-notes) for Lines 4 & 6 of Algorithm 2).
   - Explicit solutions, elimination matrices, general-system submatrix and trajectory bridges, and
     average AoI formulas for $n = 2$ and $n = 3$ heterogeneous servers (Examples 2 and 3, and
     Theorem 5; see [Formalization Notes](#formalization-notes) for Eq. (76) of Example 3),
     together with the four-regime (plus equal-service-rate and boundary) optimal arrival-rate
     allocation ${\lambda_1}^*, {\lambda_2}^*$ minimizing $\Delta$ under
     $\lambda_1 + \lambda_2 = \lambda$ for $n = 2$ heterogeneous servers (Theorem 6).

*(Note: Numerical simulation plots and the empirical FCFS numerical table in Table II are
non-theorem simulation illustrations; all mathematical definitions, algorithms, lemmas, examples,
corollaries, and theorems in the compiled paper are formalized.)*

---

## Section-to-Module Mapping

| Paper Section | Module | Main Declarations |
| :--- | :--- | :--- |
| Section II (Network model, AoI trajectories, Figure 2) | `Papers/arxiv_2106_07247/Preliminaries.lean` | `MultiSourceNetwork`, `mkHomogeneousNetwork`, `otherSourceArrivalRate`, `trafficIntensity`, `instAoI`, `updateGenTime`, `IsUsefulUpdate`, `figure2_six_update_useful_trace`, `HasTimeAverageAoI`, `HasEnsembleAverageAoI`, `hasTimeAverageAoI_of_hasEnsembleAverageAoI` |
| Section II (Probability-space correlations, SHS ODEs, Lemma 1) | `Papers/arxiv_2106_07247/StochasticHybridSystem.lean` | `shsStateProb`, `shsStateAgeCorr`, `integral_monitor_age_eq_shsAverageAoI`, `SHS`, `SHS.IsStationaryDist`, `SHS.IsSHSMomentODE`, `SHS.IsYatesBalance`, `SHS.IsYatesSolution`, `shsAverageAoI`, `SHS.yates_shs_average_aoi`, `SHS.yates_shs_average_aoi_prob` |
| Section II (Running 2-server 1-source SHS model, Example 1) | `Papers/arxiv_2106_07247/StochasticHybridSystem.lean` | `example1SHS` |
| Section III-A (Table I, Theorem 1, Eq. (8)) | `Papers/arxiv_2106_07247/HomogeneousSingleSource.lean` | `homoArrivalMap`, `homoArrivalMatrix`, `homoDeliveryMap`, `homoDeliveryMatrix`, `homoSingleSHS`, `homoSingleW`, `homoSingleV`, `homoSingleAoI`, `isYatesSolution_homoSingleV`, `homoSingle_average_aoi_eq`, `homoSingle_trajectory_average_aoi_eq`, `homoSingleAoI_one` |
| Section III-B (General $n$, Algorithm 1, Theorem 2) | `Papers/arxiv_2106_07247/HomogeneousMultiSource.lean` | `homoMultiSHS`, `IsHomoMultiSHSSolution`, `isYatesBalance_homoMultiSHS_iff`, `homoMultiC`, `homoMultiD`, `homoMultiV1`, `homoMultiA`, `homoMultiB`, `homoMultiNextV`, `homoMultiV`, `homoMultiAoI`, `homoMulti_theorem2`, `homoMulti_average_aoi_eq`, `homoMulti_trajectory_average_aoi_eq`, `homoMultiAlg1Literal_ne_shsSolution_n3` |
| Section III-B ($n = 2$, Corollary 1, Theorem 3) | `Papers/arxiv_2106_07247/HomogeneousTwoServerOpt.lean` | `homoMultiTwoServerAoI`, `homoMulti_two_servers_aoi_eq`, `homoMulti_two_servers_aoi_source_eq`, `homoMultiWeightedAoI`, `homoMultiSupportWeightedAoI`, `homoMultiOptimalRate`, `homoMultiWeightedAoI_ge_optimal`, `homoMultiWeightedAoI_eq_optimal_iff`, `homoMultiSupportWeightedAoI_ge_optimal`, `homoMultiSupportWeightedAoI_eq_optimal_iff` |
| Section IV-B & Appendix A (Permutations, $j$-increasing order, Lemma 7) | `Papers/arxiv_2106_07247/HeterogeneousPermutations.lean` | `PermState`, `IsJIncreasing`, `IsOddPerm`, `IsEvenPerm`, `permH`, `permHInv`, `incomingPermSet`, `permG`, `permIncr`, `existsUnique_permG_of_isJIncreasing`, `permIncr_permH_of_lt`, `permIncr_permH_permG_of_lt`, `permIncr_permH_eq_permH_succ_permG`, `permIncr_permH_eq_permH_base_permG`, `permIncr_permH_eq_permH_permG_of_gt` |
| Section IV-C (Lemma 2, Eq. (51), Lemma 3) | `Papers/arxiv_2106_07247/HeterogeneousStationaryMatrix.lean` | `heteroStationaryDist`, `sum_heteroStationaryDist`, `heteroStationaryDist_balance`, `heteroSHS`, `isStationaryDist_heteroSHS`, `heteroReorder`, `IsHeteroGeneralEqSolution`, `isYatesBalance_heteroSHS_iff_isHeteroGeneralEqSolution`, `heteroMatrixT`, `isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT` |
| Section IV-C (Block structure of $T$ and $T_0$ subsystems, Lemma 4) | `Papers/arxiv_2106_07247/HeterogeneousSubblockT0.lean` | `heteroMatrixT0`, `sum_vec_of_mulVec_heteroMatrixT0`, `heteroLevelMatrix`, `heteroLevelMatrix_eq_zero_of_suffix_ne`, `heteroLevelMatrix_extendPrefix`, `isUnit_det_heteroMatrixT0` |
| Appendix A (Claim C1 and column/row reduction via $T_j, R_j, T_j''$) | `Papers/arxiv_2106_07247/HeterogeneousColumnReduction.lean` | `heteroMatrixTj`, `heteroMatrixRj`, `heteroMatrixTjDoublePrime`, `heteroStageVec`, `heteroColVar`, `heteroColumnReduction_iff`, `heteroStageVec_mul_heteroMatrixTj`, `heteroStageVec_pred_refl_eq_div`, `isUnit_det_heteroSubmatrixTj`, `isUnit_det_heteroSubmatrixRj` |
| Section IV-C & Appendix A (Algorithm 3, Claim C2, Lemma 5) | `Papers/arxiv_2106_07247/HeterogeneousAlgorithms.lean` | `heteroBackwardStep`, `heteroBackwardLoop`, `heteroSolver`, `sum_heteroSolver` |
| Section IV-C & Appendix A (Positivity of `HeteroSolver`, Lemma 6) | `Papers/arxiv_2106_07247/HeterogeneousAlgorithms.lean` | `heteroSolver_nonneg`, `heteroSolver_pos` |
| Section IV-C & Appendix A (Algorithm 2, Theorem 4) | `Papers/arxiv_2106_07247/HeterogeneousAlgorithms.lean` | `heteroAlg2Level`, `heteroAlg2Solution`, `heteroAlg2AoI`, `isHeteroGeneralEqSolution_heteroAlg2Solution`, `heteroAlg2LiteralSameLevelAoI_n2`, `heteroAlg2LiteralPlusSignAoI_n2`, `heteroGeneral_existsUnique_solution`, `heteroSHS_average_aoi_eq`, `heteroSHS_trajectory_average_aoi_eq` |
| Section IV-D (Example 2, Theorem 5) | `Papers/arxiv_2106_07247/HeterogeneousTwoServers.lean` | `heteroTwoServerPi12`, `heteroTwoServerPi21`, `IsHeteroTwoServerSHSSolution`, `heteroTwoServerMatrixT`, `heteroTwoServerAoI`, `isHeteroTwoServerSHSSolution_unique`, `heteroTwoServer_average_aoi_eq`, `isHeteroGeneralEqSolution_two_iff`, `heteroSHS_two_servers_aoi_eq`, `heteroTwoServer_trajectory_average_aoi_eq` |
| Section IV-D (Example 3, $n = 3$ 24-equation system and elimination, Eqs. (70)–(78)) | `Papers/arxiv_2106_07247/HeterogeneousThreeServers.lean` | `IsHeteroThreeServerSHSSolution`, `heteroThreeServerMatrixT0`, `heteroThreeServerMatrixT1`, `heteroThreeServerMatrixR1`, `heteroThreeServerMatrixT2pp`, `heteroThreeServerMatrixR2`, `heteroThreeServerT0_elim_iff`, `heteroThreeServerT1_elim_iff`, `heteroThreeServerExplicitState`, `isHeteroThreeServerSHSSolution_unique`, `heteroThreeServer_average_aoi_eq`, `heteroThreeServerLiteralE3_counterexample` |
| Section IV-D ($n = 3$ general-framework submatrix and trajectory bridges) | `Papers/arxiv_2106_07247/HeterogeneousThreeServerBridges.lean` | `heteroThreePermEquiv`, `heteroStationaryDist_three`, `isHeteroGeneralEqSolution_three_iff`, `heteroThreeServerMatrixT0_eq_submatrix`, `heteroThreeServerMatrixT1pp_eq_submatrix`, `heteroThreeServerMatrixT2pp_eq_submatrix`, `heteroStageVec_three_one`, `heteroStageVec_three_two`, `heteroAlg2Solution_three_eq`, `heteroSHS_three_servers_aoi_eq`, `heteroThreeServer_trajectory_average_aoi_eq` |
| Section IV-D (Theorem 6, Eq. (80)) | `Papers/arxiv_2106_07247/HeterogeneousOptimalRates.lean` | `heteroOptC`, `heteroOptQuad`, `heteroOptRoot1`, `heteroOptLambda1`, `heteroOptLambda2`, `heteroTwoServerAoI_zero_left`, `heteroTwoServerAoI_zero_right`, `heteroTwoServerAoI_optimal_lambda`, `heteroTwoServerAoI_eq_optimal_iff`, `heteroTwoServerAoI_optimal_eq_service` |
| Umbrella | `Papers/arxiv_2106_07247.lean` | Re-exports all fourteen modules above |

## Formalization Notes

This section records three formula discrepancies identified in the compiled LaTeX source of
Alireza Javani, Marwen Zorgui, and Zhiying Wang, *"Age of Information for Multiple-Source
Multiple-Server Networks"*, `arXiv:2106.07247v1` (2021), together with their compiling
positive-rate counterexamples, the repaired statements formalized under standard Lean axioms, and
minor notation clarifications.

---

### 1. Part 2 Recurrence in Algorithm 1 (lines 598–609; Theorem 2, lines 617–800 of `arXiv:2106.07247v1`)

#### Source Statement (`main.tex`, lines 598–609 and 757–798 of `arXiv:2106.07247v1`)

In Section III-B of `arXiv:2106.07247v1`, Algorithm 1 computes the steady-state correlation vector
$\mathbf{v} = (v_0, v_1, \dots, v_n)$ and average Age of Information $\Delta_1 = v_0$ of Source $1$
in an $m$-source, $n$-server homogeneous LCFS network by solving the SHS balance system Eq. (16).

- **Part 1** of Algorithm 1 (lines 587–596) expresses every consecutive difference
  $w_j = v_j - v_{j-1}$ ($2 \le j \le n + 1$, where $v_{n+1} \triangleq v_0$) in the affine form
  $w_j = c_j v_1 + d_j$ and solves for $v_1$ via Eq. (33).
- **Part 2** of Algorithm 1 (lines 598–609) then computes $v_j$ for $j = 2, \dots, n$ by expressing
  $w_k = a_k v_j + b_k$ for $k = j, \dots, n + 1$ with base values $a_j = 1, b_j = -v_{j-1}$ and
  inner-loop updates (lines 603–606):
  $$a_{k+1} = \frac{n - k + 1}{k \overline{\lambda^{(1)}}} a_k +
    \frac{\mu}{k \overline{\lambda^{(1)}}} \sum_{l=2}^{k} (l - 1) a_l,$$
  $$b_{k+1} = \frac{-1}{k \overline{\lambda^{(1)}}} +
    \frac{n - k + 1}{k \overline{\lambda^{(1)}}} b_k +
    \frac{\mu}{k \overline{\lambda^{(1)}}} \sum_{l=2}^{k} (l - 1) b_l.$$

#### Discrepancy Analysis

Comparing lines 603–606 of Algorithm 1 against Eq. (37) (lines 757–765) in the authors' proof of
Theorem 2 in `arXiv:2106.07247v1` shows two transcription differences between the proof derivation
and the printed pseudocode in Part 2:

1. In the proof (Eq. (37), lines 757–764), the difference identity for $i = k \ge j$ is:
   $$1 + k \overline{\lambda^{(1)}} w_{k+1}
     = (n - k + 1) \lambda^{(1)} w_k
       + \mu \sum_{r=1}^{j-1} \left( \sum_{l=j+1}^{k} w_l + v_j - v_r \right)
       + \mu \sum_{r=j}^{k-1} \sum_{l=r+1}^{k} w_l$$
   $$= (n - k + 1) \lambda^{(1)} w_k
       + \mu \sum_{l=j+1}^{k} (l - 1) w_l
       + \mu (j - 1) v_j - \mu \sum_{r=1}^{j-1} v_r.$$
   In lines 603 and 605 of Algorithm 1, the factor $\lambda^{(1)}$ multiplying $(n - k + 1)$ is
   omitted from the leading ratio $\frac{(n - k + 1)\lambda^{(1)}}{k \overline{\lambda^{(1)}}}$.
2. In lines 604 and 606 of Algorithm 1, the summation index starts at $l = 2$ rather than $l = j$.
   When $j = 2$, $a_2 = 1$ and $b_2 = -v_1$, so $\mu(j - 1)v_j = \mu(1 \cdot a_2)v_2$ and
   $-\mu \sum_{r=1}^{j-1} v_r = \mu(1 \cdot b_2)$, making the $l = 2$ term coincide with the
   $r < j$ contribution. For $j \ge 3$, however, the affine representation $w_l = a_l v_j + b_l$
   is initialized at $l = j$, and the $r \in \{1, \dots, j - 1\}$ terms contribute
   $\mu(j - 1)v_j = \mu(j - 1)a_j v_j$ to the slope and $-\mu \sum_{r=1}^{j-1} v_r$ to the constant
   term.
   (Additionally, in Eq. (42) on line 797 of the proof text, the upper summation limit is printed
   as $n$, whereas line 608 of Algorithm 1 and Eq. (41) on line 793 include the $i = n + 1$ term
   $w_{n+1} = \frac{(n + 1) - 1}{n} w_{n+1}$.)

#### Formal Counterexamples and Repaired Statement in Lean

In `Papers/arxiv_2106_07247/HomogeneousMultiSource.lean`:

- **Benchmark SHS Solution (`Papers.arxiv_2106_07247.homoMultiV_n3_unit_rates`)**:
  For $n = 3$ servers and $m = 2$ sources with unit positive rates
  $\lambda^{(1)} = 1, \overline{\lambda^{(1)}} = 1, \mu = 1$, the unique solution to the SHS linear
  system Eq. (16) (`homoMultiSHS 3 1 1 1`) is
  $$(v_0, v_1, v_2, v_3) = \left(\frac{23}{19}, \frac{28}{57}, \frac{55}{57}, \frac{67}{57}\right),
    \quad \Delta_1 = v_0 = \frac{23}{19} = \frac{207}{171}.$$
- **Counterexamples Across Literal Interpretations**:
  1. `Papers.arxiv_2106_07247.homoMultiAlg1Literal_ne_shsSolution_n3`: under imperative carryover
     of $(a_2, b_2)$ from the $j = 2$ outer step at $n = 3, \lambda^{(1)} = \overline{\lambda^{(1)}} = \mu = 1$
     (where $\lambda^{(1)} = 1$ isolates the $l = 2$ summation-index discrepancy at $j = 3$), lines
     603–606 yield $v_3 = \frac{65}{57} \ne \frac{67}{57}$ and $\Delta_1 = \frac{205}{171} \ne \frac{23}{19}$,
     which does not satisfy `IsHomoMultiSHSSolution 3 1 1 1`.
  2. `Papers.arxiv_2106_07247.homoMultiAlg1ZeroInit_ne_shsSolution_n3`: if uninitialized entries
     $a_2 = b_2 = 0$ are used at $j = 3$ for $n = 3, \lambda^{(1)} = \overline{\lambda^{(1)}} = \mu = 1$,
     lines 603–606 yield $v_3 = \frac{362}{285} \ne \frac{67}{57}$ and
     $\Delta_1 = \frac{118}{95} \ne \frac{23}{19}$, which also does not satisfy
     `IsHomoMultiSHSSolution 3 1 1 1`.
  3. `Papers.arxiv_2106_07247.homoMultiAlg1Literal_j2_ne_shsSolution_n3`: even at $j = 2$ (where
     $l = 2$ agrees with $l = j$), for $n = 3, \lambda^{(1)} = 2, \overline{\lambda^{(1)}} = 1, \mu = 1$,
     omitting $\lambda^{(1)}$ from the leading factor yields $v_2 = \frac{668}{969}$, whereas the
     unique SHS solution has $v_2 = \frac{26}{51}$.
- **Repaired Recursion and Theorem 2 (`Papers.arxiv_2106_07247.homoMultiA`,
  `Papers.arxiv_2106_07247.homoMultiB`, `Papers.arxiv_2106_07247.homoMultiNextV`,
  `Papers.arxiv_2106_07247.homoMulti_theorem2`,
  `Papers.arxiv_2106_07247.homoMulti_average_aoi_eq`)**:
  Using the recurrence derived in Eq. (37) of the authors' proof:
  $$a_{k+1} = \frac{(n - k + 1)\lambda^{(1)}}{k \overline{\lambda^{(1)}}} a_k +
    \frac{\mu}{k \overline{\lambda^{(1)}}} \sum_{l=j}^{k} (l - 1) a_l,$$
  $$b_{k+1} = \frac{-1}{k \overline{\lambda^{(1)}}} +
    \frac{(n - k + 1)\lambda^{(1)}}{k \overline{\lambda^{(1)}}} b_k +
    \frac{\mu}{k \overline{\lambda^{(1)}}}
      \left(\sum_{l=j+1}^{k} (l - 1) b_l - \sum_{r=1}^{j-1} v_r\right),$$
  we prove that $a_i > 0$ and $b_i < 0$ for all $j \le i \le n + 1$
  (`homoMultiA_pos`, `homoMultiB_neg`) and that `homoMultiV n lam₁ lamBar μ` is the unique, strictly
  positive Yates balance solution to `homoMultiSHS n lam₁ lamBar μ`.

---

### 2. Block-Elimination Index Set and Sign in Algorithm 2 (Section IV-C, lines 1383–1386 of `arXiv:2106.07247v1`)

#### Source Statement (`main.tex`, lines 1379–1395 of `arXiv:2106.07247v1`)

In Section IV-C of `arXiv:2106.07247v1`, Algorithm 2 solves the $(n + 1)! \times (n + 1)!$ linear
system $T \mathbf{v} = \boldsymbol{\pi}$ for an $n$-server heterogeneous network by iterating
$i = 1, \dots, n$ (and finally $i = 0$) over fixed-suffix cosets of permutations with
$(q_i, \dots, q_n) = (c_i, \dots, c_n)$:

- **Line 3** (line 1383) sets
  $N \gets \{(q, i) : (q_i, \dots, q_n) = (c_i, \dots, c_n)\}$, the current $(i - 1)!$-element
  coset block at rank level $i$, and **Line 5** (line 1385) solves
  $T(N, N)\mathbf{v}(N) = \mathbf{c}(N)$ via Algorithm 3 (`HeteroSolver`).
- **Line 4** (line 1384) sets
  $\overline{N} \gets \{(q, i) : (q_i, \dots, q_n) \ne (c_i, \dots, c_n)\}$, restricting
  $\overline{N}$ to the same second index $i$.
- **Line 6** (line 1386) updates the right-hand side as
  $\mathbf{c}(\overline{N}) \gets \mathbf{c}(\overline{N}) + T(\overline{N}, N)\mathbf{v}(N)$.

#### Discrepancy Analysis

Comparing Lines 4 and 6 of Algorithm 2 against Eq. (51) (lines 1296–1299), Lemma 3 (lines
1344–1367), and Lemma 4 (lines 1434–1453) shows two discrepancies in the block-elimination update:

1. At any fixed rank level $i \in \{1, \dots, n\}$, the off-coset same-level entries of $T$ vanish
   identically: $T((q, i), (p, i)) = 0$ whenever $(q_i, \dots, q_n) \ne (p_i, \dots, p_n)$
   (`sum_heteroMatrixT_sameLevel_offCoset_eq_zero`). Consequently, restricting $\overline{N}$ in
   Line 4 to nodes with the same second index $i$ makes $T(\overline{N}, N) = 0$ identically and
   never propagates the solved block $\mathbf{v}(N)$ into later levels. In Lemma 3, the nonzero
   off-diagonal entries in columns $N$ (at level $i$) lie in unsolved rows $(q', i')$ with higher
   rank index $i' > i$ (at $i' = i + 1$ via incoming permutation transitions $-\lambda_{q'_1}$ and
   at all $i' > i$ via service completions $-\mu_{q'_i}$) and in monitor rows $(q', 0)$ (via
   service completions $-\mu_{q'_i}$). Thus $\overline{N}$ must be the set of remaining unsolved
   nodes (levels $i' > i$ and monitor level $0$).
2. In $T\mathbf{v} = \boldsymbol{\pi}$, eliminating the solved block $\mathbf{v}(N)$ from the
   remaining rows $\overline{N}$ moves $T(\overline{N}, N)\mathbf{v}(N)$ from the left-hand side to
   the right-hand side, giving
   $\mathbf{c}(\overline{N}) \gets \mathbf{c}(\overline{N}) - T(\overline{N}, N)\mathbf{v}(N)$
   (which adds positive terms because the off-diagonal entries of $T$ are non-positive). Writing
   $+$ instead of $-$ in Line 6 subtracts those positive terms from $\mathbf{c}(\overline{N})$.

#### Formal Counterexamples and Repaired Statement in Lean

In `Papers/arxiv_2106_07247/HeterogeneousAlgorithms.lean`:

- **Benchmark SHS Solution (`Papers.arxiv_2106_07247.heteroAlg2AoI_n2_unit_rates`)**:
  For $n = 2$ servers with unit positive rates $\lambda_1 = \lambda_2 = \mu_1 = \mu_2 = 1$, the
  unique SHS solution has average Age of Information $\Delta = \frac{5}{4}$.
- **Counterexamples**:
  1. `Papers.arxiv_2106_07247.heteroAlg2LiteralSameLevelAoI_n2`: restricting $\overline{N}$ to
     the same second index $i$ (so that $T(\overline{N}, N) = 0$ and $\mathbf{c}$ remains
     $\boldsymbol{\pi}$ at later levels and level $0$) at
     $n = 2, \lambda_1 = \lambda_2 = \mu_1 = \mu_2 = 1$ yields $\frac{1}{2} \ne \frac{5}{4}$.
  2. `Papers.arxiv_2106_07247.heteroAlg2LiteralPlusSignAoI_n2`: using the repaired cross-level
     index set $\overline{N}$ with the literal $+$ sign
     $\mathbf{c}(\overline{N}) \gets \mathbf{c}(\overline{N}) + T(\overline{N}, N)\mathbf{v}(N)$ at
     $n = 2, \lambda_1 = \lambda_2 = \mu_1 = \mu_2 = 1$ yields $\frac{1}{4} \ne \frac{5}{4}$.
- **Repaired Algorithm and Theorem 4 (`Papers.arxiv_2106_07247.heteroAlg2Level`,
  `Papers.arxiv_2106_07247.heteroAlg2Solution`, `Papers.arxiv_2106_07247.heteroAlg2AoI`,
  `Papers.arxiv_2106_07247.isHeteroGeneralEqSolution_heteroAlg2Solution`,
  `Papers.arxiv_2106_07247.heteroSHS_average_aoi_eq`)**:
  Subtracting the off-diagonal contributions from all previously solved earlier levels
  ($1, \dots, i - 1$ when solving level $i$, and $1, \dots, n$ when solving monitor level $0$),
  `heteroAlg2Solution` constructively solves `IsHeteroGeneralEqSolution n lam mu` for every
  $n \ge 1$ and every positive rate pair $(\boldsymbol{\lambda}, \boldsymbol{\mu})$.

---

### 3. Second-Stage Diagonal Entries in Example 3, Eq. (76) (Section IV-D, lines 1934–1944 of `arXiv:2106.07247v1`)

#### Source Statement (`main.tex`, lines 1860–1946 of `arXiv:2106.07247v1`)

In Section IV-D, Example 3 of `arXiv:2106.07247v1` illustrates Algorithm 3 (`HeteroSolver`) on the
$6 \times 6$ reduced matrix $T_0$ (lines 1864–1878) for $n = 3$ heterogeneous servers. After the
first elimination step produces $T_1''$ (lines 1883–1894) and its $3 \times 3$ submatrix $T_1$
(lines 1898–1906):
$$T_1 = \begin{bmatrix}
  \lambda_2 + \lambda_3 + \sum_{i=1}^3 \mu_i & -\lambda_1 & -\lambda_1 \\
  -\lambda_2 & \lambda_1 + \lambda_3 + \sum_{i=1}^3 \mu_i & -\lambda_2 \\
  -\lambda_3 & -\lambda_3 & \lambda_1 + \lambda_2 + \sum_{i=1}^3 \mu_i
\end{bmatrix},$$
the second elimination step subtracts column $1$ (`(1, 2, 3)`) from columns $2$ (`(2, 1, 3)`) and
$3$ (`(3, 1, 2)`) and adds rows $2$ and $3$ to row $1$. Eq. (76) (lines 1934–1942) prints the
resulting matrix as
$$T_2'' = \begin{bmatrix}
  \sum_{i=1}^3 \mu_i & 0 & 0 \\
  -\lambda_2 & \sum_{i=1}^3 \mu_i & 0 \\
  -\lambda_3 & 0 & \sum_{i=1}^3 \mu_i
\end{bmatrix},$$
and line 1944 correspondingly writes $R_2 = \mathrm{diag}\!\left(\sum_{i=1}^3 \mu_i, \sum_{i=1}^3 \mu_i\right)$.

#### Discrepancy Analysis

Subtracting column $1$ of $T_1$ from column $2$ updates the $(2, 2)$ entry from
$\lambda_1 + \lambda_3 + \sum_{i=1}^3 \mu_i$ to
$$\left(\lambda_1 + \lambda_3 + \sum_{i=1}^3 \mu_i\right) - (-\lambda_2)
  = \sum_{i=1}^3 \lambda_i + \sum_{i=1}^3 \mu_i,$$
and subtracting column $1$ of $T_1$ from column $3$ updates the $(3, 3)$ entry from
$\lambda_1 + \lambda_2 + \sum_{i=1}^3 \mu_i$ to
$$\left(\lambda_1 + \lambda_2 + \sum_{i=1}^3 \mu_i\right) - (-\lambda_3)
  = \sum_{i=1}^3 \lambda_i + \sum_{i=1}^3 \mu_i.$$
This agrees with the general formula proved in Appendix A, Claim C1 (lines 2694–2704 and 2766 of
`arXiv:2106.07247v1`), whereas Eq. (76) and line 1944 omit $\sum_{i=1}^3 \lambda_i$ from both
diagonal entries.

#### Formal Counterexamples and Repaired Statement in Lean

In `Papers/arxiv_2106_07247/HeterogeneousThreeServers.lean` and
`Papers/arxiv_2106_07247/HeterogeneousThreeServerBridges.lean`:

- **Matrix Inequality (`Papers.arxiv_2106_07247.heteroThreeServerMatrixT2ppLiteral_ne`)**:
  Whenever $\lambda_1 + \lambda_2 + \lambda_3 \ne 0$, both `heteroThreeServerMatrixT2ppLiteral` and
  `heteroThreeServerMatrixR2Literal` differ from the true eliminated matrices
  `heteroThreeServerMatrixT2pp` and `heteroThreeServerMatrixR2`.
- **Unit-Rate Counterexample (`Papers.arxiv_2106_07247.heteroThreeServerLiteralE3_counterexample`)**:
  At unit positive rates $\lambda_1 = \lambda_2 = \lambda_3 = \mu_1 = \mu_2 = \mu_3 = 1$, solving
  the stage-2 and stage-1 systems using `heteroThreeServerMatrixT2ppLiteral` yields negative
  components $v^{(1)}_{(1,2,3)} = -\frac{26}{81} < 0$ and $v_{(1,2,3), 0} = -\frac{221}{405} < 0$
  (whereas every component of the true SHS solution is strictly positive, with
  $v_{q, 0} = \frac{13}{81}$ for all $q$), and violates $T_1 \mathbf{v}_1 = \mathbf{c}_1$,
  $T_0 \mathbf{v}_0 = \mathbf{c}_0$, and `IsHeteroThreeServerSHSSolution 1 1 1 1 1 1`.
- **Repaired Matrices and General Bridges (`Papers.arxiv_2106_07247.heteroThreeServerMatrixT2pp`,
  `Papers.arxiv_2106_07247.heteroThreeServerMatrixR2`,
  `Papers.arxiv_2106_07247.heteroThreeServerMatrixT1_row_col_elim`,
  `Papers.arxiv_2106_07247.heteroThreeServerT1_elim_iff`,
  `Papers.arxiv_2106_07247.heteroThreeServerMatrixT2pp_eq_submatrix`,
  `Papers.arxiv_2106_07247.heteroThreeServerMatrixR2_eq_submatrix`)**:
  With diagonal entries $\sum_{i=1}^3 \lambda_i + \sum_{i=1}^3 \mu_i$ in positions $(2, 2)$ and
  $(3, 3)$, the row-and-column elimination identity from $T_1$ to $T_2''$, the stage-2 equivalence,
  and the submatrix identifications with `heteroMatrixTjDoublePrime 3 2` hold unconditionally.

---

### 4. Minor Source Notation Clarifications and Conventions

- **Theorem 2 ($0 < \overline{\lambda^{(1)}}$ guard)**: Algorithm 1 divides by
  $\overline{\lambda^{(1)}}$, which is positive for $m \ge 2$ sources with positive arrival rates
  (the single-source case $m = 1$, $\overline{\lambda^{(1)}} = 0$ is covered by Theorem 1).
  Accordingly, `Papers.arxiv_2106_07247.homoMulti_theorem2` and
  `Papers.arxiv_2106_07247.homoMulti_average_aoi_eq` take `0 < lamBar` explicitly.
- **Lemma 2 (`main.tex`, line 1324)**: The statement of Lemma 2 prints $\lambda_{q_1}$ in the
  third factor where the Plackett-Luce formula (and the proof at line 2532) uses $\lambda_{q_j}$;
  `Papers.arxiv_2106_07247.heteroStationaryDist` uses the correct index.
- **Lemma 4 (Eq. (58), `main.tex`, lines 1439 and 1445)**: The upper summation limit in Eq. (58)
  prints $n$ for $i$, and the base scalar $i = 1$ block is written as $\mu_1$ rather than the
  coset-dependent $\mu_{q_1}$; `Papers.arxiv_2106_07247.heteroMatrixT0` and
  `Papers.arxiv_2106_07247.heteroLevelMatrix` parameterize both cleanly.
- **Example 2 (`main.tex`, line 1698)**: For $n = 2$ servers, the diagonal service-rate sum prints
  $\sum_{i=1}^3 \mu_i$ in place of $\mu_1 + \mu_2$; `Papers.arxiv_2106_07247.heteroTwoServerMatrixT`
  uses $\mu_1 + \mu_2$.
- **Theorem 6 ($\mu_1 = \mu_2$ regime)**: The bulleted statement of Theorem 6 lists the four
  asymmetric cases ($\mu_1 < \mu_2$ and $\mu_1 > \mu_2$), while the equal-service-rate case
  $\mu_1 = \mu_2$ (${\lambda_1}^* = {\lambda_2}^* = \lambda / 2$) appears in the proof and
  following discussion (lines 2204 and 2223); the formalization covers all regimes including
  $\mu_1 = \mu_2$ (`Papers.arxiv_2106_07247.heteroTwoServerAoI_optimal_eq_service`).
