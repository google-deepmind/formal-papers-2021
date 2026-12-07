# Randomized Multiple Model Multiple Hypothesis Tracking (`arXiv:2105.01379v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Randomized Multiple Model Multiple Hypothesis Tracking*
(`arXiv:2105.01379v1`) by Haiqi Liu, Xiaojing Shen, Zhiguo Wang, Fanqin Meng, Junfeng Wang, and
Pramod K. Varshney.

## Source & Attribution

- **Title**: *Randomized Multiple Model Multiple Hypothesis Tracking*
- **Author(s)**: Haiqi Liu, Xiaojing Shen, Zhiguo Wang, Fanqin Meng, Junfeng Wang, Pramod, Varshney
- **Copyright**: Copyright © 2021 Haiqi Liu, Xiaojing Shen, Zhiguo Wang, Fanqin Meng, Junfeng Wang, Pramod, Varshney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01379 (`arXiv:2105.01379v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, propositions, corollaries, and proofs in Sections 2–4 and Appendices
A–D of `arXiv:2105.01379v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Multi-model 0-1 integer programming (IP) and linear programming (LP) relaxation** (Sections 2.1
  and 3.1, Proposition 2): $N$-scan local and global hypotheses, negative log-likelihood track
  costs, monotonic equivalence between product-likelihood maximization and linear cost
  minimization, reduction to single-model multidimensional assignment (MDA) when $S_n = 1$, and
  proof that the LP relaxation achieves an expected log-posterior no worse than any feasible 0-1 IP
  assignment.
- **Random Coefficient Matrices Kalman Filter (RCMKF)** (Section 2.2, Proposition 1, and Appendix
  B): algebraic core (`rcmkfStep`, `Matrix.pinv` Joseph-form completion-of-squares, Loewner, and
  trace identities), genuine probability-space random-coefficient dynamic system (`IsRCMKFSystem`
  via `Measure.infinitePi` under independence Conditions 1–3), Appendix B zero-mean, temporal and
  cross-noise uncorrelatedness, effective noise covariance, and second-moment propagation proofs,
  and Proposition 1 global linear minimum-variance (LMMSE) recursive state estimation optimality
  over arbitrary affine functions of measurement histories with exact error covariance tracking and
  $P$-a.e. uniqueness.
- **Multi-target randomized filtering, LP-to-IP equivalence, and block-diagonal decoupling**
  (Sections 3.2–3.5, Proposition 3, Corollary 1, and Appendices C–D): marginal target-measurement
  and target-model probability distributions, stacked multi-target randomized state and measurement
  equations, exact equivalence of the LP relaxation and 0-1 IP under target-wise minimal costs and
  zero dummy-target costs, end-to-end wiring from Proposition 3 into block-diagonal decoupling of the
  predicted covariance, innovation covariance, Moore–Penrose pseudoinverse, Kalman gain, and
  updated covariance across unshared and shared measurements, cubic matrix-inversion operation
  bounds $(R_1 - \hat{R}_1) m^3 + (\hat{R}_1 m)^3 \le (R_1 m)^3$, and track initialization and
  termination criteria.
- **Likelihood recursion and kinematic models** (Appendix A and Section 4): clutter-and-birth
  likelihood ratio decomposition, closed-form $n$-step ahead pseudo-measurement prediction and
  innovation covariance recursions, four-dimensional Constant Velocity (CV) and Coordinated Turn
  (CT) state transition matrices, continuous white-noise acceleration process noise covariance,
  IMM Markov mode transition probability matrices, and concrete intended-domain benchmark
  instantiations (the empirical Monte Carlo simulation plots in Figs. 1–3 of Section 4 are not part
  of the formal development).

## Formalization Notes

- **Condition 2 causal independence (Section 2.2, `StochasticRCMKF.lean`)**: The manuscript states
  Condition 2 as mutual independence of $\mathbf{x}_k$ and
  $\{\mathbf{F}_k, \mathbf{H}_k, k = 0, 1, 2, \dots\}$, which cannot literally hold for past
  transition matrices $\mathbf{F}_j$ ($j < k$). The formalization models the primitive shocks
  $(\mathbf{x}_0, \mathbf{F}_k, \mathbf{v}_k, \mathbf{H}_{k+1}, \mathbf{w}_{k+1})$ as mutually
  independent (`IsRCMKFSystem`) and derives the exact causal independence properties used in
  Appendix B ($\mathbf{x}_k \perp \boldsymbol{\sigma}_k^F$ and
  $\mathbf{x}_{k+1} \perp \boldsymbol{\sigma}_k^H$, `indepFun_stateSeq_modeF` and
  `indepFun_stateSeq_modeH`).
- **Effective measurement noise time index (Section 2.2)**: Following Eq. (2.16), the manuscript
  prints $\widetilde{\mathbf{w}}_{k+1} = \mathbf{w}_k + \widetilde{\mathbf{H}}_k \mathbf{x}_{k+1}$
  with a typographical shift on $\mathbf{w}_k$ and $\widetilde{\mathbf{H}}_k$; `rcmkfEffMeasNoise`
  uses the consistent $k + 1$ index matching Eq. (2.12), Proposition 1, and Appendix B.
- **Multi-target effective measurement covariance (Sections 3.2, 3.4, and Appendix D,
  `MultiTargetTracking.lean` / `Corollary1Wiring.lean`)**: Both the row-wise Section 3.2 /
  Eq. (3.38) / Appendix D formulation (`rowwiseMultiTargetEffectiveMeasCov`, block-diagonal with
  $m \times m$ blocks and unit weighting on `Rk`) and the target-wise Section 3.4 Remark expression
  (`multiTargetEffectiveMeasCov`) are formalized; both yield the Appendix D block-diagonal
  decoupling and complexity bounds (`corollary_1_partially_shared_rowwise` and
  `corollary_1_partially_shared`) and coincide with `blockDiagRect Rk` in the unshared IP-optimal
  regime (`rowwiseMultiTargetEffectiveMeasCov_of_ipFeasible`).
- **Valid-measurement coverage in Corollary 1 (`Corollary1Wiring.lean`)**:
  `corollary_1_of_proposition_3` and `corollary_1_of_proposition_3_strict` make explicit the
  implicit Section 3.4 / Appendix D assumption `hCovMeas` that every retained valid first-scan
  measurement $r_1 \in \{1, \dots, R_1\}$ is assigned to a confirmed target.
- **Track initialization hypothesis (Section 3.5, `DataAssociation.lean`)**:
  `unassociatedTrackProb_sum_eq_one` localizes the unassociated-measurement hypothesis at scan $n$
  and measurement $r_n$ to tuples satisfying $r(n) = r_n + 1$, preserving compatibility with
  `HasUnitTargetSum` for $T \ge 1$ (witnessed by `witnessUnassocDummyIP_isIPFeasible_and_trackInit`).
- **Kinematic process noise and turn rate (Section 4, `MultiTargetTracking.lean`)**: The
  manuscript prints the $(1, 1)$ entry of the process noise covariance as $\Delta T^3$ instead of
  $\Delta T^3 / 3$; `processNoiseCov` uses the balanced continuous white-noise acceleration entry
  $\Delta T^3 / 3$ (yielding strict positive definiteness for $\Delta T, q > 0$), while
  `processNoiseCovPrinted` preserves the literal printed matrix. For `ctTransitionMatrix`, the
  expressions $\sin(\omega \Delta T)/\omega$ and $(1 - \cos(\omega \Delta T))/\omega$ represent
  nonzero turn rates $\omega \ne 0$ as in the Section 4 scenario ($\omega^{(1)} = 1^\circ/\mathrm{s}$,
  $\omega^{(2)} = -3^\circ/\mathrm{s}$).

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2.1 | Multi-model MHT hypothesis space, 0-1 IP, single-model MDA reduction | `Papers/arxiv_2105_01379/DataAssociation.lean` |
| Section 2.2 | RCMKF algebraic core, `rcmkfStep`, `Matrix.pinv` Joseph-form identities | `Papers/arxiv_2105_01379/RandomCoeffKalman.lean` |
| Section 2.2 & Appendix B | Probability-space system `IsRCMKFSystem`, noise uncorrelatedness, second moments | `Papers/arxiv_2105_01379/StochasticRCMKF.lean` |
| Section 2.2 (Proposition 1) | Recursive `rcmkfFilterSeq`, error covariance tracking, global LMMSE optimality | `Papers/arxiv_2105_01379/Proposition1LMMSE.lean` |
| Section 3.1 | Randomized data association LP relaxation and Proposition 2 | `Papers/arxiv_2105_01379/DataAssociation.lean` |
| Sections 3.2–3.3 | Marginal association probabilities and multi-target random equations | `Papers/arxiv_2105_01379/DataAssociation.lean`, `Papers/arxiv_2105_01379/MultiTargetTracking.lean` |
| Section 3.4 & Appendix C | Equivalence of 0-1 IP and LP relaxation (Proposition 3) | `Papers/arxiv_2105_01379/DataAssociation.lean` |
| Section 3.4 & Appendix D | Block-diagonal innovation covariance decoupling and complexity (Corollary 1) | `Papers/arxiv_2105_01379/MultiTargetTracking.lean`, `Papers/arxiv_2105_01379/Corollary1Wiring.lean` |
| Section 3.5 | Track initialization LP and track termination rules | `Papers/arxiv_2105_01379/DataAssociation.lean` |
| Section 4 | 4D CV/CT kinematic transition matrices, process noise, IMM mode matrices | `Papers/arxiv_2105_01379/MultiTargetTracking.lean` |
| Appendix A | Likelihood formula and $n$-step pseudo-measurement prediction recursion | `Papers/arxiv_2105_01379/DataAssociation.lean` |
