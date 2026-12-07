# Formalization of `arXiv:2105.02986v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, channel estimation protocol, downlink
beamforming decomposition, moment identities, achievable-rate theorems, and Shannon
mutual-information lower bounds for RIS-aided cell-free massive MIMO.

## Formalization Notes

During formalization of Bayan Al-Nahhas, Mohanad Obeed, Anas Chaaban, and Md. Jahangir Hossain,
*"RIS-Aided Cell-Free Massive MIMO: Performance Analysis and Competitiveness"* (`arXiv:2105.02986v2`,
compiled source `ICC_B_arxiv.tex`), four linked mathematical
statement discrepancies were identified in Appendix A and Theorem 1. All four arise from a single
modeling subtlety: when $M \ge 2$ access points communicate with user $k$ through shared RISs
($S \ge 1$), the common user-to-RIS Rayleigh fading vectors $\mathbf{h}_{2,k}^s \sim
\mathcal{CN}(\mathbf{0}, \beta_{2,k}^s I_N)$ couple the total channels $g_{m,k}$ and $g_{m',k}$
across distinct access points $m \ne m'$.

Every counterexample and amended theorem below is formalized and proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv-2105.02986/Counterexamples.lean`, `DownlinkMoments.lean`, `DownlinkRate.lean`, and
`RandomPhaseRate.lean`.

### 1. Cross-AP Channel Independence Claim (Appendix A, line 306)

- **Compiled statement**: Appendix A (`ICC_B_arxiv.tex`, line 306) states:
  *"Recall that ($g_{m',k}$, $g_{m,k}$), and ($g_{m,k'}$,$g_{m,k}$), for $m' \neq m$ and
  $k' \neq k$, are independent."*
- **Note**: While $g_{m,k}$ and $g_{m,k'}$ are indeed independent for distinct users
  $k' \ne k$, the channels $g_{m',k}$ and $g_{m,k}$ at distinct access points $m' \ne m$ share the
  same user-to-RIS vectors $\mathbf{h}_{2,k}^s$. Their covariance is
  $$c_{m,m',k} = \mathbb{E}\!\left[g_{m,k}\overline{g_{m',k}}\right]
    = \sum_{s=1}^S \beta_{2,k}^s \left(\mathbf{h}_{1,m}^s \boldsymbol{\Theta} \boldsymbol{\Theta}^H
      (\mathbf{h}_{1,m'}^s)^H\right)_{1,1},$$
  which is generally nonzero (even under unit-modulus random phase shifts, where
  $\boldsymbol{\Theta}\boldsymbol{\Theta}^H = I_N$).
- **Compiling counterexample**: `Papers.arxiv_2105_02986.not_indepFun_totalChannelRV_across_aps`
  (`Counterexamples.lean`) constructs a canonical probability space (`RisSystemSpace 2 2 1 1 2`)
  satisfying all standing assumptions ($M = 2, K = 2, S = 1, N = 1, \beta_2 = \beta_d = 1,
  \mathbf{h}_{1,m}^0 = [1], \boldsymbol{\Theta} = I_1$) and proves
  $\mathbb{E}[g_{0,0}\overline{g_{1,0}}] = 1 \ne 0$, hence $\neg (g_{0,0} \perp g_{1,0})$.
- **Formalization**: `JointChannelLaw.lean` models the exact block covariance
  `jointChannelEstimateCov` retaining $c_{m,m',k}$ (`totalChannelCov`) for $m \ne m'$.

### 2. Beamforming Gain Uncertainty Variance (Eq. (18), Appendix A, line 300)

- **Compiled statement**: Appendix A (Eq. (18), line 300) states
  $\mathbb{E}[|\mathcal{B}_k|^2] = p_d \sum_{m=1}^M \eta_{m,k} \gamma_{m,k} \rho_{m,k}$,
  applying variance additivity across $m = 1, \dots, M$.
- **Note**: Because $g_{m,k} \hat{g}_{m,k}^*$ and $g_{m',k} \hat{g}_{m',k}^*$ are not
  independent when $c_{m,m',k} \ne 0$, expanding the fourth-order Gaussian moment via Isserlis/Wick
  adds the nonnegative cross-AP contribution
  $$p_d \sum_{m=1}^M \sum_{m' \ne m} \tau_c p_c \eta_{m,k}^{1/2} \eta_{m',k}^{1/2}
    w_{m,k} w_{m',k} \|c_{m,m',k}\|^2,$$
  where $w_{m,k} = \frac{\sqrt{\tau_c p_c}\,\rho_{m,k}}{\tau_c p_c \rho_{m,k} + 1}$.
- **Compiling counterexample**: `Papers.arxiv_2105_02986.counterexample_beamformingUncertainty_pr2`
  (`Counterexamples.lean`) uses $M = 2, K = 2, S = 1, N = 1, \tau_c = 2, p_c = p_d = 1,
  \eta_{m,k} = 1/4$ (satisfying the AP power constraint $\sum_k \eta_{m,k}\gamma_{m,k} = 4/5 \le 1$)
  and proves $8/5 < \mathbb{E}[\|\mathcal{B}_0\|^2] = 8/5 + 8/25 = 48/25$ (summing both ordered
  pairs $(0,1)$ and $(1,0)$, each contributing $4/25$).
- **Formalization**: `integral_norm_sq_beamformingUncertainty_eq_of_jointLaw` (`DownlinkMoments.lean`)
  gives the exact identity including the cross-AP term, and
  `integral_norm_sq_beamformingUncertainty_eq_of_cov_eq_zero` recovers Eq. (18) whenever
  $c_{m,m',k} = 0$ for all $m \ne m'$.

### 3. Multi-User Interference Variance (Eq. (20), Appendix A, line 308)

- **Compiled statement**: Appendix A (Eq. (20), line 308) states
  $\mathbb{E}[|\mathcal{U}_{kk'}|^2] = p_d \sum_{m=1}^M \eta_{m,k'} \rho_{m,k} \gamma_{m,k'}$ for
  $k' \ne k$.
- **Note**: Expanding $\mathbb{E}[|\sum_m \eta_{m,k'}^{1/2} g_{m,k} \hat{g}_{m,k'}^*|^2]$
  yields the exact cross-AP term
  $$p_d \sum_{m=1}^M \sum_{m' \ne m} \tau_c p_c \eta_{m,k'}^{1/2} \eta_{m',k'}^{1/2}
    w_{m,k'} w_{m',k'} \mathrm{Re}\!\left(c_{m,m',k} \overline{c_{m,m',k'}}\right).$$
- **Compiling counterexample**:
  `Papers.arxiv_2105_02986.counterexample_multiUserInterference_pr3` (`Counterexamples.lean`)
  proves $8/5 < \mathbb{E}[\|\mathcal{U}_{0,1}\|^2] = 8/5 + 8/25 = 48/25$ under the same
  standing-assumption configuration ($4/5 \le 1$ AP power constraint).
- **Formalization**: `integral_norm_sq_multiUserInterference_eq_of_jointLaw` (`DownlinkMoments.lean`)
  gives the exact fourth-moment formula, and
  `integral_norm_sq_multiUserInterference_eq_of_cov_eq_zero` recovers Eq. (20) when
  $c_{m,m',k} = 0$ for all $m \ne m'$.

### 4. Theorem 1 Achievable Rate Formula (Theorem 1 / Eq. (12), lines 151–160)

- **Compiled statement**: Theorem 1 (Eq. (12), line 156) states
  $$R_k = \log_2\!\left(1 + \frac{p_d \left(\sum_{m=1}^M \eta_{m,k}^{1/2} \gamma_{m,k}\right)^2}
    {p_d \sum_{k'=1}^K \sum_{m=1}^M \eta_{m,k'} \gamma_{m,k'} \rho_{m,k} + 1}\right).$$
- **Note**: Combining Items 2 and 3, the true denominator of the effective SINR in `achievableRate`
  equals `p_d ∑_{k',m} η_{m,k'} γ_{m,k'} ρ_{m,k} + crossApRatePenalty + 1`, where
  `crossApRatePenalty` sums the cross-AP contributions from $\mathcal{B}_k$ ($k' = k$) and
  $\mathcal{U}_{kk'}$ ($k' \ne k$). Note that while the $k' = k$ terms are nonnegative, individual
  $k' \ne k$ terms $\mathrm{Re}(c_{m,m',k}\overline{c_{m,m',k'}})$ may have either sign (though the
  full effective noise variance satisfies $\mathrm{Var}(E_k) \ge 1$ unconditionally).
- **Compiling counterexample**: `Papers.arxiv_2105_02986.counterexample_theorem1_ach_v`
  (`Counterexamples.lean`) proves that under all standing assumptions of Section II–IV (with
  unit RIS reflection amplitude $\alpha_0 = 1$ and feasible AP average transmit power
  $\mathbb{E}[\|x_m\|^2] \le 1$), the true achievable rate satisfies
  `achievableRate = closedFormRateCascaded < closedFormRateUncorrelated`, giving a counterexample to Eq. (12) in
  general cascaded RIS networks.
- **Formalization**:
  - `achievableRate_system_eq_closedFormRateCascaded` (`DownlinkRate.lean`) and
    `achievableRate_randomPhase_eq_closedFormRateCascaded` (`RandomPhaseRate.lean`) prove the exact
    rate `closedFormRateCascaded` (retaining `crossApRatePenalty`, preserving full RIS phase
    invariance when $\alpha_n = 1$, and satisfying `closedFormRateCascaded ≤ I(s_k; r_k) / log 2`).
  - Whenever $c_{m,m',k} = 0$ for all $m \ne m'$ (for example, $S = 0$ without RISs, mutually
    orthogonal AP-to-RIS LoS rows as witnessed in `intendedDomain_orthogonal_los_ris_witness`, or
    mutually independent channels $g_{m,k}$ across APs and users), `crossApRatePenalty = 0` and
    Eq. (12) (`closedFormRateUncorrelated`) holds verbatim
    (`achievableRate_system_eq_closedFormRateUncorrelated_of_cov_eq_zero`,
    `achievableRate_independent_eq_closedFormRateUncorrelated`, and
    `achievableRate_randomPhase_eq_closedFormRateUncorrelated_of_cov_eq_zero`).

## Source & Attribution

- **Title**: *RIS-Aided Cell-Free Massive MIMO: Performance Analysis and Competitiveness*
- **Author(s)**: Bayan Al-Nahhas, Mohanad Obeed, Anas Chaaban, Md. Jahangir Hossain
- **Copyright**: Copyright © 2021 Bayan Al-Nahhas, Mohanad Obeed, Anas Chaaban, Md. Jahangir Hossain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02986 (`arXiv:2105.02986v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, canonical probability-space constructions, intended-domain joint witnesses,
and counterexamples in `Papers.arxiv_2105_02986` and its supporting `PaperLib` module are
proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or unproved hypotheses.

- **Formalized mathematical content (`ICC_B_arxiv.tex`)**:
  - **Section II (`ChannelModel.lean`)**: diagonal RIS phase-shift response matrix $\boldsymbol{\Theta}$,
    unit-modulus unitary relation $\boldsymbol{\Theta}\boldsymbol{\Theta}^H = I_N$, AP-to-RIS LoS
    row channel $\mathbf{h}_{1,m}^s$, cascaded total channel $g_{m,k}$, variance $\rho_{m,k}$,
    cross-AP covariance $c_{m,m',k}$, phase-shift invariance, and proper complex Gaussian law
    $g_{m,k} \sim \mathcal{CN}(0, \rho_{m,k})$ under both deterministic and random phase shifts.
  - **Section III (`ChannelEstimation.lean`, `JointChannelLaw.lean`)**: synchronous uplink pilot
    reception $\mathbf{y}_m$, orthonormal pilot despreading $\tilde{y}_{m,k}$, scalar MMSE
    channel estimate $\hat{g}_{m,k} \sim \mathcal{CN}(0, \gamma_{m,k})$, estimation error
    $\tilde{g}_{m,k} \sim \mathcal{CN}(0, \rho_{m,k} - \gamma_{m,k})$, orthogonality and
    statistical independence $\tilde{g}_{m,k} \perp \hat{g}_{m,k}$, $L^2$ MSE optimality over all
    measurable pilot estimators, and the joint proper complex Gaussian law of $(g, \hat{g})$
    across all $M$ APs and $K$ users.
  - **Section IV & Appendix A (`DownlinkDefs.lean`, `DownlinkSignal.lean`, `DownlinkMoments.lean`,
    `DownlinkRate.lean`, `RandomPhaseRate.lean`)**: conjugate-beamforming transmit signal $x_m$,
    average AP power constraint $\mathbb{E}[\|x_m\|^2] \le p_d \iff \sum_k \eta_{m,k}\gamma_{m,k} \le 1$,
    use-and-then-forget received signal decomposition $r_k = \mathcal{D}_k s_k + \mathcal{B}_k s_k +
    \sum_{k' \ne k} \mathcal{U}_{kk'} s_{k'} + n_k$, pairwise orthogonality and effective noise
    variance decomposition $\mathrm{Var}(E_k)$, worst-case uncorrelated Gaussian noise
    mutual-information bound $R_k \le I(s_k; r_k) / \log 2$ (proved in
    `PaperLib/InformationTheory/KullbackLeibler/UncorrelatedAdditiveNoise.lean`), exact Wick
    second- and fourth-moment evaluations, and Theorem 1 closed-form downlink rate for both
    deterministic and arbitrary independent random RIS phase shifts.
  - **Canonical product realizations & witnesses (`SystemSpace.lean`, `Counterexamples.lean`,
    `RandomPhaseWitness.lean`)**: explicit product probability spaces `RisSystemSpace` and
    `RandomPhaseRisSpace` (with i.i.d. $\theta_n \sim \mathrm{Unif}[0, 2\pi]$), multi-AP /
    multi-user / multi-RIS intended-domain joint witnesses (both correlated and orthogonal-LoS),
    and compiling counterexamples verifying the cross-AP correlation discrepancies documented in
    `## Formalization Notes`.
- **Statement discrepancies & repairs**: Under shared user-to-RIS Rayleigh fading links, $g_{m,k}$
  and $g_{m',k}$ for distinct APs $m \ne m'$ are correlated unless AP-to-RIS LoS rows are mutually
  orthogonal or $S = 0$. The formalization provides both the exact cascaded rate formula
  `closedFormRateCascaded` (retaining `crossApRatePenalty`) and its exact reduction to the
  paper's displayed expression `closedFormRateUncorrelated` (Eq. (12)) whenever
  $c_{m,m',k} = 0$ ($m \ne m'$) or channels are mutually independent across APs. See
  `## Formalization Notes`.
- **Simulation plots outside theorem scope**: Section V defines the algebraic rate and fading
  functionals `largeScaleFading`, `sumRate`, `minUserRate`, `perUserThroughput`, and
  `coherentErgodicRate` (`DownlinkDefs.lean`, `DownlinkSignal.lean`); empirical three-slope
  pathloss simulation plots, Monte-Carlo plots, and outage curves in Figs. 2–5 are outside the
  scope of formal mathematical theorems.

## Module Overview

- `Papers/arxiv-2105.02986.lean`: top-level umbrella importing all modules of this formalization.
- `Papers/arxiv-2105.02986/ChannelModel.lean`: RIS reflection matrices, cascaded channel $g_{m,k}$,
  variance/covariance formulas, RIS phase invariance, and marginal Gaussian laws.
- `Papers/arxiv-2105.02986/ChannelEstimation.lean`: uplink pilot reception, scalar MMSE estimation,
  estimation-error independence, and $L^2$ MSE optimality.
- `Papers/arxiv-2105.02986/JointChannelLaw.lean`: joint block covariance matrix and joint proper
  complex Gaussian law of $(g, \hat{g})$ across all APs and users.
- `Papers/arxiv-2105.02986/DownlinkDefs.lean`: conjugate beamforming signal definitions, UatF
  decomposition, closed-form rate definitions, and Section V algebraic metric functionals.
- `Papers/arxiv-2105.02986/DownlinkSignal.lean`: AP power constraint equivalence, effective noise
  orthogonality and variance decomposition, mutual-information finiteness, and Shannon bound.
- `Papers/arxiv-2105.02986/DownlinkMoments.lean`: Appendix A second- and fourth-order proper
  complex Gaussian Wick moment evaluations.
- `Papers/arxiv-2105.02986/DownlinkRate.lean`: end-to-end deterministic-phase Theorem 1 closed-form
  rates, phase-invariance theorem, zero-covariance/independent reductions, and Shannon MI bounds.
- `Papers/arxiv-2105.02986/SystemSpace.lean`: canonical product probability space `RisSystemSpace`
  realizing all five stochastic families.
- `Papers/arxiv-2105.02986/Counterexamples.lean`: compiling counterexamples to Appendix A /
  Eq. (12) under shared RIS links and deterministic-phase multi-AP/user/RIS joint witnesses.
- `Papers/arxiv-2105.02986/RandomPhaseRate.lean`: random-phase disintegration yielding the
  unconditional joint law, power constraint, exact closed-form rate, and Shannon lower bound under
  arbitrary independent random RIS phase shifts.
- `Papers/arxiv-2105.02986/RandomPhaseWitness.lean`: canonical i.i.d. $\mathrm{Unif}[0, 2\pi]$
  product space `RandomPhaseRisSpace` and multi-AP/user/RIS joint witness.
- `PaperLib/InformationTheory/KullbackLeibler/UncorrelatedAdditiveNoise.lean`: general
  worst-case uncorrelated additive noise lower bound for scalar complex Gaussian inputs and
  independent Gaussian attainment theorems.
