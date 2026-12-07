# D2D-Aided Multi-Antenna Multicasting under Generalized CSIT (`arXiv:2102.01624v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Placido Mursia, Italo Atzeni, Mari Kobayashi, and David Gesbert, *"D2D-Aided Multi-Antenna Multicasting under Generalized CSIT"* (`arXiv:2102.01624v1`), covering Sections I–V, Appendix A, and the two-sector spatial domain from Section VI-C (Fig. 5(a)) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external megatheorems, and no open-conjecture axioms.

## Formalization Notes

All claims below concern the compiled LaTeX source of Placido Mursia, Italo Atzeni, Mari Kobayashi, and David Gesbert, *"D2D-Aided Multi-Antenna Multicasting under Generalized CSIT"* (`arXiv:2102.01624v1`, `main.tex`). Every formal counterexample and amended theorem is verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2102_01624`.

---

### 1. Joint Success Probability Expression (Eq. (11), `main.tex:261-263`)

- **Note**: In Section II-E(b) (Eq. (11), `main.tex:262`), the displayed inner Phase-2 decoding event writes $\big|\sum_{j \neq k} \xi_j h_{kj}\big|^2$, which:
  1. omits the Phase-1 decoding indicator $z_{j,1}(r, \mathbf{\Gamma})$ gating which UEs act as relays (cf. Eq. (17) at `main.tex:293` and Eq. (32) at `main.tex:411`);
  2. writes un-rooted $\xi_j$ instead of $\sqrt{\xi_j}$ for the amplitude of UE $j$'s transmission (cf. `main.tex:193` and Eq. (17)); and
  3. reverses the D2D channel subscripts to $h_{kj}$ instead of $h_{jk}$ (transmitter $j$ to receiver $k$, `main.tex:193`).
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2102_01624.uneditedJointSuccessProb`, `Papers.arxiv_2102_01624.uneditedJointSuccessProbNoGate`, and `Papers.arxiv_2102_01624.uneditedJointSuccessProbNoSqrt`.
  - `Papers.arxiv_2102_01624.exists_counterexample_uneditedJointSuccessProb` constructs a genuine $M = 2$, $K = 2$ ULA network with `IsTransmitCov Γ` where the true `statJointSuccessProb` is strictly smaller than `uneditedJointSuccessProb`, `uneditedJointSuccessProbNoGate`, and `uneditedJointSuccessProbNoSqrt`.
- **Amended formulation (`JointSuccessModel.lean`, `ConditionalSuccessReduction.lean`)**:
  - `Papers.arxiv_2102_01624.statJointSuccessEvent`, `Papers.arxiv_2102_01624.statJointSuccessProb`, `Papers.arxiv_2102_01624.condJointSuccessProb`, and `Papers.arxiv_2102_01624.statJointSuccessProb_eq_integral_condJointSuccessProb` implement the gated, square-root-weighted $(j, k)$ channel model consistent with Section II-A, Eq. (17), and Proposition 1.

---

### 2. Channel Covariance and Jensen Step in Lemma 1 (`main.tex:313-326`)

- **Source discrepancies**:
  1. **Rank-1 ULA covariance mismatch (`main.tex:216-218`, `314`)**: Lemma 1 states that the channel model Eq. (6) satisfies $\mathbb{E}[\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}] = \gamma_k \mathbf{I}_M$; in fact, Eq. (6) is rank-1 ($\mathbf{h}_k = \eta_k \sqrt{\gamma_k} \mathbf{a}_k$), so $\mathbb{E}[\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}] = \gamma_k \mathbf{a}_k \mathbf{a}_k^{\mathrm{H}} \neq \gamma_k \mathbf{I}_M$ whenever $M \ge 2$.
  2. **Jensen inequality direction (Eq. (21), `main.tex:320-321`)**: The proof exchanges $\mathbb{E}$ and $\max_{\mathbf{\Gamma}} \min_{k \in \mathcal{U}}$ as an upper bound ($\mathbb{E}[\max_{\mathbf{\Gamma}} \min_k \dots] \le \max_{\mathbf{\Gamma}} \min_k \mathbb{E}[\dots]$). While $\min_{k \in \mathcal{U}} \mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k$ is concave in $\mathbf{\Gamma}$ (and linear in $\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}$ at fixed $\mathbf{\Gamma}$), pulling the outer maximization $\max_{\mathbf{\Gamma}}$ outside $\mathbb{E}$ reverses the inequality: $\max_{\mathbf{\Gamma}} \mathbb{E}[\min_k \dots] \le \mathbb{E}[\max_{\mathbf{\Gamma}} \min_k \dots]$.
  3. **Subset optimality (`main.tex:314`)**: Knowing only $\mathbb{E}[\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}] = \gamma_k \mathbf{I}_M$ without channel-distribution symmetry across users is insufficient for the top-$(1-\epsilon)K$ gain subset `topGainFinset` to maximize $\mathbb{E}[\max_{\mathbf{\Gamma}} \min_{k \in \mathcal{U}} \mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k]$.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2102_01624.exists_counterexample_ulaChannel_cov_mismatch` ($M = 2$ ULA channel with nonzero off-diagonal covariance entry $(0, 1)$).
  - `Papers.arxiv_2102_01624.exists_counterexample_lem1_jensen_reversal` (an explicit isotropic channel law $\mathbb{E}[\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}] = \mathbf{I}_2$ where $\sup_{\mathbf{\Gamma}} \min_k \mathbb{E}[\mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k] = 1 < 2 \le \mathbb{E}[\max_{\mathbf{\Gamma}} \min_k \mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k]$).
  - `Papers.arxiv_2102_01624.exists_counterexample_lem1_topGainFinset_suboptimal` ($M = 2$, $K = 3$ isotropic-covariance channel where `topGainFinset γ 2` is strictly outperformed by `{1, 2}`).
- **Amended formulation (`SinglePhaseBaseline.lean`)**:
  - `Papers.arxiv_2102_01624.exp_min_quadForm_le_min_exp` (the fixed-$\mathbf{\Gamma}$ concave-$\min$ upper bound $\mathbb{E}[\min_k \dots] \le \min_k \mathbb{E}[\dots]$), `Papers.arxiv_2102_01624.max_exp_quadForm_le` (the lower-bound Jensen direction $\mathbb{E}[\min_k(\mathbf{\Gamma})] \le \mathbb{E}[\max_{\mathbf{\Gamma}'} \min_k(\mathbf{\Gamma}')]$), `Papers.arxiv_2102_01624.maxMin_exp_quadForm_topGainFinset`, `Papers.arxiv_2102_01624.statSubsetOpt_topGainFinset_of_exchangeable` (optimality of `topGainFinset` under exchangeable normalized channels), and `Papers.arxiv_2102_01624.statSubsetOpt_topGainFinset_gaussian` (concrete instantiation on independent $\mathcal{CN}(0, \gamma_k \mathbf{I}_M)$ fading `iidGaussianChannel`).

---

### 3. Algorithm 1 `(S.2)` and Theorem 1 (`main.tex:354-398`)

- **Source discrepancies**:
  1. **Step `(S.2)` equality constraint (`main.tex:356`)**: Algorithm 1 writes $r^{(n)} = \max\{r : \mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma}^{(n)}) = 1 - \epsilon\}$. For finite $K$, $\mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma}^{(n)}) \in \{m / K : 0 \le m \le K\}$ is piecewise constant and step-discontinuous, so the equality set can be empty whenever a jump crosses $1 - \epsilon$. The Section III-B prose (`main.tex:342`) and Problem Eq. (13) (`main.tex:280`) correctly specify the inequality constraint $\mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma}^{(n)}) \ge 1 - \epsilon$.
  2. **Phase-2 relay monotonicity (Eq. (27), `main.tex:373-389`)**: Under coherent D2D combining Eq. (17), adding a newly decoded relay to $\mathcal{U}$ can create destructive phase interference at another UE, shrinking the Phase-2 rate, violating `d2dMamRate` monotonicity, and preventing termination (`r^{(n+1)} = r^{(n)}`).
  3. **Phase-1 threshold separation (`main.tex:374`)**: Even when Phase-2 rates are monotone and the algorithm reaches a fixed point `(r*, Γ*)` with $\mathcal{U}^{(n+1)} = \mathcal{U}^{(n)}$, a user lying exactly on the Phase-1 threshold ($\log_2(1 + \xi_0 \mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma}^* \mathbf{h}_k) = r^*$) can permit simultaneous increases in $(r, \mathbf{\Gamma})$ along a feasible direction, so `(r*, Γ*)` need not be a Euclidean/Frobenius local maximum of Eq. (13).
  4. **Step `(S.2)` bisection upper bound (Eq. (30), `main.tex:393`)**: The paper's bisection interval bounds $r^{(n)}$ above by $\log_2(1 + \rho \max_{k \in \mathcal{U}^{(n-1)}} \mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma}^{(n)} \mathbf{h}_k)$ (with $\rho$ a typo for $\xi_0$). Because a UE outside $\mathcal{U}^{(n-1)}$ can achieve a strictly higher Phase-1 SNR under the updated covariance $\mathbf{\Gamma}^{(n)}$, the $\mathcal{U}^{(n-1)}$ upper bound can fail; `d2dMamRate_mem_bisection_Icc` widens the upper bound to $\max_{k \in \mathcal{K}}$.
- **Counterexamples (`ErrataAlgorithm.lean`)**:
  - `Papers.arxiv_2102_01624.exists_counterexample_alg1_step2_equality_empty` ($M = 2$, $K = 3$, $\epsilon = 1/3$ with empty equality set while `perfMaxRate` attains $r = 1 > 0$).
  - `Papers.arxiv_2102_01624.exists_counterexample_alg1_nonmonotone_nonconvergent` ($M = 2$, $K = 3$ with destructive D2D interference producing a strict decrease at step 2 and an infinite $(1, 0, 1, 0, \dots)$ 2-cycle).
  - `Papers.arxiv_2102_01624.exists_counterexample_alg1_fixed_point_not_local_max` ($M = 2$, $K = 3$ with positive `ξ`, nonzero `h, hd2d` (`hd2d j k = 1 / 10`), and `MonotonePhaseTwo`, terminating at $n = 1$ yet failing Frobenius-ball local optimality at every $\delta > 0$).
- **Amended formulation (`PerfectCSIT.lean`)**:
  - `Papers.arxiv_2102_01624.perfMaxRate` uses `1 - ε ≤ perfAvgSuccessProbWith ...` (`perfAvgSuccessProbWith_perfMaxRate_ge`), `Papers.arxiv_2102_01624.d2dMamRate_mem_bisection_Icc` establishes the widened $[r^{(n)}, \max_{k \in \mathcal{K}} \text{phaseOneRate}]$ bisection interval, `Papers.arxiv_2102_01624.d2dMamRate_mono` and `Papers.arxiv_2102_01624.exists_d2dMam_converges` require `MonotonePhaseTwo`, and `Papers.arxiv_2102_01624.d2dMam_isLocalMax_of_phaseOne_ne` establishes Frobenius-ball local optimality under strict Phase-1 threshold separation (`exists_perfectCSIT_localMax_witness`).

---

### 4. Proposition 1 Regularity and Eq. (51) Subscript (`main.tex:404-418`, `510-511`)

- **Source discrepancies**:
  1. **Unstated dense-network regularity in Proposition 1 (`main.tex:404-418`)**: Proposition 1 asserts $\mathrm{P}_{\mathrm{J}}(r, \mathbf{\Gamma}) \xrightarrow{\Pr} \bar{\mathrm{P}}_{\mathrm{J}}(r, \mathbf{\Gamma})$ as $K \to \infty$ under channel independence alone (referring to `[Sant20, Thm. 4]`). Without a dense-network condition ensuring that no single D2D relay dominates a non-negligible share of expected relay power into a destination (and vanishing individual Phase-2 outage hazards), the conditional joint success probability fails to concentrate around $\bar{\mathrm{P}}_{\mathrm{J}}(r, \mathbf{\Gamma})$.
  2. **Denominator subscript typo in Eq. (51) (`main.tex:510-511`)**: In Eq. (51), the exponential inside the denominator sum $\sum_{j \in \mathcal{K} \setminus \{k\}}$ writes $\exp\big(-\frac{2^{r(\epsilon_1)}-1}{\xi_0 \gamma_k \mathbf{a}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{a}_k}\big)$ (carrying outer index $k$) instead of index $j$ from Eq. (32) (`main.tex:411`).
- **Counterexamples (`ErrataAsymptotics.lean`)**:
  - `Papers.arxiv_2102_01624.exists_counterexample_prop1_without_hconc` (a sequence of independent $M = 2$ ULA networks with $K_n = n + 2$ where relay $0$ dominates all D2D links into $k \ge 1$, `detJointSuccessProb → 1`, yet `condJointSuccessProb` fails to converge in probability to `detJointSuccessProb` and `statJointSuccessProb - detJointSuccessProb` fails to converge to `0`).
  - `Papers.arxiv_2102_01624.uneditedD2DSmamOutageLHS` and `Papers.arxiv_2102_01624.exists_counterexample_e1_deter_subscript` (a $K = 2$, $M = 1$ network with distinct direct gains $\gamma = ![1, 2]$ where the true `d2dSmamOutageLHS` satisfies equality while `uneditedD2DSmamOutageLHS` strictly violates the target inequality).
- **Amended formulation (`RelayConcentration.lean`, `DeterministicEquivalent.lean`, `StatisticalMulticast.lean`)**:
  - `Papers.arxiv_2102_01624.tendsto_condJointSuccessProb_sub_detJointSuccessProb_inProb` and `Papers.arxiv_2102_01624.tendsto_statJointSuccessProb_sub_detJointSuccessProb` prove convergence in probability and in expectation under vanishing `maxRelayLinkRatio * Real.log K` and `maxPhaseTwoHazard` (`exists_denseNetwork_prop1_witness`).
  - `Papers.arxiv_2102_01624.d2dSmamOutageLHS` uses the index-$j$ denominator exponential matching Eq. (32) (`detJointSuccessProb_ge_iff_d2dSmamOutageLHS_le`, `d2dSmamOptEps1_spec`).

---

### 5. Section IV-C Pathloss Bounds, Missing `1/2`, and Proportional-$M$ Scaling (`main.tex:549-568`)

- **Source discrepancies**:
  1. **D2D pathloss upper bound Eq. (56) (`main.tex:550`)**: For $d_k \in [R_{\min}, R_{\max}]$, the upper bound $\gamma_{jk} \le (2 R_{\min})^{-\alpha}$ fails because two UEs on the inner circle $d_j = d_k = R_{\min}$ separated by $\pi / 3$ have mutual distance $d_{jk} = R_{\min} < 2 R_{\min}$ (only the lower bound $\gamma_{jk} \ge (2 R_{\max})^{-\beta}$ holds by the triangle inequality $d_{jk} \le 2 R_{\max}$).
  2. **Omitted half-duplex `1 / 2` in Eq. (59) (`main.tex:559`, `563-566`)**: Although Eq. (53) (`main.tex:544`) defines $\tilde{r}$ with pre-logarithmic factor $1/2$, Eq. (59) and the subsequent $K \to \infty$ limits omit the factor $1/2$.
  3. **Proportional scaling $M = K / c$ (`main.tex:565-568`)**: Treating $\bar{\gamma}_{\mathcal{U}}$ as fixed while scaling $M = K / c$ predicts unbounded $\log_2(1 + \sqrt{K})$ growth. In fact, $\bar{\gamma}_{\mathcal{U}} = \sum_{k \in \mathcal{U}} \gamma_k^{-1/2} \ge M R_{\min}^{\alpha/2}$ grows linearly with $M$, so the asymptotic rate $\tilde{r}$ remains uniformly bounded above by a constant independent of $(K, M)$.
- **Counterexamples (`ErrataAsymptotics.lean`)**:
  - `Papers.arxiv_2102_01624.exists_counterexample_d2d_pathloss_upper_bound` (`Rmin = 1`, `Rmax = 2`, `α = 2`, points `(0, 1)` and `(π/3, 1)` at distance `1`).
  - `Papers.arxiv_2102_01624.uneditedD2DSmamLowerBound` and `Papers.arxiv_2102_01624.exists_counterexample_r_lower_missing_half`.
  - `Papers.arxiv_2102_01624.exists_counterexample_proportional_scaling_bounded` (explicit shifted-DFT sequence with $M_n = n + 1$, $K_n = 2(n + 1)$, where `d2dSmamApproxOutageRate` is uniformly bounded above while the paper's proportional-scaling formula diverges to $\infty$).
- **Amended formulation (`StatisticalAsymptotics.lean`)**:
  - `Papers.arxiv_2102_01624.nlosPathloss_ge_two_mul_rmax`, `Papers.arxiv_2102_01624.d2dSmamLowerBound` (including `halfDuplexRate`), `Papers.arxiv_2102_01624.d2dSmamApproxOutageRate_ge`, `Papers.arxiv_2102_01624.tendsto_d2dSmamLowerBound_fixedM`, and `Papers.arxiv_2102_01624.d2dSmamApproxOutageRate_pos_lower_and_upper_proportional` (both uniform positive lower bound and uniform constant upper bound).

---

### 6. Topological Phase-2 Coherent vs. Non-Coherent Integral (Eq. (67), `main.tex:595-599`)

- **Note**: Eq. (67) (`main.tex:596-598`) equates the coherent spatial Phase-2 decoding probability
  $$\Pr\bigg[\log_2\bigg(1 + \Big|\int_{\mathcal{U}} \sqrt{\xi_{\mathrm{UE}}} f(\mathbf{p}') h(\mathbf{p}, \mathbf{p}')\,\mathrm{d}\mathbf{p}'\Big|^2\bigg) \ge r\bigg]$$
  with the non-coherent exponential formula
  $$\mathbb{E}\bigg[\exp\bigg(-\frac{2^r - 1}{\xi_{\mathrm{UE}} \int_{\mathcal{U}} f(\mathbf{p}') \gamma(\mathbf{p}, \mathbf{p}')\,\mathrm{d}\mathbf{p}'}\bigg)\bigg].$$
  Under $f \ge 0$ and $\int_{\mathcal{U}} f\,\mathrm{d}\nu \le 1$, Cauchy–Schwarz gives $(\int_{\mathcal{U}} f \sqrt{\gamma})^2 \le (\int_{\mathcal{U}} f) \int_{\mathcal{U}} f \gamma \le \int_{\mathcal{U}} f \gamma$, so the coherent expression is bounded above by the non-coherent expression (`≤`), with strict inequality whenever either $\int_{\mathcal{U}} f\,\mathrm{d}\nu < 1$ or $\gamma(\mathbf{p}, \cdot)$ is non-constant on $\mathcal{U}$ under positive measure.
- **Counterexample (`ErrataAsymptotics.lean`)**:
  - `Papers.arxiv_2102_01624.exists_counterexample_topoPhaseTwo_strict_lt` proves strict inequality `topoPhaseTwoCoherentProb < topoPhaseTwoProb` on `toyTwoSectorsSet` in both the non-constant pathloss regime ($\int_{\mathcal{U}} f\,\mathrm{d}\nu = 1$) and the constant-gain sub-domain regime ($\int_{\mathcal{U}} f\,\mathrm{d}\nu = 1/2 < 1$).
- **Amended formulation (`TopologicalCSIT.lean`)**:
  - `Papers.arxiv_2102_01624.sq_integral_mul_sqrt_le`, `Papers.arxiv_2102_01624.prob_topoPhaseTwo_fixedSet_le`, and `Papers.arxiv_2102_01624.topoPhaseTwoCoherentProb_le_topoPhaseTwoProb` prove the exact general Cauchy–Schwarz inequality relating `topoPhaseTwoCoherentProb` and `topoPhaseTwoProb`.

## Source & Attribution

- **Title**: *D2D-Aided Multi-Antenna Multicasting under Generalized CSIT*
- **Author(s)**: Placido Mursia, Italo Atzeni, Mari Kobayashi, David Gesbert
- **Copyright**: Copyright © 2021 Placido Mursia, Italo Atzeni, Mari Kobayashi, David Gesbert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01624 (`arXiv:2102.01624v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Verified exclusively under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Source discrepancies**: Six statement and proof discrepancies identified during formalization (in Eq. (11), Lemma 1, Algorithm 1 `(S.2)` / Theorem 1, Proposition 1 / Eq. (51), Section IV-C scaling bounds, and Eq. (67)) are resolved by formalizing the sharp amended statements downstream and proving genuine-carrier counterexamples to the unedited formulations in `Errata.lean`, `ErrataAlgorithm.lean`, and `ErrataAsymptotics.lean`. See `## Formalization Notes` for details.
- **Canonical carriers reused**:
  - `Matrix.HermFrobenius (Fin M)` (`PaperLib.Optimization.Conic.HermitianSemidefinite`) for Hermitian positive-semidefinite transmit covariance matrices $\mathbf{\Gamma} \succeq \mathbf{0}$ with $\mathrm{tr}(\mathbf{\Gamma}) \le 1$.
  - `Optimization.NonlinearProgram` and `IsKKTPoint` (`PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`) for smooth matrix KKT optimality in Proposition 2 / Appendix A.
  - `TauCeti.Probability.properComplexGaussianMeasure` (`TauCeti.Probability.Distributions.Gaussian.ProperComplex.{Basic,Affine,Modulus,Moments}`) for proper circularly symmetric complex Gaussian fading $\mathcal{CN}(\mathbf{0}, \mathbf{I})$.
  - `ProbabilityTheory.expMeasure` (`Mathlib.Probability.Distributions.Exponential`, `TauCeti.Probability.Distributions.Exponential.Basic`) and `MeasureTheory.Measure` Bochner integrals for exponential SNR distributions and spatial integration.

## Module Map

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [../arxiv-2102.01624.lean](Papers/arxiv_2102_01624/) | Umbrella | Re-exports all 13 formalization modules under `Papers.arxiv_2102_01624` |
| [ChannelModel.lean](Papers/arxiv_2102_01624/ChannelModel.lean) | Section II (Eqs. (1)–(13), Eq. (33)) | `quadForm`, `hermTrace`, `IsTransmitCov`, `transmitCovSet`, `phaseOneRate`, `phaseTwoRate`, `ulaArrayVector`, `losPathloss`, `nlosPathloss`, `avgSuccessProb`, `avgMulticastRate`, `outageMulticastRate`, `ProblemFeasible`, `stdComplexGaussianMeasure`, `statPhaseOneProb` |
| [JointSuccessModel.lean](Papers/arxiv_2102_01624/JointSuccessModel.lean) | Section II-E(b) (Eqs. (11)–(12)), Section IV | `statJointMeasure`, `statZ1`, `statRelaySet`, `statJointSuccessEvent`, `statJointSuccessProb`, `condJointSuccessProb`, `statOutageMulticastRate` |
| [ConditionalSuccessReduction.lean](Papers/arxiv_2102_01624/ConditionalSuccessReduction.lean) | Section II-E(b), Section IV | Coordinate independence (`iIndepFun_statZ1`), Fubini conditional reduction (`statJointSuccessProb_eq_integral_condJointSuccessProb`), rate antitonicity |
| [RelayConcentration.lean](Papers/arxiv_2102_01624/RelayConcentration.lean) | Section IV (Prop. 1, Eq. (32)) | `expectedRelayGain`, `maxRelayLinkRatio`, `maxPhaseTwoHazard`, finite-$K$ Bernstein–Chebyshev probability and mean deviation bounds |
| [DeterministicEquivalent.lean](Papers/arxiv_2102_01624/DeterministicEquivalent.lean) | Section IV (Prop. 1, Eq. (32)) | `tendsto_condJointSuccessProb_sub_detJointSuccessProb_inProb`, `tendsto_statJointSuccessProb_sub_detJointSuccessProb`, `exists_denseNetwork_prop1_witness` |
| [SinglePhaseBaseline.lean](Papers/arxiv_2102_01624/SinglePhaseBaseline.lean) | Section II-B, Section III-A (Lemma 1), Sections IV-A–B (Prop. 2), App. A | `multicastCapacity`, `mamCov`, `topGainFinset`, amended Lemma 1 (`statSubsetOpt_topGainFinset_of_exchangeable`, `iidGaussianChannel`, `statSubsetOpt_topGainFinset_gaussian`), `smamOutageRate`, `IsOrthArrayFamily`, `orthArrayCov`, global & KKT optimality (`orthArrayCov_maximizes_smamOutageRate`, `orthArrayCov_matrixKKT`, `orthArrayCov_isKKTPoint`) |
| [PerfectCSIT.lean](Papers/arxiv_2102_01624/PerfectCSIT.lean) | Section III (Alg. 1, Thm. 1) | `perfZ1`, `perfZ2`, `perfAvgSuccessProb`, `perfMaxRate`, `d2dMamStep`, `MonotonePhaseTwo`, `d2dMamRate_mono`, `exists_d2dMam_converges`, `d2dMam_isAlternatingOpt`, `d2dMam_isLocalMax_of_phaseOne_ne`, `exists_perfectCSIT_localMax_witness` |
| [StatisticalMulticast.lean](Papers/arxiv_2102_01624/StatisticalMulticast.lean) | Section IV-B (Alg. 2, Eqs. (42)–(51)) | `d2dSmamSet`, `d2dSmamNorm`, `d2dSmamCov`, `d2dSmamRate`, `d2dSmam_optimality_phaseOne`, `d2dSmamOutageLHS`, `existsUnique_d2dSmam_eps1`, `d2dSmamOptEps1_spec` |
| [StatisticalAsymptotics.lean](Papers/arxiv_2102_01624/StatisticalAsymptotics.lean) | Section IV-C (Eqs. (53)–(59)) | `d2dSmamAsymptScale`, `d2dSmamAsymptEps1`, `d2dSmamApproxOutageRate`, `tendsto_d2dSmamOptEps1_div_asymptEps1`, `tendsto_halfDuplexRate_d2dSmamRate_div_approx`, `d2dSmamLowerBound`, `tendsto_d2dSmamLowerBound_fixedM`, `d2dSmamApproxOutageRate_pos_lower_and_upper_proportional` |
| [TopologicalCSIT.lean](Papers/arxiv_2102_01624/TopologicalCSIT.lean) | Section V (Alg. 3), Section VI-C (Fig. 5(a)) | `polarPoint`, `planarDist`, `topoDirectChannel`, `topoPhaseOneProb`, `topoPhaseTwoCoherentProb`, `topoPhaseTwoProb`, `topoPhaseTwoCoherentProb_le_topoPhaseTwoProb`, `topoAvgSuccessProb`, `TmamBatch`, `d2dTmamCov`, `d2dTmamRate`, `toyTwoSectorsSet`, `polarAreaMeasure_real_toyTwoSectorsSet`, `exists_toyTwoSectors_witness` |
| [Errata.lean](Papers/arxiv_2102_01624/Errata.lean) | Section II-E(b), Section III-A (Lemma 1) | Counterexamples for discrepancies 1–2 (`exists_counterexample_uneditedJointSuccessProb`, `exists_counterexample_ulaChannel_cov_mismatch`, `exists_counterexample_lem1_jensen_reversal`, `exists_counterexample_lem1_topGainFinset_suboptimal`) |
| [ErrataAlgorithm.lean](Papers/arxiv_2102_01624/ErrataAlgorithm.lean) | Section III-B (Alg. 1, Thm. 1) | Counterexamples for discrepancy 3 (`exists_counterexample_alg1_step2_equality_empty`, `exists_counterexample_alg1_nonmonotone_nonconvergent`, `exists_counterexample_alg1_fixed_point_not_local_max`) |
| [ErrataAsymptotics.lean](Papers/arxiv_2102_01624/ErrataAsymptotics.lean) | Section IV, Section IV-B, Section IV-C, Section V | Counterexamples for discrepancies 4–6 (`exists_counterexample_prop1_without_hconc`, `exists_counterexample_e1_deter_subscript`, `exists_counterexample_d2d_pathloss_upper_bound`, `exists_counterexample_r_lower_missing_half`, `exists_counterexample_proportional_scaling_bounded`, `exists_counterexample_topoPhaseTwo_strict_lt`) |

## Figures & Numerical Evaluations

- **System architecture (Fig. 1, `img/Sys_model_22.pdf`, Section II)**: Two-phase BS multicasting and D2D opportunistic relaying geometry modeled in `ChannelModel.lean`.
- **Two-sector toy scenario (Fig. 5(a), `img/Toy_ex_scenario2.pdf`, Section VI-C)**: The explicit line-of-sight two-sector region ($R_{\max} = 20\,\mathrm{m}$, area $A = 100\,\mathrm{m}^2$, uniform UE density $\lambda = 0.5$) is formalized by `toyTwoSectorsSet`, `polarAreaMeasure`, `polarAreaMeasure_real_toyTwoSectorsSet`, `setIntegral_toyTwoSectorsSet_density`, and `exists_toyTwoSectors_witness` in `TopologicalCSIT.lean`.
- **Empirical Monte Carlo simulation plots (Section VI: Figs. 2–7) and Section VII**: Prose summary and empirical simulation figures averaged over $5 \times 10^3$ random UE drops; these contain no additional mathematical lemmas or theorems beyond Sections II–V and the Section VI-C domain model.
