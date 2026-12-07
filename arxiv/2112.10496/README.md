# Improving Energy Efficiency of Massive MIMO Relay Systems using Power Bisection Allocation for Cell-Edge Users (`arXiv:2112.10496v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Improving Energy Efficiency of Massive MIMO Relay Systems using Power Bisection Allocation for Cell-Edge Users* (`arXiv:2112.10496v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improving Energy Efficiency of Massive MIMO Relay Systems using Power Bisection Allocation for Cell-Edge Users*
- **Author(s)**: Mohammad Koolivand, Mohammad Hossein Bahonar, Mohammad Sadegh Fazel
- **Copyright**: Copyright © 2021 Mohammad Koolivand, Mohammad Hossein Bahonar, Mohammad Sadegh Fazel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10496 (`arXiv:2112.10496v1`); DOI: https://doi.org/10.1109/IranianCEE.2019.8786368; Iranian Conference on Electrical Engineering (ICEE), pp. 1470–1475, 2019.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, optimization formulations, and power-allocation algorithms in Sections II–VI of `arXiv:2112.10496v1` (`bare_conf.tex`) are formalized inside `namespace Papers.arxiv_2112_10496` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), backed by reusable fractional-programming and univariate bisection results in `PaperLib.Optimization.Fractional.AffineRatioBisection`.

Sections V–VI additionally report empirical Monte Carlo plots (Figures 2–4); the mathematical content behind those comparisons—specifically the `TDS` / `PBR-ODSB` / `PBB-ODSR` performance hierarchy, spectral-efficiency monotonicity under maximum transmit power, EE–SE tradeoff, and maximum-power energy-efficiency suboptimality—is formalized analytically and instantiated on the non-degenerate complex channel witness `sampleRelayChannel`. Five statement discrepancies found in the compiled source are documented with compiling counterexamples and verified repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `PaperLib.Optimization.Fractional.AffineRatioBisection` | Quasiconcavity of concave-over-convex/affine ratios, Dinkelbach equivalence, univariate affine-denominator quotient calculus, box clamping, derivative-sign bisection |
| `Papers.arxiv_2112_10496.ChannelModel` | Complex two-hop AF massive MIMO channel (`RelayChannel`), ZF Moore–Penrose precoders, power normalizations, trace identities, channel witness (`sampleRelayChannel`) |
| `Papers.arxiv_2112_10496.SignalAndRates` | Deterministic & stochastic signal propagation, Bochner second-moment transmit power & SINR expectations, sum rate, spectral efficiency, strict concavity, asymptotes |
| `Papers.arxiv_2112_10496.PowerAndEnergyEfficiency` | RF/coding/precoding power consumption (`PowerModel`), `energyEfficiency`, compact feasible set, univariate unimodality, max-power suboptimality, joint non-concavity & joint quasiconcavity |
| `Papers.arxiv_2112_10496.QosBounds` | QoS SINR thresholds, repaired minimum relay and BS power formulas (`relayMinPower`, `bsMinPower`), interval feasibility reductions, QoS-violation counterexamples |
| `Papers.arxiv_2112_10496.PowerBisectionAlgorithm` | Exact best responses, Algorithm 1 (`PBA`) geometric bracket expansion & bisection convergence, premature-termination counterexample |
| `Papers.arxiv_2112_10496.AlternatingAndGridSearch` | `TDS`, `PBR-ODSB`, `PBB-ODSR` grid search hierarchy & convergence, Algorithm 2 (`AOP`) monotone ascent, finite termination, cluster-point optimality, Table II modes, sample summaries |
| `Papers.arxiv_2112_10496` | Root export importing all six paper modules |

## Formalization Notes

All statements below are verified against the compiled source `bare_conf.tex` (`arXiv:2112.10496v1`) and accompanied by compiling counterexamples on non-degenerate complex channels (`sampleRelayChannel`) and power parameters (`samplePowerModel`).

### 1. Relay-to-User Channel Factorization Order (`bare_conf.tex:170`)

- **Compiled source**: Line 170 writes the $K \times N_r$ relay-to-user channel matrix as right multiplication $\mathbf{H}_{RU} = \mathbf{G}_{RU}\mathbf{D}^{1/2}$, where $\mathbf{D}$ holds the per-user large-scale fading coefficients.
- **Discrepancy**: Because $\mathbf{G}_{RU} \in \mathbb{C}^{K \times N_r}$ indexes $K$ users along rows and $N_r$ relay antennas along columns ($K \le N_r$), per-user scaling acts on the left by a $K \times K$ diagonal matrix $\mathrm{diag}(\sqrt{d_{RU,1}}, \dots, \sqrt{d_{RU,K}})\mathbf{G}_{RU}$ (`RelayChannel.relayUserChannel`). When $K < N_r$, a $K \times K$ diagonal matrix is not right-conformable with $\mathbf{G}_{RU}$, and an $N_r \times N_r$ right-diagonal factor scales antenna columns rather than user rows.
- **Counterexamples**: `relayUserChannel_rightMul_ne_leftScale` (`ChannelModel.lean`) shows row scaling vs. column scaling disagree at entry $(1,2)$, and `not_exists_rightDiag_eq_leftScale` proves that no $3 \times 3$ diagonal matrix $D$ satisfies $G_{RU} D = H_{RU}$ on `sampleRelayChannel`.

### 2. Joint Quasiconcavity of Downlink Energy Efficiency (`bare_conf.tex:334`)

- **Compiled source**: Line 334 states that *"the EE function is not a quasi-concave function of both BS and relay power simultaneously"*.
- **Discrepancy**: While both $R_{\mathrm{sum}}(P_b, P_r)$ and $\eta_{EE}(P_b, P_r)$ fail joint *concavity* on $[0,\infty) \times [0,\infty)$ (`not_concaveOn_sumRate`, `not_concaveOn_energyEfficiency` in `PowerAndEnergyEfficiency.lean`), under the uniform-SINR two-hop ZF model of Sections II–III (), $\eta_{EE}(P_b, P_r)$ **is** jointly quasiconcave on $[0,\infty) \times [0,\infty)$ for every `RelayChannel` and `PowerModel`.
- **Verification**: `RelayChannel.quasiconcaveOn_energyEfficiency` (`PowerAndEnergyEfficiency.lean`) proves `QuasiconcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) (fun p ↦ ch.energyEfficiency pm p.1 p.2)` directly from the second-derivative analysis along arbitrary line segments in $(0,\infty)^2$.

### 3. Minimum Feasible Relay Power Formula (`bare_conf.tex:354–357`)

- **Compiled source**: Lines 354–357 state
  $$P_{r_{\min}} = \max_{k=1,\dots,K} \frac{(2^{2 R_{\min,k}} - 1) M \sigma_u^2}{\alpha_b^2 - (2^{2 R_{\min,k}} - 1)\sigma_u^2}, \qquad M = (\alpha_b^2 + \sigma_r^2)\,\mathrm{tr}(\mathbf{H}_{RU}\mathbf{H}_{RU}^h)^{-1}.$$
- **Discrepancy**: Solving $\frac{W}{2}\log_2(1 + \frac{\alpha_b^2 \alpha_r^2}{\alpha_r^2 \sigma_r^2 + \sigma_u^2}) \ge R_{\min,k}$ with $\alpha_r^2 = P_r / M$ yields the SINR threshold $\theta_k = 2^{2 R_{\min,k}/W} - 1$ (including the bandwidth $W$) and denominator $\alpha_b^2 - \theta_k \sigma_r^2$ featuring the **relay** noise variance $\sigma_r^2$ rather than $\sigma_u^2$ (subject to $\alpha_b^2 > \theta_k \sigma_r^2$).
- **Repair & Counterexample**: `RelayChannel.relayMinPower` and `RelayChannel.forall_userRate_ge_iff_relayMinPower` (`QosBounds.lean`) establish the exact equivalence. `paperRelayMinPowerRaw_violates_qos` evaluates the compiled formula (`paperRelayMinPowerRaw`) on `sampleRelayChannel` at $P_b = 1$, $W = 1$, $R_{\min} \equiv 1$, yielding $19/36 < 19/12 = P_{r,\min}$ and strictly violating $R_k \ge 1$.

### 4. Minimum Feasible BS Power Formula (`bare_conf.tex:376–378`)

- **Compiled source**: Lines 376–378 state
  $$P_{b_{\min}} = \max_{k=1,\dots,K} \frac{(2^{2 R_{\min,k}} - 1) M (\alpha_r^2 + \sigma_r^2 + \alpha_u^2)}{\alpha_r^2}.$$
- **Discrepancy**: Under fixed relay transmit power $P_r$, both $\alpha_r^2 = P_r / ((\alpha_b^2 + \sigma_r^2)c_r)$ and $M$ depend on $P_b$, $\alpha_u^2$ is undefined, and the bandwidth $W$ is omitted. Solving $\gamma_{u,k}(P_b, P_r) \ge \theta_k$ directly in $P_b$ with $P_r$ fixed yields $P_{b,\min} = \max_k \frac{\theta_k c_b \sigma_r^2 (P_r + c_r \sigma_u^2)}{P_r - \theta_k c_r \sigma_u^2}$ for $P_r > \theta_k c_r \sigma_u^2$.
- **Repair & Counterexample**: `RelayChannel.bsMinPower` and `RelayChannel.forall_userRate_ge_iff_bsMinPower` (`QosBounds.lean`) prove exact equivalence. `paperBsMinPowerRaw_violates_qos` proves on `sampleRelayChannel` ($P_r = 3/10$, $P_b = 1$, $R_{\min} \equiv 1$) that for both $\alpha_u = 0$ and $\alpha_u = \sqrt{\sigma_u^2}$, `paperBsMinPowerRaw` is strictly positive yet strictly below $92/15 = P_{b,\min}$, violating $R_k \ge 1$.

### 5. Algorithm 1 Bracket-EE Stopping Criterion (`bare_conf.tex:319–329`)

- **Compiled source**: Lines 16–26 of Algorithm 1 terminate the bisection loop on $|\eta_{EE}^2 - \eta_{EE}^1| \le \epsilon$, while lines 21 and 24 retain `η_EE ← η_EE^2` and `η_EE ← η_EE^1` without refreshing the endpoint values.
- **Discrepancy**: Even when endpoint values $\eta_{EE}(P^{(2)})$ and $\eta_{EE}(P^{(1)})$ are recomputed at every iteration, unimodality allows distinct bracketing endpoints $P^{(2)} < P_r^* < P^{(1)}$ straddling the peak $P_r^*$ to share the same objective value $\eta_{EE}(P^{(2)}) = \eta_{EE}(P^{(1)})$ while $(P^{(2)} + P^{(1)}) / 2 \neq P_r^*$. The test $|\eta_{EE}(P^{(2)}) - \eta_{EE}(P^{(1)})| \le \epsilon$ then holds with $0 \le \epsilon$ and terminates immediately at a strictly suboptimal midpoint.
- **Repair & Counterexample**: `pbaApprox` (`PowerBisectionAlgorithm.lean`) tracks bracket width $(P^{(1)} - P^{(2)}) \le \epsilon$ (or step count $n$ giving $(u-l)/2^{n+1}$ error) and proves geometric convergence (`tendsto_pbaRelayApprox`, `tendsto_pbaBsApprox`). `paperPbaStop_premature_termination` exhibits a concrete bracket $[1/5, r]$ ($r \in (6, 26)$) on `sampleRelayChannel` and `samplePowerModel` at $P_b = 1$ satisfying `pbaPaperStopCond` for every $\epsilon \ge 0$ while its midpoint $(1/5 + r)/2 > 3 > P_r^*$ has strictly lower energy efficiency than at $3$ and $P_r^*$.
