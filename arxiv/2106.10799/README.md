# Performance Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical discrepancies identified in the compiled LaTeX source of Ahmed Al Amin and Soo Young Shin, *Performance Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol* (`arXiv:2106.10799v1`, submitted `2021-06-20`, `main.tex`, compiled portion lines 362–1080 ending at `\end{document}`, together with Figures 1–9). Every discrepancy below is verified by explicit Lean 4 theorems on canonical Rayleigh fading carriers and admissible system parameters, and is paired with amended formulas and exact characterizations.

---

### 1. Post-SIC and pre-SIC SINRs in Equations (9)–(10) and imperfect SIC in Theorem 1

- **Source location**: Section 2.1, Equations (8)–(10) (lines 565–573) and Section 2.3, Theorem 1, Equation (25) and proof (lines 633–657) in `main.tex` (`arXiv:2106.10799v1`).
- **Source statement**: After writing the post-SIC received signal at $UE_1$ as
  $$y_{{S,1}_{\mathrm{NOMA}}}^{t_1} = \bigl(\sqrt{p_N(1-\delta)P}\,x_2 + \beta\sqrt{p_F(1-\delta)P}\,x_3\bigr)h_{S,1} + n_1 \qquad (8),$$
  Equations (9)–(10) state
  $$\gamma_{x_2}^{t_1} = \frac{(1 - \delta)\rho |h_{S,1}|^2 p_N}{(1 - \delta) + 1} \qquad (9), \qquad \gamma_{x_3 \to x_2}^{t_1} = \frac{(1 - \delta)\rho |h_{S,1}|^2 p_F}{\beta^2 (1 - \delta)\rho |h_{S,1}|^2 p_N + 1} \qquad (10).$$
  Theorem 1 (Equation (25)) states
  $$C_1^{\mathrm{erg}} = \frac{1 - \theta}{3\ln 2}\left\{-\mathrm{Ei}\!\left(\frac{-1}{g}\right)e^{\frac{1}{g}}\right\} + \frac{1 - \theta}{3\ln 2}\left\{-\mathrm{Ei}\!\left(\frac{-1}{h}\right)e^{\frac{1}{h}}\right\},$$
  with $g \triangleq (1 - \delta)\lambda_{S,1}\rho p_N$ and $h \triangleq \lambda_{S,1}\rho p_N$.
- **Note**:
  1. From Equation (8) and $\rho = P / \sigma^2$, the physical post-SIC SINR for decoding $x_2$ after cancelling $x_3$ with residual factor $\beta \in [0, 1]$ is $\gamma_{x_2,\mathrm{phys}}^{t_1} = \frac{(1 - \delta)\rho |h_{S,1}|^2 p_N}{\beta^2 (1 - \delta)\rho |h_{S,1}|^2 p_F + 1}$ (`sinrX2Phase1Phys`), which reduces to $A = (1 - \delta)\rho |h_{S,1}|^2 p_N$ (`sinrX2Phase1Perfect`) when $\beta = 0$. Printed Equation (9) replaces the residual interference term $\beta^2 (1 - \delta)\rho |h_{S,1}|^2 p_F$ in the denominator with $(1 - \delta)$, omitting both $\beta^2$ and $\rho |h_{S,1}|^2 p_F$.
  2. In downlink NOMA SIC at $UE_1$, the far-user symbol $x_3$ ($p_F > p_N$) is decoded *first*, treating $x_2$ as full interference before cancellation, so the pre-SIC SINR is $\frac{(1 - \delta)\rho |h_{S,1}|^2 p_F}{(1 - \delta)\rho |h_{S,1}|^2 p_N + 1}$ (`sinrX3ToX2PreSIC`, matching $L$ in the proof of Theorem 2 on line 666), without $\beta^2$ in the denominator. Printed Equation (10) agrees with `sinrX3ToX2PreSIC` only at $\beta = 1$.
  3. Theorem 1 evaluates $\mathbb{E}[C_{x_2}]$ at perfect SIC ($\beta = 0$), which matches Equation (25) when $\beta = 0$ (`ergodicCapUE1_eq_paper_of_perfectSIC`), but strictly exceeds both the ergodic capacity under printed Equation (9) (`ergodicCapUE1_eq9_lt_paper`) and the physical ergodic capacity under imperfect SIC $\beta > 0$ (`ergodicCapUE1_imperfectSIC_lt_paper`), including the Section 3 benchmark configuration with $\beta = 1$ (`ergodicCapUE1_paperBenchmarkImperfectSic_lt_paper`).
- **Lean witness and comparison theorems** ([`ProtocolModel.lean`](Papers/arxiv_2106_10799/ProtocolModel.lean), [`ErgodicUser1.lean`](Papers/arxiv_2106_10799/ErgodicUser1.lean)):
  - `sinrX2Phase1Phys_zero`, `sinrX2Phase1Paper_lt_perfect`, `sinrX2Phase1Phys_lt_perfect`, `sinrX3ToX2Paper_one`.
  - `ergodicCapUE1_eq9_lt_paper`, `ergodicCapUE1_imperfectSIC_lt_paper`, `ergodicCapUE1_paperBenchmarkImperfectSic_lt_paper`, `ergodicCapUE1_paperBenchmarkEq9_lt_paper`.
- **Amended theorems** ([`ErgodicUser1.lean`](Papers/arxiv_2106_10799/ErgodicUser1.lean)):
  - `ergodicCapUE1_eq_paper_of_perfectSIC`: exact Theorem 1 identity when $\beta = 0$.
  - `ergodicCapUE1_eq_of_imperfectSIC` and `ergodicCapUE1_config_imperfectSIC`: exact closed form for general $\beta > 0$ using `eiTail`.
  - `ergodicCapUE1_eq_of_eq9`: exact closed form corresponding to printed Equation (9).

---

### 2. Figure 2 sub-slot partition vs. Section 2 text and Equations (15), (19)–(21)

- **Source location**: Section 2, Figure 2 (lines 533–542, `Fig2.jpg`) and Equations (15), (19)–(21) (lines 594–618) in `main.tex` (`arXiv:2106.10799v1`).
- **Source statement**: Figure 2 depicts the frame of total duration $T$ with three sub-blocks labeled $\theta T$, $(1 - \theta)T / 2$, and $(1 - \theta)T / 2$, omitting $x_4$ in Phase 2, whereas the surrounding Section 2 text (line 542) and Equations (15) and (19)–(21) split $(1 - \theta)T$ into three equal sub-slots of duration $(1 - \theta)T / 3$ (one for Phase-1 NOMA $(x_2, x_3)$, one for Phase-2 DF relaying of $\hat{x}_3$, and one for Phase-2 direct transmission of $x_4$ to $UE_1$).
- **Note**: In Figure 2, the $(1 - \theta)T / 2$ labels reflect a two-sub-slot diagram rather than the three-sub-slot partition $\theta T + 3 \cdot \frac{(1 - \theta)T}{3} = T$ used in the analytical capacity and relay-power formulas. (In addition, Equation (15) normalizes $E_1$ and $P_1$ by noise variance $\sigma^2$ via $\rho = P / \sigma^2$, matching $\gamma_{x_3}^{t_2} = |h_{1,2}|^2 P_1$ in Equation (14).)
- **Lean verification** ([`ProtocolModel.lean`](Papers/arxiv_2106_10799/ProtocolModel.lean)):
  - `timePartitionSum`: verifies $\theta + 3 \cdot ((1 - \theta) / 3) = 1$.
  - `harvestedEnergy_div_slot_eq_relayPower`: verifies $E_1 / ((1 - \theta)T / 3) = P_1$ for $\theta \neq 1$ and $T \neq 0$.

---

### 3. Closed-form ergodic capacity of $UE_2$ in Theorem 2 and proof CDFs

- **Source location**: Section 2.3, Theorem 2, Equations (29)–(34) and proof (lines 659–686) in `main.tex` (`arXiv:2106.10799v1`).
- **Source statement**: Theorem 2 states that the ergodic capacity of $UE_2$ is
  $$C_2^{\mathrm{erg}} = \frac{1 - \theta}{3\ln 2}\left\{-\mathrm{Ei}(-(l + q))e^{l + q} + \mathrm{Ei}(-(r + s))e^{r + s}\right\} + \frac{\theta}{\ln 2}\left\{-\mathrm{Ei}\!\left(\frac{-1}{u}\right)e^{\frac{1}{u}}\right\},$$
  where $l = \frac{1}{\lambda_{S,1}\rho(1 - \delta)}$, $q = \frac{1}{\lambda_{1,2}\rho}$, $r = \frac{1}{\lambda_{S,1}\rho p_N(1 - \delta)}$, $s = \frac{1}{\lambda_{1,2}\rho p_N}$, and $u = \lambda_{S,2}\rho$. In the proof, Equations (30)–(33) write
  $$F_l(L) = 1 - \frac{\rho\lambda_{S,1}p_F(1-\delta)}{(1-\delta)(\rho\lambda_{S,1}p_F + \rho\lambda_{S,1}p_N)}e^{\frac{-l}{\rho\lambda_{S,1}p_F(1-\delta)}},$$
  $$F_q(Q) = 1 - \frac{\rho\lambda_{S,2}p_F}{\rho\lambda_{S,2}p_F + \rho\lambda_{S,2}p_N}e^{\frac{-q}{\rho\lambda_{S,2}p_F}},$$
  $$F_m(M) = \bigl(1 - e^{\frac{-m}{r+s}}\bigr) - \bigl(1 - e^{\frac{-m}{r+s}}\bigr), \qquad F_v(V) = 1 - e^{\frac{-v}{\lambda_{S,2}\rho P}}.$$
- **Note**:
  1. In the proof, compiled Equation (32) has two identical terms whose difference is identically $0$ (`paperCdfM_eq_zero`), compiled Equation (30) omits $-p_N l$ in the exponent denominator (evaluating to $p_N \neq 0$ at $l = 0$, `paperCdfL_at_zero_ne_zero`, and omitting $\beta^2$ if imperfect SIC is used), compiled Equation (31) similarly omits $-p_N q$ in the exponent denominator of $F_q(Q)$, and compiled Equation (33) includes an extra factor $P$ in the denominator despite $V \triangleq \rho |h_{S,2}|^2$.
  2. While the second term of Theorem 2 equals $\mathbb{E}[C_{x_1}]$ (`expectedCapX1_eq`), the first term equals $\frac{1 - \theta}{3\ln 2}\,\mathbb{E}\!\left[\ln\!\left(1 + \frac{p_F Y}{p_N Y + 1}\right)\right]$ where $Y = \min((1 - \delta)\rho |h_{S,1}|^2, \rho |h_{1,2}|^2)$ (`paperFirstTermUE2_eq_twoHopNomaApprox`). This omits the direct-link SINR $\gamma_{x_3}^{t_1}$ (and $\lambda_{S,2}$) from the three-way minimum $M = \min(\gamma_{x_3 \to x_2}^{t_1}, \gamma_{x_3}^{t_1}, \gamma_{x_3}^{t_2})$, omits $\beta^2$, and replaces $\gamma_{x_3}^{t_2} = \eta\rho |h_{S,1}|^2 |h_{1,2}|^2 \left(\frac{3\theta}{1 - \theta} + \delta\right)$ with a function independent of $\eta$ and $\theta$.
  3. Consequently, Theorem 2 strictly overestimates the true ergodic capacity $C_2 = \mathbb{E}[C_{x_1}] + \mathbb{E}[C_{x_3}]$ on every Rayleigh relay channel for all sufficiently small $\eta \in (0, 1)$ (including `paperBenchmarkChannel`), and even at $\eta = 1$ for all sufficiently small $\lambda_{S,2} \in (0, \min(\lambda_{S,1}, \lambda_{1,2}))$ regardless of $\beta \in \mathbb{R}$.
- **Lean counterexamples** ([`ErgodicUser2.lean`](Papers/arxiv_2106_10799/ErgodicUser2.lean)):
  - `paperCdfM_eq_zero` and `paperCdfL_at_zero_ne_zero`: verify the algebraic CDF issues in Equations (32) and (30).
  - `ergodicCapUE2_lt_paper_of_small_ehEff`: proves that for any `IsRayleighRelayChannel ch P` and admissible parameters, there exists $\eta_0 \in (0, 1]$ such that for all $\eta \in (0, \eta_0)$, true $C_2 < C_2^{\mathrm{erg}}$.
  - `exists_small_ehEff_ergodicCapUE2_lt_paper_benchmark`: specializes the small-$\eta$ counterexample to `paperBenchmarkChannel` and `paperBenchmarkConfig`.
  - `ergodicCapUE2_lt_paper_of_small_λS2`: proves that even at $\eta = 1$ (and for every $\beta \in \mathbb{R}$), on `canonicalRayleighChannel λS1 λS2 λ12` for all sufficiently small $\lambda_{S,2} > 0$, true $C_2 < C_2^{\mathrm{erg}}$.
- **Amended theorems** ([`ErgodicUser2.lean`](Papers/arxiv_2106_10799/ErgodicUser2.lean)):
  - `paperFirstTermUE2_eq_twoHopNomaApprox`: exact probabilistic characterization of Theorem 2's first term via the two-hop NOMA SNR minimum $Y$.
  - `exactRelaySurvival`, `ergodicCapX3Exact`, `ergodicCapUE2Exact`, `expectedCapX3_eq_exact`, and `ergodicCapUE2_eq_exact`: exact Tonelli double-integral representation of $\mathbb{E}[C_{x_3}]$ and $C_2$.
  - `expectedCapX3_le_relayBound` and `expectedCapX3_le_directBound`: explicit analytical upper bounds on $\mathbb{E}[C_{x_3}]$.

---

### 4. Closed-form time-switching candidate $\theta^*$ for EE maximization (Equation (37))

- **Source location**: Section 2.4, Equations (36)–(37) (lines 698–703) in `main.tex` (`arXiv:2106.10799v1`).
- **Source statement**: With energy efficiency $\mathrm{EE} = \frac{C_{\mathrm{sum}}}{2P + P_1 + p_N}$ (Equation (36)), Equation (37) states that the optimal time-switching fraction $\theta^*$ is given by
  $$\theta^* = 1 - \frac{E_1}{\eta |h_{S,1}|^2 (2P + P_1 + p_N)}.$$
- **Note**: Substituting $E_1 = \eta\rho |h_{S,1}|^2 \theta T + \eta\delta\rho |h_{S,1}|^2 (1 - \theta)T / 3 = \frac{1 - \theta}{3} P_1(\theta)$ for $T = 1$ (`thetaStarPaper_sub_eq`) shows that the right-hand side of Equation (37) still depends implicitly on $\theta$ and on the random fading gain $|h_{S,1}|^2$, while omitting both $C_{\mathrm{sum}}(\theta)$ and $\frac{d}{d\theta} C_{\mathrm{sum}}(\theta)$ (and missing the factor $\rho$ when $P \neq \sigma^2$). Consequently, neither a one-step evaluation of Equation (37) nor its exact fixed point maximizes `energyEfficiency`.
- **Lean counterexample and identity** ([`EnergyEfficiency.lean`](Papers/arxiv_2106_10799/EnergyEfficiency.lean)):
  - `thetaStarPaper_sub_eq`: exact algebraic substitution identity showing that the right-hand side equals $1 - \frac{(1 - \theta)P_1(\theta)}{3\eta |h_{S,1}|^2 (2P + P_1(\theta) + p_N)}$.
  - `exists_thetaStarPaper_suboptimal`: explicit admissible witness ($P = 1$, $\rho = 1$, $\delta = 2/5$, $\eta = 1$, $p_N = 2/5$, $h_{S,1} = 1/2$, and strictly increasing positive $C_{\mathrm{sum}}(\theta) = 1 + \theta$) where starting at $\theta = 1/10 \in (0, 1)$, both the one-step candidate $\theta' \in (0, 1)$ and the exact fixed point $\theta_{\mathrm{fp}} = 142/157 \in (0, 1)$ satisfy $\mathrm{EE}(\theta') < \mathrm{EE}(1/10)$ and $\mathrm{EE}(\theta_{\mathrm{fp}}) < \mathrm{EE}(1/10)$.

---

### 5. OMA-IHS SNR scaling, conflicting $\gamma_{x_4}^{\mathrm{OMA}}$ definitions, and $P_1^{\mathrm{OMA}}$ (Section 2.5)

- **Source location**: Section 2.5, Equations (38)–(45) and inline SINR/power displays (lines 706–740) in `main.tex` (`arXiv:2106.10799v1`).
- **Source statement**: For the 6-slot TDMA OMA-IHS benchmark with equal slots $t_1 = t_2 = t_3 = t_4 = t_5 = t_6 = \frac{1}{6}$, lines 721–726 write:
  $$\gamma_{x_1}^{\mathrm{OMA}} = \rho |h_{S,2}|^2 P, \quad \gamma_{x_2}^{\mathrm{OMA}} = (1 - \delta)\rho |h_{S,1}|^2 P, \quad \gamma_{x_3}^{\mathrm{OMA}} = (1 - \delta)\rho |h_{S,1}|^2 P,$$
  $$\gamma_{x_4}^{\mathrm{OMA}} = \rho |h_{S,1}|^2 P, \quad \gamma_{\hat{x}_3}^{\mathrm{OMA}} = \rho |h_{1,2}|^2 P_1^{\mathrm{OMA}}, \quad \gamma_{x_4}^{\mathrm{OMA}} = \rho |h_{1,2}|^2 P, \quad P_1^{\mathrm{OMA}} = \eta\rho |h_{S,1}|^2 \left(\frac{6\theta}{1 - \theta} + \delta\right).$$
- **Note**:
  1. **Duplicate power/SNR scaling**: Since $\rho \triangleq P / \sigma^2$ (Equation (6)), multiplying $\rho |h_{i,j}|^2$ by $P$ (or by $\rho$ when $P_1^{\mathrm{OMA}}$ already contains $\rho$) scales the SNRs by an extra factor of $P$ (or $\rho$), agreeing with the physically normalized SNRs only when $P = 1$ (and $\sigma^2 = 1$).
  2. **Conflicting $\gamma_{x_4}^{\mathrm{OMA}}$ definitions and slot-$t_4$ channel**: The text on line 706 assigns slot $t_6$ to direct $S \to UE_1$ transmission of $x_4$, matching $\gamma_{x_4}^{\mathrm{OMA}} = \rho |h_{S,1}|^2 P$ on line 724 (`sinrX4OmaPaperS1`), whereas line 725 immediately redefines $\gamma_{x_4}^{\mathrm{OMA}} = \rho |h_{1,2}|^2 P$ (`sinrX4OmaPaper12`). Similarly, line 706 assigns slot $t_4$ to direct $S \to UE_2$ transmission of $x_3$ (giving physical SNR $\gamma_{x_3,\mathrm{phys}}^{\mathrm{OMA}} = \rho |h_{S,2}|^2$), whereas line 723 prints $(1 - \delta)\rho |h_{S,1}|^2 P$.
  3. **OMA relay transmit power $P_1^{\mathrm{OMA}}$**: With six equal slots $t_1 = \dots = t_6 = 1/6$ (line 706), $UE_1$ harvests energy over $t_1$ (TS, duration $1/6$) and fraction $\delta$ of $t_3$ (PS, duration $\delta / 6$) and transmits during $t_5$ (duration $1/6$), yielding physical relay power $P_1^{\mathrm{OMA,phys}} = \eta\rho |h_{S,1}|^2 (1 + \delta)$, independent of $\theta$. The printed expression $\eta\rho |h_{S,1}|^2 \left(\frac{6\theta}{1 - \theta} + \delta\right)$ agrees with $P_1^{\mathrm{OMA,phys}}$ on $(0, 1)$ only at $\theta = 1/7$.
- **Lean discrepancy proofs and amended definitions** ([`EnergyEfficiency.lean`](Papers/arxiv_2106_10799/EnergyEfficiency.lean), [`PerformanceComparison.lean`](Papers/arxiv_2106_10799/PerformanceComparison.lean)):
  - `sinrX1OmaPaper_ne_phys` ($P \neq 1$), `sinrX4OmaPaperS1_ne_12` ($\|h_{S,1}\| \neq \|h_{1,2}\|$), and `relayPowerOmaPaper_ne_phys` ($\theta \in (0, 1)$, $\theta \neq 1/7$).
  - Physically normalized 6-slot OMA-IHS definitions `sinrX1OmaPhys`, `sinrX2OmaPhys`, `sinrX3OmaPhys`, `sinrX4OmaPhys`, `relayPowerOmaPhys`, `sinrX3HatOmaPhys`, closed-form ergodic capacities `ergodicCapX1OmaPhys`–`ergodicCap1OmaPhys` (`expectedCapX1OmaPhys_eq`–`expectedCap1OmaPhys_eq`), and high-SNR comparison theorems (`expectedSumCapOmaPhys_le_upperBound`, `tendsto_omaUpperBound_div_logb_atTop`, `eventually_cnoma_gt_omaUpperBound_atTop`).

## Source & Attribution

- **Title**: *Performance Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol*
- **Author(s)**: Ahmed Al Amin, Soo Young Shin
- **Copyright**: Copyright © 2021 Ahmed Al Amin, Soo Young Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10799 (`arXiv:2106.10799v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

- **Umbrella module**: [`Papers/arxiv_2106_10799.lean`](Papers/arxiv_2106_10799/) (`Papers.arxiv_2106_10799`)
- **Compiled manuscript**: `main.tex` (`arXiv:2106.10799v1`, submitted `2021-06-20`, compiled lines 362–1080 ending at `\end{document}`, together with Figures 1–9)
- **Axioms**: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero external axioms.

## Scope

This formalization covers all analytical definitions, theorems, closed-form capacity and energy-efficiency formulas, parametric sensitivity trends, high-SNR multiplexing-gain asymptotics, and 6-slot `OMA-IHS` / conventional time-switching comparisons in Sections 1–4 of `arXiv:2106.10799v1`.

The following numerical and external elements of the preprint are outside the formal scope:

- MATLAB Monte Carlo simulation point plots in Figures 3–9 and qualitative comparison curves against external schemes (`CNOMA-HS`, `WP-CNOMA`, `CNOMA-PS`) whose equations are not defined in `main.tex`. In their place, exact Rayleigh-expectation integrals, closed-form exponential-integral expressions, formal sensitivity/asymptotic theorems, and the self-contained 6-slot `OMA-IHS` and conventional time-switching (`convTsSumCap`) comparisons are proved, and all compiled equation discrepancies are paired with compiling counterexamples and amended statements in `## Formalization Notes`.

## Mathematical Carriers

All constructions operate on genuine probability, measure, complex-analytic, and real-analytic types:

- **Rayleigh fading channels**: `RayleighRelayChannel` and `IsRayleighRelayChannel` model $(h_{S,1}, h_{S,2}, h_{1,2}) : \Omega \to \mathbb{C}^3$ over a probability space $(\Omega, P)$ with independent exponentially distributed squared channel gains `HasLaw (fun ω ↦ ‖ch.h_ij ω‖ ^ 2) (expMeasure ch.λ_ij⁻¹) P` (`iIndepFun`) and ordered link variances $0 < \lambda_{S,2} < \lambda_{S,1}, \lambda_{1,2}$, explicitly instantiated via product proper complex circular Gaussian measures (`complexCircularGaussian`, `canonicalRayleighMeasure`, `canonicalRayleighChannel`, `isRayleighRelayChannel_canonical`) and specialized to the Section 3 benchmark geometry (`paperBenchmarkChannel`).
- **System configurations and NOMA power allocation**: `SwiptNomaConfig` and `IsAdmissibleSwiptNoma` capture $(\theta, \delta, \eta, \beta, P, \sigma^2, R_{\mathrm{th},1}, R_{\mathrm{th},2})$ together with downlink NOMA power factors `nomaPowerNear` ($p_N$) and `nomaPowerFar` ($p_F = 1 - p_N$), instantiated on `paperBenchmarkConfig` ($\beta = 1$) and `paperBenchmarkPerfectSicConfig` ($\beta = 0$).
- **Ergodic capacity integrals and special functions**: Ergodic capacities are formalized as Bochner/Lebesgue expectations `∫ ω, ... ∂P` and evaluated via `Real.cauchyExpIntegral` ($\mathrm{Ei}$) and `Real.expIntegralE1` ($E_1$), using Tonelli's theorem for the exact three-link cooperative minimum integral (`ergodicCapUE2Exact`) and filter limits (`Filter.Tendsto`) for high-SNR multiplexing gains and energy-efficiency decay.

## Module Organization and Source Mapping

| Module | Manuscript Sections & Labels | Principal Formalized Content |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2106_10799/SystemModel.lean) | Sec. 2, Eqs. (1)–(2), Fig. 1, Sec. 3 benchmarks | Path-loss variance $d^{-v}$, `RayleighRelayChannel`, `IsRayleighRelayChannel`, canonical complex circular Gaussian channel `canonicalRayleighChannel`, NOMA power allocation `nomaPowerNear` / `nomaPowerFar`, `SwiptNomaConfig`, `IsAdmissibleSwiptNoma`, and benchmark instances |
| [`ProtocolModel.lean`](Papers/arxiv_2106_10799/ProtocolModel.lean) | Sec. 2.1–2.3, Eqs. (3)–(21), Fig. 2 | Transmit SNR $\rho = P / \sigma^2$, normalized four-slot partition `timePartitionSum`, Phase-1 & Phase-2 signals, harvested energy $E_1$, DF relay power $P_1$, physical vs. printed SINRs (`sinrX1Phase1`–`sinrX4Phase2`), instantaneous capacities `instCapX1`–`instCapX4`, nonnegativity, upper bounds, and measurability |
| [`ErgodicUser1.lean`](Papers/arxiv_2106_10799/ErgodicUser1.lean) | Sec. 2.3, Theorem 1, Eqs. (22), (25)–(28) | Exponential-Rayleigh Shannon capacity integral `integral_logb_two_one_add_mul_of_hasLaw_exp` via `eiTail`, Theorem 1 closed form `ergodicCapUE1Paper` under perfect SIC (`ergodicCapUE1_eq_paper_of_perfectSIC`), printed Eq. (9) closed form & strict inequality (`ergodicCapUE1_eq9_lt_paper`), physical imperfect-SIC ($\beta > 0$) closed form & strict inequality (`ergodicCapUE1_imperfectSIC_lt_paper`), and benchmark specializations |
| [`ErgodicUser2.lean`](Papers/arxiv_2106_10799/ErgodicUser2.lean) | Sec. 2.3, Theorem 2, Eqs. (23), (29)–(34) | Theorem 2 closed form `ergodicCapUE2Paper`, exact $x_1$ expectation `expectedCapX1_eq`, two-hop NOMA-SNR identification `paperFirstTermUE2_eq_twoHopNomaApprox`, exact Tonelli double-integral formula `ergodicCapUE2Exact` (`ergodicCapUE2_eq_exact`), relay/direct upper bounds, small-$\eta$ and small-$\lambda_{S,2}$ counterexamples to Theorem 2, and proof CDF checks |
| [`EnergyEfficiency.lean`](Papers/arxiv_2106_10799/EnergyEfficiency.lean) | Sec. 2.4–2.5, Eqs. (36)–(45) | Energy efficiency `energyEfficiency`, relay power monotonicity `relayPower_strictMonoOn_tsRatio`, candidate `thetaStarPaper` substitution identity `thetaStarPaper_sub_eq` and suboptimality witness `exists_thetaStarPaper_suboptimal`, printed vs. physical 6-slot TDMA `OMA-IHS` SINRs/powers/capacities, closed-form OMA ergodic capacities, and OMA discrepancy proofs |
| [`PerformanceComparison.lean`](Papers/arxiv_2106_10799/PerformanceComparison.lean) | Sec. 2.3 Eq. (35), Sec. 3.1–3.2, Figs. 3–9 | Closed-form ESC `ergodicSumCapPaper`, monotonicity/antitonicity in $\rho$, $d_{S,1}$, $\theta$, $\delta$, and $\eta$, conventional TS-SWIPT comparison (`exists_tsRatio_cnomaIhs_gt_convTs`), high-SNR multiplexing gains $(2 + \theta)/3$ vs. $2/3$ (`eventually_cnoma_gt_omaUpperBound_atTop`), and EE decay as $\rho \to \infty$ and $\theta \to 1^-$ |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2106_10799
lake exe axioms --module Papers.arxiv_2106_10799
```
