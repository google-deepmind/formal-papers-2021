# Spatiotemporal Analysis for Age of Information in Random Access Networks under LCFS-R Protocol (`arXiv:2109.08825v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the queueing, stochastic-geometry, meta-distribution, and decentralized access-optimization results of Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, and H. Vincent Poor (*Spatiotemporal Analysis for Age of Information in Random Access Networks under Last-Come First-Serve with Replacement Protocol*, `arXiv:2109.08825v1`).

## Formalization Notes

This document records verified mathematical statement discrepancies identified while formalizing `arXiv:2109.08825v1` (`AoI_RAN_TWC_v3.tex`). Each amended statement is paired with a machine-checked counterexample in the Lean modules showing that the un-repaired printed formula does not hold under the paper's standing assumptions. All proofs and counterexamples rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Corollary 1 (`cor:beta_approx`, eqs. (14), (16), (17); lines 425, 433, 437)

- **Location**: `AoI_RAN_TWC_v3.tex`, lines 425, 433, 437 (Section III.B, Corollary 1).
- **Discrepancies**:
  1. **Eq. (14) denominator (line 425)**: prints $\beta_n = \frac{(1 - \kappa_n)[\kappa_n - c_n^{(2)}]}{c_n^{(1)} - \kappa_n^2}$ instead of $\frac{(1 - \kappa_n)[\kappa_n - c_n^{(2)}]}{c_n^{(2)} - \kappa_n^2}$. Since $\kappa_n = c_n^{(1)}$, the printed denominator equals $\kappa_n - \kappa_n^2$ rather than the variance $c_n^{(2)} - \kappa_n^2$ derived in Appendix E (line 996).
  2. **Eq. (16) step indexing (line 433)**: prints $\eta_{n-1}^{(k)}$ in terms of $f_n$, whereas step $n$ computes $c_n^{(m)}$ using $\eta_n^{(k)}$ via eq. (15) (line 429).
  3. **Eq. (17) base term (line 437)**: prints $\eta_0^{(k)} = (-1)^{k+1} \binom{\delta - 1}{k - 1} \frac{2 \pi^2 \theta^\delta \xi^k p^k}{\alpha \sin(\pi \delta)}$, which carries a spurious $(-1)^{k+1}$ sign and an extra $\pi \theta^\delta$ factor relative to the integral in (16) evaluated at $a_j^{(0)} = \xi$:
     $$(-1)^{k+1} (p \xi)^k \int_0^\infty (1 + v^{\alpha/2})^{-k}\,dv = \binom{\delta - 1}{k - 1} \frac{2\pi}{\alpha \sin(\pi \delta)} (p \xi)^k.$$
     The alternating sign $(-1)^{k+1}$ is already absorbed when expanding $\Gamma(k - \delta) = (\delta - 1)\cdots(\delta - k + 1)(-1)^{k-1}\Gamma(1-\delta)$ via Euler's reflection formula.
- **Lean repair & verified counterexamples** ([`MetaDistribution.lean`](Papers/arxiv_2109_08825/MetaDistribution.lean)):
  - `betaApproxBetaRepaired` and `betaApprox_moment_match` match both the first moment $c_1$ and second moment $c_2$.
  - `errata_betaApproxBeta_counterexample`: at $(c_1, c_2) = (1/2, 1/3)$, the printed denominator yields $a = b = 1/3$ with Beta variance $3/20 \neq 1/12 = c_2 - c_1^2$ and second moment $2/5 \neq 1/3$.
  - `etaInitTermRepaired` and `etaInitTermRepaired_eq_integral` match $(-1)^{k+1}(p\xi)^k \int_0^\infty (1 + v^{\alpha/2})^{-k}\,dv$ via `radialCoeff_eq_prod_sin`.
  - `errata_etaInitTerm_counterexample`: at $(\alpha, \theta, \xi, p, k) = (4, 2, 1/2, 1/2, 2)$, the true integral factor equals $-\pi / 64 < 0$, whereas the printed formula gives $+\pi^2 \sqrt{2} / 64 > 0$.

---

### 2. Theorem 3 (Peak AoI Outage Probability; lines 545, 557, 565)

- **Location**: `AoI_RAN_TWC_v3.tex`, lines 545, 557, 561, 565 (Section III.C.2, Theorem 3).
- **Discrepancies**:
  1. In isolating $1/(p\mu_0^\Phi)$ on proof line 557, the term $1/(1 - (1-\xi)(1-p\mu_0^\Phi))$ is subtracted instead of added relative to line 349 (`condPeakAoIFormula`).
  2. The resulting quadratic in $x = p\mu_0^\Phi$ should be $c(1-\xi)x^2 + (\xi(1+c) - 2)x - \xi < 0$ (where $c = A + 2 - 1/\xi$), whose positive root (for $0 < \xi < 1$ and $c > 0$) is
     $$\frac{2 - \xi(1+c) + \sqrt{(\xi(c - 1))^2 + 4(1 - \xi)}}{2 c (1 - \xi) p}.$$
     Line 565 prints $-\xi(1+c) + \sqrt{(\xi(1+c))^2 + 4\xi c(1-\xi)}$ in the numerator, and statement line 545 additionally mis-expands the discriminant under the square root as $\xi^2 c^2 + 4\xi c + 2\xi^2 c - 3\xi^2$ (mixing signs relative to $(\xi(1+c))^2 + 4\xi c(1-\xi)$).
  3. The theorem statement omits the boundary cases $\xi = 1$ (where the quadratic degenerates to linear threshold $1/(A p)$ when $A > 0$) and $c \le 0$ ($A \le 1/\xi - 2$, or more generally $A < 1/\xi$, where outage holds almost surely).
- **Lean repair & verified counterexamples** ([`PeakAoIOutage.lean`](Papers/arxiv_2109_08825/PeakAoIOutage.lean)):
  - `peakAoIOutageThreshold`, `repairedPeakAoIOutageProb`, `lt_condPeakAoIFormula_iff_lt_threshold`, and `prob_peakAoI_outage_eq_repaired` establish the exact algebraic equivalence and outage probability across all cases.
  - `errata_paperPeakAoIOutage_stmt_counterexample`, `errata_paperPeakAoIOutage_proof_counterexample`, and `errata_paperPeakAoIOutage_uniform_cdf_lt`: at $(\xi, p, A, \mu) = (1/2, 1/2, 4, 3/5)$ (with $c = 4 > 0$), all standing assumptions hold and `condPeakAoIFormula (1/2) (1/2) (3/5) = 190/39 > 4`, yet $\mu = 3/5$ strictly exceeds both the printed statement threshold $(\sqrt{53}-5)/4$ and proof threshold $(\sqrt{41}-5)/4$ (while lying strictly below the amended threshold $(\sqrt{17}-1)/4$); consequently both printed CDF expressions strictly underestimate the outage probability on `Uniform(0, 1)`.

---

### 3. Lemma 4 (eq. (36) `equ:CndTXSucProb_Domint`; line 622)

- **Location**: `AoI_RAN_TWC_v3.tex`, line 622 (Section IV.B, Lemma 4).
- **Discrepancies**:
  1. The exterior Campbell/PGFL integral over $\mathbb{R}^2 \setminus W$ omits the PPP spatial intensity factor $\lambda$ (`ENNReal.ofReal lam`).
  2. The finite product for generic link $i$ writes the exclusion index $j \neq 0$ instead of $j \neq i$ (whereas the proof lines 630 and 634 correctly write $j \neq i$).
- **Lean repair & verified counterexamples** ([`LocallyAdaptive.lean`](Papers/arxiv_2109_08825/LocallyAdaptive.lean)):
  - `repairedCondTxSucProbGivenW`, `repairedCondTxSucProbGivenW_eq_split`, `condExp_condTxSucProb_stoppedCompact`, and `condExp_condTxSucProb_compact` restore both $\lambda$ and $j \neq i$ (`S.erase i`), proved directly from Zuyev's strong Markov property (`IsPoissonRandomMeasure.condExp_expNeg_lf_fst_of_compactStoppingSet` and `IsPoissonRandomMeasure.condExp_expNeg_restrict_compl_fst_of_compactStoppingSet`).
  - `lemma4_erratum_missing_lambda_counterexample` shows that omitting $\lambda$ (for $\lambda = 2$, $W = \overline{B}(0,1)$, $\theta = r = 1$, $\alpha = 4$) disagrees with both the amended formula and the true Poisson conditional expectation; `lemma4_erratum_wrong_index_counterexample` exhibits the $j \neq 0$ vs $j \neq i$ mismatch for $i = 1$ under all standing assumptions ($\alpha = 4 > 2$, $y_1 = 2 e_0$, $\|y_1 - X_1\| = 1 = r$).

---

### 4. Theorem 4 & Appendix F (eqs. (38)–(39) and (60)–(62); lines 644, 648, 1002–1012)

- **Location**: `AoI_RAN_TWC_v3.tex`, lines 644, 648, 1002–1012 (Section IV.B, Theorem 4 & Appendix F `equ:MasTrn`, `equ:FixPnt_PRF`).
- **Discrepancies**:
  1. **Dropped $a_j^\Phi$ numerators in (38)–(39)**: differentiating the decoupled objective $\exp(\theta r^\alpha / \rho + B\eta) / (\eta \prod_{j} (1 - \eta a_j^\Phi / (1 + \mathcal{D}_{0j})))$ yields
     $$\frac{1}{\eta} - \sum_{j \neq 0,\, X_j \in W} \frac{a_j^\Phi}{1 + \mathcal{D}_{0j} - a_j^\Phi \eta} - B = 0,$$
     whereas lines 644, 648, 1007, and 1011 drop $a_j^\Phi$ from the numerator (printing $1 / (1 + \mathcal{D}_{0j} - a_j^\Phi \eta)$) and mix $y_j \in W$ with $X_j \in W$ in the index set.
  2. **Mean-field surrogate in Appendix F (`equ:MasTrn`, eq. (60); line 1003)**: Appendix F substitutes spatially varying neighbor policies $\gamma_j^\Phi$ with a single scalar parameter $\eta_W$ via mass transport inside $\mathbb{E}_\Phi^0\big[1 / (\gamma_0^\Phi \mu_0^{\Phi | W})\big]$, writing an equality sign where the RHS is a decoupled single-parameter surrogate.
- **Lean repair & verified counterexamples** ([`LocallyAdaptiveOpt.lean`](Papers/arxiv_2109_08825/LocallyAdaptiveOpt.lean)):
  - `localOptFixedPointGap` restores $a_j^\Phi$ in the numerator, and `surrogateAvgAoIObj_strict_min_on_Ioc` proves that `optimalLocalAccessProb` uniquely and strictly minimizes `surrogateAvgAoIObj` on $(0, 1]$.
  - `theorem4_erratum_dropped_aj_counterexample`: with three active neighbors ($a_j = 1/2 = \mathrm{bufferActiveProb}(1/3, 1/2, 1)$, $\mathcal{D}_{0j} = 2$, $B = 0$, $\alpha = 4 > 2$), the true optimal access probability is $\eta^* = 1$ with objective $(216/125)e$, whereas the un-repaired eq. (39) evaluates to $6/5 > 1$ and eq. (38) selects $\eta = 6/7$ with strictly worse objective $(2401/1296)e$.
  - `theorem4_erratum_nonexact_mass_transport_counterexample`: on a symmetric 2-point probability space with $(\gamma_0, \gamma_1) \in \{(1/4, 3/4), (3/4, 1/4)\}$ and $\alpha = 4 > 2$, $\mathbb{E}[1/(\gamma_0 \mu_0)] = (416/105)e$ differs from both the self-substituted average $(352/105)e$ and the mean-constant objective $(8/3)e$.

---

### 5. Minor Intermediate Display Notes

- **Appendix A (`lines 880, 898`)**: Two intermediate displays in the proof of Lemma 1 omit the access probability $p$ (writing $\mu_0^\Phi / (1 - (1 - p\mu_0^\Phi)(1-\xi))$ instead of $(p\mu_0^\Phi)/(1 - (1 - p\mu_0^\Phi)(1-\xi))$ in line 880, and similarly in line 898). The final formulas of Lemma 1 (`lines 348–349`) are unaffected and are proved without modification in [`QueueingAoI.lean`](Papers/arxiv_2109_08825/QueueingAoI.lean) and [`RenewalAoI.lean`](Papers/arxiv_2109_08825/RenewalAoI.lean).

## Source & Attribution

- **Title**: *Spatiotemporal Analysis for Age of Information in Random Access Networks under Last-Come First-Serve with Replacement Protocol*
- **Author(s)**: Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor
- **Copyright**: Copyright © 2021 Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.08825 (`arXiv:2109.08825v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2109_08825` and its supporting `PaperLib` modules are proved without `sorry` and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or megatheorems. Explicit modeling scopes relative to `AoI_RAN_TWC_v3.tex`:

- **Mean-field approximation (Assumption 1, Section III.A.2)**: The paper adopts Assumption 1 to decouple spatially interacting queues into conditionally independent stationary links. Rather than positing Assumption 1 as an axiom, each conditional theorem states its exact independence, infinite-product, or marked Poisson random-measure hypotheses explicitly (`HasLaw ... (Measure.infinitePi ...)`, `iIndepFun`, `IsPoissonRandomMeasure`).
- **Annealed vs. quenched network AoI (Section II.C, eqs. (3)–(4))**: `SpatialNetwork.lean` formalizes the annealed $(\lambda \pi R^2)^{-1}$-normalized disk expectation identity $(\lambda \pi R^2)^{-1}\mathbb{E}[\int_{B(0,R)} f(\theta_x N)\,dN(x)] = \mathbb{E}^0[f]$ and its $R \to \infty$ limit via Campbell–Mecke and Slivnyak; [`SpatialErgodic.lean`](Papers/arxiv_2109_08825/SpatialErgodic.lean) proves the quenched pathwise spatial ergodic limit and $\limsup_{R \to \infty}$ ratio with random point-count denominator $\Phi(B(0, R))$ matching eqs. (3)–(4) (`ae_tendsto_spatialAvg_ball_of_ppp`, `networkAoI_quenched_eq`, `networkAvgAoI_quenched_eq`, `networkPeakAoI_quenched_eq`, and unconditional `ℝ≥0∞` versions `networkAvgAoI_quenched_eq_ennreal`, `networkPeakAoI_quenched_eq_ennreal`).
- **Theorem 1 fixed-point existence and Corollary 1 convergence (Section III.B)**: `MetaDistribution.lean` proves all Appendix D complex/integer Mellin moment identities, Gil–Pelaez inversion (`metaDist_fixedPoint_eq`) characterizing any fixed point $F$ (`HasLaw ... F P`), and the full $\mathbb{N}$-indexed Corollary 1 Beta-approximation sequence (`betaApproxMeasureSeq`, `betaApproxMeasureSeq_moments_and_density`) for all $n \in \mathbb{N}$ when $\lambda > 0$. [`MetaDistFixedPoint.lean`](Papers/arxiv_2109_08825/MetaDistFixedPoint.lean) proves Theorem 1 fixed-point existence for **every** spatial intensity $\lambda \ge 0$ (`exists_metaDist_fixedPoint`, via stochastic-dominance monotonicity and moment identification). [`BetaApproxConv.lean`](Papers/arxiv_2109_08825/BetaApproxConv.lean) proves Corollary 1 convergence $f_n \to f$ (`eq. (12)`) across three regimes: exact convergence when $\xi = 1$ for all $\lambda > 0$ (`tendsto_betaApproxPDFSeq_of_xi_eq_one`), full contraction convergence to the self-consistent fixed-point Beta density for $0 < \lambda < \lambda_0$ (`exists_lam_pos_tendsto_betaApproxPDFSeq`), and subsequential convergence on $\mathbb{R}$ for all $\lambda > 0$ (`exists_subseq_tendsto_betaApproxPDFSeq`); global full-sequence convergence of the two-moment Beta iteration for arbitrary $\lambda > 0$ (without $\xi = 1$ or the contraction regime) is unproved in the source paper and remains out of scope.
- **Theorem 2 integrability boundary (Section III.C.1, eqs. (18)–(19))**: Reflecting footnote `AoI_RAN_TWC_v3.tex:454`, `networkAvgAoIOfLaw` requires `Integrable (fun t ↦ 1 / (p * t)) F`, which holds for `betaMeasure a b` iff `1 < a` (`integrable_one_div_mul_betaMeasure_iff`).
- **Decoupled locally adaptive surrogate (Section IV.B, Theorem 4 & Appendix F)**: Appendix F (`equ:MasTrn`, `equ:FixPnt_PRF`; eqs. (60)–(62), lines 1002–1012) replaces spatially varying neighbor policies $\gamma_j^\Phi$ by a scalar parameter $\eta_W$. `LocallyAdaptiveOpt.lean` proves the unique global minimizer of this decoupled surrogate objective and exhibits a counterexample proving Appendix F's mass-transport step is a mean-field surrogate rather than an exact identity (`## Formalization Notes`).
- **Source discrepancies repaired**: Four statement discrepancies in Corollary 1, Theorem 3, Lemma 4, and Theorem 4 are amended in the proved theorems and witnessed with compiling counterexamples in `## Formalization Notes`.

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2109_08825` under [`Papers/arxiv_2109_08825/`](Papers/arxiv_2109_08825/):

| Module | Source Coverage (`AoI_RAN_TWC_v3.tex`) | Main Formalized Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2109_08825/Defs.lean) | Sec. II.A–C, III.A–B | Planar bipolar geometry, SINR decoding threshold (`theta_lt_sinrValue_iff`), LCFS-R step/trajectory, `timeAvgAoI`, `peakAoI`, `bufferNonEmptyMatrix`, `bufferActiveProb`, `condAvgAoIFormula`, `condPeakAoIFormula` |
| [`QueueingAoI.lean`](Papers/arxiv_2109_08825/QueueingAoI.lean) | Sec. II.C Def. 1 & Lemma 3 / App. C | Generation-time equivalence (`lcfsrAge_eq_sub_latestDelivGen`, `lcfsrAge_succ_eq_ite`), two-state Markov unichain & stationary limit (`stationary_bufferNonEmptyMatrix`, `ae_tendsto_lcfsrPreTxActiveFrac`, `tendsto_integral_lcfsrPreTxActiveFrac`) |
| [`RenewalAoI.lean`](Papers/arxiv_2109_08825/RenewalAoI.lean) | Lemma 1 / App. A | Geometric comparison & moment identities (`probReal_le_of_indepFun_geomOne`, `integral_min_of_indepFun_geomOne`, `integral_mul_indicator_le_of_indepFun_geomOne`), excursion renewal-reward convergence (`ae_timeAvgAoI_eq_condAvgAoIFormula`, `ae_peakAoI_eq_condPeakAoIFormula`, expected versions) |
| [`SpatialNetwork.lean`](Papers/arxiv_2109_08825/SpatialNetwork.lean) | Sec. II.A, II.C eqs. (3)–(4), III.A eqs. (5)–(6), Lemma 2 / App. B | Doob displacement (`isPoissonRandomMeasure_bipolarReceiver`, `identDistrib_bipolarReceiver_transmitter`), annealed Campbell–Palm/Slivnyak network AoI (`networkAvgAoI_palm_eq`, `networkPeakAoI_palm_eq`, `networkAoI_slivnyak_tendsto_integral`), Lemma 2 SINR tails (`condTxSucProbFinset_eq_measureReal_sinrValue`, `condTxSucProbSeq_eq_measureReal_sinrValue`, `ae_condTxSucProbMeasure_pos_of_ppp`) |
| [`SpatialErgodic.lean`](Papers/arxiv_2109_08825/SpatialErgodic.lean) | Sec. II.C eqs. (3)–(4) | Quenched pathwise spatial ergodic theorem (`ae_tendsto_spatialAvg_ball_of_ppp`, `ae_tendsto_spatialAvg_ball_of_ppp_nonneg`, `ae_tendsto_spatialAvg_ball_of_ppp_ennreal`) and `limsup_{R → ∞}` network average/peak AoI with random denominator $\Phi(B(0, R))$ (`networkAoI_quenched_eq`, `networkAvgAoI_quenched_eq`, `networkPeakAoI_quenched_eq`, `networkAvgAoI_quenched_eq_ennreal`, `networkPeakAoI_quenched_eq_ennreal`) |
| [`MetaDistribution.lean`](Papers/arxiv_2109_08825/MetaDistribution.lean) | Theorem 1 / App. D, Corollary 1 / App. E | Marked PPP Campbell transforms (`integral_metaCondSuccessProb_pow_eq`, `integral_metaCondSuccessProb_cpow_I_mul_eq`), Theorem 1 Gil–Pelaez meta-distribution (`tendsto_metaDist_cdf_of_continuousAt`, `metaDist_fixedPoint_eq`), amended Corollary 1 Beta approximation recursion (`betaApproxMeasureSeq_moments_and_density`, `betaApprox_moment_match`, `radialCoeff_eq_prod_sin`, `etaInitTermRepaired_eq_integral`), formalization notes witnesses |
| [`MetaDistFixedPoint.lean`](Papers/arxiv_2109_08825/MetaDistFixedPoint.lean) | Theorem 1 (`thm:Meta_SINR`, eq. (11)) | Theorem 1 fixed-point existence for all `λ ≥ 0` (`metaDistStep`, `exists_metaDist_fixedPoint`) via quantile-coupling stochastic dominance and moment identification |
| [`BetaApproxConv.lean`](Papers/arxiv_2109_08825/BetaApproxConv.lean) | Corollary 1 (`cor:beta_approx`, eq. (12)) | Corollary 1 Beta-approximation convergence: exact `ξ = 1` stationarity for all `λ > 0` (`tendsto_betaApproxPDFSeq_of_xi_eq_one`), full contraction convergence for `0 < λ < λ₀` (`exists_lam_pos_tendsto_betaApproxPDFSeq`), and subsequential convergence for all `λ > 0` (`exists_subseq_tendsto_betaApproxPDFSeq`) |
| [`AoIAnalysis.lean`](Papers/arxiv_2109_08825/AoIAnalysis.lean) | Theorem 2, Remarks 1–3 | Network average AoI deconditioning & Beta formula (`integral_condAvgAoIFormula_eq_networkAvgAoIOfLaw`, `networkAvgAoIOfLaw_betaMeasure`), Remark 1 (`noiseLimitedAvgAoI`), favorable-system lower bound & Jensen/PGFL (`favorableAvgAoILowerBound_le_integral_condAvgAoIFormula`), Remark 2 (`aoiDensityThreshold`, Lambert-W), Remark 3 (`approxOptimalAccessProb`) |
| [`PeakAoIOutage.lean`](Papers/arxiv_2109_08825/PeakAoIOutage.lean) | Theorem 3 (eqs. (28)–(32)) | Amended Theorem 3 outage threshold and probability (`peakAoIOutageThreshold`, `repairedPeakAoIOutageProb`, `lt_condPeakAoIFormula_iff_lt_threshold`, `prob_peakAoI_outage_eq_repaired`, `prob_peakAoI_outage_eq_cdf`), formalization notes witnesses (`errata_paperPeakAoIOutage_{stmt,proof}_counterexample`, `errata_paperPeakAoIOutage_uniform_cdf_lt`) |
| [`LocallyAdaptive.lean`](Papers/arxiv_2109_08825/LocallyAdaptive.lean) | Sec. IV.A–B, Lemma 4 (eqs. (33)–(36)) | `IsLocalAccessPolicy`, `shiftedAccessProb`, `interferenceDistanceRatio`, amended Lemma 4 stopping-set conditional expectation (`condExp_condTxSucProb_stoppedCompact`, `condExp_condTxSucProb_countableRange`, `condExp_condTxSucProb_compact`, `repairedCondTxSucProbGivenW_eq_split`), non-vacuous witness (`exists_condExp_condTxSucProb_nonvacuous_witness`), formalization notes witnesses |
| [`LocallyAdaptiveOpt.lean`](Papers/arxiv_2109_08825/LocallyAdaptiveOpt.lean) | Sec. IV.B, Theorem 4 / App. F, Alg. 1, Remarks 4–5 | Amended Theorem 4 unique global minimizer (`surrogateAvgAoIObj_strict_min_on_Ioc`, `optimalLocalAccessProb_eq_one_iff`), `locallyAdaptiveSchedule`, Remarks 4–5 (`optimalLocalAccessProb_strict_lt_of_D_lt`, `condPeakAoIFormula_surrogate_strict_min_on_Ioc`), log-throughput & `a_j = 1` specialization, formalization notes witnesses |

### Supporting Upstream Modules

Key paper-independent `PaperLib/` modules used by this formalization include:

- `PaperLib.Dynamics.Ergodic.PoissonSuspension` and `PaperLib.Dynamics.Ergodic.TempelmanErgodic.*`: Poisson suspension ergodicity (`isNullFamily_iff_poissonSuspension_ergodic`) and Tempelman's pointwise ergodic theorem for growing Euclidean balls.
- `PaperLib.Probability.PointProcess.StationaryPalm.{PalmMeasure, Shift}` and `PaperLib.Probability.StochasticGeometry.{CampbellMecke.Mecke, MarkedThinning, PlanarShotNoise}`: shift/Palm calculus, Campbell–Mecke/Slivnyak identities, and `α > 2` planar shot-noise integrability.
- `PaperLib.Probability.MarkovChain.Unichain`, `PaperLib.Probability.Renewal.Reward.Basic`, and `PaperLib.Analysis.SpecialFunctions.LambertW`: two-state unichain ergodicity, excursion renewal-reward convergence, and Lambert-W threshold inversion.
- `PaperLib.Probability.Cdf.GilPelaez`: Gil–Pelaez inversion theorem for real and positive (`log`-transformed) random variables (`tendsto_gilPelaez_rpow_of_pos`, `tendsto_gilPelaez_rpow_cdf_of_continuousAt`).
- `PaperLib.Probability.StochasticGeometry.StoppingSet.Basic`: compact stopping sets `IsCompactStoppingSet`, stopped σ-algebras `stoppedCompactMeasureAlgebra` and `stoppedCompactLFMeasureAlgebra`, and dyadic outer approximations.
- `PaperLib.Probability.StochasticGeometry.StoppingSet.StrongMarkov`: strong Markov property for Poisson and marked Poisson random measures with respect to compact stopping sets (`condExp_expNeg_restrict_compl_fst_of_compactStoppingSet`, `condExp_expNeg_lf_fst_of_compactStoppingSet`).

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2109_08825.SpatialErgodic'
lake exe module-system 'Papers.arxiv_2109_08825'
lake exe runLinter Papers.arxiv_2109_08825
```
