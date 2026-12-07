# Constrained Ensemble Langevin Monte Carlo (`arXiv:2102.04279v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zhiyan Ding and Qin Li**, *Constrained Ensemble Langevin Monte Carlo*, *Foundations of Data Science* **4** (2022), DOI `10.3934/fods.2021034` (`arXiv:2102.04279v4`, compiled source `submit_revision.tex`).

## Overview

This formalization covers **100%** of the mathematical definitions, algorithms, lemmas, propositions, theorems, and corollaries in `submit_revision.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms:

1. **Ensemble gradient estimators & EnLMC variance blowup** (Sections 2.2, 3.1, 5.1): unbiasedness of the exact-directional ensemble gradient estimator (`eqn:ensemble_approx`), finite-difference bias bound (`eqn:fd_error`), conditional pairwise second-moment blowup on $f(x) = \|x\|^2/2$ in 1D (`eqn:var_F_comp2`), Proposition 1 (`prop:blowupvariance`), and Theorem 3.1 (`thm:blowupvariance`) with its $m = 1$ compact-support counterexample and sharp $m \ge 2$ repair.
2. **Constrained Ensemble LMC (CEnLMC) error & trajectory coupling** (Sections 3.2, 3.3.1, 5.2.1): Lemma 5.1 (`lem:E^m_i`) gradient approximation bound, Theorem 3.2 (`thm:convergenceofCEnLMC_z`, eqs. (37)–(38)) $L^1$ coupling bounds against classical LMC in both non-convex $L$-smooth and $\mu$-strongly convex settings, and Corollary 1 (`cor:disxznonconvex`, eq. (39)) with its exponent discrepancy witness and sharp repair.
3. **Classical LMC coupling & $W_1$ / weak convergence** (Sections 3.3.1, 5.2.2, Appendix A): synchronous coupling between classical LMC and the stationary overdamped Langevin diffusion (Proposition 2, `thm:disyz`), Theorem 3.3 (`thm:convergenceofCEnLMC`) $W_1$ marginal convergence and $O(1/\sqrt{N})$ empirical weak convergence for Lipschitz observables, and Lemma B.1 (`lem:largeN`, Appendix B) with its $d = 1$ counterexample and unit-ball volume repair.
4. **Asymptotic gradient-evaluation savings** (Sections 3.3.2, 5.3): Lemma 5.2 (`lem:largeN2`, eq. (80)) counterexample and repaired iterated-limit convergence as $N \to \infty$ then $\eta \to 0^+$, Theorem 3.4 (`thm:ratioofcalculation`, eqs. (44)–(46)) Gaussian noise, energy, and neighbor-count tail bounds, and Corollary 2 (`cor:ratio`) parameter-tuning thresholds.

Section 4 (`sec:numerics`, `submit_revision.tex:698–754`) presents empirical Monte Carlo simulations (`Example 1` and `Example 2`, Figures 1–6) and contains no mathematical theorem statements. Five locally repairable discrepancies in `arXiv:2102.04279v4` are recorded with formal counterexamples and sharp repairs under [Formalization Notes](#formalization-notes) below.

## Reusable `PaperLib` Modules

- `PaperLib/Probability/Diffusion/LogConcaveGibbs.lean`: integrability, finite moments, and Gaussian identification for strongly log-concave Gibbs measures (`MeasureTheory.gibbsMeasure volume 1 f`), the Dalalyan–Karagulyan gradient second-moment bound $\mathbb{E}_{\gamma_f}\|\nabla f\|^2 \le Ld$ with harmonic sharpness, isotropic closed-ball directional averaging, and asymptotic i.i.d. neighbor occupancy.
- `PaperLib/Probability/Diffusion/OverdampedLangevinInvariance.lean`: stationary Gibbs invariance (`ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure`) for overdamped Langevin diffusions driven by `ProbabilityTheory.IsStandardBrownianVec` and `ProbabilityTheory.pathwiseFlow` proved unconditionally under standard Lean axioms via time-space rescaling to unit-time Gibbs stationarity, together with its stationary gradient second-moment corollary and base-case and sharpness theorems.

## Paper Modules & Source Mapping

Root export module: [`Papers/arxiv-2102.04279.lean`](Papers/arxiv_2102_04279/) (all declarations in `namespace Papers.arxiv_2102_04279`).

| Paper Reference (`submit_revision.tex`) | Lean Module | Key Declarations |
|---|---|---|
| §2.2, `eqn:def_alpha`–`eqn:def_d`, `eqn:p_j_x_j` | `Defs.lean` | `alphaConst`, `ensembleGradExact`, `ensembleGradApprox`, `gaussianStepDensity`, `integral_inv_gaussianStepDensity_smul` |
| §3.1, Alg. 1 (`alg:EnOLMC`), `eqn:secondapproximation`–`eqn:update_alg1` | `Defs.lean` | `enLMCForcePair`, `enLMCForce`, `enLMCState`, `enLMCPos`, `enLMCDens`, `enLMCErrorAt` |
| §3.2, Alg. 2 (`alg:CEnOLMC`), `eqn:w`–`eqn:algcelmc`, `eqn:lmc` | `Defs.lean` | `cEnLMCNeighbors`, `cEnLMCAccept`, `cEnLMCForce`, `cEnLMCExactForce`, `cEnLMCPos`, `lmcPos`, `IsParticleNoise`, `exists_isParticleNoise` |
| §2.2 `eqn:ensemble_approx`, `eqn:fd_error` | `EnLMCBlowup.lean` | `integral_ensembleGradExact`, `norm_sub_integral_ensembleGradApprox_le`, `norm_sub_integral_ensembleGradApprox_le_mul` |
| §3.1 `eqn:var_F_comp2`, Prop. 1 (`prop:blowupvariance`), Thm. 3.1 (`thm:blowupvariance`) | `EnLMCBlowup.lean` | `lintegral_norm_sq_enLMCForcePair_stdGaussian_eq_top`, `enLMC_error_secondMoment_eq_top`, `enLMC_secondMoment_eq_top` ($m \ge 2$), `enLMC_stepOne_secondMoment_lt_top_counterexample`, `enLMC_stepOne_secondMoment_eq_top_of_stdGaussian` |
| §5.2.1 `bound:discrete3`, bias/fluctuation split | `CEnLMCDiscError.lean` | `cEnLMCDiscBias`, `norm_cEnLMCDiscBias_le_half`, `cEnLMCFluctAt`, `cEnLMCErrorAt_eq_discBias_add_fluctAt`, `cEnLMC_discError_integral_le` |
| §5.2.1 `eqn:conerror2` (neighbor-refined variance) | `CEnLMCVariance.lean` | `cEnLMC_ensembleError_sq_integral_le_inv_neighbors`, `cEnLMC_discFluct_sq_integral_le` |
| §5.2.1 Lem. 5.1 (`lem:E^m_i`), §3.3.1 Thm. 3.2 (`thm:convergenceofCEnLMC_z`), Cor. 1 (`cor:disxznonconvex`) | `CEnLMCError.lean` | `cEnLMC_error_integral_le`, `cEnLMC_dist_lmc_nonconvex`, `cEnLMC_dist_lmc_stronglyConvex`, `cEnLMC_dist_lmc_cor_repaired`, `cEnLMC_dist_lmc_cor_literal`, `cor_onecondition_literal_not_uniform`, `cEnLMC_stronglyConvex_nonvacuous` |
| §5.2.2 Prop. 2 (`thm:disyz`), App. A (`pfthm:disyz`), App. B Lem. B.1 (`lem:largeN`) | `LMCConvergence.lean` | `lmc_dist_stationary_langevin_le`, `lmc_dist_stationary_langevin_w1_le`, `exists_coupled_cEnLMC_langevin`, `neighbor_count_limsup_le_repaired`, `neighbor_count_limsup_le_literal_of_unitBallVol_le_one`, `neighbor_count_literal_counterexample` |
| §3.3.1 Thm. 3.3 (`thm:convergenceofCEnLMC`, parts 1 & 2) | `Convergence.lean` | `cEnLMC_wasserstein1_le`, `cEnLMC_weak_convergence_le`, `cEnLMC_convergence_nonvacuous` |
| §5.3 Lem. 5.2 (`lem:largeN2`, eq. (80)) | `NeighborLimsup.lean` | `lem_largeN2_literal_counterexample`, `cEnLMC_neighbors_le_prob_bound`, `cEnLMC_excess_step_le`, `cEnLMC_neighbor_prob_tendsto_zero`, `cEnLMC_dist_lmc_iterated_tendsto_zero` |
| §3.3.2 Thm. 3.4 (`thm:ratioofcalculation`), Cor. 2 (`cor:ratio`) | `GradientSaving.lean` | `hasFiniteMoment_one_of_klDiv_ne_top`, `cEnLMC_noise_tail_limsup_le`, `cEnLMC_energy_tail_literal_counterexample`, `cEnLMC_energy_tail_prob_repaired`, `cEnLMC_neighbors_zero_lt_prob_eq_one`, `cEnLMC_neighbors_small_prob_tendsto_zero`, `cEnLMC_fallback_prob_cor_repaired`, `cor_ratio_Fstar_depends_on_fStar` |

## Formalization Notes

The following five locally repairable discrepancies were identified in `arXiv:2102.04279v4` (`submit_revision.tex`). For each item, the formalization commits both a standard-Lean-axioms counterexample to the literal statement and a sharp repaired theorem with all downstream consequences proved.

1. **Theorem 3.1 (`thm:blowupvariance`, `submit_revision.tex:370–375`, `838–868`, `arXiv:2102.04279v4`)**: The literal statement claims $\mathbb{E}|x^m_i|^2 = \infty$ for all $m > 0$ ($m \ge 1$) for Algorithm 1 on $d = 1$, $f(x) = x^2/2$. The proof derives $\mathbb{E}|x^{m+1}_i|^2 \ge \mathbb{E}|E^m_i|^2 = \infty$ from Proposition 1 (`prop:blowupvariance`, `submit_revision.tex:766–771`), which holds for $m \ge 1$ and therefore yields blowup for all $m + 1 \ge 2$. At $m = 1$, Algorithm 1 leaves $p^0_j$ unspecified: initializing $x^0_j \sim \mathrm{Unif}([-1, 1])$ with $p^0_j = 1/2$ yields finite second moment at $m = 1$, whereas $x^0_j \sim \mathcal{N}(0, 1)$ with exact Gaussian density $p^0_j = (2\pi)^{-1/2}\exp(-|x^0_j|^2/2)$ already blows up at $m = 1$.
   - Counterexample at $m = 1$: `Papers.arxiv_2102_04279.enLMC_stepOne_secondMoment_lt_top_counterexample` (and `Papers.arxiv_2102_04279.enLMC_stepOne_secondMoment_lt_top_of_uniformClosedBall`).
   - Gaussian $m = 1$ blowup and sharp $m \ge 2$ repair: `Papers.arxiv_2102_04279.enLMC_stepOne_secondMoment_eq_top_of_stdGaussian`, `Papers.arxiv_2102_04279.enLMC_secondMoment_eq_top`.

2. **Corollary 1 (`cor:disxznonconvex`, eq. (39), `eqn:onecondition`, `submit_revision.tex:566–575`, `arXiv:2102.04279v4`)**: Substituting the literal threshold $N^\ast = \frac{R_1^{d/(1-\rho)}\kappa^{1/(1-\rho)} d^{2/(1-\rho)}}{\mu^{1/(1-\rho)}\eta^{d/(1-\rho)}\epsilon^{2/(1-\rho)}} \exp\left(\frac{R_2(R_2+R_1)}{2(1-\rho)h}\right)$ and $M_f = (N^\ast)^\rho + f^\ast$ into Theorem 3.2 (eq. (38), `eqn:thm:disxz`, `submit_revision.tex:552`) yields $(N^\ast)^{-(1-\rho)/2} \propto \exp(-R_2(R_2+R_1)/(4h))$ because $N^\ast$ appears inside a square root, leaving an uncancelled factor $\exp(R_2(R_2+R_1)/(4h))$ that grows without bound as $R_2 \to \infty$. Removing the extra factor of $2$ in the exponent denominator to $\exp\left(\frac{R_2(R_2+R_1)}{(1-\rho)h}\right)$ cancels the exponential amplification completely and yields the uniform bound $(\sqrt{2} + 1)\epsilon$.
   - Discrepancy witness and literal bound: `Papers.arxiv_2102_04279.cor_onecondition_literal_not_uniform`, `Papers.arxiv_2102_04279.cEnLMC_dist_lmc_cor_literal`.
   - Sharp repair: `Papers.arxiv_2102_04279.cEnLMC_dist_lmc_cor_repaired`.

3. **Lemma 5.2 (`lem:largeN2`, eq. (80), `eqn:iterationboundnew2`, `submit_revision.tex:1113–1125`, `arXiv:2102.04279v4`)**: The literal statement claims an $N'$ independent of $\eta, \epsilon_m$ such that for $N > N'$ and $\mathbb{E}|x^m_i - z^m_i| \le \epsilon_m$, $\mathbb{P}(N^m_i \le N^\ast) \le 1 - B(\epsilon_m)$ with $\lim_{\epsilon_m \to 0} B(\epsilon_m) = 0$. Two slips occur: (i) the probability bound direction is inverted ($1 - B(\epsilon_m) \to 1$ rather than $\le B(\epsilon_m) \to 0$, cf. `submit_revision.tex:1182`), and (ii) $N'$ cannot be chosen independently of $\epsilon_m$ without controlling $\eta$ (at $m = 1$, $x^1_i = z^1_i$ satisfies $\epsilon_1 = 0$ for every $N$, yet for any fixed $N$ the isolated-particle event $\{N^1_i \le 1\}$ has strictly positive probability). For fixed small $\eta \le \frac{\mu R_2}{4 L d}$, both the excess discrepancy above the finite-difference bias $\frac{Ld}{2\mu}\eta$ and the small-neighbor probability $\mathbb{P}(N^m_i \le K)$ vanish uniformly as $N \to \infty$, yielding $\lim_{\eta \to 0^+} \limsup_{N \to \infty} \sup_{0 \le m \le M, i} \mathbb{E}|x^m_i - z^m_i| = 0$.
   - Counterexample: `Papers.arxiv_2102_04279.lem_largeN2_literal_counterexample`.
   - Sharp repairs: `Papers.arxiv_2102_04279.cEnLMC_neighbor_prob_tendsto_zero`, `Papers.arxiv_2102_04279.cEnLMC_dist_lmc_iterated_tendsto_zero`.

4. **Theorem 3.4 (`thm:ratioofcalculation`, eqs. (44)–(46), `submit_revision.tex:634–646`) and Corollary 2 (`cor:ratio`, `submit_revision.tex:649–658`, `arXiv:2102.04279v4`)**:
   - In eq. (45) (`boundofP2`, `submit_revision.tex:638`), taking $N \to \infty$ then $\eta \to 0^+$ drives $x^m_i \to z^m_i$, but the discrete LMC trajectory $z^m_i$ still differs from the stationary Gibbs process $y^m_i \sim p$ by the initial coupling error $e^{-\mu h m/2} W_1(q_0, p)$ and the Euler–Maruyama discretization error $5\kappa\sqrt{hd}$ (`submit_revision.tex:1239`). Choosing $q_0 = \mathcal{N}(200, 1)$ for $f(x) = x^2/2$ and $M_f = 100$ gives probability $\ge 1/2 > 1/50$ at $m = 0$. Retaining this coupling error yields the sharp bound $\frac{2\kappa d}{M_f - f^\ast} + \sqrt{\frac{2\kappa L}{M_f - f^\ast}}(W_1(q_0, p) + 5\kappa\sqrt{hd})$.
   - In eq. (44) (`boundofP1`, `submit_revision.tex:637`) and eq. (46) (`boundofP3`, `submit_revision.tex:639`), $w^{-1}_i = \infty$ at $m = 0$ gives $N^0_i = 0 < N^\ast$ with probability $1$ (and $\xi^{m-1}_i$ is indexed by $m \ge 1$), so eqs. (44), (46), and Corollary 2 hold over $1 \le m \le M$.
   - In Corollary 2 (`cor:ratio`, `submit_revision.tex:650`), adding a constant $C$ to $f$ leaves $\mu, L$, and $p$ unchanged while shifting $f^\ast$ by $C$, so the threshold $F^\ast$ necessarily depends on $f^\ast$ (as well as $\mu, L, h, W_1(q_0, p)$).
   - Counterexamples: `Papers.arxiv_2102_04279.cEnLMC_energy_tail_literal_counterexample`, `Papers.arxiv_2102_04279.cEnLMC_neighbors_zero_lt_prob_eq_one`, `Papers.arxiv_2102_04279.cor_ratio_Fstar_depends_on_fStar`.
   - Sharp repairs: `Papers.arxiv_2102_04279.cEnLMC_noise_tail_limsup_le`, `Papers.arxiv_2102_04279.cEnLMC_energy_tail_prob_step_repaired`, `Papers.arxiv_2102_04279.cEnLMC_energy_tail_prob_repaired`, `Papers.arxiv_2102_04279.cEnLMC_neighbors_small_prob_tendsto_zero`, `Papers.arxiv_2102_04279.cEnLMC_fallback_prob_cor_repaired`.

5. **Lemma B.1 (`lem:largeN`, `submit_revision.tex:1344–1349`, `arXiv:2102.04279v4`)**: At `submit_revision.tex:1356`, $\int_{|z| < \eta} p(x_1 + z)\,\mathrm{d}z \le M\,\mathrm{vol}(B_\eta(0)) = M \omega_d \eta^d$, where $\omega_d = \mathrm{vol}(B_1(0)) = \pi^{d/2}/\Gamma(d/2 + 1)$ is the volume of the unit Euclidean $d$-ball. The factor $\omega_d$ is omitted in `lem:largeN`: in dimension $d = 1$ ($\omega_1 = 2$) with $p = \mathbf{1}_{[0,1]}$, $M = 1$, $c = 1$, the limit equals $1 - e^{-2} > 1 - e^{-1}$. The literal bound holds whenever $\omega_d \le 1$ ($d \ge 13$, since $\omega_5 \approx 5.2638$ and $\omega_{12} \approx 1.3353 > 1 > \omega_{13} \approx 0.9106$), and in general equals $1 - \exp(-c M \omega_d)$.
   - Counterexample: `Papers.arxiv_2102_04279.neighbor_count_literal_counterexample`.
   - Sharp repair and $\omega_d \le 1$ corollary: `Papers.arxiv_2102_04279.neighbor_count_limsup_le_repaired`, `Papers.arxiv_2102_04279.neighbor_count_limsup_le_literal_of_unitBallVol_le_one`.

## Source & Attribution

- **Title**: *Constrained Ensemble Langevin Monte Carlo*
- **Author(s)**: Zhiyan Ding, Qin Li
- **Copyright**: Copyright © 2021 Zhiyan Ding, Qin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04279 (`arXiv:2102.04279v4`); DOI: https://doi.org/10.3934/fods.2021034; Foundations of Data Science 4 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
