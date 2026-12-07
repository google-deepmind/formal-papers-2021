# Reconfigurable Intelligent Surface aided Massive MIMO Systems with Low-Resolution DACs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2103.08871v2` in `namespace Papers.arxiv_2103_08871`.

## Source & Attribution

- **Title**: *Reconfigurable Intelligent Surface aided Massive MIMO Systems with Low-Resolution DACs*
- **Author(s)**: Jianxin Dai, Yuanyuan Wang, Cunhua Pan, Kangda Zhi, Hong Ren, Kezhi Wang
- **Copyright**: Copyright © 2021 Jianxin Dai, Yuanyuan Wang, Cunhua Pan, Kangda Zhi, Hong Ren, Kezhi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08871 (`arXiv:2103.08871v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, propositions, algorithms, and counterexamples in
`Papers/arxiv_2103_08871/` are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional or
open-conjecture hypotheses:

- **Section II (System Model, Eqs. 1–9 & Table I)**: uniform linear array (ULA) steering vectors
  (`ulaSteeringVec`, defined via `InformationTheory.steeringVector`), reconfigurable intelligent
  surface (RIS) reflection and unit-modulus phase-shift matrices (`risPhaseMatrix`, defined via
  `InformationTheory.phaseShiftDiag` and certified `InformationTheory.IsUnimodularDiag`), Rician
  BS-to-RIS and RIS-to-user fading channels (`ricianChannelG` via
  `InformationTheory.ricianChannel`, `ricianUserVecH`, `ricianChannelH`), cascaded channel
  $\mathbf{F}^H = \mathbf{H}^H \mathbf{\Phi} \mathbf{G}$ and $\mathbf{F} = (\mathbf{F}^H)^H$
  (bridged entrywise to `InformationTheory.singleReflectChannel`), additive quantization noise model
  (AQNM) distortion factor $\rho(b)$ (with updated `arXiv:2103.08871v2` Table I value
  $\rho(1) = 0.3634$) and linear gain $\alpha(b) = 1 - \rho(b)$, Hermitian positive-semidefinite
  quantization covariance $\mathbf{R}_{\mathbf{n}_q \mathbf{n}_q}$, downlink received-signal
  decomposition, and the canonical product proper complex Gaussian scattering measure
  (`canonicalScatteringMeasure`).
- **Section III (Achievable Rate Analysis & Theorem 1, Eqs. 10–23)**: normalized maximum ratio
  transmission (MRT) precoder $\mathbf{W} = \mathbf{F} / \sqrt{\mathrm{Tr}(\mathbf{F}^H
  \mathbf{F})}$, trace-cleared instantaneous and channel-conditioned SINR (justified via
  `integral_aqnmQuantNoise_quadraticForm` and `integral_awgn_norm_sq`), $L^1$ integrability of
  the exact ergodic achievable rate $R_k = \mathbb{E}[\log_2(1 + \gamma_k)]$ (`ergodicUserRate`
  integrating $\log_2(1 + \mathrm{conditionalSINR})$), exact Rician second- and fourth-order
  moments of the cascaded channel entries and user vectors (including Eq. 21's user-norm identity
  `expectation_norm_sq_cascadedUserVecF` and Eq. 22's exact fourth-order entry moment
  `expectation_norm_pow_four_cascadedChannelF_entry`), and Theorem 1 identifying the Mullen--Zhang
  expectation-ratio rate approximation (`mullenZhangApproxUserRate`) with the closed-form
  analytical rate (`closedFormUserRate`) once the remaining polynomial coefficients in Eqs.
  (15)–(17) and (20) of `arXiv:2103.08871v2` are repaired to their exact proper complex Gaussian
  values (see `## Formalization Notes` below). Note that Theorem 1 in the preprint states
  $R_k \approx R_k^{\mathrm{closed}}$ via the Mullen--Zhang heuristic
  $\mathbb{E}[\log_2(1 + X / Y)] \approx \log_2(1 + \mathbb{E}[X] / \mathbb{E}[Y])$; accordingly,
  we define both `ergodicUserRate` and `mullenZhangApproxUserRate` separately and prove the exact
  equality `mullenZhangApproxUserRate = closedFormUserRate`.
- **Section IV (Phase Shift Optimization, Eq. 24 & Algorithms 1–2)**: continuous
  ($\mathcal{F}_1 = [0, 2\pi]^N$) and $B$-bit discrete ($\mathcal{F}_2$) RIS phase-shift sets
  (including bit-width monotonicity `discretePhaseSet_mono` and discrete-vs-continuous global
  optimum comparison `isMaxOn_discretePhaseSet_le_continuousPhaseSet`), nearest-point Euclidean and
  unit-circle phase quantization with uniform chordal bound $\pi / 2^B$, equivalence between
  maximizing $R_{\mathrm{sum}}$ and minimizing PSO fitness $R'(\bm{\theta}) =
  -R_{\mathrm{sum}}(\bm{\theta})$, compactness/finiteness global maximizer existence, the literal
  unclamped `arXiv:2103.08871v2` adaptive-inertia PSO trajectory (`unclampedAdaptivePSOTrajectory`),
  and the `[0.1, 1.1]`-guarded `adaptivePSOTrajectory`, both with monotone nondecreasing sum-rate
  ascent (evaluating the global-best improvement condition of Algorithm 2 via scalar fitness
  $R'(\mathbf{g}^{(t+1)}) < R'(\mathbf{g}^{(t)})$).
- **Abstract & Section V (DAC Resolution Asymptotics & Path Loss, Eq. 25)**: distance-dependent
  path-loss law $PL(D) = PL_0 (D / D_0)^{-\kappa}$ (`largeScalePathLoss`, reusing
  `InformationTheory.largeScalePathLoss`), strict monotonicity of `closedFormUserRate` and
  `closedFormSumRate` in the DAC quantization bit resolution $b \in \mathbb{N}$, strict gap below
  the ideal infinite-resolution DAC benchmark (`idealDACSumRate`) at every finite $b$, convergence
  as $b \to \infty$ to `idealDACUserRate` and `idealDACSumRate`, and a joint non-vacuity witness on
  Section V's benchmark configuration ($M = 64, N = 16, K = 6, B = 2, K_G = 1, K_k = 10$). The
  empirical Monte-Carlo simulation curves plotted in Figs. 2–4 are numerical experiments rather
  than theorem statements; their analytical structural properties (strict monotonicity in $b$ and
  $b \to \infty$ convergence to the ideal-DAC asymptote) are proved analytically in
  `ResolutionAsymptotics.lean`.

## Formalization Notes

In `arXiv:2103.08871v2`, the authors corrected the `arXiv:2103.08871v1` matrix transpose
conventions in Eqs. (8), (10), and (20) ($\mathbf{F}^H = \mathbf{H}^H \mathbf{\Phi} \mathbf{G} \in
\mathbb{C}^{K \times M}$, $\mathbf{W} = \mathbf{F} / \sqrt{\mathrm{Tr}(\mathbf{F}^H \mathbf{F})}$,
and $\mathrm{diag}(\mathbf{F}\mathbf{F}^H)$), Table I's $\rho(1) = 0.3634$, Eq. (22)'s
fourth-order entry moment $\mathbb{E}\{|\mathbf{f}_{km}|^4\}$, and Eq. (16)'s cross-phase
conjugation term $\bar{\mathbf{h}}_i^H \bar{\mathbf{h}}_k$. During formalization of
`arXiv:2103.08871v2` (`IRS-DAC.tex`), six remaining algebraic, index, and comparison discrepancies
were verified under all standing hypotheses of the preprint ($M, N, K \ge 1$, $K \ge 2$ for
multi-user items, $P > 0$, $\sigma^2 > 0$, $\varepsilon, \beta_k > 0$, $K_G, K_k \ge 0$ with
positive Rician factors as needed, half-wavelength ULA spacing $d / \lambda = 1 / 2$, unit-modulus
RIS phase shifts $\theta_n \in [0, 2\pi)$, and independent standard circularly symmetric complex
Gaussian scattering $\mathcal{CN}(0, 1)$, witnessed jointly by
`Papers.arxiv_2103_08871.sectionV_joint_nonvacuity`). All remaining discrepancies are proved as
public, `sorry`-free counterexample theorems under standard Lean axioms in
`Papers/arxiv_2103_08871/MomentDiscrepancies.lean`, alongside sharp repairs and all downstream
theorems in `SystemModel.lean`, `ChannelMoments.lean`, `PhaseOptimization.lean`
(`PhaseOptimization/{Defs,Quantization,ParticleSwarm}.lean`), `AchievableRate.lean`, and
`ResolutionAsymptotics.lean`:

1. **Line-1 MRT scaling in Eq. (11)** (`IRS-DAC.tex:315–320`, `arXiv:2103.08871v2`):
   Line 1 of Eq. (11) (`IRS-DAC.tex:316`) keeps $\mathbf{w}_k = \mathbf{f}_k / \sqrt{\Gamma}$ in
   the numerator $|\mathbf{f}_k^H \mathbf{w}_k|^2$ while writing $|\mathbf{f}_k^H \mathbf{f}_i|^2$
   in place of $|\mathbf{f}_k^H \mathbf{w}_i|^2$ in the denominator before clearing
   $\Gamma = \mathrm{Tr}(\mathbf{F}^H \mathbf{F})$ on line 320. Whenever $\Gamma \neq 1$, line 1
   and line 2 differ strictly unless the denominator uses $\mathbf{w}_i$.
   - **Disproof theorem**: `Papers.arxiv_2103_08871.errata_eq11_line1_mrt_discrepancy`.
   - **Repaired formalization**: `Papers.arxiv_2103_08871.instantaneousSINR`,
     `Papers.arxiv_2103_08871.mrtInstantaneousSINR`, and
     `Papers.arxiv_2103_08871.instantaneousSINR_mrtPrecodingMatrix_eq`.

2. **Desired-signal fourth-moment polynomial $E_k^{\mathrm{signal}}$ in Eq. (15)**
   (``, `IRS-DAC.tex:363–374`, `arXiv:2103.08871v2`):
   On line 370, $E_k^{\mathrm{signal}}$ prints
   $N^2(K_G^2 + 2 K_G K_k + 2 K_G + 2 K_k + 1)$ with $K_G^2$ in place of $K_k^2$, whereas
   evaluating $\mathbb{E}\{\|\mathbf{f}_k\|^4\}$ gives
   $N^2(K_k^2 + 2 K_k + 2 K_G K_k + 2 K_G + 1)$ (`expectation_norm_pow_four_cascadedUserVecF`).
   The exact difference is $M \delta_k^2 N^2 (K_k^2 - K_G^2)$, which is nonzero whenever
   $M, N \ge 1$, $\varepsilon, \beta_k > 0$, and $K_k \neq K_G$ (including Section V's benchmark
   $K_G = 1, K_k = 10$).
   - **Disproof theorems**: `Papers.arxiv_2103_08871.expectation_signal_sub_paperSignalPowerTerm`
     and `Papers.arxiv_2103_08871.errata_eq15_signalPower_discrepancy`.
   - **Repaired formalization**: `Papers.arxiv_2103_08871.signalPowerTerm` and
     `Papers.arxiv_2103_08871.expectation_norm_pow_four_cascadedUserVecF`.

3. **Multi-user interference polynomial and inner product in Eq. (16)** (``,
   `IRS-DAC.tex:376–389`, `arXiv:2103.08871v2`):
   Eq. (16) still writes $K_G K_i |\psi_k(\mathbf{\Phi})|^2 (K_G M N + N K_k + N + 2 M)$ with
   $|\psi_k(\mathbf{\Phi})|^2$ in place of $|\psi_i(\mathbf{\Phi})|^2$ on line 383 (breaking
   $k \leftrightarrow i$ symmetry of $\mathbb{E}\{|\mathbf{f}_k^H \mathbf{f}_i|^2\}$) and still
   writes $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i^H|^2$ in place of
   $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2$ on line 385.
   - **Disproof theorem**: `Papers.arxiv_2103_08871.errata_eq16_interference_discrepancy`.
   - **Repaired formalization**: `Papers.arxiv_2103_08871.interferencePowerTerm` and
     `Papers.arxiv_2103_08871.expectation_norm_sq_dotProduct_cascadedUserVecF`.

4. **Cross-user correlation in Eq. (20) and printed $I_k^{\mathrm{DAC}}$ in Eq. (17)**
   (``, ``, `IRS-DAC.tex:393–411, 448–459`,
   `arXiv:2103.08871v2`):
   Eq. (20) (`IRS-DAC.tex:457`) still factors $\mathbb{E}\{|\mathbf{f}_{km}|^2 |\mathbf{f}_{im}|^2\}$
   into $\mathbb{E}\{|\mathbf{f}_{km}|^2\}\mathbb{E}\{|\mathbf{f}_{im}|^2\}$ for $i \neq k$, and
   Eq. (17) (`IRS-DAC.tex:404–408`) omits the resulting cross-user covariance terms (while also
   writing unsubscripted $\delta^2$ for $\delta_k^2$ on lines 398 and 478). Because
   $\mathbf{f}_{km} = \mathbf{h}_k^H \mathbf{\Phi} \mathbf{G}_{:,m}$ and
   $\mathbf{f}_{im} = \mathbf{h}_i^H \mathbf{\Phi} \mathbf{G}_{:,m}$ share the random BS-to-RIS
   column $\mathbf{G}_{:,m}$, their covariance adds
   $$\delta_k \delta_i \Big(2 K_G K_k K_i \mathrm{Re}\{\psi_k(\mathbf{\Phi}) \psi_i^H(\mathbf{\Phi}) \bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i\} + 2 K_G K_k |\psi_k(\mathbf{\Phi})|^2 + 2 K_G K_i |\psi_i(\mathbf{\Phi})|^2 + 2 K_G N + K_k K_i |\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2 + N(K_k + K_i + 1)\Big).$$
   - **Disproof theorem**: `Papers.arxiv_2103_08871.errata_eq17_eq20_dacQuantNoise_discrepancy`.
   - **Repaired formalization**:
     `Papers.arxiv_2103_08871.expectation_norm_sq_mul_norm_sq_cascadedChannelF_entry`,
     `Papers.arxiv_2103_08871.dacNoisePowerTerm`, and
     `Papers.arxiv_2103_08871.expectation_aqnmQuantNoise_term`.

5. **Combined closed-form rate in Theorem 1, Eq. (14)** (``,
   `IRS-DAC.tex:342`, `arXiv:2103.08871v2`):
   Substituting the printed `arXiv:2103.08871v2` expressions Eqs. (15)–(17) and Eq. (18) into
   Eq. (14) yields a closed-form rate (`paperClosedFormUserRate`) that still disagrees strictly
   with `mullenZhangApproxUserRate` (Eq. 19) under all standing assumptions. Replacing
   Eqs. (15)–(17) with `signalPowerTerm`, `interferencePowerTerm`, and `dacNoisePowerTerm`
   restores exact equality with Eq. (19) and preserves all downstream phase-optimization and
   DAC-resolution results.
   - **Disproof theorem**: `Papers.arxiv_2103_08871.errata_eq14_theorem1_rate_discrepancy`.
   - **Repaired formalization**: `Papers.arxiv_2103_08871.closedFormUserRate`,
     `Papers.arxiv_2103_08871.mullenZhangApproxUserRate_eq_closedFormUserRate`, and
     `Papers.arxiv_2103_08871.canonical_mullenZhangApproxUserRate_eq_closedFormUserRate`.

6. **Vector vs. scalar fitness comparison in Algorithm 2** (``,
   `IRS-DAC.tex:614–629`, `arXiv:2103.08871v2`):
   Line 616 of Algorithm 2 tests global-best improvement via the vector inequality
   $\mathbf{g}^{(t+1)} < \mathbf{g}^{(t)}$ between $N$-dimensional RIS phase-shift vectors rather
   than comparing the scalar fitness values $R'(\mathbf{g}^{(t+1)}) < R'(\mathbf{g}^{(t)})$
   (equivalently $R_{\mathrm{sum}}(\mathbf{g}^{(t+1)}) > R_{\mathrm{sum}}(\mathbf{g}^{(t)})$). A
   coordinatewise nondecreasing move in $[0, 2\pi]^N$ can strictly improve `closedFormSumRate` and
   `psoFitness` while failing every coordinatewise strict-decrease test. Additionally, Algorithm 2
   places `Initialize c = 0;` (`IRS-DAC.tex:614`) inside the `adjust` block (which if executed on
   every iteration would prevent `c` from reaching the halving branch `c > 5` on lines 628–629;
   we initialize `c = 0` once at trajectory start $t = 0$ and thread `st.c` across steps), and
   `arXiv:2103.08871v2` removes the $[0.1, 1.1]$ bounds on $\omega$ from prose (`IRS-DAC.tex:600`).
   We formalize both the literal unclamped `arXiv:2103.08871v2` adaptive inertia trajectory
   (`unclampedAdaptivePSOTrajectory`) and the `[0.1, 1.1]`-clamped formalization boundedness guard
   (`clampedAdaptiveInertia`, `adaptivePSOTrajectory`).
   - **Disproof theorem**: `Papers.arxiv_2103_08871.errata_alg2_vectorComparison_discrepancy`.
   - **Repaired formalization**: `Papers.arxiv_2103_08871.adjustAdaptiveInertia`,
     `Papers.arxiv_2103_08871.clampedAdaptiveInertia`,
     `Papers.arxiv_2103_08871.unclampedAdaptivePSOTrajectory`, and
     `Papers.arxiv_2103_08871.adaptivePSOTrajectory` (evaluating
     `decide (psoFitness R_sum s'.gbest < psoFitness R_sum st.1.gbest)`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2103_08871.lean` | Top-level umbrella importing all modules of the formalization |
| `Papers/arxiv_2103_08871/SystemModel/Channel.lean` | Section II ULA steering vectors (`InformationTheory.steeringVector`), RIS phase/reflection matrices (`InformationTheory.phaseShiftDiag`), LoS and Rician channels (`InformationTheory.ricianChannel`), and cascaded channels $\mathbf{F}^H = \mathbf{H}^H \mathbf{\Phi} \mathbf{G}$, $\mathbf{F} = (\mathbf{F}^H)^H$ |
| `Papers/arxiv_2103_08871/SystemModel/AqnmSignal.lean` | Section II AQNM distortion factor $\rho(b)$ (Table I and $b > 5$), linear gain $\alpha = 1 - \rho$, Hermitian positive-semidefinite quantization covariance, and four-term downlink received-signal decomposition |
| `Papers/arxiv_2103_08871/SystemModel/Scattering.lean` | Canonical product proper complex Gaussian scattering space (`CanonicalScatteringSpace`, `canonicalScatteringMeasure`) and coordinate independence |
| `Papers/arxiv_2103_08871/SystemModel.lean` | Section II umbrella re-exporting `Channel`, `AqnmSignal`, and `Scattering` |
| `Papers/arxiv_2103_08871/ChannelMoments/Gaussian/Coupling.lean` | Scaling factor `deltaFactor` and effective LoS RIS coupling $\psi_c(\mathbf{\Phi})$ |
| `Papers/arxiv_2103_08871/ChannelMoments/Gaussian/Measures.lean` | Standard isotropic proper complex Gaussian measures and Hölder triples |
| `Papers/arxiv_2103_08871/ChannelMoments/Gaussian/MixedEval.lean` | Coordinate mixed moments and affine pushforward for proper complex Gaussian laws |
| `Papers/arxiv_2103_08871/ChannelMoments/Gaussian/Mixed.lean` | Linear and mixed-quartic affine Gaussian moment identities |
| `Papers/arxiv_2103_08871/ChannelMoments/Gaussian/Quad.lean` | Coupled quadratic-quartic proper complex Gaussian expectation functionals |
| `Papers/arxiv_2103_08871/ChannelMoments/Gaussian/Independence.lean` | Joint/marginal scattering laws, column independence, and unitary phase-twist invariance |
| `Papers/arxiv_2103_08871/ChannelMoments/Gaussian.lean` | Umbrella re-exporting `ChannelMoments.Gaussian.*` submodules |
| `Papers/arxiv_2103_08871/ChannelMoments/NormalizedEntries.lean` | Normalized cascaded channel entry reduction, `MemLp` integrability, and entry moments |
| `Papers/arxiv_2103_08871/ChannelMoments/QuadraticForms.lean` | Cross-user entry expectation, antenna-summed fourth moment, and multi-user interference moment |
| `Papers/arxiv_2103_08871/ChannelMoments/EntryMoments.lean` | Public entrywise second-order (Eq. 21), fourth-order (Eq. 22), and cross-user expectations |
| `Papers/arxiv_2103_08871/ChannelMoments/VectorMoments.lean` | Public desired-signal fourth moment $E_k^{\mathrm{signal}}$, interference $I_{ki}$, and trace $E_k^{\mathrm{noise}}$ |
| `Papers/arxiv_2103_08871/ChannelMoments/QuantNoise.lean` | Deterministic MRT trace cancellation and AQNM quantization noise expectation $I_k^{\mathrm{DAC}}$ |
| `Papers/arxiv_2103_08871/ChannelMoments.lean` | Section III public Rician cascaded channel moment umbrella |
| `Papers/arxiv_2103_08871/PhaseOptimization/Defs.lean` | Section IV shared phase-set predicates, PSO fitness `psoFitness`, `AdaptiveInertiaRule`, projection/clamping maps, and Section V PSO constants |
| `Papers/arxiv_2103_08871/PhaseOptimization/Quantization.lean` | Section IV phase-set geometry, bit-width monotonicity (`discretePhaseSet_mono`), phase quantization bounds, and global maximizer attainment |
| `Papers/arxiv_2103_08871/PhaseOptimization/ParticleSwarm.lean` | Section IV Hilbert-projected PSO, velocity-clamped PSO, literal unclamped `unclampedAdaptivePSOTrajectory`, `[0.1, 1.1]`-guarded `adaptivePSOTrajectory`, monotone ascent, and quantized outputs |
| `Papers/arxiv_2103_08871/PhaseOptimization.lean` | Section IV umbrella re-exporting `PhaseOptimization.{Defs,Quantization,ParticleSwarm}` |
| `Papers/arxiv_2103_08871/AchievableRate.lean` | Section III MRT precoder, instantaneous/conditional SINR (`integral_awgn_norm_sq`), ergodic-rate integrability, Theorem 1 closed-form rate identity, phase continuity, and PSO specialization |
| `Papers/arxiv_2103_08871/ResolutionAsymptotics.lean` | Abstract & Section V strict DAC-bit monotonicity, ideal perfect-DAC benchmark and $b \to \infty$ convergence, Eq. (25) path-loss model (`InformationTheory.largeScalePathLoss`), and Section V joint non-vacuity |
| `Papers/arxiv_2103_08871/MomentDiscrepancies.lean` | Machine-checked genuine-carrier counterexamples for all remaining `arXiv:2103.08871v2` discrepancies documented in `## Formalization Notes` |

Shared paper-independent prerequisites live in
`PaperLib/InformationTheory/ArrayChannel/Defs.lean` (`InformationTheory.steeringVector`,
`InformationTheory.phaseShiftDiag`, `InformationTheory.IsUnimodularDiag`,
`InformationTheory.singleReflectChannel`),
`PaperLib/InformationTheory/Coding/SicOrder/Basic.lean` (`InformationTheory.ricianChannel`,
`InformationTheory.quantizedPhaseSet`, `InformationTheory.largeScalePathLoss`),
`PaperLib/Optimization/ParticleSwarm/Basic.lean`, and
`TauCeti.Probability.Distributions.Gaussian.ProperComplex`
(`TauCeti.Probability.properComplexGaussianMeasure`).
