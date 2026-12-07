# Formalization of Dai et al., `arXiv:2110.06439v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the statistical CSI uplink rate analysis,
hardware-impairment (HWI) fourth-moment derivations, pure-NLoS power-scaling limit, phase-shift
optimization, and elitist genetic algorithm (Algorithm 1) in Jianxin Dai, Feng Zhu, Cunhua Pan,
Hong Ren, and Kezhi Wang, *"Statistical CSI-Based Transmission Design for Reconfigurable
Intelligent Surface-aided Massive MIMO Systems with Hardware Impairments"* (`arXiv:2110.06439v1`,
compiled source `HWI.tex`).

All formalizable definitions, moment identities, rate derivations, scaling theorems, optimization
results, Algorithm 1 dynamics and complexity guarantees, and statement-discrepancy counterexamples
are proved strictly inside `namespace Papers.arxiv_2110_06439` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero local `axiom` or
`megatheorem` declarations. Several printed expressions in `HWI.tex` contain typographical and
algebraic discrepancies documented with exact counterexamples and repaired statements in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Statistical CSI-Based Transmission Design for Reconfigurable Intelligent Surface-aided Massive MIMO Systems with Hardware Impairments*
- **Author(s)**: Jianxin Dai, Feng Zhu, Cunhua Pan, Hong Ren, Kezhi Wang
- **Copyright**: Copyright © 2021 Jianxin Dai, Feng Zhu, Cunhua Pan, Hong Ren, Kezhi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.06439 (`arXiv:2110.06439v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Reused Infrastructure

- **Canonical carriers**: Reuses `InformationTheory.complexGaussian1D` from
  [`PaperLib.InformationTheory.GaussianChannel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/GaussianChannel.lean),
  `GeneticAlgorithm.{crossoverLeft, bestPopIdx, bestPopVal, IsElitistTransition, antitone_bestPopVal_of_forall_isElitistTransition}` from
  [`PaperLib.Optimization.GeneticAlgorithm.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GlobalOptimization/GeneticAlgorithm/Basic.lean),
  `RadioPropagation.dBmToWatts` from
  [`PaperLib.InformationTheory.RadioPropagation.Decibel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/ChannelCapacity/RadioPropagation/Decibel.lean),
  `Tuple.sortDesc` from `Mathlib.Data.Fin.Tuple.Sort`,
  `TauCeti.Probability.uniformMeasure` and its characteristic function from
  `TauCeti.Probability.Distributions.Uniform.Basic`,
  complex Gaussian moment lemmas from `TauCeti.Probability.Distributions.Gaussian.{Moments, ProperComplex.Modulus}`,
  and independent product-coordinate projections from `TauCeti.MeasureTheory.Constructions.Pi`.
- **Probability model & channel moments**: Models the joint probability measure `baseMeasure`
  via independent uniform RIS phase noise `[-k_r π, k_r π]` (`uniformCentered`), circularly symmetric
  complex Gaussian NLoS matrices/vectors, transmitted signals, transmit distortion, AWGN, and the
  conditional receive-distortion Markov kernel `rxDistortionMeasure`, proving the MRC decomposition
  (`mrcOutput_eq_decomp`, compiled eq. (10) ``), second-order and fourth-order single-user
  and cross-user channel moments (compiled eqs. (12)–(16), Appendices A.1–A.2 compiled eqs.
  (22)–(36)), and the closed-form achievable ergodic rate identity `achievableRate_closedForm_eq`
  (compiled eq. (11) ``, which models the closed-form Jensen/use-and-then-forget rate
  expression studied in Section III).
- **Power scaling, phase optimization & Algorithm 1**: Proves the pure-NLoS (`ρ = 0`, `ε = 0`,
  `p_k = p / M`, `M → ∞`) asymptotic rate convergence `tendsto_achievableRate_nlos_powerScaling`
  (compiled eq. (17) ``), continuity, `2π`-periodicity, and global maximizer existence on
  `[0, 2π)^N` for `sumRate` and `minRate` (compiled eqs. (18)–(21)), Algorithm 1's ordered
  two-point crossover (`twoPointCrossover`), descending population sort (`rankedPop`), three-way
  top-`S_e` / middle-`S_p` / bottom-`S_m` partition, uniform mutation (`uniformMutate`), Baker's
  stochastic universal sampling (`susSelectIdx` with exact interval characterization
  `susSelectIdx_eq_iff`, zero-weight exclusion `pos_weight_of_susSelectIdx`, and `< 1` zero-bias
  bound `susSelectIdx_count_bounds`), `100 * N`-bounded run (`gaTrace` / `gaOutput` /
  `gaOutput_spec`) and evaluation complexity (`gaRunEvalCost_maxIter` = `100 * S * M * N^3`), joint
  HWI-aware vs. HWI-oblivious maximizer existence (`hwi_aware_ge_hwi_oblivious`), strict HWI-aware
  superiority (`exists_hwi_aware_strictly_gt_hwi_oblivious`) for a valid nondegenerate system, and
  non-vacuity (`benchmarkParams_sumRate_pos`, `benchmarkParams_nlos_limit_pos`) on the Section V
  benchmark parameters `benchmarkParams` (`M = 50`, `N = 25`, `K = 4`, `k_r = k_u = k_b = 0.08`,
  `-104 dBm` noise, `30 dBm` user power). Empirical Monte-Carlo simulation curves (Section V,
  Figs. 2–4) are not formalized beyond the exact benchmark configuration and analytical HWI-aware
  comparison.
- **Discrepancy repairs**: See [Formalization Notes](#formalization-notes) for the six algebraic/typographical
  discrepancies in `HWI.tex` (compiled eqs. (12), (13), (16), (29), (31), (33)) together with
  verified counterexamples in [`RawDisproofs.lean`](Papers/arxiv_2110_06439/RawDisproofs.lean) under standard Lean axioms.

## Module Map

- Root export: [`Papers/arxiv_2110_06439.lean`](Papers/arxiv_2110_06439/) (`public import` of all
  16 modules below).
- [`Defs.lean`](Papers/arxiv_2110_06439/Defs.lean): `SystemParams`, `SystemParams.Valid`, `GAParams`, USPA steering vectors
  (compiled eq. (7)), RIS phase matrices (compiled eqs. (1)–(2)), Rician/Rayleigh channels (compiled
  eqs. (3)–(6), (8)), `baseMeasure` & `rxDistortionMeasure`, `receivedSignal` (compiled eq. (9)
  ``), `mrcOutput_eq_decomp` (compiled eq. (10) ``), and `expSignal`,
  `expInterf`, `expNoise`, `expHwi`, `achievableRate` (compiled eq. (11) ``).
- [`Moments.lean`](Papers/arxiv_2110_06439/Moments.lean): USPA norm/orthogonality lemmas, `risAngleProj` moments over
  `uniformCentered`, complex Gaussian scalar 2nd/4th moments, `risChannelElem` four-term
  decomposition `risChannelElem_eq_four_terms` (compiled eq. (24) ``).
- [`GaussianTools.lean`](Papers/arxiv_2110_06439/GaussianTools.lean): Fubini, product-coordinate projection, `MemLp`
  Hölder-triple helpers, and 1st–4th order scalar and linear-form complex Gaussian integration.
- [`ChannelMoments.lean`](Papers/arxiv_2110_06439/ChannelMoments.lean): Product-space factorizations (`RisSpace`,
  `ChanSpace`, `measurePreserving_ris`, `measurePreserving_chan`), `risElemOnRis`, and closed-form
  noise power `expNoise_eq` (compiled eq. (14) ``).
- [`HwiDerivations.lean`](Papers/arxiv_2110_06439/HwiDerivations.lean): Conditional receive/transmit distortion expectation
  identity `expHwi_eq` (compiled eqs. (15) ``, (22)–(23)), single-antenna fourth-moment
  cross decomposition `integral_norm_sq_mul_combinedChannelVec_decomp` (compiled eqs. (28)–(29)),
  and direct/RIS cross terms.
- [`GaussianFourthMoments.lean`](Papers/arxiv_2110_06439/GaussianFourthMoments.lean): `phaseNoiseFourthMoment`, 4-factor
  complex Gaussian Wick contraction `integral_wick_four_sum_complexGaussianPi`, shifted fourth
  moments, and `RisSpace` Fubini/integrability lemmas.
- [`SingleUserMoments.lean`](Papers/arxiv_2110_06439/SingleUserMoments.lean): Appendix A.1 component projections (compiled
  eqs. (26)–(27) ``, ``), `gChan`, and MRC signal/noise expectations
  (`integral_mrcSignal_norm_sq`, `integral_mrcNoise_norm_sq`).
- [`ClosedFormRates.lean`](Papers/arxiv_2110_06439/ClosedFormRates.lean): Single-user fourth moments and the repaired
  closed-form signal expectation `expSignal_eq` (compiled eq. (12) ``) +
  `expSignal_eq_of_kr_zero`.
- [`CrossMoments.lean`](Papers/arxiv_2110_06439/CrossMoments.lean): Cross-user `losUserInnerProd`,
  `phaseNoiseCrossFourthMoment`, `phaseNoiseCrossCoeff`, `rc1..rc4`, and Appendix A.2 component
  cross-projections `integral_re_risComp*` (compiled eqs. (33)–(36) ``–``).
- [`CrossFourthMoments.lean`](Papers/arxiv_2110_06439/CrossFourthMoments.lean): Repaired compiled eq. (31) (``,
  `integral_sum_sq_risComp_eq`), sign-flip involution vanishing lemmas, compiled eq. (30)
  (``, `integral_norm_sq_mul_risChannelElem_eq`), and repaired compiled eq. (16)
  (``, `integral_norm_sq_mul_combinedChannelVec_eq`).
- [`InterferenceKernels.lean`](Papers/arxiv_2110_06439/InterferenceKernels.lean): Bilinear BS-RIS and user-RIS conditional
  inner-product kernels (`rfA`, `rfU`, `rfS`, `integral_risBs_dot_sq`, `integral_user_dot_sq`).
- [`InterferenceMoments.lean`](Papers/arxiv_2110_06439/InterferenceMoments.lean): Repaired compiled eq. (13) (``,
  `expInterf_eq`, `expInterf_eq_of_kr_zero`), `integral_mrcInterf_norm_sq`, explicit closed-form
  expressions (`closedFormSignal`, `closedFormInterf`, `closedFormNoise`,
  `closedFormEntryCrossFourth`, `closedFormHwi`, `closedFormRate`), `expHwi_closedForm_eq`, and
  `achievableRate_closedForm_eq`.
- [`RawDisproofs.lean`](Papers/arxiv_2110_06439/RawDisproofs.lean): Unedited printed formulas (`rawEq10Rhs`, `rawEq11Rhs`,
  `rawEq14Rhs`, `rawEq24Rhs`, `rawZ1Rhs`, `rawZ2Rhs`) and 11 explicit counterexample theorems
  under `SystemParams.Valid` and standard Lean axioms.
- [`PowerScaling.lean`](Papers/arxiv_2110_06439/PowerScaling.lean): Pure-NLoS (`ρ = 0`, `ε = 0`) channel moments and the
  `p_k = p / M`, `M → ∞` asymptotic rate limit `tendsto_achievableRate_nlos_powerScaling` (compiled
  eq. (17) ``).
- [`ScalingAndOpt.lean`](Papers/arxiv_2110_06439/ScalingAndOpt.lean): `sumRate` / `minRate` positivity, continuity,
  `2π`-periodicity, global maximizer existence on `[0, 2π)^N` (`exists_isMaxOn_Ico_sumRate`,
  `exists_isMaxOn_Ico_minRate`, compiled eqs. (18)–(21)), Section V `benchmarkParams` non-vacuity,
  and HWI-aware vs. HWI-oblivious phase optimality (`hwi_aware_ge_hwi_oblivious`,
  `exists_hwi_aware_strictly_gt_hwi_oblivious`).
- [`GeneticAlgorithmOpt.lean`](Papers/arxiv_2110_06439/GeneticAlgorithmOpt.lean): Full Algorithm 1 (`HWI.tex:313-331`)
  formalization — ordered `twoPointCrossover`, descending `rankedPop` via `Tuple.sortDesc`,
  three-way `eliteSlice`/`middleSlice`/`bottomSlice` partition, `uniformMutate`, Baker's SUS
  `susSelectIdx` (with `susSelectIdx_eq_iff`, `pos_weight_of_susSelectIdx`,
  `susSelectIdx_count_bounds`), `gaStep`, `100 * N`-bounded run `gaTrace` / `gaOutput` /
  `gaOutput_spec`, specializations `gaSumRateOutput_spec` / `gaMinRateOutput_spec`, evaluation
  complexity `gaRunEvalCost_maxIter` (`100 * S * M * N^3`), and `benchmark_gaSumRate_nonvacuous`.

## Formalization Notes

This note records six statement discrepancies and six minor notational typos observed while
formalizing `HWI.tex`
(`arXiv:2110.06439v1`, Jianxin Dai, Feng Zhu, Cunhua Pan, Hong Ren, Kezhi Wang, *"Statistical
CSI-Based Transmission Design for Reconfigurable Intelligent Surface-aided Massive MIMO Systems
with Hardware Impairments"*). Each discrepancy is accompanied by a verified counterexample in
[`RawDisproofs.lean`](Papers/arxiv_2110_06439/RawDisproofs.lean) (proved under `SystemParams.Valid` and standard Lean
axioms) and a sharp repaired theorem in `Papers.arxiv_2110_06439`. Equation numbers below cite
the compiled IEEEtran numbering `(1)–(36)` alongside each LaTeX `` and source line.

### Substantive Statement Discrepancies

### 1. Compiled Eq. (12) (``, `HWI.tex:222-229`) — $\mathbb{E}^k_{\text{signal}}(\bm{\Theta})$

- **Printed statement (`HWI.tex:224,227`)**: Prints `+\xi_k^2(M^2+M)` inside the factor
  `a_k M N (M + 1)(...)` (`HWI.tex:227`) rather than as a separate additive term, and writes
  `c_k^2` (`HWI.tex:224`) in place of the fourth-order phase-noise moment
  $\mathbb{E}\{|f_k(\tilde{\Theta})|^4\}$.
- **Counterexamples (`RawDisproofs.lean`, `rawEq10Rhs`)**:
  - `Papers.arxiv_2110_06439.exists_valid_raw_eq10_counterexample`: for pure Rayleigh direct links
    (`a_k = 0`, `M = N = 1`, `ξ_k = 1`), `expSignal = 2 ≠ 0 = rawEq10Rhs`.
  - `Papers.arxiv_2110_06439.exists_valid_raw_eq10_pos_ak_counterexample`: even with `a_k > 0`
    and `k_r = 0` (`M = 2`, `N = 1`, `ν = μ = ξ = 1`, `ρ = ε = 0`), `expSignal = 30 ≠ 60 = rawEq10Rhs`.
  - `Papers.arxiv_2110_06439.exists_valid_raw_eq10_kr_pos_counterexample`: when `k_r > 0`
    (`M = 1`, `N = 2`, `k_r = 1`), Jensen's inequality gives $c_k^2 = 4 < \mathbb{E}\{|f_k(\tilde{\Theta})|^4\}$,
    contradicting `expSignal = rawEq10Rhs`.
- **Repaired formalization**: [`ClosedFormRates.lean`](Papers/arxiv_2110_06439/ClosedFormRates.lean) proves `expSignal_eq`
  (moving `ξ_k^2 * (M^2 + M)` outside `a_k * M * N * (M + 1)` and using
  `phaseNoiseFourthMoment sys k θ`) together with the `k_r = 0` specialization `expSignal_eq_of_kr_zero`.

### 2. Compiled Eq. (13) (``, `HWI.tex:231-239`) — $\mathbb{E}^{k,i}_{\text{interf}}(\bm{\Theta})$ (`k ≠ i`)

- **Printed statement (`HWI.tex:233,236-237`)**: (i) Omits the deterministic user-RIS LoS
  inner-product term $+ M^2 a_k a_i \varepsilon_k \varepsilon_i \|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i\|^2$;
  (ii) replaces $(1 - \mathrm{sinc}^2(k_r \pi)) \|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i\|^2$ in the
  cross-projection factor with $(1 - \mathrm{sinc}^2(k_r \pi)) N$ (`HWI.tex:237`); (iii) conjugates
  $f_k^H(\bm{\Theta}) f_i(\bm{\Theta})$ instead of $f_k(\bm{\Theta}) f_i^*(\bm{\Theta})$ (`HWI.tex:236`;
  compare compiled eq. (33) `` at `HWI.tex:559`); and (iv) writes $c_k c_i$ (`HWI.tex:233`)
  instead of $\mathbb{E}\{|f_k(\tilde{\Theta})|^2 |f_i(\tilde{\Theta})|^2\}$ when $k_r > 0$.
- **Counterexamples (`RawDisproofs.lean`, `rawEq11Rhs`)**:
  - `Papers.arxiv_2110_06439.exists_valid_raw_eq11_counterexample`: with `k_r = 0`, `N = 1`, `ρ = 0`,
    `ε = 1`, `ξ = 0`, `expInterf = 2 ≠ 7 / 4 = rawEq11Rhs`.
  - `Papers.arxiv_2110_06439.exists_valid_raw_eq11_kr_pos_counterexample`: with `k_r = 1 > 0`,
    `N = 2`, `ρ = ε = 1`, `ξ = 0`, `rawEq11Rhs = 43 / 8 < 45 / 8 ≤ expInterf`.
- **Repaired formalization**: [`InterferenceMoments.lean`](Papers/arxiv_2110_06439/InterferenceMoments.lean) proves
  `expInterf_eq` (with `+ M^2 a_k a_i ε_k ε_i ‖losUserInnerProd sys k i‖^2`,
  `phaseNoiseCrossCoeff sys k i θ`, and `phaseNoiseCrossFourthMoment sys k i θ`) and `expInterf_eq_of_kr_zero`.

### 3. Compiled Eq. (16) (``, `HWI.tex:262-279`) — $\mathbb{E}\{|\text{g}_{i_m}|^2 |\text{g}_{k_m}|^2\}$

- **Printed statement (`HWI.tex:264-277`)**: Combines the `i = k` and `i ≠ k` cases into a single
  unbranched sum (adding both `2 \xi_k^2` and `\xi_i \xi_k`, and both `i = k` and `i ≠ k` channel-scale
  terms simultaneously). For `i ≠ k`, `HWI.tex:275-277` additionally omits
  $+ a_k a_i \varepsilon_k \varepsilon_i \|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i\|^2$, prints
  `(\varepsilon_k^2 + \varepsilon_i) c_i + 2` in place of separate `c_k` and `c_i` terms multiplying
  $(\rho N + \varepsilon_i N + N + 2)$ and $(\rho N + \varepsilon_k N + N + 2)$, drops $\pi$ in
  $1 - \mathrm{sinc}^2(k_r)$ (`HWI.tex:277`), writes $N$ for $\|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i\|^2$,
  conjugates $f_k^H f_i$, and replaces $\mathbb{E}\{|f_k(\tilde{\Theta})|^2 |f_i(\tilde{\Theta})|^2\}$
  with $c_k c_i$.
- **Counterexamples (`RawDisproofs.lean`, `rawEq14Rhs`)**:
  - `Papers.arxiv_2110_06439.exists_valid_raw_eq14_counterexample`: for `ν = 0`, `ξ = 1`, `M = N = 1`,
    true moment is `1 ≠ 3 = rawEq14Rhs`.
  - `Papers.arxiv_2110_06439.exists_valid_raw_eq14_ne_counterexample`: with nondegenerate RIS links
    (`0 < ν`, `0 < channelScale sys k`, `0 < channelScale sys i`, `M = N = 1`, `ρ = ε = ξ = 0`,
    `ν = μ = 1`, `i ≠ k`), true moment is `2 ≠ 6 = rawEq14Rhs`.
  - `Papers.arxiv_2110_06439.exists_valid_raw_eq14_kr_pos_counterexample`: with `0 < k_r` (`k_r = 1`),
    `0 < channelScale sys k`, `0 < channelScale sys i`, `M = N = 1`, `ρ = ε = ν = μ = 1`, `ξ = 0`,
    `i ≠ k`, true moment is `7 / 4 < rawEq14Rhs` (disproving the literal `(1 - sinc^2(k_r)) N`
    printing at `HWI.tex:277`).
- **Repaired formalization**: [`CrossFourthMoments.lean`](Papers/arxiv_2110_06439/CrossFourthMoments.lean) proves the branched
  formula `integral_norm_sq_mul_combinedChannelVec_eq` (matching `closedFormEntryCrossFourth` in
  [`InterferenceMoments.lean`](Papers/arxiv_2110_06439/InterferenceMoments.lean)).

### 4. Third identity in Compiled Eq. (29) (`HWI.tex:500-506`, line 504) — $\mathbb{E}\{|\text{d}_{k_m}|^2 |\text{v}_{i_m}|^2\}$

- **Printed statement (`HWI.tex:504`)**: Prints `\mathbb{E}\{|d_{k_m}|^2 |v_{i_m}|^2\} = \xi_i \mathbb{E}\{|v_{i_m}|^2\}`
  with index `\xi_i` instead of `\xi_k`.
- **Counterexample (`RawDisproofs.lean`, `rawEq24Rhs`)**:
  `Papers.arxiv_2110_06439.exists_valid_raw_eq24_counterexample` exhibits `ξ_0 = 0`, `ξ_1 = 1`
  (`i = 1`, `k = 0`), giving `0 ≠ 1 = rawEq24Rhs`.
- **Repaired formalization**: `integral_norm_sq_mul_combinedChannelVec_decomp` in
  [`HwiDerivations.lean`](Papers/arxiv_2110_06439/HwiDerivations.lean) proves the identity with `sys.ξ k`.

### 5. Compiled Eq. (31) (``, `HWI.tex:536-543`) — $\mathbb{E}\{\sum_{\omega=1}^4 |\text{v}_{k_m}^\omega|^2 \sum_{\omega=1}^4 |\text{v}_{i_m}^\omega|^2\}$ (`k ≠ i`)

- **Printed statement (`HWI.tex:539-541`)**: (i) Prints `+ 1` instead of `+ N` inside
  `\rho \varepsilon_k c_k (\rho \varepsilon_i c_i + \rho N + \varepsilon_i N + N)` (`HWI.tex:539`);
  (ii) prints `\rho \varepsilon_k c_i` instead of `\rho \varepsilon_i c_i` (`HWI.tex:540`);
  (iii) omits `+ \varepsilon_k \varepsilon_i \|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i\|^2` and drops
  `+ 1` inside `\varepsilon_k N (\rho \varepsilon_i c_i + \rho N + \varepsilon_i N + N + 1)`
  (`HWI.tex:540-541`); and (iv) uses `c_k c_i` instead of `phaseNoiseCrossFourthMoment` when `k_r > 0`.
- **Counterexample (`RawDisproofs.lean`, `rawZ1Rhs`)**:
  `Papers.arxiv_2110_06439.exists_valid_raw_z1_counterexample` (`N = 1`, `ρ = ε = 1`, `k_r = 0`,
  `ξ = 0`) gives true value `20 ≠ 19 = rawZ1Rhs`.
- **Repaired formalization**: `integral_sum_sq_risComp_eq` in
  [`CrossFourthMoments.lean`](Papers/arxiv_2110_06439/CrossFourthMoments.lean).

### 6. Compiled Eq. (33) (``, `HWI.tex:555-562`) — $\mathbb{E}\{\mathrm{Re}(v^1_{k_m}(v^3_{k_m})^*) \mathrm{Re}(v^1_{i_m}(v^3_{i_m})^*)\}$

- **Printed statement (`HWI.tex:559-560`)**: Writes $(1 - \mathrm{sinc}^2(k_r \pi)) N$ instead of
  $(1 - \mathrm{sinc}^2(k_r \pi)) \|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i\|^2$ in the second
  summand of $\mathbb{E}\{\mathrm{Re}(f_k(\tilde{\Theta}) f_i^*(\tilde{\Theta}) \bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i)\}$.
- **Counterexample (`RawDisproofs.lean`, `rawZ2Rhs`)**:
  `Papers.arxiv_2110_06439.exists_valid_raw_z2_counterexample` (`N = 2`, `ρ = ε = 1`, `k_r = 1 > 0`)
  gives true value `2 ≠ 1 = rawZ2Rhs`.
- **Repaired formalization**: `phaseNoiseCrossCoeff` and `integral_re_risComp13_mul_eq` in
  [`CrossMoments.lean`](Papers/arxiv_2110_06439/CrossMoments.lean).

### Minor Notational Typos & Equation-Numbering Alignment

1. **Swapped AoA/AoD angle arguments in LoS RIS-BS matrix (`HWI.tex:144`, compiled eq. (5))**:
   Writes $\overline{\mathbf{H}}_{rb} = \mathbf{a}_M(\phi^a_{rb}, \phi^e_{rb}) \mathbf{a}_N^H(\psi^a_{rb}, \psi^e_{rb})$,
   swapping $\psi_{rb}$ (BS AoA) and $\phi_{rb}$ (RIS AoD) relative to `HWI.tex:150-152,214,431`.
   Formalized consistently with BS-side $\psi_{rb}$ and RIS-side $\phi_{rb}$ in `losRisBsChannel`.
2. **AWGN dimension typo (`HWI.tex:180`)**: Prints $\mathbf{n} \in \mathcal{CN}(0, \sigma^2 \bm{I}_N)$
   rather than $\sigma^2 \bm{I}_M$ matching $\mathbf{y} \in \mathbb{C}^{M \times 1}$; formalized
   with `Fin sys.M → ℂ` in `awgnMeas`.
3. **Omitted user index `i` in $\mathbb{E}^k_{\text{interf}}(\bm{\Theta})$ (`HWI.tex:209,214,233,254`, compiled eqs. (11), (13), (15))**:
   Eqs. (11), (13), and (15) omit the second index `i` from the symbol $\mathbb{E}^k_{\text{interf}}(\bm{\Theta})$
   even though it denotes $\mathbb{E}\{|\mathbf{g}_k^H \mathbf{g}_i|^2\}$ for `i ≠ k`; formalized
   with both indices as `expInterf sys θ k i` and `closedFormInterf sys θ k i`.
4. **Omitted expectation operator on LHS (`HWI.tex:262`, compiled eq. (16) ``)**: Writes
   $|\text{g}_{i_m}|^2 |\text{g}_{k_m}|^2 =$ instead of $\mathbb{E}\{|\text{g}_{i_m}|^2 |\text{g}_{k_m}|^2\} =$
   (introduced on line 261).
5. **Missing element subscript `n` in $v_{k_m}^3$ (`HWI.tex:432`, compiled eq. (24) ``)**:
   Writes $\mathbf{a}_N(\psi^a_{kr}, \psi^e_{kr})$ inside the $\sum_{n=1}^N$ sum instead of its $n$-th
   entry $a_{N,n}(\psi^a_{kr}, \psi^e_{kr})$.
6. **Cross-reference typo (`HWI.tex:591`)**: References `(\ref{s6})` instead of `(\ref{s5})` at the
   conclusion of Appendix A (`HWI.tex:591`).
7. **Compiled IEEEtran equation numbering `(1)–(36)`**: In `HWI.tex`, the two-row `align` blocks
   at lines 126–135 (`(3)–(4)`) and 143–149 (`(5)–(6)`), the un-`\notag`ed `s.t.` lines in Section
   IV (`(18)–(21)` at lines 300–310), and the four unlabelled numbered equations in Appendix A (`(22)`
   at line 392, `(23)` at line 407, `(29)` at lines 500–506, and `(32)` at line 546) yield compiled
   IEEEtran equation numbers `(1)–(36)`: in particular `` is `(11)`, `` is
   `(12)`, `` is `(13)`, `` is `(14)`, `` is `(15)`, `` is
   `(16)`, `` is `(17)`, `` is `(18)–(19)`, `` is `(20)–(21)`,
   `` is `(24)`, ``–`` are `(25)–(27)`, `` is `(28)`,
   `HWI.tex:504` is in `(29)`, `` is `(30)`, `` is `(31)`, and
   ``–`` are `(33)–(36)`. For stability with existing imports, the disproof
   identifiers `rawEq10Rhs`, `rawEq11Rhs`, `rawEq14Rhs`, and `rawEq24Rhs` retain their names in
   [`RawDisproofs.lean`](Papers/arxiv_2110_06439/RawDisproofs.lean) while targeting compiled equations `(12)`, `(13)`,
   `(16)`, and `(29)`, respectively (`rawZ1Rhs` and `rawZ2Rhs` target `(31)` and `(33)`).
