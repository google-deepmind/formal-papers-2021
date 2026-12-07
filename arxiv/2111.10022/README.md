# Concurrent Transmission and Multiuser Detection of LoRa Signals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Concurrent Transmission and Multiuser Detection of LoRa Signals* (`arXiv:2111.10022v1`).

## Source & Attribution

- **Title**: *Concurrent Transmission and Multiuser Detection of LoRa Signals*
- **Author(s)**: The Khai Nguyen, Ha H. Nguyen, Ebrahim Bedeer
- **Copyright**: Copyright © 2021 The Khai Nguyen, Ha H. Nguyen, Ebrahim Bedeer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10022 (`arXiv:2111.10022v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, and counterexample in `Papers.arxiv_2111_10022` is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Where the source preprint contains algebraic or regime discrepancies (such as `Eq. (24)` for `L ≥ 2` or `Remark 1` for `α > 1`), the formalization proves the valid regime (`L = 1` with `0 ≤ P_th`, and `0 < α ≤ 1` with corrected SCA terms) and verifies explicit counterexamples in [Errata.lean](Papers/arxiv_2111_10022/Errata.lean) (see [Formalization Notes](#formalization-notes)). Section VI (`Simulation Results`, numerical parameters and Monte Carlo SER curves) consists of empirical simulations and lies outside the mathematical proof scope.

## Module Map

- [Papers/arxiv_2111_10022.lean](Papers/arxiv_2111_10022/) — Root re-export module for `Papers.arxiv_2111_10022`.
- [SystemModel.lean](Papers/arxiv_2111_10022/SystemModel.lean) — Multiuser LoRa uplink system parameters (`LoRaSystem`), baseband and shifted chirps (`loraBaseChirp`, `loraChirp`), periodicity and discrete chirp orthogonality (`sum_loraChirp_mul_star`), received signal (`receivedSignal`), algebraic dechirping identity (`loraChirp_mul_star_baseChirp`), normalized `M`-point DFT spectral decomposition (`dftBin_dechirpedSignal`), and expected bin powers (`expectedBinPower`, `singleEdBinPower`, `pairEdBinPower`, `avgActiveBinMean`, `avgActiveBinVar`).
- [NonCoherentML.lean](Papers/arxiv_2111_10022/NonCoherentML.lean) — Complex Gaussian phase-rotation invariance and DFT bin vector law (`hasLaw_dftBinVector_properComplexGaussian`), Gamma/Erlang and scaled chi-square bin power laws (`hasLaw_binPower_gammaMeasure`, `hasLaw_binPower_chiSquaredMeasure`, `binPowerPDF_eq`), strong-law asymptotic convergence as `N_t → ∞` (`tendsto_loraBinPower_ae`), joint likelihood and exact log-likelihood (`log_jointLikelihood_eq_exactLogLikelihood`), and ML maximization equivalence (`isMLMaximizer_iff_mlMetric`).
- [StageOneDetection.lean](Papers/arxiv_2111_10022/StageOneDetection.lean) — Stage 1 normalized gateway-sum bin powers (`totalBinPower`), strong-law limit (`tendsto_totalBinPower_ae`, `asymptoticTotalBinPower_eq_cases`), exact mean and variance (`integral_totalBinPower_eq_mean`, `variance_totalBinPower_eq_var`), top-`N_u` thresholding rule (`stage1ActiveBins`), Gaussian active-bin and Erlang inactive-bin tail probabilities (`activeBinExceedProb_eq_measureReal_Ioi_gaussianReal`, `inactiveBinBelowProb_eq_sum`), and conditional correct-identification integral `P(correct | N^+ = N_u)` (`probCorrectNu`).
- [TwoStageDetection.lean](Papers/arxiv_2111_10022/TwoStageDetection.lean) — Lemma 1 surjection recurrence and Stirling closed form (`surjTupleCount_eq_card_surjective`, `surjTupleCount_eq_factorial_mul_stirlingSecond`, `sum_activeChirpCountProb_eq_one`), exact conditional probability (`probCorrectOfCount`), detection lower bound and error upper bound (`probCorrectLowerBound`, `probErrorUpperBound_mem_Icc`), proof of the lower-bound inequality in the valid `L = 1` regime (`probCorrectLowerBound_le_probCorrect_of_L_eq_one`), and Stage 2 reduced candidate search space and ML equivalence (`card_stage2Candidates`, `isStage2Maximizer_iff`).
- [PowerControl.lean](Papers/arxiv_2111_10022/PowerControl.lean) — Euclidean-space Jaccard similarity coefficients (`vecJaccard_nonneg`, `vecJaccard_le_one`, `vecJaccard_eq_one_iff`, `jaccardSingle_mem_Ioc`, `jaccardPair_mem_Ioc`), optimization problems `𝒪𝒫_1` and `𝒪𝒫_2` with epigraph equivalence (`isOP2Feasible_iff_op1MaxSimilarity_le`), inverse Jaccard algebraic reformulations (`inv_jaccardSingle_ge_iff`, `inv_jaccardPair_ge_iff`), convexity of `𝒪𝒫_3^(κ)` (`convex_isOP3Feasible`), inner-approximation soundness for `0 < α ≤ 1` (`isOP2Feasible_of_isOP3Feasible`), and monotone objective convergence (`sca_monotone_objective`, `tendsto_sca_monotone_sequence`).
- [Errata.lean](Papers/arxiv_2111_10022/Errata.lean) — Compiling counterexamples on multiuser `LoRaSystem` instances (`M = 128, N_u = 2, L = 2`) for the eight statement discrepancies detailed in [Formalization Notes](#formalization-notes).
- [Formalization Notes](#formalization-notes) — Statement discrepancies in `arXiv:2111.10022v1` and their verified repairs.

## Formalization Notes

All notes below refer to the compiled source `main.tex`
(`arXiv:2111.10022v1`). Counterexamples on realistic multiuser `LoRaSystem` instances (`M = 128`,
`SF = 7`, `N_u = 2`, `L = 2`, `N_t ≥ 2`, `p_g > 0`, `ε > 0`) are verified in
`Papers/arxiv_2111_10022/Errata.lean` under standard Lean axioms.

1. **Constant term in the log-likelihood (`Eq. (11)`, `main.tex:173`)**:
   - *Printed statement*: `main.tex:173` writes the constant preceding the double sum in
     `ln L(r_1, ..., r_L | m)` as `1 / (N_t - 1)!`.
   - *Discrepancy*: Taking `ln` of the `L M`-fold product in `Eq. (10)` (`main.tex:163`) produces
     `- L M ln((N_t - 1)!)` rather than `1 / (N_t - 1)!`. Since the constant is independent of the
     symbol vector `m`, the argmax decision rule in `Eq. (12)` (`main.tex:184`) is unaffected.
   - *Witness and repair*: `erratum_eq11_log_likelihood_constant` in `Errata.lean` verifies on
     `errataSystemNt3` (`M = 128, N_u = 2, L = 2, N_t = 3`) that
     `ln L = -256 ln 2 + mlMetric ≠ (1 / 2) + mlMetric`, and
     `log_jointLikelihood_eq_exactLogLikelihood` in `NonCoherentML.lean` proves the exact identity
     with `- L M ln((N_t - 1)!)`.

2. **Omitted `N_t` normalization factor in the inactive-bin CDF (`Eq. (21)`, ``, `main.tex:294`)**:
   - *Printed statement*: `main.tex:294` writes the inactive-bin CDF `P(Υ_{\bar g} < U_0)` with
     argument `U_0 / σ^2` instead of `N_t U_0 / σ^2`.
   - *Discrepancy*: By `Eq. (13)` (`main.tex:203`), `Υ[k] = (1 / N_t) ∑_{ℓ=1}^L r_{ℓ,k}`, where
     each `r_{ℓ,k}` is Erlang(`N_t`, `σ^2`) (`Eq. (9)`). Thus `Υ_{\bar g}` has law
     `Gamma(N_t L, σ^2 / N_t)`, so `P(Υ_{\bar g} < U_0) = P(N_t L, N_t U_0 / σ^2)`.
   - *Witness and repair*: `erratum_eq21_missing_Nt_scaling` in `Errata.lean` evaluates
     `errataDistinctPowerSystem` (`M = 128, N_u = 2, L = 2, N_t = 2, σ^2 = 1`) at `U_0 = 2` and
     proves `printedInactiveBinBelowProb < inactiveBinBelowProb`. `inactiveBinBelowProb` in
     `StageOneDetection.lean` uses `N_t U_0 / σ^2`.

3. **Index typo in the active-bin conditional probability (`Eq. (22)`, ``, `main.tex:305`)**:
   - *Printed statement*: Inside the product over `q ≠ g`, `main.tex:305` writes
     `(U_0 - L μ_g) / sqrt(2 L σ_q^2 / N_t)`, reusing `μ_g` instead of `μ_q`.
   - *Discrepancy*: For the `q`-th active frequency bin (`q ≠ g`), `Eq. (20)` (`main.tex:285`)
     uses the mean `L μ_q` together with variance `L σ_q^2 / N_t`. When users have distinct powers
     (`p_0 ≠ p_1`), `μ_g ≠ μ_q`.
   - *Witness and repair*: `erratum_eq22_active_bin_index` in `Errata.lean` evaluates
     `errataDistinctPowerSystem` (`p_0 = 1, p_1 = 2`, `U_0 = 300`) and proves `L μ_0 = 258`,
     `L μ_1 = 514`, and that `activeBinExceedProb` (`> 1 / 2`) disagrees with the `μ_g`-substituted
     expression (`< 1 / 2`). `activeBinExceedProb` and `probCorrectNu` in `StageOneDetection.lean`
     use `μ_q`.

4. **Multi-gateway ordering (`main.tex:322`) and lower-bound inequality (`Eq. (24)`, `main.tex:326–330`)**:
   - *Printed statement*: `main.tex:322` asserts that selecting the `i` smallest values of `μ_g`
     (`Eq. (17)`) is equivalent to selecting the `i` smallest values of `σ_g^2` (`Eq. (18)`), and
     `Eq. (24)` (`main.tex:326–330`) claims `P(correct | N^+ = i) ≥ P^(LB)(correct | N^+ = i)` for
     general `L`.
   - *Discrepancy*: For `L = 1`, `σ_g^2 = μ_g^2`, so `μ_g` and `σ_g^2` induce the exact same order
     and `P(correct | N^+ = i) ≥ P^(LB)(correct | N^+ = i)` holds whenever `0 ≤ P_th`. For `L ≥ 2`,
     however, Jensen's inequality gives `σ_g^2 ≥ μ_g^2`, so a user with smaller mean `μ_0 < μ_1` can
     have larger variance `σ_0^2 > σ_1^2`, and two users sharing a bin can yield a smaller tail
     probability `P(Υ[k] > P_th)` than the single-user minimum-mean proxy.
   - *Witness and repair*: `erratum_line322_mean_var_order` (`errataOrderSystem`) proves
     `μ_0 = 129 < 130 = μ_1` while `σ_0^2 = 32770 > 16900 = σ_1^2`, and
     `erratum_eq24_multi_gateway_lower_bound` (`errataLowerBoundSystem`, `i = 1`, `P_th = 2`)
     proves `probCorrectOfCount < probCorrectLowerBoundOfCount`. `TwoStageDetection.lean` proves
     the exact lower bound `probCorrectLowerBound_le_probCorrect_of_L_eq_one` in the valid `L = 1`,
     `0 ≤ P_th` regime.

5. **Omitted `+ 3` shift in the SCA denominators (`Eqs. (41), (45), (46)`, `main.tex:488, 509, 517`)**:
   - *Printed statement*: `Eq. (37)` (``, `main.tex:466`) divides by
     `λ^(κ) + 3`, whereas `Eqs. (41), (45), (46)` (``, ``, ``)
     drop `+ 3` and write `λ^(κ)` and `λ^(κ - 1)` in the denominators of the tangent linearization.
   - *Discrepancy*: Applying `x^2 / y ≥ (2 x̄ / ȳ) x - (x̄^2 / ȳ^2) y` to `θ^2 / (λ + 3)` requires
     evaluating at `y = λ^(κ) + 3` and `ȳ = λ^(κ - 1) + 3`. Dropping `+ 3` admits points that
     violate `IsOP2Feasible`.
   - *Witness and repair*: `erratum_eqs41_45_46_missing_plus_three` in `Errata.lean` proves on
     `errataSymmetricSystem` (`M = 128, N_u = 2, L = 2, N_t = 2, σ^2 = 1`) that dropping `+ 3`
     accepts `(fun _ ↦ 1, 3 / 2)` despite `J_{0,1}^{-1} = 1 < 3 / 2`. `IsOP3Feasible`,
     `isOP3Feasible_self`, and `isOP2Feasible_of_isOP3Feasible` in `PowerControl.lean` retain
     `(λ^(κ) + 3)` and `(λ^(κ - 1) + 3)` throughout.

6. **Printed `σ` vs `σ^2` in `Eqs. (42), (44)–(46)` (`main.tex:494, 503, 511, 519`) and `"lower bound"` wording (`main.tex:500`)**:
   - *Printed statement*: Expanding `μ̂_g^T μ̂_{g'}` in `Eq. (42)` (``, `main.tex:494`)
     writes `σ(M β_{g,ℓ} p_g + M β_{g',ℓ} p_{g'} + σ)` instead of
     `σ^2(M β_{g,ℓ} p_g + M β_{g',ℓ} p_{g'} + σ^2)`, and propagates `σ` into `Eqs. (44)–(46)`. In
     addition, `main.tex:500` calls `Eq. (44)` `"a lower bound of (42)"`, whereas `Eq. (43)` upper
     bounds `x y`.
   - *Discrepancy*: Because `μ̂_{g,ℓ} = M β_{g,ℓ} p_g + σ^2`, the cross-plus-noise term in
     `μ̂_{g,ℓ} μ̂_{g',ℓ}` has factor `σ^2`, not `σ`. Whenever `σ^2 > 1` (`σ < σ^2`), replacing `σ^2`
     by `σ` weakens the constraint and admits points violating `IsOP2Feasible`.
   - *Witness and repair*: `erratum_eqs42_44_45_46_sigma_exponent` in `Errata.lean` verifies on
     `errataNoiseFourSystem` (`σ^2 = 4`, `σ = 2`) that `(fun _ ↦ 1, 21 / 20)` satisfies the printed
     `σ` inequality (`34412.4 ≥ 33800`) while violating `IsOP2Feasible` (`J_{0,1}^{-1} = 1 < 21 / 20`),
     and proves `1 * 2 < (1 * 1 / 4) * (1 / 1 + 2 / 1)^2` at `p = (1, 2)`. `PowerControl.lean` uses
     `σ^2` throughout.

7. **Missing factor `2` in `θ_{g,g',ℓ}^{(2,κ)}` (`Eqs. (47)–(48)`, `main.tex:524, 529`) and missing self-term in `Eq. (46)` (`main.tex:518`)**:
   - *Printed statement*: `Eq. (47)` (``) defines
     `θ_{g,g',ℓ}^{(2,κ)} = M β_{g,ℓ} p_g^(κ) + M β_{g',ℓ} p_{g'}^(κ) + 2 σ^2`, and `Eq. (46)`
     (``) uses the same RHS as `Eq. (45)` (`p_g^(κ) p_{g'}^(κ) ∑ M^2 β_{g,ℓ} β_{g',ℓ}`
     plus noise).
   - *Discrepancy*: Expanding `(J_{g,g'}^{(2)})^{-1} ≥ λ` (`Eq. (36)`) requires
     `‖μ̂_{g,g'} + μ̂_{g'}‖^2 / (λ + 3) ≥ μ̂_{g,g'}^T μ̂_{g'}`, where
     `μ̂_{g,g',ℓ} + μ̂_{g',ℓ} = M β_{g,ℓ} p_g + 2 M β_{g',ℓ} p_{g'} + 2 σ^2` (factor `2` on
     `M β_{g',ℓ} p_{g'}`) and `μ̂_{g,g'}^T μ̂_{g'}` contains the additional self-term
     `(p_{g'})^2 ∑_{ℓ=1}^L M^2 β_{g',ℓ}^2` as well as `2 M β_{g',ℓ} p_{g'}` inside the `σ^2` sum.
   - *Witness and repair*: `erratum_eqs46_47_48_pair_theta_and_self_term` in `Errata.lean` verifies
     on `errataAntiCorrelatedSystem` at `α = 1` (even with `+ 3` and `σ^2` restored) that using the
     printed `θ^{(2,κ)}` and omitting `(p_{g'})^2 ∑ M^2 β_{g',ℓ}^2` accepts `(fun _ ↦ 1, 2)`
     (`24961.5 ≥ 14850`) whereas `(J_{0,1}^{(2)})^{-1} = 58753 / 33153 < 2`. `thetaPair` and
     `IsOP3Feasible` in `PowerControl.lean` include both terms.

8. **Optimal solutions of `𝒪𝒫_3^(κ)` under `α > 1` violating `𝒪𝒫_2` (`Remark 1`, `Eq. (48)`, `main.tex:527–536`)**:
   - *Printed statement*: `Remark 1` scales `θ_{g,g',ℓ}^{(2,κ)}` by `α > 1` (`Eq. (48)`, `main.tex:529`)
     and states at `main.tex:536` that every optimal solution of `𝒪𝒫_3^(κ)` is a feasible point of
     `𝒪𝒫_2`.
   - *Discrepancy*: Scaling `θ_{g,g',ℓ}^{(2,κ)}` by `α > 1` multiplies the pair-Jaccard LHS by
     `α^2 > 1`, relaxing `(J_{g,g'}^{(2)})^{-1} ≥ λ` whenever `α > 1` (it remains a valid inner
     approximation for `0 < α ≤ 1`, and preserves `J_{g,g'}^{-1} ≥ λ` for any `α`).
   - *Witness and repair*: `erratum_remark1_optimal_solution_infeasible` in `Errata.lean` proves on
     `errataAntiCorrelatedSystem` (`ε = 128 > 0`, `p_max = 1`, `α = 2`) that `(fun _ ↦ 1, 5945 / 1849)`
     is the unique optimal solution of `𝒪𝒫_3^(κ)` and that **every** optimal solution of `𝒪𝒫_3^(κ)`
     violates `IsOP2Feasible`. `PowerControl.lean` proves `isOP3Feasible_single_jaccard_le` for
     arbitrary `α` and `isOP2Feasible_of_isOP3Feasible` for `0 < α ≤ 1`.
