# Formalization of `arXiv:2112.09052v1`: Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise Secure Key Exchange

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise Secure Key Exchange*
- **Author(s)**: Christiana Chamon, Shahriar Ferdous, and Laszlo B. Kish
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.09052v1 (`arXiv:2112.09052v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2112.09052v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes in Lean 4 (`v4.36.0`) all analytical definitions, circuit equations, ideal
thermal-noise security properties, and compromised-RNG attacks contained in `arXiv:2112.09052v1`
(`main.tex`, *Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise Secure Key
Exchange* by Christiana Chamon, Shahriar Ferdous, and Laszlo B. Kish). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
genuine `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` probability and cryptographic carriers.
Empirical MATLAB simulations, Monte-Carlo histograms, and FFT anti-aliasing plots in Section 3 are
computational demonstrations outside the formal theorem statements, while every analytical equation
and probabilistic scaling law in Section 3 is proved formally.

## Module Structure

- [Papers/arxiv_2112_09052.lean](Papers/arxiv_2112_09052/) — top-level re-export module.
- [Papers/arxiv_2112_09052/Defs.lean](Papers/arxiv_2112_09052/Defs.lean) — symmetric-key cipher and
  One-Time Pad recall (`Cslib` / `CslibFrontier`), KLJN resistor configurations (`HH`, `LL`, `HL`,
  `LH`), physical circuit carrier `KLJNCircuit` and Section 3.1 `demoCircuit`, circuit equations
  (Eqs. `(3)`–`(9)`), three-level voltage separation, algebraic decoding for Alice and Bob, and
  Gaussian Johnson-noise probability models (`IsJohnsonNoisePair`, `IsKLJNNoiseSnapshot`,
  `IsKLJNNoiseProcess`).
- [Papers/arxiv_2112_09052/IdealSecurity.lean](Papers/arxiv_2112_09052/IdealSecurity.lean) — exact
  Gaussian laws of wire voltage `U_w` and wire current `I_w`, probabilistic derivation of the
  Johnson formula `E[U_w²] = 4 k T_eff R_p Δf_B`, thermal-equilibrium zero covariance and zero mean
  power flow (`E[P_w] = 0`), statistical independence `U_w ⟂ I_w`, exact single-sample and `n`-sample
  distributional equality of `(U_w, I_w)` under `HL` and `LH`, and Section 3.1 Gaussian ensemble
  averaging and RMS scaling.
- [Papers/arxiv_2112_09052/BilateralAttack.lean](Papers/arxiv_2112_09052/BilateralAttack.lean) —
  full-precision single-sample bilateral attack identifying the exact resistor state almost surely,
  unbiased Bernoulli(`1/2`) 1-bit power-flow direction law, independence of the `HL` and `LH` 1-bit
  sequences, exact `1 / 2^n` survival and `1 - 1 / 2^n` cracking probabilities in both Gaussian
  measure theory and discrete `CslibFrontier` bitstrings (`PMF.iid`, `BitString.uniformList`),
  exponential convergence, and quantized Nyquist time-scaling bounds
  `1 / 2^{t/τ} ≤ P(t) < 2 / 2^{t/τ}` with `1 / 2^{1000 t}` on `demoCircuit`.
- [Papers/arxiv_2112_09052/UnilateralAttack.lean](Papers/arxiv_2112_09052/UnilateralAttack.lean) —
  Stage-1 hypothesis test (`U_w + I_w R_L = U_{L,A}`) identifying Alice's resistor almost surely
  from a single sample, closed-form wrong-hypothesis residuals, instantaneous algebraic
  unidentifiability of Bob's resistor (explaining why the full bit exchange period is needed),
  Stage-2 exact algebraic recovery of Bob's resistor from `U_{w,eff}²`, and finite-sample Chebyshev
  consistency (`O(1/N) → 0`) of Eve's empirical bit-exchange-period threshold classifier.
- [Papers/arxiv_2112_09052/GaussianModel.lean](Papers/arxiv_2112_09052/GaussianModel.lean) —
  canonical product-measure Gaussian probability space `Measure.pi` inhabiting
  `IsKLJNNoiseProcess c n` for every circuit `c` and sample count `n`, together with unconditional
  concrete instantiations on the Section 3 `100 ms` (`n = 100`) demonstration circuit and
  `10`-series ensemble average.

## Statement-to-Source Mapping

| Compiled source (`main.tex`, `arXiv:2112.09052v1`) | Lean declaration(s) in `Papers.arxiv_2112_09052` |
| :--- | :--- |
| §1.1, Eqs. `(1)`–`(2)` (`ciphertext`, `plaintext`, L62–70) | `symmetricCipher`, `symmetricCipher_correct` |
| §1.1, One-Time Pad (L72) | `oneTimePad`, `oneTimePad_perfectlySecret`, `oneTimePadCipher`, `oneTimePadCipher_correct`, `oneTimePadCipher_advantage_eq_zero` |
| §1.2, Eqs. `(3)`–`(4)` (`Uw`, `Iw`, L87–93) | `wireCurrent`, `wireVoltage`, `wireVoltage_eq_weighted_avg`, `wireVoltage_add_current_mul_resA` |
| §1.2, Eqs. `(5)`–`(6)` (`meansquare`, `Rp`, L97–106) | `parallelResistance`, `wireMeanSquareVoltage`, `wireVoltage_hasLaw`, `wireVoltage_variance_eq_johnson`, `wireVoltage_second_moment_eq_johnson` |
| §1.2, Fig. 3 (`threelevels`, L109–116) | `parallelResistance_three_levels`, `wireMeanSquareVoltage_three_levels`, `state_eq_LL_of_wireMeanSquareVoltage_eq`, `state_eq_HH_of_wireMeanSquareVoltage_eq`, `alice_recovers_bob_from_wireMeanSquareVoltage`, `bob_recovers_alice_from_wireMeanSquareVoltage`, `wireVoltage_wireCurrent_cov_eq_zero`, `wirePower_integral_eq_zero`, `wireVoltage_indep_wireCurrent`, `kljn_secure_states_wire_identDistrib`, `kljn_secure_states_trace_identDistrib` |
| §2.1, Eq. `(7)` (`Pw`, L134–141) | `wirePower`, `wirePower_eq_ratio`, `bilateral_true_state_power_eq`, `bilateral_distinct_states_power_eq_zero`, `bilateral_exact_attack_identifies_state_ae` |
| §2.1 & §3.2, 1-bit resolution (L142, L205–208) | `powerDirection`, `powerSign`, `wirePower_pos_prob_eq_half`, `wirePower_neg_prob_eq_half`, `wirePower_zero_prob_eq_zero`, `statePowerDirection_true_prob`, `statePowerDirection_false_prob`, `statePowerDirection_HL_indep_LH` |
| §2.2 & §3.3, Eq. `(8)` (`UA`, L146–162, L241–255) | `eveHypAliceVoltage`, `eveUnilateralAliceDecision`, `unilateral_true_hyp_matches`, `unilateral_stage1_alice_low_exact`, `unilateral_hyp1_residual_when_alice_high`, `unilateral_hyp2_residual_when_alice_low`, `unilateral_false_hyp_match_prob_zero`, `unilateral_stage1_identifies_alice_ae`, `unilateral_bob_unidentifiable_from_snapshot`, `eveRecoverParallelRes`, `eveRecoverBobRes`, `eveUnilateralBobRes`, `unilateral_stage2_exact_recovery`, `unilateral_full_attack_recovers_state_ae`, `sampleMeanSquare_expectation_eq`, `sampleMeanSquare_variance_eq`, `unilateral_stage2_threshold_error_le`, `unilateral_stage2_error_bound_tendsto_zero` |
| §3.1, Gaussian emulation & Eq. `(9)` (`Nyquist`, L173–196) | `demoCircuit`, `demoCircuit_nyquistTimeStep`, `demoCircuit_parallelResistances`, `ensembleAverage_hasLaw_gaussianReal`, `johnsonScale_hasLaw_gaussianReal`, `demo_ensemble_average_10` |
| §3.2, Eq. `(10)` (`probability`, L210–217) & Fig. 8 (`log_securecases`, `log_crack`, L226–237) | `bilateral_oneBit_singleStep_collision_prob`, `bilateral_oneBit_survival_prob_eq`, `bilateral_oneBit_survival_prob_toReal`, `bilateral_oneBit_crack_prob_eq`, `bilateral_oneBit_crack_prob_toReal`, `pmf_iid_bitstrings_collision_prob`, `pmf_iid_bitstrings_crack_prob`, `uniformList_collision_prob`, `bilateral_oneBit_survival_tendsto_zero`, `bilateral_oneBit_crack_tendsto_one` |
| §3.2, Eq. `(11)` (`poft`, L218–224) | `quantizedSurvivalProb`, `quantizedSurvivalProb_at_sample`, `quantizedSurvivalProb_bounds`, `demoCircuit_survival_exponent` |
| Concrete intended-domain non-vacuity (`100 ms`, `demoCircuit`) | `canonicalNoise_isKLJNNoiseProcess`, `demo_snapshot_inhabited`, `demo_100ms_kljn_process` |

## Upstream Libraries Reused

- **Mathlib**: `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.HasLaw`,
  `ProbabilityTheory.HasGaussianLaw`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.iIndepFun`,
  `ProbabilityTheory.variance`, `ProbabilityTheory.covariance`, `MeasureTheory.Measure.pi`,
  `MeasureTheory.Measure.prod`, and Chebyshev's inequality (`meas_ge_le_variance_div_sq`).
- **TauCeti**: `TauCeti.Probability.integral_sq_gaussianReal` and
  `TauCeti.Probability.integral_sub_pow_four_gaussianReal`
  (`TauCeti.Probability.Distributions.Gaussian.Moments`).
- **Cslib**: `Cslib.Crypto.Protocols.PerfectSecrecy.otp`,
  `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`, and
  `Cslib.Probability.PMF.uniformOfFintype`.
- **CslibFrontier**: `Cslib.Crypto.Cipher`, `Cslib.Crypto.Cipher.ofPure`,
  `Cslib.Crypto.Cipher.ofPure_correct`, `Cslib.Crypto.Cipher.otpCipher`,
  `Cslib.Crypto.Cipher.otpCipher_correct`, `Cslib.Crypto.Cipher.advantage_oneTimeExperiment_otpCipher`,
  `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.map_not_true`, and
  `Cslib.BitString.uniformList`.

## Formalization Notes

- **Manuscript version scope**: This formalization targets `arXiv:2112.09052v1` (`main.tex`),
  titled *"Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise Secure Key
  Exchange"* by Christiana Chamon, Shahriar Ferdous, and Laszlo B. Kish, and covers 100% of the
  analytical mathematics in that manuscript. It does not cover the later single-author dissertation
  expansion (*"Random Number Generator, Zero-Crossing, and Nonlinearity Attacks against the
  Kirchhoff-Law-Johnson-Noise (KLJN) Secure Key Exchange Protocol"* by Christiana Chamon)
  associated with the latest `arXiv:2112.09052` metadata record.
- **Independent binary sequences in Eq. `(10)`**: In Section 3.2 (`main.tex`, L210–224), the exact
  `1 / 2^n` collision law holds for any two independent uniform binary sequences and in particular
  for the two secure KLJN configurations `HL` and `LH`, whose 1-bit power-flow sequences depend on
  disjoint pairs of independent thermal noise generators (`(U_{H,A}, U_{L,B})` vs.
  `(U_{L,A}, U_{H,B})`). Both the Gaussian KLJN process law and the discrete `CslibFrontier`
  bitstring formulations are proved unconditionally.
- **Concrete 100 ms witness scope**: `demo_100ms_kljn_process` witnesses the canonical `100 ms`
  (`n = 100`) Gaussian process on `demoCircuit` together with ideal passive indistinguishability,
  the `1 / 2^100` 1-bit bilateral survival law, and Stage-1 unilateral identification; full-precision
  bilateral identification is established in `bilateral_exact_attack_identifies_state_ae`.
