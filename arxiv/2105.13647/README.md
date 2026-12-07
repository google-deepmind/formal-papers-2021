# Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave MIMO Systems

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2105.13647v5**: Sung Hyuck Hong, Jaeyong Park, Sung-Jin Kim, and Junil Choi, *"Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave MIMO Systems"* (`arXiv:2105.13647v5`, DOI: `10.1109/TWC.2022.3157880`).

## Source & Attribution

- **Title**: *Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave MIMO Systems*
- **Author(s)**: Sung Hyuck Hong, Jaeyong Park, Sung-Jin Kim, Junil Choi
- **Copyright**: Copyright © 2021 Sung Hyuck Hong, Jaeyong Park, Sung-Jin Kim, Junil Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13647 (`arXiv:2105.13647v5`); DOI: https://doi.org/10.1109/TWC.2022.3157880; arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: `Papers.arxiv_2105_13647`
- **Formalization notes**: None (`## Formalization Notes`).
- **Scope**: Formalizes all mathematical models, definitions, lemmas, propositions, algorithms, asymptotic optimality theorems, complexity bounds, and non-vacuity guarantees across Sections II–V and Appendix A of `arXiv:2105.13647v5` (narrowband MIMO in Sections II–III, broadband MIMO-OFDM in Section IV, Algorithm 1 & Algorithm 2 with Table I asymptotic complexity in Section V, and Lemma 1's proof in Appendix A). Section VI (*Simulation Results*, Figs. 2–8) consists of Monte Carlo numerical performance plots over 10,000 random channel realizations rather than mathematical theorems; the Figure 1 system architecture (`IRS_diagram.eps`) and Figure 5 asymptotic orthogonality mechanism are captured mathematically in Sections II–III.

## Module Overview

Root export module: `Papers/arxiv_2105_13647.lean`

| Module | Mathematical Content |
|:--- |:--- |
| `Defs.lean` | UPA steering vectors (`upaVec`, `upaResponse`), Dirichlet kernel bounds, spatial non-aliasing, Saleh–Valenzuela narrowband (`svChannel`) & OFDM (`ofdmChannel`) channels, IRS reflection matrix (`irsReflectionMatrix`, `proposedIrsMatrix`), operational & waterfilling spectral efficiency (`spectralEfficiency`, `maxSpectralEfficiency`, `waterfillingRate`) |
| `ChannelGram.lean` | Vector/Frobenius norm identities, off-diagonal Gram error bounds (`frobeniusNormSq_totalChannel_gram_sub_le`), probability-1 non-aliasing for continuous/independent AoA/AoD distributions, asymptotic UPA orthogonality |
| `IrsReflection.lean` | Appendix A & Section III.B: Rayleigh-quotient upper bound (`lemma1_norm_q_sq_le`), equality characterization (`lemma1_norm_q_sq_eq_iff`), IRS Gram eigenvector convergence (`proposition1_tendsto_norm_q_sq_sub_maxEigenvalue`) |
| `SvdReduction.lean` | Matrix SVD on Euclidean spaces (`exists_matrix_svd`), semi-unitary SVD truncation combiners/precoders, Frobenius/singular-value perturbation inequalities |
| `IrsDesign.lean` | IRS coupling matrix (`diffFreqF`, `diffFreqG`), off-index norm suppression (`tendsto_vecNormSq_qVec_off_zero`), target quadratic alignment, asymptotic Gram Frobenius convergence (`tendsto_frobeniusNormSq_totalChannel_gram_proposed`) |
| `IrsSpectrum.lean` | Leading-path eigenvector optimality (`proposition2_ir_eigenvector`, `proposition2_tr_eigenvector`), quadratic IRS channel scaling (`tendsto_frobeniusNormSq_adjustedTotalChannel_sub`), and random-gain max-product lower bound (`integral_max_sq_gain_prod_ge`) |
| `Waterfilling.lean` | Section III.A equivalence of `maxSpectralEfficiency` and `waterfillingRate`, monotonicity and uniform Lipschitz/continuity in singular values, optimal baseband SVD solution |
| `AnalogReduction.lean` | Proposition 3 upper bound (`proposition3_le`) and reduction of `(P4)` analog design to effective-channel SVD truncation (`proposition3_eq_svd_truncation`) |
| `MatrixPerturbation.lean` | Polar-like perturbation: extracting exact semi-unitary frames close to asymptotically orthogonal dictionaries (`exists_isSemiUnitary_frobenius_close_of_gram_close`) and asymptotic singular-value matching |
| `AsymptoticSpectrum.lean` | Active path gains (`activePathGains`), rank-`(nTR + 1)` limit channel (`adjustedChannelLimit`), convergence of every singular value and `maxSpectralEfficiency` of `H_tot⋆` |
| `AnalogDictionary.lean` | Candidate dictionaries `A_t = [A_t^TR, A_t^TI]` and `A_r = [A_r^TR, A_r^IR]`, column selection (`selectCols`), constant-modulus constraints, uniform semi-unitarity, and top-`k` score capture (`IsTopScoreSelection`) |
| `ActivePathNorms.lean` | Asymptotic column-norm convergence of `H_tot⋆ A_t` and `(H_tot⋆)ᴴ A_r`, proving top-norm column selectors capture the `rRF`/`tRF` dominant active paths |
| `EffectiveChannel.lean` | Effective channel `H_eff⋆ = (W_RF⋆)ᴴ H_tot⋆ F_RF⋆` spectrum & capacity convergence (`tendsto_maxSpectralEfficiency_effectiveChannel_of_captures`) to `maxSpectralEfficiency` of the ideal `Ns`-truncated active submatrix |
| `NarrowbandAnalog.lean` | Algorithm 1 analog combiner `W_RF⋆` (`alg1AnalogCombiner`) and precoder `F_RF⋆` (`alg1AnalogPrecoder`) with effective-channel optimality |
| `HybridStability.lean` | Loewner/trace stability bounds for `hybridSpectralEfficiency` under semi-unitary drift (`abs_hybridSpectralEfficiency_sub_spectralEfficiency_le`) |
| `NarrowbandBaseband.lean` | Algorithm 1 baseband combiner `W_BB⋆`, unscaled/scaled precoder `F_BB⋆ = γ⋆ F_hat_BB⋆`, exact power constraint `‖F_RF⋆ F_BB⋆‖_F^2 = P_TX`, `γ⋆ → 1`, and capacity convergence |
| `Algorithm1.lean` | End-to-end Algorithm 1 main theorem (`tendsto_algorithm1_narrowband`): simultaneous unit-modulus IRS, constant-modulus RF chains, positive-definite hybrid combiner, exact TX power, and asymptotic optimality |
| `OfdmChannel.lean` | Section IV.A–B broadband MIMO-OFDM channel `proposedOfdmTotalChannel`, per-subcarrier reduction, and common IRS optimality (`tendsto_frobeniusNormSq_ofdm_gram_eq`) |
| `OfdmAnalog.lean` | Section IV.C stacked multi-carrier array projections (`ofdmBlockTxArray`, `ofdmBlockRxArray`), `colFreq` block-selection scoring (`IsTopFreqSelection`), Algorithm 2 analog beamformers (`alg2AnalogCombiner`, `alg2AnalogPrecoder`), and pigeonhole active-path capture (`ofdm_freq_capture_of_all_subcarriers`) |
| `OfdmBeamformer.lean` | Section IV.D per-subcarrier baseband design (`alg2BasebandCombiner`, `alg2BasebandPrecoder`) and end-to-end Algorithm 2 main theorem (`tendsto_algorithm2_ofdm`) |
| `ComplexityAnalysis.lean` | Section V & Table I explicit operation counts (`irsDesignFlops`, `narrowbandHybridFlops`, `narrowbandProposedFlops`, `ofdmProposedFlops`, `table1BaselineNarrowbandFlops`, `table1BaselineOfdmFlops`), exact `Θ(...)` / `O(...)` bounds, and strict `o(...)` dominance over MO/GMD baselines when `M = o(min(N_t, N_r))` |
| `JointWitness.lean` | Concrete non-degenerate Pythagorean-angle MIMO witness (`witnessP_TR`, `witnessP_IR`, `witnessP_TI`, `joint_algorithm1_algorithm2_nonvacuous`) proving joint non-vacuity of Algorithm 1 and Algorithm 2 optimality with strict RF-chain truncation `rRF = tRF = 2 < 3` |

## Source Correspondence

| Paper Item (Section / Label) | Principal Lean Declaration(s) |
|:--- |:--- |
| Sec. II–III.A: UPA model, SV channel, `(P1)`–`(P3)`, waterfilling equivalence | `upaResponse`, `svChannel`, `totalChannel`, `maxSpectralEfficiency_eq_waterfilling` |
| Sec. III.B, Lemma 1 & App. A (`inequality_lemma1`) | `lemma1_norm_q_sq_le`, `lemma1_norm_q_sq_eq_of_eigenvector`, `lemma1_norm_q_sq_eq_iff` |
| Sec. III.B, Proposition 1 (`eq_proposition`) | `proposition1_tendsto_norm_q_sq_sub_maxEigenvalue` |
| Sec. III.B, Proposition 2 (`Proposition2_1st_eq`, `Proposition2_2nd_eq`) | `proposition2_ir_eigenvector`, `proposition2_tr_eigenvector`, `tendsto_frobeniusNormSq_adjustedTotalChannel_sub`, `integral_max_sq_gain_prod_ge` |
| Sec. III.C, Proposition 3 (`inequality_prop3`) & analog design `(P4)` | `proposition3_le`, `proposition3_eq_svd_truncation`, `tendsto_maxSpectralEfficiency_narrowband_analog` |
| Sec. III.D & Sec. V, Algorithm 1 (`alg1`) | `tendsto_algorithm1_narrowband` |
| Sec. IV & Sec. V, Broadband MIMO-OFDM & Algorithm 2 (`alg2`) | `proposedOfdmTotalChannel_eq_proposedTotalChannel`, `ofdm_freq_capture_of_all_subcarriers`, `tendsto_algorithm2_ofdm` |
| Sec. V & Table I (`section:DandCA`, `table1`) | `isTheta_irsDesignFlops`, `isTheta_narrowbandHybridFlops`, `isLittleO_narrowbandHybridFlops_irs`, `isTheta_narrowbandProposedFlops`, `isTheta_ofdmProposedFlops`, `isBigO_narrowbandProposedFlops_table1Baseline`, `isBigO_ofdmProposedFlops_table1Baseline`, `isLittleO_narrowbandProposedFlops_table1Baseline`, `isLittleO_ofdmProposedFlops_table1Baseline` |
| Joint non-vacuity sanity check | `joint_algorithm1_algorithm2_nonvacuous` |
