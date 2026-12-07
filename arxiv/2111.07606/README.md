# Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven Autoencoders

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nunzio A. Letizia and Andrea M. Tonello, *Discriminative Mutual Information
Estimation for the Design of Channel Capacity Driven Autoencoders*, `arXiv:2111.07606v1`.

## Formalization Notes

Two minor Case-1 typographical discrepancies occur in `Theory.tex`
(`arXiv:2111.07606v1`). Both are formalized with genuine counterexamples and adjusted formulations in
[`Errata.lean`](Papers/arxiv_2111_07606/Errata.lean), [`MineAndSmile.lean`](Papers/arxiv_2111_07606/MineAndSmile.lean), and
[`GammaDime.lean`](Papers/arxiv_2111_07606/GammaDime.lean).

### 1. SMILE density-ratio lower clipping sign (`Theory.tex:16`, `arXiv:2111.07606v1`)

- **Printed statement**: `Theory.tex:16` writes $\mathrm{clip}(e^{T(x)}, -e^{-\tau}, e^\tau)$,
  placing a minus sign on the lower threshold $-e^{-\tau}$.
- **Note**: For all $\tau, t \in \mathbb{R}$, $-e^{-\tau} < 0 < e^t$, so the
  negative lower bound is never active on exponentiated density ratios (`naiveSmileDensityClip_exp_inactive`),
  allowing ratios arbitrarily close to $0$ instead of confining them to $[e^{-\tau}, e^\tau]$
  (witnessed at $\tau = 0, t = -1$ in `naiveSmileDensityClip_counterexample`).
- **Formalization**: Clipping the log-critic $T$ to $[-\tau, \tau]$ via `smileClip` confines
  $e^{\mathrm{smileClip}(\tau, t)}$ to $[e^{-\tau}, e^\tau]$ for every $\tau \ge 0$
  (`smile_lower_bound_repair` in `Errata.lean`, `exp_smileClip_mem_Icc` and `ofReal_smileObj_le_klDiv`
  in `MineAndSmile.lean`).

### 2. Unshifted $T = \log D$ in the $f$-DIME KL reduction (`Theory.tex:104`, `arXiv:2111.07606v1`)

- **Printed statement**: Under the KL generator $f_1(u) = u \log u$ with Fenchel conjugate
  $f_1^*(t) = e^{t - 1}$, `Theory.tex:104` substitutes $T(\mathbf{x}, \mathbf{y}) = \log D(\mathbf{x}, \mathbf{y})$
  into the $f$-DIME objective $\mathcal{J}_f(T)$ to recover the d-DIME ($\alpha = 1$) lower bound.
- **Note**: Substituting the unshifted $T = \log D$ into `fDimeValue (scaledKlConj 1)`
  yields `dDimeBound 1 μ ν (fun x ↦ D x / Real.exp 1)` rather than `dDimeBound 1 μ ν D`
  (`fDime_kl_unshifted_identity`). In particular, at the constant discriminator $D \equiv 1$ it
  evaluates to $-e^{-1} \ne 0$ (`fDime_kl_unshifted_counterexample_const_one`), and at the strictly
  positive optimal discriminator $D^*$ on `bscQuarterBoolMeasure` it attains $I(\rho) - e^{-1} < I(\rho)$
  (`fDime_kl_unshifted_counterexample_bscQuarter`).
- **Formalization**: Using the shifted parameterization $T = \log D + 1$ (`Theory.tex:43` and
  `Appendix.tex:49`, `T = \log D + 1/\gamma`) recovers `dDimeBound 1 μ ν D` and
  `gammaDimeBound γ μ ν D` identically (`fDime_kl_shift_repair` in `Errata.lean` and
  `gammaDimeBound_eq_scaled_fDimeValue` in `GammaDime.lean`).

### Editorial Note

In `Theory.tex` (lines 123–152), the proof of Lemma 1 is wrapped in a `\begin{comment}` block and
placed in `Appendix.tex` (``), where it is compiled in full; both the
lemma and its complete Appendix derivation via Fenchel duality for the scaled Kullback–Leibler
generator $f_\gamma(u) = \frac{u}{\gamma} \log u$ are formalized verbatim in
[`GammaDime.lean`](Papers/arxiv_2111_07606/GammaDime.lean).

## Source & Attribution

- **Title**: *Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven Autoencoders*
- **Author(s)**: Nunzio A. Letizia, Andrea M. Tonello
- **Copyright**: Copyright © 2021 Nunzio A. Letizia, Andrea M. Tonello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.07606 (`arXiv:2111.07606v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, variational bound, generator correspondence, theorem,
proof, network/channel model, and analytic concavity property from the compiled source
(`arXiv:2111.07606v1`) is formalized and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Formalized**: joint-to-marginal density ratios and log-density-ratio mutual information
  representations; communication rates and the $\mathrm{AE}(6, 3)$ / $\mathrm{AE}(3, 9)$
  parameters; label-smoothed cross-entropy and conditional-entropy lower bounds; capacity-driven
  autoencoder loss and variational surrogate dominance; the encoder–channel–decoder Markov chain,
  constrained channel capacity (including complex AWGN capacity), softmax decoder, and 2-layer
  LeakyReLU + `Real.softplus` MLP networks; MINE, SMILE clipping and $\tau \to \infty$ limit,
  NWJ, $I_{\mathrm{NWJ}} \le I_{\mathrm{MINE}}$, and d-DIME; the $f$-DIME Fenchel duality
  framework and GAN / i-DIME value function; scaled KL generators, affine invariance, Lemma 1
  with its full Appendix derivation for $\gamma$-DIME, and Figure 1 (`pics/gammaDIME.pdf`)
  concavity/convexity regimes and slope flatness ordering; plus Case-1 counterexamples and repairs
  for two minor typographical discrepancies in `Theory.tex` (see `## Formalization Notes`).
- **Outside formal proof scope**: Section V empirical neural-network training curves (BLER and
  estimated mutual information plots over AWGN and Rayleigh fading channels).

## Module Overview

All paper-specific declarations live in `namespace Papers.arxiv_2111_07606` and are re-exported
from [`Papers/arxiv_2111_07606.lean`](Papers/arxiv_2111_07606/):

| Module | Compiled source coverage | Key declarations |
|:--- |:--- |:--- |
| [`Autoencoder.lean`](Papers/arxiv_2111_07606/Autoencoder.lean) | Section I (``), Section II (``), Section V rates (``) | `densityRatio`, `channelDensityRatio`, `toReal_mutualInfo_eq_integral_log_densityRatio`, `commRate`, `commRate_two_pow`, `commRate_ae_6_3`, `commRate_ae_3_9` |
| [`AutoencoderLoss.lean`](Papers/arxiv_2111_07606/AutoencoderLoss.lean) | Section II (``, Eqs. (2)–(4), ``) | `smoothedTargetDist`, `smoothedCrossEntropyLoss_eq_convex_comb`, `condEntropyReal_le_crossEntropyLoss`, `capacityDrivenLoss_le_surrogate_of_le`, `channelCapacity`, `mutualInfo_postProcessed_channel_le_channelCapacity` |
| [`NetworksAndChannel.lean`](Papers/arxiv_2111_07606/NetworksAndChannel.lean) | Section II Markov chain & softmax decoder, Eq. (25), Section V MLP (``) & AWGN capacity | `encoderChannelLaw_map_prod_id`, `channelMutualInfo_encoder_comap`, `mutualInfo_decoded_encoder_channel_le_channelCapacity`, `powerAdmissibleComplex`, `channelCapacity_complexAWGNKernel`, `softmaxDecoder`, `condEntropyReal_le_crossEntropyLoss_softmax`, `softplusDiscriminator`, `leakyReluLayer`, `twoLayerLeakyReluFeatures`, `mineMlpCritic`, `dimeMlpDisc`, `exists_softplus_mlp_ae_end_to_end_witness` |
| [`MineAndSmile.lean`](Papers/arxiv_2111_07606/MineAndSmile.lean) | Section III (``, Eq. (6) ``, line 16) | `mineObj`, `mineEstimator_le_toReal_mutualInfo`, `klDiv_eq_iSup_ofReal_mineObj`, `smileClip`, `smileClip_eq_self_iff`, `ofReal_smileObj_le_klDiv`, `tendsto_smileObj_atTop_mineObj` |
| [`Nwj.lean`](Papers/arxiv_2111_07606/Nwj.lean) | Section III (``, Eq. (7) ``, $I_{\mathrm{NWJ}} \le I_{\mathrm{MINE}}$) | `nwjObj`, `nwjEstimator_le_toReal_mutualInfo`, `nwjObj_le_mineObj`, `nwjObj_eq_mineObj_iff`, `nwjEstimator_le_mineEstimator`, `nwjObj_lt_mineObj_uniformBool` |
| [`DDime.lean`](Papers/arxiv_2111_07606/DDime.lean) | Section III (``, Eqs. (8)–(10) ``, ``, ``) | `dDimeValue`, `dDimeBound`, `dDimeOptDisc`, `nwjObj_log_add_one_eq_dDimeBound_one`, `dDimeBound_eq_nwjObj`, `klDiv_eq_iSup_ofReal_dDimeBound`, `dDimeBound_optDisc_eq_toReal_klDiv`, `dDimeValue_le_dDimeValue_optDisc`, `exists_fullSupport_bsc_variational_witness` |
| [`FDime.lean`](Papers/arxiv_2111_07606/FDime.lean) | Section IV (``, Eqs. (11)–(20), ``, ``) | `fenchelConjPos`, `fenchelConjPos_deriv_eq`, `fDimeValue`, `ofReal_fDimeValue_le_fDiv`, `fDiv_eq_iSup_ofReal_fDimeValue_of_deriv`, `fDimeEstimator_opt_eq_toReal_mutualInfo`, `ganGenerator`, `ganConj`, `ofReal_ganValue_le_fDiv` |
| [`GammaDime.lean`](Papers/arxiv_2111_07606/GammaDime.lean) | Section IV (Eqs. (21)–(24), ``), `Appendix.tex` (``, Eqs. (26)–(34)) | `scaledKlGen`, `fDiv_scaledKlGen_one`, `fDiv_add_linear`, `fDiv_ganGenerator_diagonalBoolMeasure_lt_klDiv`, `scaledKlConj`, `fenchelConjPos_scaledKlGen`, `gammaDimeValue`, `gammaDimeBound`, `gammaDimeOptDisc`, `gammaDimeBound_eq_scaled_fDimeValue`, `ofReal_gammaDimeBound_le_klDiv`, `gammaDimeBound_optDisc_eq_toReal_klDiv`, `klDiv_eq_iSup_ofReal_gammaDimeBound` |
| [`GammaDimeGeometry.lean`](Papers/arxiv_2111_07606/GammaDimeGeometry.lean) | Section IV Figure 1 (``, `pics/gammaDIME.pdf`) & binary benchmarks | `gammaDimeNormalized`, `gammaDimeNormalized_le_opt`, `gammaDimeNormalized_figure_peaks`, `second_deriv_gammaDimeNormalized_at_one`, `strictConcaveOn_gammaDimeNormalized_of_one_le`, `gammaDimeInflection`, `strictConcaveOn_gammaDimeNormalized_Ioo`, `strictConvexOn_gammaDimeNormalized_Ioi`, `abs_deriv_gammaDimeNormalized_lt`, `exists_positive_channel_gammaDime_witness` |
| [`Errata.lean`](Papers/arxiv_2111_07606/Errata.lean) | Case-1 formalization notes (`Theory.tex:16`, `Theory.tex:104`) | `naiveSmileDensityClip_counterexample`, `smile_lower_bound_repair`, `fDime_kl_unshifted_identity`, `fDime_kl_unshifted_counterexample_const_one`, `fDime_kl_unshifted_counterexample_bscQuarter`, `fDime_kl_shift_repair` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2111_07606'`
- `lake exe axioms --module 'Papers.arxiv_2111_07606'` (`propext`, `Classical.choice`, `Quot.sound`)
- Repository source-option, documentation, and statement checks
