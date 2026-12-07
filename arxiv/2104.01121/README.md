# Irregular Gabor Frames of Cauchy Kernels (`arXiv:2104.01121`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Source**: Yurii Belov, Aleksei Kulikov, Yurii Lyubarskii, *Irregular Gabor frames of Cauchy kernels*, `arXiv:2104.01121v2` (`main.tex`).

### 1. Constant Cauchy Integral Prefactor $2\pi i$ in `` (`main.tex`, lines 231–241)

- **Location in source**: Displayed calculation `` (`main.tex`, lines 231–241), evaluating
  $$\langle \phi_{\lambda, n}, \bar{f}_k \rangle = \int_{-\infty}^{\infty} \frac{h_k(t) e^{-2i\pi(\mu_n - \mu_k)t}}{t - (\lambda + iw)}\,dt$$
  for $\Re w > 0$ and $k \ge n$.
- **Observation**: By Cauchy's integral formula in the upper half-plane ($\Im(\lambda + iw) = \Re w > 0$), the residue evaluation of the integral carries the constant prefactor $2\pi i$:
  $$\int_{-\infty}^{\infty} \frac{h_k(t) e^{-2i\pi(\mu_n - \mu_k)t}}{t - (\lambda + iw)}\,dt = 2\pi i\, e^{-2i\pi \mu_n \lambda} h_k(\lambda + iw) e^{2i\pi \mu_k \lambda} e^{2\pi w(\mu_n - \mu_k)},$$
  whereas the displayed right-hand side of `` omits the constant factor $2\pi i$.
- **Counterexample**: `Papers.arxiv_2104_01121.errata_label9_missing_two_pi_I_counterexample` (`Papers/arxiv_2104_01121/Sufficiency.lean`) exhibits $M = \Lambda = \mathbb{Z}$ (`IsLocallyFiniteFreqSet M` with enumeration $\mu(n) = n$ and `IsPaleyWienerSamplingSet (maxGap M) Λ`), $w = 1$ ($\Re w > 0$), $\lambda = 1 \in \Lambda$, $n = 0 \le k = 1$, and a nonzero $f \in L^2(\mathbb{R}, \mathbb{C})$ supported in frequency on $[\mu_1, \mu_2] = [1, 2]$ for which the integral in `` is integrable, equals $2\pi i$ times $e^{-2i\pi \mu_n \lambda} h_k(\lambda + iw) e^{2i\pi \mu_k \lambda} e^{2\pi w(\mu_n - \mu_k)}$, and differs strictly both in complex value and in modulus from the unscaled right-hand side.
- **Impact and repaired declarations**: Because $|2\pi i| = 2\pi > 0$ is a nonzero constant independent of $\lambda$, $n$, $k$, and $f$, the omission rescales every frame coefficient $c_{\lambda, n}$ uniformly by $2\pi i$ and rescales the two-sided $\ell^2(\Lambda \times M)$ frame bounds uniformly by $(2\pi)^2 = 4\pi^2$. The Main Theorem and proof structure remain completely valid. In the Lean 4 formalization, the exact $2\pi i$ prefactor is retained in `Papers.arxiv_2104_01121.inner_conjCauchyGaborAtomLp_eq_integral` (`Papers/arxiv_2104_01121/CauchyKernel.lean`) and carried explicitly into `Papers.arxiv_2104_01121.isCauchyGaborFrameWith_of_locallyFinite_and_sampling` and `Papers.arxiv_2104_01121.isCauchyGaborFrame_of_locallyFinite_and_sampling` (`Papers/arxiv_2104_01121/Sufficiency.lean`), as well as `Papers/arxiv_2104_01121/Necessity.lean`.

## Source & Attribution

- **Title**: *Irregular Gabor frames of Cauchy kernels*
- **Author(s)**: Yurii Belov, Aleksei Kulikov, Yurii Lyubarskii
- **Copyright**: Copyright © 2022 Yurii Belov, Aleksei Kulikov, Yurii Lyubarskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01121 (`arXiv:2104.01121`); DOI: https://doi.org/10.1016/j.acha.2021.11.001; Applied and Computational Harmonic Analysis (Rank #167)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Yurii Belov, Aleksei Kulikov, and Yurii Lyubarskii, *Irregular Gabor frames of Cauchy kernels* (`main.tex`, `arXiv:2104.01121v2`).

For a parameter $w \in \mathbb{C}$ with $\Re w \neq 0$, consider the Cauchy kernel window $g(t) = (t - i w)^{-1} \in L^2(\mathbb{R})$ and, for subsets $\Lambda, M \subset \mathbb{R}$, the irregular Gabor system

$$\mathcal{G}(\Lambda, M) = \left\{\frac{e^{-2\pi i \mu t}}{t - \lambda - i w} : \lambda \in \Lambda,\ \mu \in M\right\} \subset L^2(\mathbb{R}).$$

The main theorem characterizes when $\mathcal{G}(\Lambda, M)$ is a frame in $L^2(\mathbb{R})$:

> **Main Theorem (`main_theorem`).** Let $M, \Lambda \subset \mathbb{R}$ and $w \in \mathbb{C}$ with $\Re w \neq 0$. Then $\mathcal{G}(\Lambda, M)$ is a frame in $L^2(\mathbb{R})$ if and only if $M$ is a locally finite frequency set with maximal gap $\beta(M) = \sup_n (\mu_{n+1} - \mu_n) < \infty$ and $\Lambda$ is a sampling set for the Paley–Wiener space $PW_{[0, \beta(M)]}$.

All declarations live in `namespace Papers.arxiv_2104_01121` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2104_01121.lean`](Papers/arxiv_2104_01121/): Root module re-exporting all submodules below.
- [`CauchyKernel.lean`](Papers/arxiv_2104_01121/CauchyKernel.lean): Cauchy kernel window `cauchyKernelFun` / `cauchyKernelLp` (``), sharpness `not_memLp_cauchyKernelFun_of_re_eq_zero`, irregular Gabor atoms `cauchyGaborAtomLp` and system `cauchyGaborSystemLp` (``), frame predicates `IsCauchyGaborFrameWith` / `IsCauchyGaborFrame`, conjugation duality `isCauchyGaborFrameWith_iff_conj` (``), half-plane reflection symmetry `isCauchyGaborFrameWith_neg_iff`, and exact Plancherel inner products `inner_conjCauchyGaborAtomLp_eq_integral` and `inner_conjCauchyGaborAtomLp_self_of_le` (``).
- [`LocallyFiniteSet.lean`](Papers/arxiv_2104_01121/LocallyFiniteSet.lean): Locally finite frequency sets `IsLocallyFiniteFreqSet` (``, ``), maximal gap `maxGap`, intrinsic relative-density and uniform unit-interval counting characterization `isLocallyFiniteFreqSet_iff_relDense_and_unitCount`, concrete lattice and perturbed-lattice witnesses, orthogonal Paley–Wiener frequency decomposition `hasSum_norm_paleyWienerProj_Icc_sq` and `hasSum_paleyWienerProj_Icc` (``, ``), and the invertible upper-triangular exponential band operator `cauchyBandMatrixEquiv` (``, ``).
- [`PaleyWienerIcc.lean`](Papers/arxiv_2104_01121/PaleyWienerIcc.lean): Paley–Wiener space `PaleyWienerIcc` (``), entire Fourier–Laplace extension `evalEntire`, reproducing kernel Hilbert space instance `instRKHSPaleyWienerIcc`, modulation-shift equivalence `modulateShiftEquiv`, vertical-shift equivalence `verticalShift` (`z ↦ z + i w`) with two-sided $L^2$ bounds, and reflection-modulation equivalence `reflectModEquiv`.
- [`PaleyWienerSampling.lean`](Papers/arxiv_2104_01121/PaleyWienerSampling.lean): Sampling sets `IsPaleyWienerSamplingSetWith` and `IsPaleyWienerSamplingSet` (``), reproducing-kernel sampling bridge `isPaleyWienerSamplingSetWith_iff_rkhsIsSamplingSet`, bandwidth monotonicity `IsPaleyWienerSamplingSetWith.mono_bandwidth`, negation invariance `isPaleyWienerSamplingSetWith_neg_iff`, two-sided vertical-shift invariance `IsPaleyWienerSamplingSetWith.verticalShift` and `IsPaleyWienerSamplingSetWith.of_verticalShift`, and inner bandwidth exhaustion `isPaleyWienerSamplingSetWith_of_forall_Ioo`.
- [`PaleyWienerSamplingWitnesses.lean`](Papers/arxiv_2104_01121/PaleyWienerSamplingWitnesses.lean): Parseval–Plancherel sampling on shifted uniform lattices `hasSum_sq_eval_add_div_int` and `isPaleyWienerSamplingSetWith_inv_mul_int`, non-sampling of $\mathbb{Z}$ for $PW_{[0, 3/2]}$ (`not_isPaleyWienerSamplingSet_range_int_three_halves`), and sampling of $(\frac{1}{2}\mathbb{Z}) \setminus \{0, \frac{1}{2}\}$ for $PW_{[0, 1]}$ (`isPaleyWienerSamplingSetWith_halfInt_diff_zero_half`).
- [`Sufficiency.lean`](Papers/arxiv_2104_01121/Sufficiency.lean): Proof of `1) => 2)` (`isCauchyGaborFrameWith_of_locallyFinite_and_sampling`, `isCauchyGaborFrame_of_locallyFinite_and_sampling`) via band decomposition, triangular Cauchy residue pairing, and `cauchyBandMatrixEquiv`, together with the prefactor counterexample `errata_label9_missing_two_pi_I_counterexample` for `` (see `## Formalization Notes`).
- [`Necessity.lean`](Papers/arxiv_2104_01121/Necessity.lean): Proof of `2) => 1)` (`locallyFinite_and_sampling_of_isCauchyGaborFrameWith`, `locallyFinite_and_sampling_of_isCauchyGaborFrame`) deriving uniform unit-interval counts, relative density, and uniform $PW_{[0, \mu_{n+1} - \mu_n]}$ sampling bounds from the frame inequality.
- [`MainTheorem.lean`](Papers/arxiv_2104_01121/MainTheorem.lean): Headline equivalence `isCauchyGaborFrame_iff_locallyFinite_and_sampling` / `main_theorem`, regular and irregular Gabor frame witnesses (`isCauchyGaborFrame_regular_lattice`, `isCauchyGaborFrame_irregular_sin_and_scaled_int`), and the Remark witness of essential $(\Lambda, M)$ non-symmetry (`cauchyGaborFrame_asymmetry_witness`).

## Source Correspondence (`arXiv:2104.01121v2`)

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2104_01121`) | Module |
|---|---|---|
| Cauchy kernel window (``) | `cauchyKernelFun`, `cauchyKernelLp`, `memLp_cauchyKernelFun` | `CauchyKernel.lean` |
| Irregular Gabor system $\mathcal{G}(\Lambda, M)$ (``) | `cauchyGaborAtomLp`, `cauchyGaborSystemLp`, `IsCauchyGaborFrame` | `CauchyKernel.lean` |
| Definition 1: $PW_{[0, \beta]}$ (``) | `PaleyWienerIcc`, `evalEntire`, `apply_eq_intervalIntegral_zero_beta` | `PaleyWienerIcc.lean` |
| Definition 2: Sampling set (``) | `IsPaleyWienerSamplingSetWith`, `IsPaleyWienerSamplingSet`, `isPaleyWienerSamplingSetWith_iff_rkhsIsSamplingSet` | `PaleyWienerSampling.lean` |
| Definition 3: Locally finite set (``, ``) | `IsLocallyFiniteFreqSet`, `maxGap` | `LocallyFiniteSet.lean` |
| Main Theorem (`1) => 2)`, ``–``) | `isCauchyGaborFrame_of_locallyFinite_and_sampling`, `errata_label9_missing_two_pi_I_counterexample` | `Sufficiency.lean` |
| Main Theorem (`2) => 1)`, lines 305–331) | `locallyFinite_and_sampling_of_isCauchyGaborFrame` | `Necessity.lean` |
| Main Theorem (`1) <=> 2)`, lines 198–202) | `isCauchyGaborFrame_iff_locallyFinite_and_sampling`, `main_theorem` | `MainTheorem.lean` |
| Remark: Non-symmetry in $(\Lambda, M)$ (lines 335–336) | `cauchyGaborFrame_asymmetry_witness` | `MainTheorem.lean` |
