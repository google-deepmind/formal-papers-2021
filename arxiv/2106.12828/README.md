# Orthogonal Time Frequency Space Modulation: A Discrete Zak Transform Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2106.12828v1`, deriving the Discrete Zak Transform (DZT) calculus, pulse-shaping OFDM overlay equivalence, CP-OTFS delay-Doppler input-output relations over time-frequency dispersive channels, proper complex Gaussian noise invariance, and delay-Doppler spreading properties under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below apply to the compiled LaTeX source of Franz Lampel, Alex Alvarado, and Frans M. J. Willems, *"Orthogonal Time Frequency Space Modulation: A Discrete Zak Transform Approach"*, `arXiv:2106.12828v1`. Each item preserves the paper's standing assumptions, records the corrected formula proved under standard Lean axioms, and ships a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2106_12828/ErrataCounterexamples.lean).

### 1. Inverse DZT–DFT Formula and Appendices A–C

1. **Missing `j` in Eq. (16) (`DZT.tex:109`)**:
   - *Compiled text*: prints $X[k] = \frac{1}{\sqrt{L}} \sum_{n=0}^{L-1} Z_x[n,k]\,e^{-2\pi \frac{k}{KL} n}$, omitting the imaginary unit $j$ in the exponential.
   - *Corrected form*: $X[k] = \frac{1}{\sqrt{L}} \sum_{n=0}^{L-1} Z_x^{(L,K)}[n,k]\,e^{-j2\pi \frac{k}{KL} n}$ (`dft_eq_sum_dzt` in `ZakRelations.lean`).
   - *Counterexample*: `erratum_idzt_freq_no_I_ne` (`L = 2, K = 1`, `x[n] = n mod 2`, `k = 1`).

2. **Missing `2\pi` in Appendix B, Eqs. (77)–(79) (`Appendices/appendix_inv_DZT.tex:3, 7, 11`)**:
   - *Compiled text*: lines 3, 7, and 11 print $e^{-j \frac{k}{KL}(n+lL)}$, $e^{-j \frac{k-k'}{K}l} e^{-j \frac{k}{KL}n}$, and $e^{-j \frac{k}{KL}n}$ without the $2\pi$ factor (line 7 also writes $Z[n, k']$ without the subscript $x$).
   - *Corrected form*: include $2\pi$ in every Fourier exponential (`dft_eq_sum_dzt` in `ZakRelations.lean`).
   - *Counterexample*: `erratum_idzt_freq_no_two_pi_ne` (`L = 2, K = 1`, `x[n] = n mod 2`, `k = 1`).

3. **Denominator `KL` instead of `K` in Appendix A, Eq. (74) (`Appendices/appendix_DFT_Zak.tex:4`)**:
   - *Compiled text*: prints $\frac{k}{KL}l$ instead of $\frac{k}{K}l$ in $e^{j2\pi(\frac{k'}{KL}(n+lL) - \frac{k}{KL}l)}$ (lines 9 and 13 carry the right denominator $K$).
   - *Corrected form*: $e^{j2\pi(\frac{k'}{KL}(n+lL) - \frac{k}{K}l)}$ (`dzt_eq_sum_dft` in `ZakRelations.lean`).
   - *Counterexample*: `erratum_appendix_dft_zak_denom_ne` (`L = 2, K = 2, n = 0, k = 1`).

4. **Summation upper bound `L - 1` instead of `K - 1` in Appendix C, Eqs. (80)–(81) (`Appendices/appendix_prod.tex:3, 7`)**:
   - *Compiled text*: sums $l', l''$ from $0$ to $L - 1$ instead of $K - 1$.
   - *Corrected form*: $0 \le l', l'' \le K - 1$, matching the DZT sum range (`sum_dzt_mul_conj_exp_eq_seqInner` in `ZakProduct.lean`).
   - *Counterexample*: `erratum_appendix_prod_range_ne` (`L = 1, K = 2`).

### 2. Discrete Zak Transform Examples and Shift Property (`DZT.tex`)

5. **Swapped `(L, K) = (4, 6)` delay spacing in Example 2, Eqs. (21) and (23) (`DZT.tex:154, 157, 165`)**:
   - *Compiled text*: for $Z_x^{(4,6)}[n,k] = \delta[n]\delta[k]$ (where $L = 4, K = 6$, matching Fig. 5), lines 154 and 165 write $\delta[n - 6l]$ and $\delta[n - 3 - 6l]$, and line 157 states `spacing L = 6`.
   - *Corrected form*: periodized spacing $L = 4$, giving $x[n] = \frac{1}{\sqrt{6}} \sum_{l=0}^{5} \delta_{24}[n - 4l]$ and $y[n] = \frac{1}{\sqrt{6}} \sum_{l=0}^{5} \delta_{24}[n - 3 - 4l] e^{j2\pi \frac{5}{6} l}$ (`zakBasis`, `zakBasis_eval_shift`, `dzt_zakBasis` in `ZakBasis.lean`).
   - *Counterexample*: `erratum_ex_idzt_swap_counterexample` (`(L, K) = (4, 6)` at `(n, k) = (2, 0)`).

6. **Missing periodization and sign flip in the Zak basis `v_{n,k}` in Example 2, Eq. (24) (`DZT.tex:172`)**:
   - *Compiled text*: defines $v_{n,k}[n'] = \frac{1}{\sqrt{K}} \sum_{l=0}^{K-1} \delta[n' - n + lL]\, e^{j2\pi \frac{k}{K} l}$ with unperiodized Kronecker deltas and $+lL$.
   - *Corrected form*: $KL$-periodized deltas with $-lL$ shift, $v_{n,k}[n'] = \frac{1}{\sqrt{K}} \sum_{l=0}^{K-1} \delta_{KL}[n' - n - lL]\, e^{j2\pi \frac{k}{K} l}$ (`zakBasis`, `dzt_zakBasis`, `seqInner_zakBasis` in `ZakBasis.lean`).
   - *Counterexample*: `erratum_zakBasis_sign_and_period_counterexample` (`L = 1, K = 3, n = 0, k = 1`).

7. **Shift multiple `m` instead of `l` in Eq. (28) (`DZT.tex:211`)**:
   - *Compiled text*: for $m = lL$, prints $Z_y[n,k] = e^{-j2\pi \frac{k}{K} m} Z_x[n,k]$.
   - *Corrected form*: $Z_y[n,k] = e^{-j2\pi \frac{k}{K} l} Z_x[n,k]$ (`dzt_shift_mul_left` in `ZakRelations.lean`).
   - *Counterexample*: `erratum_shiftL_counterexample` (`L = 2, K = 3, l = 1, m = 2`).

### 3. OFDM Overlay (`overlay.tex`)

8. **Extra outer sum and `k/L` exponent in Eq. (39) (`overlay.tex:53`)**:
   - *Compiled text*: prints $s[n + mL] = \frac{1}{\sqrt{L}} \sum_{m=0}^{K-1} \sum_{l=0}^{L-1} a_{m,l}\, e^{j2\pi \frac{k}{L} n}$, summing over the LHS index $m$ and using $k$ for $l$ in the exponent.
   - *Corrected form*: $s[n + mL] = \frac{1}{\sqrt{L}} \sum_{l=0}^{L-1} a_{m,l}\, e^{j2\pi \frac{l}{L} n}$ for $0 \le n < L$, $0 \le m < K$ (`ofdmMod_rectPulse_eq_idft` in `OfdmOverlay.lean`).
   - *Counterexample*: `erratum_ofdm_rect_extra_sum_counterexample` (`L = 2, K = 2`).

9. **Missing `j` in Eq. (44) (`overlay.tex:74`)**:
   - *Compiled text*: prints $e^{-2\pi \frac{n'-n}{L} l}$ and $e^{2\pi \frac{k}{K} m}$ without $j$.
   - *Corrected form*: include $j$ in both exponentials (`ofdmMod_isfft_eq` in `OfdmOverlay.lean`).
   - *Counterexample*: `erratum_ofdm_dzt_no_I_counterexample` (`L = 2, K = 1`, `Z[0,0] = 1`, `n = 1`).

10. **Missing modular reduction `(n)_L, (k)_K` in Eqs. (46) and (48) (`overlay.tex:79, 83, 93`)**:
    - *Compiled text*: writes $Z_x[n, k]$ unreduced for general $(n, k) \in \mathbb{Z}^2$ in `overlay.tex:79`, Eq. (46) (`overlay.tex:83`), and Eq. (48) (`overlay.tex:93`).
    - *Corrected form*: $Z_s[n,k] = \sqrt{KL}\, Z_x[(n)_L, (k)_K]\, Z_g[n,k]$ and output $KL\, Z_x[(n)_L, (k)_K]\, Z_g[n,k]\, Z_\gamma^{\ast}[n,k]$, valid on all $(n,k) \in \mathbb{Z}^2$ (`dzt_ofdmMod_isfft`, `sfft_ofdmDemod_ofdmMod_isfft` in `OfdmOverlay.lean`).
    - *Counterexample*: `erratum_zs_outside_rect_counterexample` (`L = 2, K = 2`, `(n, k) = (2, 1)`).

### 4. Matched Filter and Cyclic Prefix (`OTFS.tex`)

11. **Upper summation limit `N + L_CP` in matched-filter approximation, Eq. (57) (`OTFS.tex:65`)**:
    - *Compiled text*: writes $\sum_{n=0}^{N+L_{\mathrm{CP}}}$ instead of $\sum_{n=0}^{N+L_{\mathrm{CP}}-1}$ (contradicting lines 12, 48, and 70).
    - *Corrected form*: upper summation limit $N + L_{\mathrm{CP}} - 1$ (`sampledApproxMF_eq_sampledLinearConv` in `OtfsChannel.lean`).
    - *Counterexample*: `erratum_mf_upper_limit_counterexample` (`N = 1, L_CP = 0`).

12. **Integer-delay CP equivalence requires integer Doppler on wrap-around indices (`OTFS.tex:114`)**:
    - *Compiled text*: states that if $\tau_p = n_p T$ with $n_p \in \mathbb{N}$ (and $n_p \le L_{\mathrm{CP}}$ per line 38), then Eq. (63) is exact for $0 \le m \le KL - 1$.
    - *Corrected form*: exact equality on $0 \le m < n_p$ requires integer Doppler $k_p \in \mathbb{Z}$ (`pathLinearConv_kroneckerDelta_eq_pathCircularConv` in `OtfsChannel.lean`); fractional $k_p$ introduces the wrap-around factor $e^{j2\pi k_p}$ (`pathCircularConv_kroneckerDelta_eq_exp_mul_pathLinearConv`), while non-wrap-around indices $n_p \le m < KL$ agree for arbitrary $k_p \in \mathbb{R}$ (`pathLinearConv_kroneckerDelta_eq_pathCircularConv_of_ge`, and `pathLinearConv_eq_of_support_le_Lcp` on $L_{\mathrm{CP}} \le m < KL$).
    - *Counterexample*: `erratum_cp_fractional_doppler_counterexample` (`L = 2, K = 2, L_CP = 1, n_p = 1, k_p = 1/2, m = 0`).

### 5. Delay-Doppler Spreading (`DD.tex`)

13. **Missing `j` in Section 5.1 Doppler DZT, Eq. (67) (`DD.tex:14`)**:
    - *Compiled text*: writes $e^{2\pi \frac{k_p}{KL}(n+lL)} e^{-2\pi \frac{k}{K} l}$ without $j$.
    - *Corrected form*: include $j$ in both exponents (`dzt_ddModSeq_eq_dirichletKernel` in `DelayDopplerSpread.lean`).
    - *Counterexample*: `erratum_dd_doppler_no_I_counterexample` (`L = 1, K = 2, k_p = 1, n = 0, k = 0`).

14. **Missing `1/\sqrt{K}` factor in integer-delay DZT magnitude (`DD.tex:30`)**:
    - *Compiled text*: states that for $\tau_p = n_p T$, $|Z_{h_p}[n,k]|$ reduces to $\delta[n - n_p]$, omitting $\frac{1}{\sqrt{K}}$ (whereas line 50 prints $Z_{h_p}[n,k] = \frac{1}{\sqrt{K}}\delta[n - n_p]$).
    - *Corrected form*: $|Z_{h_p}[n,k]| = \frac{1}{\sqrt{K}} \delta[n - n_p]$ on $0 \le n, n_p < L$ (`dzt_intDelay_eq` in `DelayDopplerSpread.lean`).
    - *Counterexample*: `erratum_int_delay_norm_counterexample` (`L = 1, K = 2, n_p = 0, n = 0, k = 0`).

15. **Phase index `n_p` instead of `n - n_p` in Example 6, Eq. (71) (`DD.tex:52`)**:
    - *Compiled text*: prints $Z_y[n,k] = \sum_{p=0}^{P-1} \alpha_p e^{j2\pi \frac{k_p}{N} n_p} Z_x[n - n_p, k - k_p]$.
    - *Corrected form*: $Z_y[n,k] = \sum_{p=0}^{P-1} \alpha_p e^{j2\pi \frac{k_p}{N}(n - n_p)} Z_x[n - n_p, k - k_p]$ (`ex_integer_shift`, `ex_integer_shift_piecewise` in `DelayDopplerSpread.lean`).
    - *Counterexample*: `erratum_integer_shift_phase_counterexample` (`L = 2, K = 2, P = 1, n_p = 1, k_p = 1, n = 0, k = 1`).

## Source & Attribution

- **Title**: *Orthogonal Time Frequency Space Modulation: A Discrete Zak Transform Approach*
- **Author(s)**: Franz Lampel, Alex Alvarado, Frans M. J. Willems
- **Copyright**: Copyright © 2021 Franz Lampel, Alex Alvarado, Frans M. J. Willems (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12828 (`arXiv:2106.12828v1`); DOI: https://doi.org/10.3390/e24121704; arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Standard Lean axioms only**: Every declaration across all 8 modules compiles under `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s and zero external axioms.
- **Canonical carriers**: Reuses `Mathlib.Analysis.Fourier.ZMod`, `PaperLib.Analysis.Fourier.CyclicPlancherel`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`, `Mathlib.MeasureTheory.Integral.Bochner.Basic`, and `TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine` (`properComplexGaussianMeasure`).
- **Continuous-time & noise modeling**: Section 4's narrow-Doppler matched-filter approximation (Eq. (55)) is formalized via an explicit quantitative upper bound (`norm_ambiguity_sub_approx_le`) and asymptotic limit (`tendsto_ambiguity_sub_approx`) on the ambiguity integral residual. Matched-filtered discrete noise statistics `w ~ CN(0, N_0 I)` and unitary preservation under the DZT matrix are formalized via `TauCeti.Probability.properComplexGaussianMeasure` (`noise_dzt_properComplexGaussian`). Figures and out-of-scope iterative message-passing detectors are represented through their underlying analytical formulas, support/phase theorems, and TDL-E resolution comparisons.
- **Statement discrepancies**: Literal source typos and missing side conditions in `arXiv:2106.12828v1` are documented with compiling counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2106_12828/Defs.lean) | Sec. 2.1–2.2 (Eqs. (1)–(19)) | `dzt`, `downsample`, `dft`, `idft`, `idzt_time`, `dzt_quasiPeriodic_left`, `dft_eq_unitaryDFT`, `circConv_eq_cyclicConv` |
| [ZakRelations.lean](Papers/arxiv_2106_12828/ZakRelations.lean) | Sec. 2.1, 2.3; App. A, B, D | `dzt_of_support_lt`, `dzt_eq_sum_dft`, `dzt_eq_exp_mul_dzt_dft`, `dft_eq_sum_dzt`, `dzt_shift_mul_left`, `dzt_mul`, `exShift_piecewise` |
| [ZakBasis.lean](Papers/arxiv_2106_12828/ZakBasis.lean) | Sec. 2.2 (Example 2, Eqs. (20)–(24)) | `zakBasis`, `zakBasis_periodic`, `dzt_zakBasis`, `seqInner_zakBasis`, `eq_sum_dzt_mul_zakBasis` |
| [ZakProduct.lean](Papers/arxiv_2106_12828/ZakProduct.lean) | Sec. 2.2–2.3; App. C, E | `sum_dzt_mul_conj_exp_eq_seqInner`, `dzt_mul_conj_eq_sum_seqInner`, `dzt_circConv` |
| [OfdmOverlay.lean](Papers/arxiv_2106_12828/OfdmOverlay.lean) | Sec. 3 (`overlay.tex`) | `isfft`, `sfft`, `ofdmMod`, `ofdmDemod`, `IsBiorthogonalPulses`, `rectPulse`, `ofdmMod_rectPulse_eq_idzt`, `dzt_ofdmMod_isfft`, `isBiorthogonalPulses_iff_dzt_mul_conj`, `exNonrectPulse`, `exNonrectDual` |
| [OtfsChannel.lean](Papers/arxiv_2106_12828/OtfsChannel.lean) | Sec. 4 (`OTFS.tex`) | `otfsTransmitSignal`, `tfDispersiveChannel`, `scatterChannel`, `matchedFilter`, `norm_ambiguity_sub_approx_le`, `tendsto_ambiguity_sub_approx`, `raisedCosine`, `pathLinearConv`, `pathCircularConv`, `pathLinearConv_kroneckerDelta_eq_pathCircularConv`, `dzt_ddRxSignal`, `noise_dzt_properComplexGaussian` |
| [DelayDopplerSpread.lean](Papers/arxiv_2106_12828/DelayDopplerSpread.lean) | Sec. 5 (`DD.tex`) | `dirichletKernel`, `dzt_ddModSeq_eq_dirichletKernel`, `dzt_norm_indep_of_support_Ico`, `exDelaySpread_phase`, `ex_integer_shift`, `ex_integer_shift_piecewise`, `dzt_pathCircularConv_eq_twoStage`, `exFracDelayDoppler_point_source`, `tdlE_nuMax_lt_dopplerResolution` |
| [ErrataCounterexamples.lean](Papers/arxiv_2106_12828/ErrataCounterexamples.lean) | `## Formalization Notes` & joint check | 15 compiling formalization notes disproofs (`erratum_*`), `joint_otfs_system_nonvacuous` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2106_12828
lake exe axioms --module Papers.arxiv_2106_12828
```
