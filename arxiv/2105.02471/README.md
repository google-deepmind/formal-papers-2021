# Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Subhroshekhar Ghosh, Meixia Lin, and Dongfang Sun,
*Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets*,
`arXiv:2105.02471v2` (*IEEE Transactions on Signal Processing*, Vol. 70, 2022,
DOI: `10.1109/TSP.2022.3153596`).

All mathematical declarations live inside `namespace Papers.arxiv_2105_02471` and are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero extra axioms. Section 6 (`levelset.tex:553–654`, numerical simulation experiments, Figures
1–4, and Table 1) contains empirical evaluation rather than mathematical theorems and is outside
the theorem inventory below.

## Formalization Notes

The notes below record minor notational discrepancies and grouping clarifications identified during
the Lean 4 formalization of Subhroshekhar Ghosh, Meixia Lin, and Dongfang Sun,
*Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets*, `arXiv:2105.02471v2`
(`levelset.tex`), together with kernel-checked counterexample and
disambiguation theorems on the paper's canonical mathematical carriers in
`Papers/arxiv_2105_02471/SourceErrata.lean`.

### 1. Rodrigues Exponent and Normalization in $\{H_k\}$ (`levelset.tex:239, 243`, `arXiv:2105.02471v2`)

- **Source statement**: In Section 2.1 (``, `levelset.tex:237–244`), the text
  writes:
  $$H_k(x) = \frac{(-1)^k}{2^{2k-1/4}\pi^k k!}e^{\frac{3}{2}\pi x^2}\frac{\mathrm{d}^k}{\mathrm{d}x^k}\left(e^{-2\pi x^2}\right),\quad k = 0, 1, \dots,$$
  and states that $\{H_k\}$ are polynomials orthonormal in $L^2(\mathbb{R})$ with respect to the
  Gaussian window $g(x) = 2^{1/4} e^{-\pi x^2}$, i.e.,
  $\int H_k(x) H_l(x) g(x)\,\mathrm{d}x = \delta_{kl}$.
- **Note**: Differentiating $e^{-2\pi x^2}$ $k$ times produces a polynomial multiple of
  $e^{-2\pi x^2}$, so multiplying by $e^{\frac{3}{2}\pi x^2}$ leaves a residual Gaussian factor
  $e^{-\frac{1}{2}\pi x^2}$ rather than a polynomial; moreover, at $k = l = 0$ the printed
  prefactor $2^{1/4}$ gives $\int_{\mathbb{R}} H_0(x)^2 g(x)\,\mathrm{d}x = 2^{1/4} \neq 1$.
  (Multiplying by $e^{2\pi x^2}$ and taking the square root of the denominator normalization yields
  polynomials orthonormal against $g^2(x) = \sqrt{2}\,e^{-2\pi x^2}$, whereas orthonormality
  against $g(x) = 2^{1/4} e^{-\pi x^2}$ corresponds to rescaling the argument by $\sqrt{2\pi}$ and
  normalizing by $2^{-1/8}/\sqrt{k!}$.)
- **Resolution in formalization**: `paperOrthogonalPoly` (`HermiteGabor.lean`) defines
  $H_k \in \mathbb{R}[X]$ via Mathlib's `Polynomial.hermite` so that
  `integral_paperOrthogonalPoly_mul_gaussianWindow` proves
  $\int_{\mathbb{R}} H_k(x) H_l(x) g(x)\,\mathrm{d}x = \delta_{kl}$ for all $k, l \in \mathbb{N}$.
- **Kernel-checked counterexample**: `rawHermitePolyZero` and `erratum_hermitePoly_k0_integral`
  (`SourceErrata.lean`) evaluate the unedited $k = 0$ expression against `gaussianWindow` and prove
  `(∫ x : ℝ, (rawHermitePolyZero x) ^ 2 * (gaussianWindow x).re) = (2 : ℝ) ^ (1 / 4 : ℝ)` and
  `≠ 1`.

### 2. Square-Root Normalization in `\eqref{eq: def_hk}` (`levelset.tex:247, 250`, `arXiv:2105.02471v2`)

- **Source statement**: In Section 2.1 (``, eq. `\eqref{eq: def_hk}`,
  `levelset.tex:247–252`), the Hermite functions are written as
  $$h_k(x) = \frac{(-1)^k}{2^{2k-1/2}\pi^k k!}e^{\pi x^2}\frac{\mathrm{d}^k}{\mathrm{d}x^k}\left(e^{-2\pi x^2}\right),$$
  followed by the statements that $\{h_k\}$ form an orthonormal basis of $L^2(\mathbb{R})$ and have
  Bargmann transform $B h_k(z) = \pi^{k/2} z^k / \sqrt{k!}$ (citing Gröchenig, Theorem 3.4.2).
- **Note**: The denominator in `\eqref{eq: def_hk}` omits the square root over
  $2^{2k-1/2}\pi^k k!$. Without the square root, at $k = 0$ the formula gives
  $h_0(x) = \sqrt{2}\,e^{-\pi x^2} = 2^{1/4} g(x)$ rather than $g(x) = 2^{1/4} e^{-\pi x^2}$, so
  $\|h_0\|_{L^2(\mathbb{R})}^2 = \sqrt{2} \neq 1$ and $B h_0(z) = 2^{1/4} \neq 1$.
- **Resolution in formalization**: `paperHermiteReal` (`HermiteGabor.lean`) includes `Real.sqrt` on
  $2^{2k-1/2}\pi^k k!$, so that `orthonormal_paperHermiteLp`, `paperHermiteBasis`,
  `bargmannTransform_paperHermiteLp`, and Proposition 2 (`stft_gaussianWindow_paperHermiteLp`) hold
  verbatim.
- **Kernel-checked counterexample**: `rawHermiteFunZero` and
  `erratum_hermiteFunction_k0_norm_sq` (`SourceErrata.lean`) prove that the unedited $k = 0$
  expression satisfies `(∫ x : ℝ, (rawHermiteFunZero x) ^ 2) = Real.sqrt 2` and `≠ 1`.

### 3. Prefactor $\sqrt{\pi}$ Between $\mathcal{F}[\xi](z)$ and $V_g \xi(u, v)$ (`levelset.tex:293–298, 323`, `arXiv:2105.02471v2`)

- **Source statement**: In Section 2.2 (``, `levelset.tex:293`), the prose preceding
  Proposition 3 (``) writes ${\cal F}[\xi](z) := V_g \xi(u, v)$ (citing
  Bardenet, Flamant, and Chainais, Propositions 2 and 3 (`\cite[Proposition 2 and Proposition 3]{Bar20}`)), while eq. `\eqref{eq: def_Fxi}` (`levelset.tex:298`)
  inside Proposition 3 writes
  $${\cal F}[\xi](z) = \sqrt{\pi} \exp\!\left(i\pi u v - \frac{\pi}{2}|z|^2\right) \sum_{k=0}^{\infty} \langle \xi, h_k \rangle \frac{\pi^{k/2} z^k}{\sqrt{k!}}.$$
- **Note**: In Section 2.1, Definition 1 (``, `levelset.tex:208`) defines
  $V_\phi f(u, v) = \langle f, M_v T_u \phi\rangle_{L^2}$ sesquilinearly (conjugating $M_v T_u\phi$),
  giving Proposition 2 (``, `levelset.tex:258`):
  $V_g h_k(u, v) = \exp(-\pi i u v - \frac{\pi}{2}|z|^2)\frac{\pi^{k/2}\overline{z}^k}{\sqrt{k!}}$.
  In Section 2.2 (`levelset.tex:280–283`), the distributional pairing
  $\langle f, M_v T_u \phi\rangle := f(M_v T_u \phi)$ is $\mathbb{C}$-bilinear without complex
  conjugation (sending $v \mapsto -v$ for real windows, `distStft_toTemperedDistribution_of_real`),
  which flips $(-\pi i u v, \overline{z}^k)$ to $(+\pi i u v, z^k)$
  (`distStft_gaussianWindow_paperHermite`), but still has unit $L^2$-norm window $\|M_v T_u g\|_2 = 1$
  and therefore unit variance $\mathbb{E}[|V_g \xi(u, v)|^2] = 1$. Including the $\sqrt{\pi}$
  prefactor in `\eqref{eq: def_Fxi}` gives ${\cal F}[\xi](u + iv) = \sqrt{\pi}\,V_g \xi(u, v)$ and
  matches Proposition 4 (``, `levelset.tex:315–325`), where
  $\sigma^2(z) = \pi$. In Sections 7.5–7.8 (`levelset.tex:885, 953`), the proofs bound the noise
  contribution $|V_g \xi(u, v)|$ in $y = \lambda h_k + \xi$ by $\sup_{z \in \mathbb{B}_L}
  |{\cal F}[\xi](z)|$, which remains valid for the unscaled distributional Gabor transform because
  $|V_g \xi(u, v)| = |{\cal F}[\xi](z)| / \sqrt{\pi} \le |{\cal F}[\xi](z)|$ (`1 < √π`).
- **Resolution in formalization**: `whiteNoiseGabor` (`WhiteNoiseField.lean`) is defined by
  `\eqref{eq: def_Fxi}` so that Propositions 3–5 and Theorem 1 hold with exact constants,
  `whiteNoiseGabor_eq_sqrt_pi_mul_distStft` proves
  ${\cal F}[\xi](u + iv) = \sqrt{\pi}\,V_g \xi(u, v)$, and `norm_distStft_le_whiteNoiseGaborSup`
  (`LevelSetGeometry.lean`) bridges to Theorems 2–5 on `distStft`.
- **Kernel-checked counterexample**: `erratum_distStft_vs_whiteNoiseGabor_variance`
  (`SourceErrata.lean`) proves under `whiteNoiseMeasure` that
  `∫ ξ, ‖distStft gaussianWindowSchwartz ξ 0 0‖ ^ 2 ∂whiteNoiseMeasure = 1` whereas
  `whiteNoiseVariance 0 = Real.pi ≠ 1`.

### 4. Ambient Space of Noisy Observations $y = \lambda h_k + \xi$ (`levelset.tex:395`, `arXiv:2105.02471v2`)

- **Source statement**: In Section 3.3, Theorem 2 (``,
  `levelset.tex:392–395`) considers $y = \lambda h_k + \xi$ where $\xi$ has distribution $\mu_1$,
  and writes: *"Then it can be seen that $y\in {\cal S}(\mathbb{R})$."*
- **Note**: In Section 2.2 (`levelset.tex:285–292`), the white noise measure $\mu_1$ is a
  Borel probability measure on the space of tempered distributions ${\cal S}'(\mathbb{R})$, under
  which the Hermite coordinates $(\langle \xi, h_n\rangle)_{n \ge 0}$ are i.i.d. standard normal
  random variables. Consequently $\sum_{n=0}^\infty \langle \xi, h_n\rangle^2 = \infty$ almost
  surely, so $\mu_1$-almost every $\xi$ (and hence $y = \lambda h_k + \xi$) lies in
  ${\cal S}'(\mathbb{R}) \setminus L^2(\mathbb{R})$ and not in ${\cal S}(\mathbb{R}) \subseteq
  L^2(\mathbb{R})$.
- **Resolution in formalization**: `noisyModeSignal` (`LevelSetGeometry.lean`) defines
  $y = \lambda h_k + \xi$ in ${\cal S}'(\mathbb{R}, \mathbb{C})$ via the canonical embedding of
  $h_k \in L^2(\mathbb{R}, \mathbb{C})$ into ${\cal S}'(\mathbb{R}, \mathbb{C})$.
- **Kernel-checked counterexample**: `erratum_whiteNoise_ae_not_in_range_L2` (`SourceErrata.lean`)
  proves that for every $\lambda \in \mathbb{R}$ and $k \in \mathbb{N}$, for
  `whiteNoiseMeasure`-almost every $\xi$, `noisyModeSignal lam k ξ` is not in the image of
  $L^2(\mathbb{R}, \mathbb{C})$ inside ${\cal S}'(\mathbb{R}, \mathbb{C})$.

### 5. Mode Index Range $1 \le k \le k_0$ vs. $k \in [0, k_0]$ (`levelset.tex:436, 481–485`, `arXiv:2105.02471v2`)

- **Source statement**: In Section 4.2.1 (``, `levelset.tex:436`),
  the alternative hypothesis $H_1$ is written with *"some integer $k \in [0, k_0]$"*.
- **Note**: Section 4.1 (``, `levelset.tex:424`) specifies the
  standing model assumption $1 \le k \le k_0$, the detection criterion immediately below at
  `levelset.tex:438` takes $\max_{1 \le k \le k_0} \mathbb{P}_k[\psi_{\theta(\delta)} = 0] \le
  \delta$, and the minimax peak quantity $\mathfrak{M}(l)$ in eq. `\eqref{eq:minimax}`
  (`levelset.tex:448`) minimizes over $1 \le k \le l$. Likewise, in Section 4.3 (`levelset.tex:481–485`),
  $\beta(k) < 1$ holds for $k \in \mathbb{N}_+$, whereas at $k = 0$ one has $C(0, r) = 1$ and
  $\beta(0) = 1$.
- **Resolution in formalization**: Theorems 3, 4, and 5 (`signalDetection_spectrogramTest`,
  `estimation_mode_index`, `estimation_signal_strength`) take `(hk₀ : 1 ≤ k₀)` and evaluate their
  finite extrema over `Finset.Icc 1 k₀` ($1 \le k \le k_0$), matching Section 4.1,
  `levelset.tex:438`, `levelset.tex:494`, and `levelset.tex:503`.
- **Kernel-checked counterexample**: `erratum_betaBound_zero_eq_one` (`SourceErrata.lean`) proves
  `(∀ r : ℝ, radialProfileRatio 0 r = 1) ∧ betaBound 0 = 1 ∧ ¬ betaBound 0 < 1`.

### 6. Grouping of $\exp(14K/\delta)^2$ in Theorem 5 (`levelset.tex:499, 1023`, `arXiv:2105.02471v2`)

- **Source statement**: In Section 4.3, Theorem 5 (``,
  `levelset.tex:499`) assumes $1 \ge \delta > 0$ and writes the box-size hypothesis as
  $L > \max\{\sqrt{k_0/\pi}, \pi, \exp(14K/\delta)^2\}$.
- **Note**: Typographically, $\exp(14K/\delta)^2$ could be read either as
  $\exp((14K/\delta)^2)$ or as $(\exp(14K/\delta))^2 = \exp(28K/\delta)$. On the Theorem 5 regime
  $0 < \delta \le 1$ (where $14K/\delta \ge 14K > 2$), one has
  $(14K/\delta)^2 > 28K/\delta$, so $\exp((14K/\delta)^2) > (\exp(14K/\delta))^2$. In the proof of
  Theorem 5 (Section 7.8, `levelset.tex:1023`), the authors define
  $\tau(\delta) = \delta\sqrt{\log L} - 14K > 0$, which is equivalent to
  $\sqrt{\log L} > 14K/\delta \iff L > \exp((14K/\delta)^2)$, whereas the weaker outer-squared
  condition $L > (\exp(14K/\delta))^2$ fails to ensure $\tau(\delta) > 0$.
- **Resolution in formalization**: `estimation_signal_strength` (`SignalEstimation.lean`) uses
  `Real.exp ((14 * whiteNoiseBoundConst / delta) ^ 2) < L`.
- **Kernel-checked disambiguation witness**: `erratum_exp_sq_parenthesization`
  (`SourceErrata.lean`) exhibits the in-domain Theorem 5 witness $k_0 = 1$, $\delta = 1$, and
  $L = \exp(28 K + 1)$, proving $1 \le k_0$, $0 < \delta \le 1$,
  $\max(\sqrt{k_0/\pi}, \pi) < L$, and $(\exp(14K/\delta))^2 < L$, while giving a counterexample to both
  $0 < \delta\sqrt{\log L} - 14K$ and $\exp((14K/\delta)^2) < L$.

## Source & Attribution

- **Title**: *Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets*
- **Author(s)**: Subhroshekhar Ghosh, Meixia Lin, Dongfang Sun
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.02471 (`arXiv:2105.02471v2`); DOI: https://doi.org/10.1109/TSP.2022.3153596; IEEE Transactions on Signal Processing, Vol. 70, 2022
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Paper Correspondence

All modules are re-exported by `Papers/arxiv_2105_02471.lean`:

| Module | Paper Sections & Items | Key Declarations |
|:--- |:--- |:--- |
| `HermiteGabor.lean` | §1 (`\eqref{eq: def_spectrogram}`), §2.1 Def. 1 (``), Prop. 1 (``), `\eqref{eq: def_hk}`, Prop. 2 (``), §3.3 Prop. 6 (``, `\eqref{eq: max_ratio}`), §7.4 | `stftFun`, `stft`, `spectrogramFun`, `spectrogram`, `gaussianWindow`, `gaussianWindowLp`, `bargmannTransform`, `stft_gaussianWindow_eq_bargmann` (Prop. 1), `paperOrthogonalPoly`, `paperHermite`, `paperHermiteBasis`, `stft_gaussianWindow_paperHermiteLp` (Prop. 2), `hermitePeakValue`, `sSup_norm_stft_gaussianWindow_paperHermite`, `norm_stft_gaussianWindow_paperHermite_div_max_eq` (Prop. 6) |
| `WhiteNoiseGabor.lean` | §2.2 Def. 2, Def. 3, distributional STFT | `SchwartzSpace`, `RealSchwartzSpace`, `TemperedDistributionSpace`, `IsRealTempered`, `distStft`, `distStft_toTemperedDistribution_of_real`, `distStft_gaussianWindow_paperHermite`, `temperedDistribution_hasSum_paperHermite`, `borel_temperedDistribution_eq_comap_paperHermite` |
| `WhiteNoiseMeasure.lean` | §2.2 white noise probability space $(\mathcal{S}'(\mathbb{R}), \mathcal{B}(\mathcal{S}'(\mathbb{R})), \mu_1)$ | `whiteNoiseMeasure`, `ae_isRealTempered_whiteNoiseMeasure`, `hasLaw_eval_paperHermite_whiteNoiseMeasure`, `charFun_whiteNoiseMeasure_real`, `eq_whiteNoiseMeasure_of_charFun_real`, `hasLaw_eval_whiteNoiseMeasure_of_orthonormal` |
| `WhiteNoiseField.lean` | §2.2 Prop. 3 (``, `\eqref{eq: def_Fxi}`), §3.1 Prop. 4 (``), Prop. 5 (``), §7.1–7.2 | `whiteNoiseEntireSeries`, `whiteNoiseGabor`, `whiteNoiseGabor_eq_sqrt_pi_mul_distStft`, `tendsto_whiteNoiseGaborPartial_L2`, `ae_differentiable_whiteNoiseEntireSeries` (Prop. 3), `whiteNoiseCovariance_eq`, `whiteNoiseVariance_eq` (Prop. 4), `whiteNoiseCanonicalDist`, `whiteNoiseCanonicalDist_sq_eq` (Prop. 5) |
| `WhiteNoiseEntropy.lean` | §3.2 `\eqref{eq: def_BL}`, Def. 4, §7.3 | `gaborBox`, `whiteNoiseGaborSup`, `gaborCoveringNumber` (Def. 4), `gaborCoveringBound`, `gaborCoveringNumber_gaborBox_le`, `integral_exp_neg_sq_Ioi_lt`, `dudleyIntegral_coveringNumber_gaborBox_lt_fourteen_mul_sqrt_log` |
| `WhiteNoiseChaining.lean` | §3.2, §7.3 | `gaborGamma2Const`, `gamma2_gaborBox_le` |
| `WhiteNoiseBound.lean` | §3.2 Thm. 1 (``), §7.3 | `whiteNoiseBoundConst`, `whiteNoiseBoundConst_pos`, `boundedness_whiteNoise` (Thm. 1) |
| `LevelSetGeometry.lean` | §3.3 `\eqref{eq: level_threshold}`, Thm. 2 (``), §4.1–4.2 `\eqref{eq: one_mode}`, `\eqref{eq:test}`, `\eqref{eq:minimax}`, Thm. 3 (``), §7.5–7.6 | `spectrogramLevelSet`, `noisyModeSignal`, `stochGeom_noisyMode` (Thm. 2), `spectrogramDetectionTest`, `minimaxPeakValue`, `signalDetection_spectrogramTest` (Thm. 3) |
| `SignalEstimation.lean` | §4.3 Def. 5 (``), `\eqref{eq:beta}`, `\eqref{eq:cknot}`, Thm. 4 (``), Thm. 5 (``), §5 Alg. 1 (``) & Rem. 2, §7.7–7.8 | `nearestInt`, `thetaHat`, `kHat`, `lambdaHat` (Def. 5), `radialProfileRatio`, `betaBound`, `betaBound_lt_one`, `modeStrengthFactor`, `estimation_mode_index` (Thm. 4), `estimation_signal_strength` (Thm. 5), `algMaxSpectrogram`, `algLevelSet`, `algModeEstimateOfRadii`, `remarkGridPoint`, `remarkLevelMatrix`, `remarkLineIndex`, `remarkSliceEntry`, `remarkSliceChordLengths`, `remarkAllChordLengths`, `remarkBinExceedsThreshold` |
| `SourceErrata.lean` | Companion witnesses for `## Formalization Notes` §§1–6 | `erratum_hermitePoly_k0_integral`, `erratum_hermiteFunction_k0_norm_sq`, `erratum_distStft_vs_whiteNoiseGabor_variance`, `erratum_whiteNoise_ae_not_in_range_L2`, `erratum_betaBound_zero_eq_one`, `erratum_exp_sq_parenthesization` |

## Formalized Items & Fidelity Summary

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Def. 1 ``, `\eqref{eq: def_spectrogram}`, `\eqref{eq: def_stft}` (`levelset.tex:157, 208–217`) | `stftFun`, `stft`, `stft_eq_integral`, `spectrogramFun`, `spectrogram` | Explicit `(ϕ f : Lp ℂ 2 volume) (u v : ℝ)` on `stft` and `spectrogram` (and `(ϕ f : ℝ → ℂ) (u v : ℝ)` on pointwise variants) matching $\phi, f \in L^2(\mathbb{R})$, $u, v \in \mathbb{R}$. | $V_\phi f(u,v) = \langle M_v T_u \phi, f\rangle_{\mathbb{C}} = \int_{\mathbb{R}} f(t)\overline{\phi(t-u)}e^{-2\pi i t v}\,\mathrm{d}t$ and $S_\phi f(u,v) = \lVert V_\phi f(u,v)\rVert^2$. | `MeasureTheory.Lp ℂ 2 volume`, `Gabor.stft`, `Gabor.stftFun`, `Gabor.timeFreqShiftLp`. | Verified sesquilinear inner-product convention on `Lp ℂ 2 volume` and $2\pi$ modulation sign. | `FAITHFUL` |
| Prop. 1 `` (`levelset.tex:225–235`) | `gaussianWindow`, `gaussianWindowLp`, `norm_gaussianWindowLp`, `bargmannIntegral`, `bargmannTransform`, `stft_gaussianWindow_eq_bargmann` | Explicit `(f : Lp ℂ 2 volume) (u v : ℝ)` matching $f \in L^2(\mathbb{R})$ and $z = u + iv \in \mathbb{C}$. | $\lVert g\rVert_{L^2} = 1$ for $g(t) = 2^{1/4}e^{-\pi t^2}$ and $V_g f(u,v) = \exp(-\pi i u v - \frac{\pi}{2}\lvert z\rvert^2) B f(\overline{z})$. | `Gabor.gaussianWindowLp`, `Gabor.bargmannTransformPi`, `MeasureTheory.Lp ℂ 2 volume`. | Checked phase $-\pi i u v$, Gaussian decay $-\frac{\pi}{2}\lvert z\rvert^2$, and conjugation `conj z`. | `FAITHFUL` |
| Hermite modes $\{H_k\}$, $\{h_k\}$ `\eqref{eq: def_hk}` & Bargmann formula (`levelset.tex:237–253`) | `paperOrthogonalPoly`, `integral_paperOrthogonalPoly_mul_gaussianWindow`, `paperHermiteReal`, `paperHermite`, `paperHermiteBasis`, `paperHermiteLp`, `orthonormal_paperHermiteLp`, `bargmannTransform_paperHermiteLp` | Explicit `(k : ℕ)`, `(k l : ℕ)`, `(z : ℂ)` matching $k, l \in \mathbb{N}$ and $z \in \mathbb{C}$. | $\int_{\mathbb{R}} H_k(x) H_l(x) g(x)\,\mathrm{d}x = \delta_{kl}$, $\{h_k\}$ is an orthonormal `HilbertBasis` of $L^2(\mathbb{R})$, and $B h_k(z) = \pi^{k/2} z^k / \sqrt{k!}$. | `Polynomial.hermite`, `TauCeti.hermiteFunction`, `Complex.scaledHermiteHilbertBasis`. | Includes the square root on $2^{2k-1/2}\pi^k k!$ in `\eqref{eq: def_hk}` and polynomial $H_k \in \mathbb{R}[X]$ (`## Formalization Notes` §§1–2; `erratum_hermitePoly_k0_integral`, `erratum_hermiteFunction_k0_norm_sq`). | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Prop. 2 `` (`levelset.tex:258–264`) | `stft_gaussianWindow_paperHermiteLp`, `stftFun_gaussianWindow_paperHermite`, `norm_stft_gaussianWindow_paperHermiteLp` | Explicit `(k : ℕ) (u v : ℝ)` matching $k \in \mathbb{N}$ and $z = u + iv$. | $V_g h_k(u,v) = \exp(-\pi i u v - \frac{\pi}{2}\lvert z\rvert^2)\frac{\pi^{k/2}\overline{z}^k}{\sqrt{k!}}$. | `stft`, `gaussianWindowLp`, `paperHermiteLp`. | Exact phase $-\pi i u v$ and antiholomorphic monomial $\overline{z}^k$ for all $k \in \mathbb{N}$. | `FAITHFUL` |
| Defs. 2–3, distributional STFT & white noise $\mu_1$ (`levelset.tex:269–292`) | `SchwartzSpace`, `RealSchwartzSpace`, `TemperedDistributionSpace`, `distStft`, `whiteNoiseMeasure`, `charFun_whiteNoiseMeasure_real`, `eq_whiteNoiseMeasure_of_charFun_real`, `hasLaw_eval_whiteNoiseMeasure_of_orthonormal` | `(φ : 𝓢(ℝ, ℝ))` on characteristic functional, `IsRealTempered` support on uniqueness, `Orthonormal ℝ` on finite projections. | Unique Borel probability measure $\mu_1$ on $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ supported on real tempered distributions with $\mathbb{E}[e^{i\langle\xi,\phi\rangle}] = e^{-\frac{1}{2}\lVert\phi\rVert_{L^2}^2}$ and i.i.d. $\mathcal{N}(0,1)$ orthonormal projections. | `SchwartzMap`, `TemperedDistribution`, `borel`, `Measure.infinitePi`, `gaussianReal 0 1`. | Proved from first principles on infinite-dimensional `𝓢'(ℝ, ℂ)` under standard Lean axioms. | `FAITHFUL` |
| Prop. 3 `` & `\eqref{eq: def_Fxi}` (`levelset.tex:293–305`) | `whiteNoiseEntireSeries`, `whiteNoiseGabor`, `whiteNoiseGabor_eq_sqrt_pi_mul_distStft`, `tendsto_whiteNoiseGaborPartial_L2`, `ae_differentiable_whiteNoiseEntireSeries` | Explicit `(z : ℂ)` and `(ξ : 𝓢'(ℝ, ℂ)) (u v : ℝ)` matching $z = u + iv \in \mathbb{C}$ and $\xi \sim \mu_1$. | Partial sums of `\eqref{eq: def_Fxi}` converge in $L^2(\mu_1)$ to $\mathcal{F}[\xi](z) = \sqrt{\pi}\,V_g\xi(u,v)$, and the power series is $\mu_1$-almost surely entire. | `whiteNoiseGabor`, `distStft`, `Differentiable ℂ`, `eLpNorm ... 2 whiteNoiseMeasure`. | Reconciles the $\sqrt{\pi}$ prefactor between `\eqref{eq: def_Fxi}` and $V_g\xi(u,v)$ (`## Formalization Notes` §3; `erratum_distStft_vs_whiteNoiseGabor_variance`). | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Prop. 4 `` (`levelset.tex:315–325`) | `integral_whiteNoiseGabor`, `whiteNoiseCovariance`, `whiteNoiseCovariance_eq`, `whiteNoiseVariance`, `whiteNoiseVariance_eq` | Explicit `(u₁ v₁ u₂ v₂ : ℝ)` and `(z : ℂ)` matching $z = u_1 + iv_1, w = u_2 + iv_2 \in \mathbb{C}$. | $K(z,w) = \pi\exp(i\pi u_1 v_1 - i\pi u_2 v_2 - \frac{\pi}{2}\lvert z\rvert^2 - \frac{\pi}{2}\lvert w\rvert^2 + \pi z\overline{w})$ and $\sigma^2(z) = \pi$. | Bochner `∫` over `whiteNoiseMeasure`, `whiteNoiseGabor`. | Derived from genuine Bochner expectations over `whiteNoiseMeasure` with `MemLp 2` integrability. | `FAITHFUL` |
| Prop. 5 `` (`levelset.tex:327–337`) | `whiteNoiseCanonicalDist`, `whiteNoiseCanonicalDist_sq_eq` | Explicit `(u₁ v₁ u₂ v₂ : ℝ)` matching $z = u_1 + iv_1, w = u_2 + iv_2 \in \mathbb{C}$. | $d^2(z,w) = 2\pi[1 - \cos(\pi(u_1 + u_2)(v_1 - v_2))\exp(-\frac{\pi}{2}\lvert z - w\rvert^2)]$. | `whiteNoiseCanonicalDist`, `whiteNoiseGabor`, `whiteNoiseMeasure`. | Defined as $L^2(\mu_1)$ increment norm; nonnegativity guards `Real.sqrt`. | `FAITHFUL` |
| `\eqref{eq: def_BL}`, Def. 4 & §7.3 Dudley integral (`levelset.tex:342–353, 758–814`) | `gaborBox`, `gaborCoveringNumber`, `gaborCoveringNumber_gaborBox_le`, `gaborCoveringNumber_gaborBox_eq_one`, `dudleyIntegral_coveringNumber_gaborBox_lt_fourteen_mul_sqrt_log` | `{L : ℝ} (hL : Real.pi ≤ L)` matching $L \ge \pi$. | Defines minimal internal ball-covering number $N(T, d, \varepsilon)$ and proves $\int_0^\infty \sqrt{\log N(\mathbb{B}_L, d, \varepsilon)}\,\mathrm{d}\varepsilon < 14\sqrt{\log L}$. | `ProbabilityTheory.quasiClosedBallOn`, `gaborBox`, `whiteNoiseCanonicalDist`, `ProbabilityTheory.millsRatio`. | Improper integral over `Ioi 0` proved via `N = 1` for $\varepsilon \ge 2\sqrt{\pi}$ and Gordon's Mills' ratio inequality. | `FAITHFUL` |
| Thm. 1 `` (`levelset.tex:357–364`) | `whiteNoiseGaborSup`, `whiteNoiseBoundConst`, `whiteNoiseBoundConst_pos`, `boundedness_whiteNoise` | `{L τ : ℝ} (hL : Real.pi ≤ L) (hτ : 0 < τ)` matching $L \ge \pi, \tau > 0$. | $\mathbb{P}[\sup_{z \in \mathbb{B}_L}\lvert\mathcal{F}[\xi](z)\rvert \le \sqrt{2}(14K+\tau)\sqrt{\log L}] \ge 1 - 4\exp(-\frac{\tau^2}{2\pi}\log L)$ with universal $K > 0$. | `whiteNoiseGaborSup`, `whiteNoiseBoundConst`, `ProbabilityTheory.gamma2`, `HasSubgaussianMGF`. | Compactness and continuity guard `sSup` on `gaborBox L`; universal constant $K > 0$ independent of $L, \tau$. | `FAITHFUL` |
| Prop. 6 ``, `\eqref{eq: max_ratio}` (`levelset.tex:371–382`) | `hermitePeakValue`, `norm_stft_gaussianWindow_paperHermite_le`, `norm_stft_gaussianWindow_paperHermite_eq_max_of_radius`, `sSup_norm_stft_gaussianWindow_paperHermite`, `norm_stft_gaussianWindow_paperHermite_div_max_eq` | `(k : ℕ)` and `{u v r : ℝ} (hr : √(u^2+v^2) - √(k/π) = r * √(k/π))`. | $\max_{u,v \in \mathbb{R}}\lvert V_g h_k(u,v)\rvert = \prod_{t=1}^k \sqrt{k/(et)}$ attained on $\sqrt{u^2+v^2} = \sqrt{k/\pi}$, with ratio $(1+r)^k / e^{k(r+r^2/2)}$. | `stft`, `gaussianWindowLp`, `paperHermiteLp`, `hermitePeakValue`. | `hermitePeakValue_pos` guards division; `BddAbove` and nonemptiness guard `sSup`. | `FAITHFUL` |
| `\eqref{eq: level_threshold}` & Thm. 2 `` (`levelset.tex:384–407`) | `spectrogramLevelSet`, `noisyModeSignal`, `stochGeom_noisyMode` | `{k : ℕ} {L lam tau : ℝ}` with `max (√(k/π)) π ≤ L`, `0 < tau`, and exact lower bound on `\|lam\|`. | $0 < \alpha \le 1/5$ and $\mu_1$-probability $\ge 1 - 4\exp(-\frac{\tau^2}{2\pi}\log L)$ that $\emptyset \neq \Lambda(3\sqrt{2}(14K+\tau)\sqrt{\log L}) \subseteq \{\lvert V_g h_k\rvert / \text{peak}(k) > \alpha\}$. | `spectrogramLevelSet`, `noisyModeSignal`, `distStft`, `whiteNoiseMeasure`. | Models $y = \lambda h_k + \xi$ in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ (`## Formalization Notes` §4; `erratum_whiteNoise_ae_not_in_range_L2`). | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| `\eqref{eq:test}`, `\eqref{eq:minimax}` & Thm. 3 `` (`levelset.tex:431–460`) | `spectrogramDetectionTest`, `minimaxPeakValue`, `signalDetection_spectrogramTest` | `{k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L lam delta : ℝ}` with `max (√(k₀/π)) π ≤ L`, `0 < delta`, and `\eqref{eq: signal_strengh_detection}`. | $\max(\mathbb{P}^0[\psi_{\theta(\delta)} = 1], \max_{1 \le k \le k_0} \mathbb{P}_k[\psi_{\theta(\delta)} = 0]) \le \delta$. | `spectrogramDetectionTest`, `minimaxPeakValue`, `Finset.sup'`, `whiteNoiseMeasure`. | Uses $1 \le k \le k_0$ matching §4.1, `levelset.tex:438`, and `\eqref{eq:minimax}` (`## Formalization Notes` §5; `erratum_betaBound_zero_eq_one`). | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Def. 5 `` (`levelset.tex:466–473`) | `nearestInt`, `thetaHat`, `kHat`, `lambdaHat` | `(x : ℝ)` on `nearestInt : ℝ → ℤ`; `(L : ℝ) (y : 𝓢'(ℝ, ℂ))` on `thetaHat`, `kHat`, `lambdaHat`. | Signed nearest integer `round x : ℤ` (`nearestInt`), $\hat{\theta} = \sup\{\theta \ge 0 : \psi_\theta(y)=1\}$, $\hat{k} = [[\pi(\inf_{z \in \Lambda(\hat{\theta})}\lvert z\rvert)^2]]$, and $\hat{\lambda} = \hat{\theta}/\text{peak}(\hat{k})$. | `round`, `sSup`, `sInf`, `spectrogramDetectionTest`, `spectrogramLevelSet`, `hermitePeakValue`. | Nonemptiness and compactness of $\Lambda(\hat{\theta})$ proved for $L \ge 0$; nonnegative squared radius guards `Int.toNat` in `kHat`. | `FAITHFUL` |
| `\eqref{eq:beta}`, `\eqref{eq:cknot}` & Thm. 4 `` (`levelset.tex:476–495`) | `radialProfileRatio`, `betaBound`, `betaBound_lt_one`, `modeStrengthFactor`, `estimation_mode_index` | `{k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L lam tau : ℝ}` with `max (√(k₀/π)) π ≤ L`, `0 < tau`, and `\|lam\| ≥ t_mode(tau)`. | $\inf_{1 \le k \le k_0} \mathbb{P}_k[\hat{k} = k] \ge 1 - 4\exp(-\frac{\tau^2}{2\pi}\log L)$ via `(Finset.Icc 1 k₀).inf'`. | `kHat`, `betaBound`, `modeStrengthFactor`, `minimaxPeakValue`, `Finset.inf'`. | Strict bound `betaBound k < 1` for $k \ge 1$ guards positive denominator in `modeStrengthFactor`. | `FAITHFUL` |
| Thm. 5 `` (`levelset.tex:498–506`) | `estimation_signal_strength` | `{k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L lam delta : ℝ}` with `0 < delta ≤ 1`, `L > max {√(k₀/π), π, exp((14K/delta)^2)}`, and `\|lam\| ≥ t_strength`. | $\inf_{1 \le k \le k_0} \mathbb{P}_k[\lvert\hat{\lambda}/\lvert\lambda\rvert - 1\rvert \le \delta] \ge 1 - 4\exp(-\frac{\delta^2\log^2 L}{2\pi}(1 - \frac{14K}{\delta\sqrt{\log L}})^2)$. | `lambdaHat`, `modeStrengthFactor`, `minimaxPeakValue`, `Finset.inf'`. | Clarifies $\exp((14K/\delta)^2)$ grouping per `levelset.tex:1023` (`## Formalization Notes` §6; `erratum_exp_sq_parenthesization`). | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Alg. 1 `` & Rem. 2 (`levelset.tex:512–547`) | `algMaxSpectrogram`, `algMaxSpectrogram_eq_thetaHat`, `algLevelSet`, `algModeEstimateOfRadii`, `remarkGridPoint`, `remarkLevelMatrix`, `remarkLineIndex`, `remarkLineIndex_one`, `remarkSliceEntry`, `remarkSliceChordLengths`, `remarkAllChordLengths`, `remarkBinExceedsThreshold` | `(L : ℝ) (y : 𝓢'(ℝ, ℂ))`, `(N i j : ℕ)`, `(kappa : ℝ)`, `(M count : ℕ)`. | Formalizes $m_L$ (`= thetaHat` for $L \ge 0$), $\Lambda(0.2 m_L)$, $\lfloor \pi \eta^2\rfloor$, grid $(u_i, v_j)$, binary matrix $S_{ij}$, signed line indices $j_i^m \in \mathbb{Z}$, slice entries $b_i^m$, chord-length sets $D^m$ and $D = \bigcup_{m=1}^M D^m$, and threshold $> 3M/2$. | `spectrogramLevelSet`, `gaborBox`, `nearestInt`, `Int.floor`. | Signed `remarkLineIndex : ℝ → ℕ → ℝ → ℕ → ℤ` avoids negative truncation (`remarkLineIndex_one`); range guard $1 \le j_i^m \le 2N+1$ in `remarkSliceEntry`. | `FAITHFUL` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2105_02471'
lake exe axioms --module 'Papers.arxiv_2105_02471'
```
