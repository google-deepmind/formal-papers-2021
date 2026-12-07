# Injectivity of Sampled Gabor Phase Retrieval in Spaces with General Integrability Conditions

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of `arXiv:2112.10136v4` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Injectivity of sampled Gabor phase retrieval in spaces with general integrability conditions*
- **Author(s)**: Matthias Wellershoff
- **Copyright**: Copyright © 2024 Matthias Wellershoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10136 (`arXiv:2112.10136v4`); DOI: https://doi.org/10.1016/j.jmaa.2023.127692; Journal of Mathematical Analysis and Applications 530 (2024), 127692
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Formalized Version**: `arXiv:2112.10136v4` (`wellershoff2021injectivity.tex`).
- **Coverage**: Formalizes all definitions, lemmas, and theorems of Sections 1, 2, and 3 of `arXiv:2112.10136v4`, together with the supporting background theories (fractional Fourier transform on $\mathcal{S}(\mathbb{R})$ and $\mathcal{S}'(\mathbb{R})$, $L^p$ Paley–Wiener spaces, Beurling's lower uniform density and sampling theorem, real-exponent Müntz–Szász approximation, and Zalik's Gaussian-translate completeness theorem). Three minor sign/exponent discrepancies in the printed statements of Lemma 2.1 (`lem:frftandgabor`), Lemma 2.4 (`lem:acha_masterlockI`), and Theorem 3.2 (`thm:generalised_main_thm`) are documented in `## Formalization Notes` below alongside compiling counterexamples and sharp repaired formulations.

## Formalization Notes

Three minor discrepancies between the printed text of `arXiv:2112.10136v4` (`wellershoff2021injectivity.tex`) and the exact mathematical statements were identified, formally refuted under standard Lean axioms, and proved in sharp repaired form:

1. **Sign of the rotation angle and cross-term phase in Lemma 2.1 (`lem:frftandgabor`, `wellershoff2021injectivity.tex:394`)**
   - **Discrepancy**: With the paper's conventions
     $$\mathrm{R}_\theta(x, \omega) := (x \cos \theta - \omega \sin \theta,\; x \sin \theta + \omega \cos \theta), \qquad (\mathrm{M}_\omega \mathrm{T}_x \phi)(t) = \mathrm{e}^{2\pi\mathrm{i} t \omega} \phi(t - x),$$
     the printed statement of Lemma 2.1 reads
     $$\mathcal{G}\mathcal{F}_\theta f(x, \omega) = \mathrm{e}^{\pi\mathrm{i}(x^2 - \omega^2)\sin\theta\cos\theta + 2\pi\mathrm{i} x\omega \sin^2\theta} \cdot \mathcal{G}f(\mathrm{R}_{-\theta}(x, \omega)).$$
     The discrepancy stems from an internal pairing-convention mismatch between lines 309, 367, and 384 of `wellershoff2021injectivity.tex`: line 309 defines $\mathcal{G}f(x, \omega) = \int_{\mathbb{R}} f(t)\phi(t-x)\mathrm{e}^{-2\pi\mathrm{i} t\omega}\,\mathrm{d}t$, which under the bilinear pairing $\langle f, \psi \rangle = \int_{\mathbb{R}} f\psi$ used on lines 380 and 384 ($\langle \mathcal{F}_\theta f, \psi \rangle = \langle f, \mathcal{F}_\theta \psi \rangle$) equals $\langle f, \mathrm{M}_{-\omega}\mathrm{T}_x \phi \rangle$ rather than $\langle f, \mathrm{M}_\omega \mathrm{T}_x \phi \rangle$ (line 367, corresponding to the sesquilinear $L^2$ pairing). Substituting the actual bilinear test function $\mathrm{M}_{-\omega}\mathrm{T}_x\phi$ gives
     $$\mathcal{F}_\theta \mathrm{M}_{-\omega} \mathrm{T}_x \phi = \mathrm{e}^{\pi\mathrm{i}(x^2 - \omega^2)\sin\theta\cos\theta - 2\pi\mathrm{i} x\omega \sin^2\theta} \cdot \mathrm{M}_{-(x\sin\theta + \omega\cos\theta)} \mathrm{T}_{x\cos\theta - \omega\sin\theta} \phi,$$
     whose $(\text{space}, \text{frequency})$ parameters are $(x\cos\theta - \omega\sin\theta,\; x\sin\theta + \omega\cos\theta) = \mathrm{R}_\theta(x, \omega)$ with cross-term phase $-2\pi\mathrm{i} x\omega\sin^2\theta$.
   - **Formal refutation**: `Papers.arxiv_2112_10136.counterexample_wellershoff_lemma_2_1_printed` explicitly refutes the universal printed formula at $\theta = \pi / 2$, $f(t) = \phi(t - 1) \in \mathcal{S}(\mathbb{R})$, and $(x, \omega) = (0, 1)$, building on `Papers.arxiv_2112_10136.counterexample_wellershoff_lemma_2_1`, which shows
     $$\lvert \mathcal{G}\mathcal{F}_{\pi/2} f(0, 1) \rvert = \lvert \mathcal{G}f(\mathrm{R}_{\pi/2}(0, 1)) \rvert = \lvert \mathcal{G}f(-1, 0) \rvert = \mathrm{e}^{-2\pi} \neq 1 = \lvert \mathcal{G}f(1, 0) \rvert = \lvert \mathcal{G}f(\mathrm{R}_{-\pi/2}(0, 1)) \rvert.$$
   - **Repaired statement**: Proved in `Papers.arxiv_2112_10136.gabor_fractionalFourier` and `Papers.arxiv_2112_10136.norm_gabor_fractionalFourier`:
     $$\mathcal{G}\mathcal{F}_\theta f(x, \omega) = \mathrm{e}^{\pi\mathrm{i}(x^2 - \omega^2)\sin\theta\cos\theta - 2\pi\mathrm{i} x\omega \sin^2\theta} \cdot \mathcal{G}f(\mathrm{R}_{\theta}(x, \omega)).$$

2. **Young-convolution exponent range for $p > 2$ in Lemma 2.4 (`lem:acha_masterlockI`, `wellershoff2021injectivity.tex:458-481`)**
   - **Discrepancy**: Lemma 2.4 states that for every $p \in [1, \infty]$, $B > 0$, $\omega \in \mathbb{R}$, and $f \in \mathrm{PW}_B^p$, one has $x \mapsto \lvert \mathcal{G}f(x, \omega) \rvert^2 \in \mathrm{PW}_{2B}^q$ where $q \in [1, \infty]$ satisfies $1 + \frac{1}{q} = \frac{2}{p}$ (applied in the proof via Young's convolution inequality to $F_\omega \ast F_\omega^\#$). Whenever $p \in (2, \infty]$, however, $\frac{2}{p} < 1 \le 1 + \frac{1}{q}$ for every $q \in [1, \infty]$, so no exponent $q \in [1, \infty]$ satisfies $1 + \frac{1}{q} = \frac{2}{p}$. (Additionally, lines 476 and 480 print $F \ast F_\omega^\#$ in place of $F_\omega \ast F_\omega^\#$.)
   - **Formal refutation**: `Papers.arxiv_2112_10136.counterexample_wellershoff_lemma_2_4` proves that for every $p > 2$ there exists no $q \in [1, \infty]$ satisfying $1 + q^{-1} = p^{-1} + p^{-1}$, and exhibits a nonzero $f \in \mathrm{PW}_1^\infty$ ($B = 1$, $p = \infty$, $\omega = 0$) satisfying all standing assumptions of Lemma 2.4 whose squared Gabor magnitude slice belongs to $\mathrm{PW}_2^\infty$.
   - **Repaired statement**: When $p \in [1, 2]$, the unique $q \in [1, \infty]$ solving $1 + \frac{1}{q} = \frac{2}{p}$ applies directly (`Papers.arxiv_2112_10136.normSq_gabor_mem_paleyWienerLp`). When $p \in [2, \infty]$, nestedness $\mathrm{PW}_B^p \subseteq \mathrm{PW}_B^2$ gives $F_\omega \ast F_\omega^\# \in L^\infty([-2B, 2B]) \subseteq L^q([-2B, 2B])$ for **every** $q \in [1, \infty]$ (including $q = \infty$ and $q = 1$), proved in `Papers.arxiv_2112_10136.normSq_gabor_mem_paleyWienerLp_of_two_le`, yielding $x \mapsto \lvert \mathcal{G}f(x, \omega) \rvert^2 \in \mathrm{PW}_{2B}^1$ uniformly across all $p \in [1, \infty]$ in `Papers.arxiv_2112_10136.normSq_gabor_mem_paleyWienerLp_one`.

3. **Sign of the rotation angle in Theorem 3.2 (`thm:generalised_main_thm`, `wellershoff2021injectivity.tex:625-635`)**
   - **Discrepancy**: In the proof of Theorem 3.2 (`wellershoff2021injectivity.tex:634`), Lemma 2.1 is invoked to deduce $\lvert \mathcal{G}\mathcal{F}_{-\theta} f \rvert = \lvert \mathcal{G}\mathcal{F}_{-\theta} g \rvert$ on $\Omega \times X$ from $\lvert \mathcal{G}f \rvert = \lvert \mathcal{G}g \rvert$ on $\mathrm{R}_\theta(\Omega \times X)$. By the repaired Lemma 2.1 ($\lvert \mathcal{G}\mathcal{F}_{-\theta} f(u) \rvert = \lvert \mathcal{G}f(\mathrm{R}_{-\theta}(u)) \rvert$), that transition step fails in general: $\lvert \mathcal{G}f \rvert$ on $\mathrm{R}_\theta(\Omega \times X)$ corresponds to $\lvert \mathcal{G}\mathcal{F}_{-\theta} f \rvert$ on $\mathrm{R}_{2\theta}(\Omega \times X)$, whereas $\lvert \mathcal{G}\mathcal{F}_{-\theta} f \rvert$ on $\Omega \times X$ corresponds to sampling $\lvert \mathcal{G}f \rvert$ on $\mathrm{R}_{-\theta}(\Omega \times X)$ for $f, g \in \mathcal{F}_\theta L^p([-B, B])$ (equivalently, samples on $\mathrm{R}_\theta(\Omega \times X)$ recover signals in $\mathcal{F}_{-\theta} L^p([-B, B])$). At $\theta \in \pi\mathbb{Z}$ and $\theta \in \frac{\pi}{2} + \pi\mathbb{Z}$, the printed statement remains valid because $\mathrm{R}_\theta$ agrees with $\mathrm{R}_{-\theta}$ up to sign flips preserving uniqueness sets for $\mathrm{PW}_{2B}^1$ and Zalik's divergence condition.
   - **Formal refutation**: `Papers.arxiv_2112_10136.counterexample_wellershoff_theorem_3_2` exhibits $B = 1$, $\theta = \pi / 4$, the $\mathrm{PW}_2^1$-uniqueness lattice $X = \frac{1}{5}\mathbb{Z}$, $\Omega = \mathbb{N}$ ($\sum_{n=1}^\infty n^{-1} = \infty$), and $f = \mathcal{F}_{\pi/4} u_1$, $g = \mathcal{F}_{\pi/4} u_2$ where
     $$u_{1,2}(t) = \mathrm{e}^{\pi t^2}\bigl(\mathbf{1}_{(-1,0)}(t) \pm \mathrm{i}\mathbf{1}_{(0,1)}(t)\bigr),$$
     which belong to $\mathcal{F}_{\pi/4} L^p([-1, 1])$ for **every** $p \in [1, \infty]$ and satisfy $\lvert \mathcal{G}f(u) \rvert = \lvert \mathcal{G}g(u) \rvert$ for every $u \in \mathrm{R}_{\pi/4}(\Omega \times X)$, yet $\neg\mathrm{PhaseEquiv}(f, g)$.
   - **Repaired statement**: Both sharp forms are proved in `Papers.arxiv_2112_10136.generalised_main_theorem` (for $f, g \in \mathcal{F}_\theta L^p([-B, B])$ on $\mathrm{R}_{-\theta}(\Omega \times X)$) and `Papers.arxiv_2112_10136.generalised_main_theorem_rot` (for $f, g \in \mathcal{F}_{-\theta} L^p([-B, B])$ on $\mathrm{R}_{\theta}(\Omega \times X)$).

## Module Structure

- [`Papers/arxiv-2112.10136.lean`](Papers/arxiv_2112_10136/): Top-level entry module re-exporting all formalization submodules.
- [`Papers/arxiv-2112.10136/Basic.lean`](Papers/arxiv_2112_10136/Basic.lean):
  - Global phase equivalence `PhaseEquiv`, `phaseSetoid`, and sampled Gabor phase retrieval operator `phaseRetrievalOp` (Eq. (1), `eq:equivalence`).
  - Fractional Fourier transform spaces `InFrftLpSpace` ($\mathcal{F}_\theta L^p([-B, B])$), bandwidth and exponent monotonicity, and characterization via Fourier transforms of inverse-rotated distributions.
  - Phase-space covariance of the Gabor transform under fractional Fourier transforms (`lem:frftandgabor`: `gabor_fractionalFourier`, `norm_gabor_fractionalFourier`), quantitative witness `counterexample_wellershoff_lemma_2_1`, and printed-formula refutation `counterexample_wellershoff_lemma_2_1_printed`.
  - Bandlimitedness of the modulated Gabor transform and squared spectrogram (`lem:acha_masterlockI`: `gaborDist_eq_fourier_mul_gaussian`, `gabor_modulate_mem_paleyWienerLp`, `fourier_convolution_involuteReflect`, `normSq_gabor_mem_paleyWienerLp`, `normSq_gabor_mem_paleyWienerLp_of_two_le`, `normSq_gabor_mem_paleyWienerLp_one`, and `counterexample_wellershoff_lemma_2_4`), plus strict uniform discreteness bridges `isUniformlyDiscrete_iff_strict` and `isUniformlyDiscrete_real_iff_strict`.
- [`Papers/arxiv-2112.10136/MainResults.lean`](Papers/arxiv_2112_10136/MainResults.lean):
  - 1-to-1 recalls of Beurling's sampling theorem (`thm:beurling_sampling`: `beurling_sampling_theorem`) and Zalik's Gaussian-translate completeness theorem (`thm:zalik_full`: `zalik_theorem_continuous`, `zalik_theorem_lp`).
  - Spectral autocorrelation recovery via Zalik's Gaussian-translate completeness theorem and recovery up to unimodular phase, establishing the general uniqueness-set theorem `main_theorem_of_uniquenessSet` and **Theorem 3.1** (`thm:mainthm`: `main_theorem`, `main_theorem_phaseRetrievalOp`) on $\mathrm{PW}_B^p$ ($1 \le p \le \infty$, $B > 0$) for uniformly discrete sets $X$ with $D^-(X) > 4B$ and countable sets $\Omega$ with $\sum_{\omega \in \Omega \setminus \{0\}} |\omega|^{-1} = \infty$.
- [`Papers/arxiv-2112.10136/RotatedAndLattice.lean`](Papers/arxiv_2112_10136/RotatedAndLattice.lean):
  - **Theorem 3.2** (`thm:generalised_main_thm`: `generalised_main_theorem`, `generalised_main_theorem_rot`, `generalised_main_theorem_phaseRetrievalOp`) for fractional Fourier transform spaces $\mathcal{F}_\theta L^p([-B, B])$ on rotated sets $R_{-\theta}(\Omega \times X)$ (and $R_\theta(\Omega \times X)$ for $\mathcal{F}_{-\theta} L^p([-B, B])$).
  - **Theorem 1.1** (`thm:simplemaintheorem`: `simple_main_theorem`, `simple_main_theorem_lp`, `simple_main_theorem_lp_stft`, `simple_main_theorem_phaseRetrievalOp`) for $L^p([-B, B])$ ($1 \le p \le \infty$) sampled on $\mathbb{N} \times b\mathbb{Z}$ with $0 < b < (4B)^{-1}$.
  - Joint non-vacuity witnesses `nonvacuity_main_theorem`, `nonvacuity_generalised_main_theorem`, and `nonvacuity_simple_main_theorem`, Nyquist-threshold witness `counterexample_subcritical_lattice`, and printed Theorem 3.2 disproof `counterexample_wellershoff_theorem_3_2`.

## Supporting Mathematical Library Modules

- `PaperLib.Analysis.Gabor.GaussianWindow`: Normalized Gaussian window $\phi(t) = 2^{1/4}\mathrm{e}^{-\pi t^2}$ in $L^2(\mathbb{R})$ and $\mathcal{S}(\mathbb{R})$.
- `PaperLib.Analysis.Gabor.ShortTimeFourier`: Short-time Fourier transform `Gabor.stftFun` / `Gabor.stft`, Bargmann–Fock bridge, and $L^p$ phase equivalence `Gabor.LpPhaseEquiv`.
- `PaperLib.Analysis.Gabor.SchwartzFractionalFourier`: Planar phase-space rotations, fractional Fourier transform on $\mathcal{S}(\mathbb{R})$ and $\mathcal{S}'(\mathbb{R})$, duality, inversion, and Gabor transform phase-space covariance.
- `PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete`: Metric uniform discreteness `Metric.IsUniformlyDiscrete`.
- `PaperLib.Analysis.Fourier.BeurlingSampling.LowerDensity`: Lower uniform Beurling density $D^-(X)$ and lattice density evaluation.
- `PaperLib.Analysis.Fourier.BeurlingSampling.PaleyWienerLp`: $L^p$ Paley–Wiener spaces $\mathrm{PW}_B^p$, canonical entire representatives of exponential type $2\pi B$, uniqueness sets, and sampling sets.
- `PaperLib.Analysis.Fourier.BeurlingSampling.EntirePaleyWiener`: Upper and lower half-plane Phragmén–Lindelöf bounds, Montel normal-family compactness, and entire Paley–Wiener reconstruction.
- `PaperLib.Analysis.Fourier.BeurlingSampling.ZeroReplacement`: Entire zero-replacement operators on $\mathrm{PW}_B^1$.
- `PaperLib.Analysis.Fourier.BeurlingSampling.SubnyquistWindow`: Sub-Nyquist window extraction for uniformly discrete sets with $D^-(X) < 2B$.
- `PaperLib.Analysis.Fourier.BeurlingSampling.SincWitness`: Explicit localized $\mathrm{sinc}$-product witnesses for Beurling sampling necessity.
- `PaperLib.Analysis.Fourier.BeurlingSampling.SamplingTheorem`: Full equivalence of Beurling's sampling theorem ($2B < D^-(X) \iff X$ is a sampling set for $\mathrm{PW}_B^1$) and supercritical lattice uniqueness.
- `PaperLib.Analysis.Fourier.MuntzSzaszReal`: Real-exponent Müntz–Szász density theorem on $C([A, B], \mathbb{C})$ and $L^p([A, B], \mathbb{C})$.
- `PaperLib.Analysis.Fourier.ZalikMuntzSzasz`: Zalik's Gaussian-translate completeness theorem on $C([a, b], \mathbb{C})$ and $L^p([a, b], \mathbb{C})$.

## Source-to-Formalization Correspondence

| Source Reference (`arXiv:2112.10136v4`) | Section | Lean Declaration (`Papers.arxiv_2112_10136.*`) | Status |
| :--- | :--- | :--- | :--- |
| Eq. (1) (`eq:equivalence`) & operator $\mathcal{A}$ | Sec. 1 | `PhaseEquiv`, `phaseSetoid`, `phaseRetrievalOp`, `injective_phaseRetrievalOp_on_iff` | Formalized |
| Theorem 1.1 (`thm:simplemaintheorem`) | Sec. 1 | `simple_main_theorem`, `simple_main_theorem_lp`, `simple_main_theorem_lp_stft`, `simple_main_theorem_phaseRetrievalOp`, `nonvacuity_simple_main_theorem` | Formalized |
| Definition of $\mathcal{F}_\theta$ & $R_\theta$ | Sec. 2.1 | `Gabor.fractionalFourierDist`, `Gabor.planarRotation` | Formalized |
| Lemma 2.1 (`lem:frftandgabor`) | Sec. 2.1 | `gabor_fractionalFourier`, `norm_gabor_fractionalFourier`, `counterexample_wellershoff_lemma_2_1`, `counterexample_wellershoff_lemma_2_1_printed` | Formalized (see Formalization Notes) |
| Definition of uniform discreteness | Sec. 2.2 | `Metric.IsUniformlyDiscrete`, `isUniformlyDiscrete_iff_strict`, `isUniformlyDiscrete_real_iff_strict` | Formalized |
| Definition of $\mathrm{PW}_B^p$, uniqueness & sampling sets | Sec. 2.2 | `MeasureTheory.IsPaleyWienerLp`, `IsPaleyWienerUniquenessSet`, `IsPaleyWienerSamplingSet` | Formalized |
| Theorem 2.2 (`thm:beurling_sampling`) | Sec. 2.2 | `beurling_sampling_theorem` (`Real.isPaleyWienerSamplingSet_iff_two_mul_lt_lowerUniformDensity`) | Formalized |
| Lemma 2.4 (`lem:acha_masterlockI`) | Sec. 2.2 | `gaborDist_eq_fourier_mul_gaussian`, `gabor_modulate_mem_paleyWienerLp`, `fourier_convolution_involuteReflect`, `normSq_gabor_mem_paleyWienerLp`, `normSq_gabor_mem_paleyWienerLp_of_two_le`, `normSq_gabor_mem_paleyWienerLp_one`, `counterexample_wellershoff_lemma_2_4` | Formalized (see Formalization Notes) |
| Theorem 2.6 (`thm:zalik_full`) | Sec. 2.3 | `zalik_theorem_continuous`, `zalik_theorem_lp` | Formalized |
| Theorem 3.1 (`thm:mainthm`) | Sec. 3 | `main_theorem_of_uniquenessSet`, `main_theorem`, `main_theorem_phaseRetrievalOp`, `nonvacuity_main_theorem` | Formalized |
| Definition of $\mathcal{F}_\theta L^p([-B, B])$ | Sec. 3 | `InFrftLpSpace`, `inFrftLpSpace_pi_div_two_iff`, `InFrftLpSpace.mono`, `InFrftLpSpace.mono_exponent` | Formalized |
| Theorem 3.2 (`thm:generalised_main_thm`) | Sec. 3 | `generalised_main_theorem`, `generalised_main_theorem_rot`, `generalised_main_theorem_phaseRetrievalOp`, `nonvacuity_generalised_main_theorem`, `counterexample_wellershoff_theorem_3_2` | Formalized (see Formalization Notes) |
