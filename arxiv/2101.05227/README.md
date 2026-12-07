# Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. R. Mirotin, *Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc* (`arXiv:2101.05227`).

**Important Notice**: Theorem 3(2) (`main.tex:314-321`) does not hold as stated in the sufficiency direction; we formalize its explicit refutation under all standing hypotheses in `Papers.arxiv_2101_05227.not_theorem3_2_iff` (see [Formalization Notes](#formalization-notes)), while Corollary 1 (`main.tex:474-479`) holds without assuming boundedness of $\mathcal{H}_{K,\mu}$ and is proved directly in `Papers.arxiv_2101_05227.corollary1`. In addition, the literal unguarded statement of Lemma 1 (`main.tex:93-108`) has a counterexample formalized in `Papers.arxiv_2101_05227.not_lemma1_bochner_integral_eval_ae`, and the repaired continuous-evaluation and weighted-$L^1$ Bochner evaluation theorems used in the main proofs are formalized in `Defs.lean` (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

Source: A. R. Mirotin, *Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc*, `arXiv:2101.05227` (`main.tex`).

### 1. Lemma 1 (`main.tex:93-108`) — Missing Measurability and Embedding Hypotheses

Lemma 1 asserts that if $(X, m)$ is a measure space, $\mathcal{F}(X)$ is a Banach space of $m$-measurable functions on $X$ satisfying (a) norm convergence implies convergence of a subsequence $m$-a.e., $(\Omega, \mu)$ is a $\sigma$-compact quasi-metric space with positive Radon measure $\mu$, (b) $F(w, \cdot) \in \mathcal{F}(X)$ $\mu$-a.e., and (c) $w \mapsto F(w, \cdot)$ is Bochner integrable, then $m$-a.e. $\bigl((B)\int_\Omega F(w, \cdot)\, d\mu(w)\bigr)(z) = \int_\Omega F(w, z)\, d\mu(w)$.

- **Discrepancy and counterexample**: Hypotheses (a)--(c) alone do not force joint measurability of $(w, z) \mapsto F(w, z)$ on $\Omega \times X$, pointwise integrability $w \mapsto F(w, z) \in L^1(\mu)$, or continuity of $\mathcal{F}(X) \hookrightarrow L^1_{\mathrm{loc}}(X, m)$. In `Papers/arxiv_2101_05227/Lemma1Counterexample.lean`, using $(X, m) = (\mathbb{R} \oplus \mathbb{N}, \mathrm{volume} \oplus \mathrm{count})$, $(\Omega, \mu) = (\mathbb{N}, \sum_{k=0}^\infty 2^{-(k+1)} \delta_k)$, and an $\ell^1(\mathbb{N}, \mathbb{C})$-isometric function space built from a weak-$(1,1)$ singular-integral limit via Boole's inequality (`Lemma1CounterexampleSpace`), all hypotheses of literal Lemma 1 hold while both pointwise $m$-a.e. integrability and $m$-a.e. Bochner evaluation fail (`Papers.arxiv_2101_05227.lemma1Counterexample_holds`, `Papers.arxiv_2101_05227.not_lemma1_bochner_integral_eval_ae`).
- **Amended formalization**: `Defs.lean` provides two sharp replacements tailored to every downstream application in the paper:
  - `Papers.arxiv_2101_05227.bochner_integral_eval_of_continuous_eval`: exact pointwise evaluation when point evaluations are continuous linear functionals (used for Theorems 1, 2, 3(1), 5).
  - `Papers.arxiv_2101_05227.bochner_integral_eval_ae_of_weighted_l1`: $m$-a.e. evaluation under joint `AEStronglyMeasurable` on $\Omega \times X$ and a continuous positively weighted $L^1(X, m)$ embedding, deriving Fubini product integrability via Tonelli (used on `MeasureTheory.Lp` in `BergmanApprox.lean` for Theorem 4).

### 2. Theorem 3(2) (`main.tex:314-321`, proof `main.tex:390-468`) — Sufficiency Direction Counterexample

Theorem 3(2) asserts that for $0 < p < 1$ and $K(w)/(1 - |w|)^{1/p} \in L^1(\mu)$, the Hausdorff operator $\mathcal{H}_{K,\mu}$ is bounded on $H^p(\mathbb{D})$ if and only if for every $g \in \widetilde{\Lambda}_p$, the sequence
$$c_n = \int_{\mathbb{D}} K(w)\left(\frac{g(0)}{\overline{w}^n} + \underset{z=\overline{w}}{\mathrm{res}}\left(\left(\frac{wz-1}{z-\overline{w}}\right)^n\frac{g(z)}{z}\right)\right)d\mu(w),\quad n \in \mathbb{Z}_+\eqno(4)$$
is the sequence of Fourier coefficients of some function $h \in \widetilde{\Lambda}_p$.

- **Proof gap and counterexample**: At `main.tex:390`, Dunford–Schwartz Theorem II.2.7 is applied to $\mathcal{H}_{K,\mu}$ without first establishing that $\mathcal{H}_{K,\mu}$ maps $H^p(\mathbb{D})$ into $H^p(\mathbb{D})$ (for $0 < p < 1$, $H^p(\mathbb{D})$ is not locally convex, so weighted $L^1$ integrability of $K(w)/(1-|w|)^{1/p}$ does not yield Bochner-integral or $p$-norm convergence in $H^p(\mathbb{D})$). Because $(H^p(\mathbb{D}))^* \cong \widetilde{\Lambda}_p$ is a Banach space and the dual action of $C_{\varphi_w}$ on $\widetilde{\Lambda}_p$ is bounded by $((1+|w|)/(1-|w|))^{1/p}$, condition (4) holds whenever $K(w)/(1-|w|)^{1/p} \in L^1(\mu)$ and $\mu(\{0\}) = 0$, even when $\mathcal{H}_{K,\mu}$ is unbounded on $H^p(\mathbb{D})$.
- **Formalized refutation**: For $p = 1/2$, $K(w) = 1$, and $\mu = \sum_{j=0}^\infty (j+1)^{-2} \delta_{i/(2(j+1))}$ (`Papers.arxiv_2101_05227.muCounterexample`):
  - All standing hypotheses hold (`Papers.arxiv_2101_05227.theorem3_2_counterexample_nonvacuous`, including `muCounterexample {0} = 0` and $K(w)/(1-|w|)^2 \in L^1(\mu)$).
  - Condition (4) holds for every $g \in \widetilde{\Lambda}_{1/2}$ (`Papers.arxiv_2101_05227.theorem3_2_eq4_holds_for_counterexample`).
  - Nevertheless, $\mathcal{H}_{1,\mu}$ is unbounded on $H^{1/2}(\mathbb{D})$ (`Papers.arxiv_2101_05227.not_isBoundedHausdorffOnHardy_muCounterexample` and `Papers.arxiv_2101_05227.not_exists_radialMean_bound_muCounterexample`), tested on the normalized reproducing kernels $k_r(z) = (1 - r^2)^2 / (1 - r z)^4$.
  - This yields the refutation `Papers.arxiv_2101_05227.not_theorem3_2_iff` and explicit witness `Papers.arxiv_2101_05227.exists_counterexample_theorem3_2_sufficiency` under standard Lean axioms.
- **Downstream results**: No downstream results were left unformalized; Corollary 1 (`main.tex:474-479`), although derived in `main.tex:471` from Theorem 3(2), does not depend on the false equivalence and is proved directly in `Papers.arxiv_2101_05227.corollary1`.

### 3. Pole-Splitting Convention at $w = 0$ in Equation (4) (`main.tex:317-318, 431-433`)

In `main.tex:431-433`, the contour integral $\frac{1}{2\pi i}\int_{|z|=1} \left(\frac{w z - 1}{z - \overline{w}}\right)^n \frac{g(z)}{z}\, dz$ is separated into the residue at $z = 0$ (written as $g(0)/\overline{w}^n$) plus the residue at $z = \overline{w}$. That separation requires $w \ne 0$ when $n \ge 1$; at $w = 0$, the poles coincide at $z = 0$, where the contour integral evaluates to $(-1)^n g^{(n)}(0)/n!$. The counterexample measure `muCounterexample` satisfies `muCounterexample {0} = 0`, avoiding this singularity.

### 4. Independence of Corollary 1 (`main.tex:474-479`)

In `main.tex:471`, Corollary 1 is obtained by specializing Theorem 3(2) at $g(z) = z$ under the assumption that $\mathcal{H}_{K,\mu}$ is bounded on $H^p(\mathbb{D})$. In fact, the conclusion holds for every $0 < p < 1$ and $K(w)/(1 - |w|)^{1/p} \in L^1(\mu)$ without assuming boundedness of $\mathcal{H}_{K,\mu}$, via the explicit holomorphic kernel integral $h(\zeta) = \int_{\mathbb{D}} K(w)\frac{(|w|^2 - 1)\zeta}{(1 - w\zeta)^2}\, d\mu(w) \in \widetilde{\Lambda}_p$, as formalized directly in `Papers.arxiv_2101_05227.corollary1`.

### 5. Minor Typographical and Definition Notes

- **Theorem 1 proof (`main.tex:164, 167`)**: $|f(-z)|$ appears where $|f(0)|$ is used from `main.tex:160`; `Bloch.lean` uses the sound $|f(0)|$ bound.
- **Theorem 2 statement and proof (`main.tex:223, 275`)**: $\mathcal{H}_{K,A_\alpha}$ and $dA_\alpha(w)$ appear as typographical slips for $\mathcal{H}_{K,A}$ and $dA(w)$ stated at `main.tex:217, 221`; `Bergman.lean` formalizes the stated $\mathcal{H}_{K,A}$ bound. Also `Complex.weightedDiskAreaMeasure α` omits the normalization factor $(\alpha + 1)$, which cancels identically in the operator norm `L^p_a → L^p_a` for Theorem 2; see `BergmanApprox.lean` for the normalized probability measure $dA_\alpha = (\alpha + 1)(1 - |z|^2)^\alpha\, dA$.
- **Hardy norm display (`main.tex:287`)**: the factor $\frac{1}{2\pi}$ is omitted in eq. (`main.tex:287`) while present at `main.tex:290, 339, 349`; `Complex.DiskHardySpace.radialMean` uses the normalized probability circle average $(2\pi)^{-1}\int_0^{2\pi}$.
- **Zygmund class $\Lambda_*$ (`main.tex:300`)**: `main.tex:300` writes the strict inequality $|\varphi(x + h) - 2\varphi(x) + \varphi(x - h)| < A h$ for $h > 0$; `Papers.arxiv_2101_05227.IsPeriodicZygmund` matches this strict inequality verbatim (equivalent to the non-strict definition upon increasing $A$).
- **Theorem 5 proof (`main.tex:568`)**: $=$ appears as a typographical slip for $\le$ in the norm estimate for $(f \circ \varphi_{\varepsilon w})^\triangle$; `Hardy.lean` uses $\le$.

## Source & Attribution

- **Title**: *Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc*
- **Author(s)**: A. R. Mirotin
- **Copyright**: Copyright © 2021 A. R. Mirotin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05227 (`arXiv:2101.05227v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical function space carriers (`Complex.DiskBlochSpace`, `Complex.DiskWeightedBergmanSpace`, `Complex.DiskHardySpace`, `TauCeti.unitDiscMoebius`, and `TauCeti.Contour.residue`).

- **Formalized results**:
  - Section 1 & Lemma 1 (`Defs.lean`, `Lemma1Counterexample.lean`): Involutive Möbius automorphisms $\varphi_w(z) = (w - z)/(1 - \overline{w} z)$, Hausdorff operators $(\mathcal{H}_{K,\mu} f)(z) = \int_{\mathbb{D}} K(w) f(\varphi_w(z))\, d\mu(w)$ (Definition 1), discrete Hausdorff operators for atomic measures (Section 1 Example), separation between discrete Hausdorff operators and Hausdorff–Berezin operators $\mathbb{K}f(z) = \int_{\mathbb{D}} K(w) f(\varphi_z(w))\, dH(w)$ (Section 1 Remark), the boundary smoothness class $\widetilde{\Lambda}_p$ ($0 < p < 1$), the Laurent binomial expansion underlying Corollary 1, the refutation of the literal unguarded statement of Lemma 1 (`Papers.arxiv_2101_05227.not_lemma1_bochner_integral_eval_ae`, `Papers.arxiv_2101_05227.lemma1Counterexample_holds`), and the repaired Bochner integral evaluation lemmas (`Papers.arxiv_2101_05227.bochner_integral_eval_of_continuous_eval`, `Papers.arxiv_2101_05227.bochner_integral_eval_ae_of_weighted_l1`).
  - Section 2.1 (`Bloch.lean`): Möbius invariance of the Bloch seminorm and boundedness with operator norm bound of $\mathcal{H}_{K,\mu}$ on the Bloch space $\mathcal{B}$ (Theorem 1).
  - Section 2.2 (`Bergman.lean`): Boundedness and operator norm bound of $\mathcal{H}_{K,A}$ on weighted Bergman spaces $L^p_a(dA_\alpha)$ for $p \ge 1$, $\alpha > -1$ (Theorem 2).
  - Section 3 Weighted $L^p$ Identity Approximation (`BergmanApprox.lean`): Normalized weighted area probability measure $dA_\alpha = (\alpha + 1)(1 - |z|^2)^\alpha\, dA$ and strong identity approximation $\lim_{\varepsilon \to 0^+} \|\mathcal{H}_\varepsilon f - f\|_{L^p(dA_\alpha)} = 0$ on $L^p(\mathbb{D}, dA_\alpha)$ ($1 \le p < \infty$, $\alpha > -1$, Theorem 4).
  - Section 2.3 & Section 3 Hardy Spaces (`Hardy.lean`): Boundedness and operator norm bound of $\mathcal{H}_{K,\mu}$ on Hardy spaces $H^p(\mathbb{D})$ for $1 \le p < \infty$ (Theorem 3(1)), and strong identity approximation $\lim_{\varepsilon \to 0^+} \|\mathcal{H}_\varepsilon f - f\|_{H^p} = 0$ (Theorem 5).
  - Section 2.3 Corollary 1 (`HardyCorollary.lean`): Direct proof (`Papers.arxiv_2101_05227.corollary1`) that for $0 < p < 1$ and $K(w)/(1 - |w|)^{1/p} \in L^1(\mu)$, the sequence $c_n = n \int_{\mathbb{D}} K(w) w^{n-1}(|w|^2 - 1)\, d\mu(w)$ consists of the boundary Fourier coefficients of a function $h \in \widetilde{\Lambda}_p$ (`corollary1WitnessFun`), without assuming boundedness of $\mathcal{H}_{K,\mu}$.
  - Section 2.3 Theorem 3(2) refutation (`HardyCounterexample.lean`, `HardyEq4.lean`, `HardyRefutation.lean`): Disproof of the stated equivalence in Theorem 3(2) under all standing hypotheses using an explicit finite positive atomic measure $\mu = \sum_{j=0}^\infty (j+1)^{-2} \delta_{i/(2(j+1))}$ at $p = 1/2$, $K \equiv 1$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2101_05227.lean` | Root umbrella module re-exporting all 10 leaf modules |
| `Papers/arxiv_2101_05227/Defs.lean` | Definition 1, discrete Hausdorff example, Hausdorff–Berezin separation, amended Lemma 1, $\widetilde{\Lambda}_p$, Corollary 1 Laurent expansion |
| `Papers/arxiv_2101_05227/Lemma1Counterexample.lean` | Counterexample and disproof of the literal unguarded statement of Lemma 1 (`not_lemma1_bochner_integral_eval_ae`) |
| `Papers/arxiv_2101_05227/Bloch.lean` | Theorem 1 (Bloch space boundedness and operator norm estimate) |
| `Papers/arxiv_2101_05227/Bergman.lean` | Theorem 2 (weighted Bergman boundedness and operator norm bound) |
| `Papers/arxiv_2101_05227/BergmanApprox.lean` | Normalized $dA_\alpha$ measure and Theorem 4 (weighted Bergman identity approximation) |
| `Papers/arxiv_2101_05227/Hardy.lean` | Theorem 3(1) (Hardy $H^p$, $1 \le p < \infty$, boundedness) and Theorem 5 (Hardy $H^p$ identity approximation) |
| `Papers/arxiv_2101_05227/HardyCorollary.lean` | `diskFourierCoeff` and direct proof of Corollary 1 (`corollary1`) for $0 < p < 1$ |
| `Papers/arxiv_2101_05227/HardyCounterexample.lean` | `IsBoundedHausdorffOnHardy`, `muCounterexample`, and unboundedness of $\mathcal{H}_{1,\mu}$ on $H^{1/2}(\mathbb{D})$ |
| `Papers/arxiv_2101_05227/HardyEq4.lean` | Equation (4) residue moment `theorem3_2_eq4_coeff` and Fourier/residue correspondence for `eq4DualAtom` |
| `Papers/arxiv_2101_05227/HardyRefutation.lean` | Non-vacuity and refutation of Theorem 3(2) (`not_theorem3_2_iff`, `exists_counterexample_theorem3_2_sufficiency`) |
| `## Formalization Notes` | Mathematical discrepancy notes |
