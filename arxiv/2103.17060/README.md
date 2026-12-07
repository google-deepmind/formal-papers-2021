# Formalization of *$\alpha$-Geodesical Skew Divergence* (`arXiv:2103.17060v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Masanari Kimura and Hideitsu Hino**, *$\alpha$-Geodesical Skew Divergence* (`arXiv:2103.17060v4`, DOI: `10.3390/e23050528`, *Entropy* 2021, 23(5):528), inside `namespace Papers.arxiv_2103_17060`.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source of Masanari Kimura and Hideitsu Hino, *$\alpha$-Geodesical Skew Divergence* (`preprint.tex`, `arXiv:2103.17060v4`, DOI `10.3390/e23050528`). Every item below includes both a formalized counterexample or witness under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2103_17060` and the repaired, formally proved theorem.

---

### 1. Convexity of $f_\alpha^{-1}$ for $\alpha > 1$ (`preprint.tex:238`)

- **Source statement**: `preprint.tex` line 238 states that the inverse function $f_\alpha^{-1}$ is convex when $\alpha \in [-1, 1]$ and concave when $\alpha \in (-\infty, -1] \cup (1, \infty)$.
- **Formalization note**: For $\alpha > 1$, the exponent $p(\alpha) = 2 / (1 - \alpha)$ is strictly negative, so $y \mapsto y^{2/(1-\alpha)}$ has positive second derivative $p(\alpha)(p(\alpha)-1) y^{p(\alpha)-2} > 0$ and is strictly convex on $(0, \infty)$, rather than concave.
- **Witness and repair (`Interpolation.lean`)**:
  - Disproof: `Papers.arxiv_2103_17060.not_concaveOn_fMeanGenInv_of_gt_one` ($\forall \alpha > 1,\ \neg\,\mathrm{ConcaveOn}\ \mathbb{R}\ (0,\infty)\ (\mathrm{fMeanGenInv}\ \alpha)$).
  - Amended statement: `Papers.arxiv_2103_17060.convexOn_fMeanGenInv` ($\mathrm{ConvexOn}\ \mathbb{R}\ (0,\infty)\ (\mathrm{fMeanGenInv}\ \alpha)$ for all $\alpha \ge -1$, covering both $[-1, 1]$ and $(1, \infty)$) and `Papers.arxiv_2103_17060.concaveOn_fMeanGenInv` for $\alpha \le -1$.

### 2. Endpoint Limits of Discrete $\alpha$-Divergence (`preprint.tex:396, 400`)

- **Source statement**: `preprint.tex` line 396 defines
  $$D_\alpha[\bm{p} \Vert \bm{q}] = \frac{4}{1 - \alpha^2}\Bigl(1 - \sum_i p_i^{\frac{1-\alpha}{2}} q_i^{\frac{1+\alpha}{2}}\Bigr),$$
  and line 400 comments that the KL-divergence $D_{\mathrm{KL}}[p \Vert q]$ corresponds to $\alpha = 1$.
- **Formalization note**: With $(1-\alpha)/2$ on $p_i$ and $(1+\alpha)/2$ on $q_i$, differentiating at $\alpha = \pm 1$ yields $\lim_{\alpha \to 1} D_\alpha[\bm{p} \Vert \bm{q}] = \sum_i q_i \log(q_i / p_i) = D_{\mathrm{KL}}[\bm{q} \Vert \bm{p}]$ and $\lim_{\alpha \to -1} D_\alpha[\bm{p} \Vert \bm{q}] = \sum_i p_i \log(p_i / q_i) = D_{\mathrm{KL}}[\bm{p} \Vert \bm{q}]$, matching Amari's $\delta$-divergence convention at $\delta = (1-\alpha)/2$.
- **Verified bridges (`InformationGeometryModels.lean`)**:
  - `Papers.arxiv_2103_17060.tendsto_alphaDivergenceVec_one`
  - `Papers.arxiv_2103_17060.tendsto_alphaDivergenceVec_neg_one`
  - `Papers.arxiv_2103_17060.alphaDivergenceVec_eq_deltaDivDensity` and `Papers.arxiv_2103_17060.alphaDivergenceVec_eq_deltaDiv`.

### 3. Normalization Factor in Definition of $\alpha$-Geodesic (`preprint.tex:453`)

- **Source statement**: `preprint.tex` lines 447–454 (`Definition 2.9`) write $r_i(t) = c(t) f_\alpha^{-1}((1-t)f_\alpha(p(x_i)) + t f_\alpha(q(x_i)))$ followed by $c(t) = 1 / \sum_{i=1}^n r_i(t)$.
- **Formalization note**: Since $r_i(t)$ already contains $c(t)$, defining $c(t)$ in terms of $r_i(t)$ is self-referential (whereas normalizing by the unnormalized $f$-interpolation sum makes $r_i(t)$ sum to $1$).
- **Amended definition and theorem (`GeodesicSkew.lean`, `InformationGeometryModels.lean`)**:
  - `Papers.arxiv_2103_17060.alphaGeodesicVec` divides $m_f^{(t,\alpha)}(p_i, q_i)$ by $\sum_j m_f^{(t,\alpha)}(p_j, q_j)$.
  - `Papers.arxiv_2103_17060.alphaGeodesicVec_pos` and `Papers.arxiv_2103_17060.sum_alphaGeodesicVec_eq_one` establish strict positivity and $\sum_i r_i(t) = 1$.

### 4. Closed-Form Expression at $\alpha = 3$ (`preprint.tex:496`)

- **Source statement**: `preprint.tex` line 496 states
  $$D_{\mathrm{GS}}^{(3,\lambda)}[p \Vert q] = D_{\mathrm{S}}^{(\lambda)}[p \Vert q] + H(p) + H(q).$$
- **Formalization note**: Since $m_f^{(\lambda, 3)}(p, q) = ((1-\lambda)/p + \lambda/q)^{-1} = pq / (\lambda p + (1-\lambda)q)$, the ratio $p / m_f^{(\lambda,3)}(p, q)$ equals $(\lambda p + (1-\lambda)q)/q$, giving
  $$D_{\mathrm{GS}}^{(3,\lambda)}[p \Vert q] = \int_{\mathcal{X}} p \log\frac{\lambda p + (1-\lambda)q}{q}\, d\mu.$$
  Notice also that $D_{\mathrm{GS}}^{(3,0)}[p \Vert q] = D_{\mathrm{KL}}[p \Vert p] = 0$, whereas $D_{\mathrm{S}}^{(0)}[p \Vert q] + H(p) + H(q) = H(p) + H(q) \neq 0$ in general; likewise the identity fails at $\lambda = 1/2$.
- **Witness and exact identity (`GeodesicSkew.lean`, `Properties.lean`)**:
  - Disproof: `Papers.arxiv_2103_17060.not_alphaGeodesicSkewDiv_three_eq_skew_add_entropy` (explicit Boolean witness at $\lambda = 1/2$, $p = (1/3, 2/3)$, $q = (1/4, 3/4)$).
  - Exact formula: `Papers.arxiv_2103_17060.alphaGeodesicSkewDiv_three_left`.

### 5. Subadditivity in $\alpha$ — Proposition 3.5 (`preprint.tex:610–620`)

- **Source statement**: `preprint.tex` lines 610–620 (Proposition 3.5) assert
  $$D_{\mathrm{GS}}^{(\alpha+\beta,\lambda)}[p \Vert q] \le D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q] + D_{\mathrm{GS}}^{(\beta,\lambda)}[p \Vert q]$$
  for all $\alpha, \beta \in \mathbb{R}$ and $\lambda \in [0, 1]$.
- **Formalization note**: Since $D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$ is monotonically increasing in $\alpha$ (`alphaGeodesicSkewDiv_mono_alpha`), the inequality can fail when $\alpha, \beta > 0$ (where $\alpha + \beta > \alpha, \beta$) and holds unconditionally when $-1 \le \beta \le 0$ (or symmetrically $-1 \le \alpha \le 0$).
- **Witness and repair (`Properties.lean`)**:
  - Disproof: `Papers.arxiv_2103_17060.exists_alphaGeodesicSkewDiv_add_gt` and `Papers.arxiv_2103_17060.not_subadditive_alphaGeodesicSkewDiv` at $\alpha = \beta = 1$, $\lambda = 1/10$ on `Bool`.
  - Amended statement: `Papers.arxiv_2103_17060.alphaGeodesicSkewDiv_add_le_of_nonpos` (for $-1 \le \beta \le 0$, $\lambda \in [0, 1]$, and finite KL divergence).

### 6. Endpoint Cases and Typo in $\alpha \to \pm\infty$ Limits — Lemmas 3.1 and 3.2 (`preprint.tex:638–696`)

- **Source statement**: `preprint.tex` lines 638–696 (`Lemma 3.1`, `Lemma 3.2`) state that $\lim_{\alpha \to \infty} D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q] = \int p \log(p / \min\{p,q\})\,d\mu$ and $\lim_{\alpha \to -\infty} D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q] = \int p \log(p / \max\{p,q\})\,d\mu$ hold for all $\lambda \in [0, 1]$ (with line 673 also printing $\lim_{\alpha \to \infty}$ in place of $\lim_{\alpha \to -\infty}$).
- **Formalization note**: At $\lambda = 0$, $D_{\mathrm{GS}}^{(\alpha, 0)}[p \Vert q] = 0$ for all $\alpha$, and at $\lambda = 1$, $D_{\mathrm{GS}}^{(\alpha, 1)}[p \Vert q] = D_{\mathrm{KL}}[p \Vert q]$ for all $\alpha$, neither of which equals the $\min$ or $\max$ limit whenever $p \neq q$ with $\int p \log(p/q) \neq 0$. Both limits hold for every interior $\lambda \in (0, 1)$.
- **Witnesses and repairs (`Properties.lean`)**:
  - Disproofs at $\lambda \in \{0, 1\}$: `Papers.arxiv_2103_17060.not_tendsto_alphaGeodesicSkewDiv_atTop_zero`, `Papers.arxiv_2103_17060.not_tendsto_alphaGeodesicSkewDiv_atTop_one`, `Papers.arxiv_2103_17060.not_tendsto_alphaGeodesicSkewDiv_atBot_zero`, `Papers.arxiv_2103_17060.not_tendsto_alphaGeodesicSkewDiv_atBot_one`.
  - Amended statements on $\lambda \in (0, 1)$: `Papers.arxiv_2103_17060.tendsto_alphaGeodesicSkewDiv_atTop` and `Papers.arxiv_2103_17060.tendsto_alphaGeodesicSkewDiv_atBot`.

### 7. Convexity and Strong Convexity — Theorem 3.1 (`preprint.tex:724–782`)

- **Source statement**: `preprint.tex` lines 724–782 (Theorem 3.1) assert that $D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$ is strongly convex in $p$ with respect to the total variation norm, with proof lines 728–781 claiming modulus $1$ (namely $\Delta \ge \frac{t(1-t)}{2}\|p_1 - p_0\|^2$) for all $\alpha, \lambda$.
- **Formalization note**: In `preprint.tex` line 728, the proof fixes $r \coloneqq m_f^{(\alpha,\lambda)}(p, q)$ as independent of $p$ when applying the second-order expansion to $D_{\mathrm{KL}}[p \Vert r]$. In reality, $r(x)$ depends on $p(x)$ unless $\lambda = 1$. Computing the exact second derivative of $p \mapsto p \log(p / m_f^{(\lambda,\alpha)}(p, q))$ yields the sharp classification:
  1. **Convexity**: holds for all $\alpha \ge -1$ and $\lambda \in [0, 1]$, and fails for every $\alpha < -1$ and $\lambda \in (0, 1)$.
  2. **Uniform strong convexity w.r.t. `tvDist`**: holds on $\alpha \in [1, 3]$ and $\lambda \in (0, 1]$ with sharp modulus $c = \lambda$ (in Mathlib, `MeasureTheory.tvDist` on probability measures with densities $p_0, p_1$ equals $\int |p_1 - p_0|\,d\mu$ directly without a $1/2$ prefactor, matching `preprint.tex` line 761 via `PosProbDensity.tvDist_toMeasure_eq_integral`, so the sharp quadratic lower bound is $\frac{t(1-t)}{2}\lambda\,\mathrm{tvDist}(p_1, p_0)^2$, recovering modulus $1$ at $\lambda = 1$, or equivalently $4\lambda$ under the $[0, 1]$-scaled convention $\frac{1}{2}\int |p_1 - p_0|\,d\mu$); uniform strong convexity with any $c > 0$ fails whenever $\lambda = 0$, $\alpha < 1$ ($\lambda < 1$), or $\alpha > 3$ ($\lambda < 1$), and $c > \lambda$ fails even at $\alpha = 1$.
- **Amended theorems and seven sharpness counterexamples across five boundary regimes (`StrongConvexity.lean`)**:
  - Repaired convexity & strong convexity: `Papers.arxiv_2103_17060.alphaGeodesicSkewDiv_convex`, `Papers.arxiv_2103_17060.alphaGeodesicSkewDiv_convex_of_lt_one`, `Papers.arxiv_2103_17060.alphaGeodesicSkewDiv_stronglyConvex`, `Papers.arxiv_2103_17060.klIntegral_stronglyConvex`.
  - Disproofs / sharpness witnesses:
    - $\lambda = 0$: `Papers.arxiv_2103_17060.not_strongConvex_zero_right`.
    - $c > \lambda$ at $\alpha = 1$ (and modulus $1$ for $\lambda < 1$): `Papers.arxiv_2103_17060.not_strongConvex_gt_lam_at_one`, `Papers.arxiv_2103_17060.not_strongConvex_modulus_one`.
    - $\alpha < -1$ non-convexity: `Papers.arxiv_2103_17060.not_convex_of_lt_neg_one`, `Papers.arxiv_2103_17060.not_convex_neg_three`.
    - $\alpha < 1$ ($\lambda < 1$) failure of uniform strong convexity: `Papers.arxiv_2103_17060.not_uniform_strongConvex_of_lt_one`.
    - $\alpha > 3$ ($\lambda < 1$) failure of uniform strong convexity: `Papers.arxiv_2103_17060.not_uniform_strongConvex_of_gt_three`.

### 8. Normalization Factor in Section 4 Exponential-Family Geodesics (`preprint.tex:806, 814, 820`)

- **Source statement**: `preprint.tex` lines 806 and 814 write $\psi(\lambda)$ in the geodesic expansion, and line 820 displays $p(\bm{x}; \bm{\theta}(\lambda)) = m_f^{(\lambda, 1)}(p(\bm{x}; \bm{\theta}_p), p(\bm{x}; \bm{\theta}_q))$, even though line 817 explicitly notes the normalization factor $c(\lambda) = \exp\{-\psi(\lambda)\}$.
- **Formalization note**: The quantity denoted $\psi(\lambda)$ in lines 806 and 814 is the excess log-partition $\psi((1-\lambda)\bm{\theta}_p + \lambda\bm{\theta}_q) - (1-\lambda)\psi(\bm{\theta}_p) - \lambda\psi(\bm{\theta}_q)$ (with $k(\bm{x})$ omitted in line 806), and omitting $c(\lambda) = e^{-\psi_{\mathrm{ex}}(\lambda)}$ in line 820 violates equality with the unnormalized geometric mean $m_f^{(\lambda,1)}$ whenever $\psi$ is strictly convex.
- **Witness and amended identity (`ExponentialMixture.lean`, `InformationGeometryModels.lean`)**:
  - Amended identities: `Papers.arxiv_2103_17060.ExponentialDensityFamily.log_geodesic_eq`, `Papers.arxiv_2103_17060.ExponentialDensityFamily.density_geodesic_eq_fInterp`.
  - Disproof of literal `preprint.tex` line 820 on `categoricalExpFamily 1`: `Papers.arxiv_2103_17060.not_categoricalExpFamily_density_geodesic_eq_fInterp`.

### 9. Vector-Space Closure, Infinite-Measure $L^r$, and Indiscernibles in Section 5 (`preprint.tex:860–962`)

- **Source statement**: Section 5 (`preprint.tex` lines 860–962) defines $\mathcal{F}_q = \{f_q^{(\alpha,\lambda)} \mid \alpha \in \mathbb{R}, \lambda \in [0, 1]\}$ and $\mathcal{F}_+ = \{f_q^{(\alpha,\lambda)} \mid \alpha \in \mathbb{R}, \lambda \in (0, 1], q \in \mathcal{P}\}$, states in Theorem 5.1 (`L871–932`) that $(\mathcal{F}_q, \|\cdot\|_p)/\mathcal{N}$ is a Banach space by arguing from upper boundedness and continuity to $L^p$ integrability, and states in Corollary 5.1 (`L950–962`) that $D_{\mathrm{GS}}^{(\alpha,\lambda)}[u \Vert q] = 0 \iff u = q$ for all $\alpha \in \mathbb{R}, \lambda \in (0, 1]$, so $(\mathcal{F}_+, \|\cdot\|_p)$ is a Banach space (note also Eq. (45), `preprint.tex` line 860, misplaces the outer $1/p$ exponent outside the integral sign rather than around the integral).
- **Formalization notes**:
  - **5A (Vector-space closure)**: Neither $\mathcal{F}_q$ nor $\mathcal{F}_+$ is closed under negation, scalar multiplication, addition, or containing $0 \in \mathcal{F}_+$.
  - **5B (Infinite-measure $L^r$ integrability)**: Boundedness and continuity of $f_q^{(\alpha,\lambda)}$ do not imply $L^r(\nu)$-integrability when the base measure $\nu$ over input densities is infinite.
  - **5C (Identity of indiscernibles for $\alpha < -1$)**: For $\alpha < -1$, $D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$ can vanish for distinct $p \neq q$ (since $f_\alpha^{-1}$ is concave, making the integrand change sign and allowing exact cancellation).
- **Witnesses and repaired Banach-space theorem (`FunctionSpace.lean`)**:
  - **5A disproofs**: `Papers.arxiv_2103_17060.not_neg_mem_genFamilyRef`, `Papers.arxiv_2103_17060.not_two_smul_mem_genFamilyRef`, `Papers.arxiv_2103_17060.not_add_self_mem_genFamilyRef`, `Papers.arxiv_2103_17060.not_neg_mem_genFamilyPos`, `Papers.arxiv_2103_17060.not_zero_mem_genFamilyPos`.
  - **5B disproof**: `Papers.arxiv_2103_17060.not_memLp_gsdProfile_of_infinite_measure`.
  - **5C disproofs**: `Papers.arxiv_2103_17060.exists_alphaGeodesicSkewDiv_eq_zero_ne_of_neg_three`, `Papers.arxiv_2103_17060.not_alphaGeodesicSkewDiv_eq_zero_iff_of_lt_neg_one`.
  - **Amended Theorem 5.1 & Corollary 5.1**: `Papers.arxiv_2103_17060.memLp_gsdProfile_of_memLp_klIntegral`, `Papers.arxiv_2103_17060.isComplete_closedSubmodule_via_riesz_fischer`, `Papers.arxiv_2103_17060.gsdBanachSpace`, `Papers.arxiv_2103_17060.instCompleteSpace_gsdBanachSpace`, `Papers.arxiv_2103_17060.gsdPosBanachSpace`, `Papers.arxiv_2103_17060.instCompleteSpace_gsdPosBanachSpace`, and `Papers.arxiv_2103_17060.boolSample_gsdLp_ne_zero` (together with `Papers.arxiv_2103_17060.alphaGeodesicSkewDiv_eq_zero_iff` in `Properties.lean` for $\alpha \ge -1, \lambda \in (0, 1]$).

### 10. Explicit Integrability, Codomain, and Regularity Hypotheses (`preprint.tex:249–386, 478–782`)

- **Codomain and finite-KL integrability (`GeodesicSkew.lean`, `Interpolation.lean`, `Properties.lean`, `StrongConvexity.lean`)**: Because $D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$ can take strictly negative values when $\alpha < -1$ (`exists_alphaGeodesicSkewDiv_neg_of_lt_neg_one`), `alphaGeodesicSkewDiv` is defined as an $\mathbb{R}$-valued Bochner integral rather than $[0, \infty]$-valued. Global theorems covering $\alpha \ge 1$, $\lambda = 1$, or the KL upper bound in Proposition 3.8 explicitly assume `klDivergence p.toNonneg q ≠ ∞` (equivalently `Integrable (fun x ↦ p x * Real.log (p x / q x)) μ`) so Bochner integrals are genuine and never default to `0`; unconditional counterparts (`alphaGeodesicSkewDiv_nonneg_of_Ico`, `alphaGeodesicSkewDiv_eq_zero_iff_of_Ico`, `alphaGeodesicSkewDiv_mono_alpha_of_lt_one`, `alphaGeodesicSkewDiv_strictMono_alpha_of_lt_one`, `continuousOn_alphaGeodesicSkewDiv_of_lt_one`, `tendsto_alphaGeodesicSkewDiv_atBot`, `alphaGeodesicSkewDiv_ge_integral_max_of_lt_one`, `alphaGeodesicSkewDiv_convex_of_lt_one`) are proved without KL-finiteness whenever $\alpha < 1$ and $\lambda \in [0, 1)$.
- **Parametric smoothness and domination (`StatisticalManifold.lean`, `ExponentialMixture.lean`)**: `ParametricDensityFamily` and `ExponentialDensityFamily` make explicit the $C^3$-regularity and local integrable domination hypotheses implicitly used in `preprint.tex` lines 249–386 and 401–429 for differentiating Fisher information and KL integrals under the integral sign. These hypotheses hold automatically on any finite sample space (`ParametricDensityFamily.ofFintype`) and are realized concretely by `categoricalExpFamily` and `categoricalMixFamily`.

## Source & Attribution

- **Title**: *$\alpha$-Geodesical Skew Divergence*
- **Author(s)**: Masanari Kimura, Hideitsu Hino
- **Copyright**: Copyright © 2021 Masanari Kimura, Hideitsu Hino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.17060 (`arXiv:2103.17060v4`); DOI: https://doi.org/10.3390/e23050528; Entropy. 2021; 23(5):528
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms and completeness**: All ten Lean modules in `Papers.arxiv_2103_17060` compile with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero conjectural hypotheses.
- **Full compiled source coverage**: Every mathematical definition, proposition, lemma, theorem, and corollary in the compiled LaTeX source (`preprint.tex`, lines 1–991) is formalized — including the Section 1 density spaces and classical divergences, Section 2 $f$-interpolation, discrete $\alpha$-divergence and $\alpha$-geodesics, statistical manifold connections (`Propositions 2.1–2.7`), $\alpha$-geodesical skew divergence and its symmetrization, Section 3 analytic properties (`Propositions 3.1–3.8`, `Lemmas 3.1–3.2`, `Theorem 3.1`), Section 4 exponential-family geodesic identities, and Section 5 Banach function spaces (`Theorem 5.1`, `Corollary 5.1`) — together with amended statements and concrete counterexamples for every source discrepancy detailed in `## Formalization Notes`.
- **Canonical carriers**: Probability densities and divergences connect via `MeasureTheory.Measure.withDensity` to `InformationTheory.klDiv`, `InformationTheory.jensenShannonDiv`, `InformationTheory.jeffreysDiv`, `MeasureTheory.tvDist`, `InformationTheory.deltaDiv` / `deltaDivDensity`, `InformationTheory.fisherMatrix` / `fisherBilin`, `MeasureTheory.Lp`, and `TauCeti.Manifold.ContMDiffNondegenerateMetric` / `alphaConnection`. Concrete finite models (`boolPosDensity`, `finPosDensity`, `categoricalExpFamily`, `categoricalMixFamily`, `categoricalExpFisherMetric`, `boolSampleFamily`) witness joint hypothesis satisfiability, strict Fisher positive definiteness, non-flatness, and nonvanishing Amari–Chentsov cubic form.
- **Figures and discussion**: Empirical plots (Figures 1, 2, and 4, `preprint.tex` lines 589–636, 934–940), conceptual schematic diagrams (Figures 3 and 5, lines 837–844, 942–948), and Section 6 (`Conclusions and Discussion`, lines 974–980) contain numerical illustrations, diagrams, and prose remarks without separate formal theorem statements; the underlying mathematical monotonicity, continuity, $\alpha$-geodesic representation, and non-flatness/Banach properties illustrated by the figures are formalized directly.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2103_17060/Defs.lean) | §1 (L89–165) | `PosProbDensity`, `NonnegProbDensity`, `klDivergence`, `jensenShannonDivergence`, `jeffreysDivergence`, `skewDivergence`, `boolPosDensity`, `finPosDensity` |
| [`GeodesicSkew.lean`](Papers/arxiv_2103_17060/GeodesicSkew.lean) | §2, §2.2–2.3 | `fMeanGen`, `fMeanGenInv`, `fInterp`, `alphaDivergenceVec`, `alphaRepr`, `dualEtaFromTheta`, `alphaGeodesicVec`, `alphaGeodesicSkewDiv`, `symmAlphaGeodesicSkewDiv` |
| [`Interpolation.lean`](Papers/arxiv_2103_17060/Interpolation.lean) | §2, §3 | `convexOn_fMeanGenInv`, `not_concaveOn_fMeanGenInv_of_gt_one`, `fInterp_anti_alpha`, `continuousOn_fInterp`, `tendsto_fInterp_*`, `integrable_alphaGeodesicSkewIntegrand_*` |
| [`Properties.lean`](Papers/arxiv_2103_17060/Properties.lean) | §3 Props 3.1–3.8, Lemmas 3.1–3.2 | `alphaGeodesicSkewDiv_nonneg`, `alphaGeodesicSkewDiv_eq_zero_iff`, `exists_alphaGeodesicSkewDiv_ne_swap`, `alphaGeodesicSkewDiv_mono_alpha`, `exists_alphaGeodesicSkewDiv_add_gt`, `continuousOn_alphaGeodesicSkewDiv`, `tendsto_alphaGeodesicSkewDiv_*` |
| [`StrongConvexity.lean`](Papers/arxiv_2103_17060/StrongConvexity.lean) | §3 Thm 3.1 | `alphaGeodesicSkewDiv_convex`, `alphaGeodesicSkewDiv_stronglyConvex`, `klIntegral_stronglyConvex`, `not_strongConvex_*`, `not_convex_*`, `not_uniform_strongConvex_*` |
| [`FunctionSpace.lean`](Papers/arxiv_2103_17060/FunctionSpace.lean) | §5 Thm 5.1, Cor 5.1 | `gsdProfile`, `genFamilyRef`, `genFamilyPos`, `not_*_mem_genFamily*`, `not_memLp_gsdProfile_of_infinite_measure`, `isComplete_closedSubmodule_via_riesz_fischer`, `gsdBanachSpace`, `gsdPosBanachSpace`, `boolSample_gsdLp_*` |
| [`StatisticalManifold.lean`](Papers/arxiv_2103_17060/StatisticalManifold.lean) | §2.1 Defs 2.2–2.6, Props 2.5–2.6 | `coordPartial`, `ParametricDensityFamily`, `fisherMatrix_scoreOp_eq`, `posDef_fisherMetricMatrix_iff_injective`, `leviCivitaChristoffel_eq_midpoint`, `alphaChristoffel_eq_expectation`, `IsCoordAlphaFlat` |
| [`ExponentialMixture.lean`](Papers/arxiv_2103_17060/ExponentialMixture.lean) | §2.1 Props 2.1–2.4, §4 | `ExponentialDensityFamily`, `isCoordAlphaFlat_one`, `isCoordAlphaFlat_neg_one_iff_zero`, `MixtureDensityFamily`, `isCoordAlphaFlat_neg_one`, `isCoordAlphaFlat_one_iff_zero`, `log_geodesic_eq`, `density_geodesic_eq_fInterp`, `alphaGeodesicSkewDiv_one_geodesic` |
| [`InformationGeometryModels.lean`](Papers/arxiv_2103_17060/InformationGeometryModels.lean) | §2.1 Prop 2.7, L396–471, §4 | `neg_coordPartial_klIntegral_eq_eChristoffel`, `tendsto_alphaDivergenceVec_*`, `alphaDivergenceVec_eq_deltaDiv*`, `coordPartial_alphaDualPotential`, `sum_alphaGeodesicVec_eq_one`, `categoricalExpFamily*`, `categoricalMixFamily*`, `not_categoricalExpFamily_density_geodesic_eq_fInterp` |
| [`CategoricalManifold.lean`](Papers/arxiv_2103_17060/CategoricalManifold.lean) | §2.1 statistical manifold realization | `categoricalExpFisherMetric`, `cubicForm_categoricalExpFisherMetric_flat_apply`, `isStatisticalConnection_categoricalExpFisherMetric_*`, `isLeviCivitaConnection_categoricalExpFisherMetric_alphaConnection_zero`, `cubicForm_categoricalExpFisherMetric_flat_ne_zero` |
