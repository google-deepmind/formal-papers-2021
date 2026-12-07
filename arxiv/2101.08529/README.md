# Information Theoretic Results for Stationary Time Series and the Gaussian-Generalized von Mises Time Series (`arXiv:2101.08529v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Riccardo Gatto (2021), *Information theoretic results for stationary time series and the Gaussian-generalized von Mises time series* (`arXiv:2101.08529v1`).

All results are formally proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Six local discrepancies in the compiled preprint are documented with compiling counterexample theorems and repaired proofs in [Formalization Notes](#formalization-notes); all downstream theorems are proved in full.

## Source & Attribution

- **Title**: *Information theoretic results for stationary time series and the Gaussian-generalized von Mises time series*
- **Author(s)**: Riccardo Gatto
- **Copyright**: Copyright © 2021 Riccardo Gatto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08529 (`arXiv:2101.08529v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2101_08529` and are exported through `Papers/arxiv_2101_08529.lean`:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2101_08529/Defs.lean` | Sections 1, 2.2, 3.3 | Spectral and circular densities (`IsSpectralDensity`, `IsCircularDensity`), `GvM_k` densities (`gvmCircularDensity`, `gvmSpectralDensity`), integral constants (`gvmG`, `gvmH`, `gvmA`, `gvmB`), rotation matrix (`rotMatrix`), autocovariance function (`acvfOfSpectral`), constraints (`SatisfiesConstraint`), Toeplitz matrix (`acvfToeplitzMatrix`), sample a.c.v.f. (`sampleACVF`), exponential tilts, and spectral d.f. (`gvmSpectralDF`). |
| `Papers/arxiv_2101_08529/SpectralKL.lean` | Sections 1, 2.2 | Spectral KL divergence (`spectralKL`), scaling and Gibbs inequality, Shannon spectral entropy (`spectralEntropy`), classical circular entropy identity (`classicalCircularEntropy_eq_log_two_pi_sub_kl`), and **Theorem 1** (`theorem_c100_part1`, `theorem_c100_part2`, `theorem_c100_of_shift_invariant`). |
| `Papers/arxiv_2101_08529/SpectralEntropy.lean` | Section 2.2 | Unshifted-`h₁` counterexamples for Theorem 1, **Corollary 1** (`corollary_c22_part1`–`corollary_c22_part4`), **Example 1** (von Mises entropy, a.c.v.f. Eq. (19), and repaired axial symmetry characterization), and non-vacuity witness (`theorem_c100_corollary_c22_nonvacuous`). |
| `Papers/arxiv_2101_08529/StationaryProcess.lean` | Sections 2.1, 2.3 | Herglotz representation on `(-π, π]` (`herglotz_iff_existsUnique_measure_Ioc`), real block covariance kernel and matrix (`radSymmCovKernel`, `realBlockCovMatrix`, `sigmaK`), strict positive definiteness (`posDef_sigmaK_of_strictPos_spectralDensity`), canonical strictly stationary centered radially symmetric Gaussian time series (`radSymmGaussianLaw`, `radSymmGaussianSeries`), a.c.v.f. characterization (`acvf_iff_isPositiveDefiniteSub`), and Cramér–Rozanov spectral representation with zero-mean orthogonal increments (`gaussianGvM_cramerRozanov`). |
| `Papers/arxiv_2101_08529/TemporalEntropy.lean` | Section 2.3 | Multivariate Gaussian differential entropy (`shannonDiffEntropy_multivariateGaussianPDFReal`, `temporalEntropy_multivariateGaussian_eq`), multivariate Gaussian maximum entropy property with exact KL gap and unique attainment, shift invariance under strict stationarity, constraint-determined block covariance `constraintACVF`, **Theorem 2** (`theorem_t200_part1`, `theorem_t200_part2`), simultaneous spectral and temporal max-entropy of Gaussian-`GvM_k` over all competing processes matching `C_1, ..., C_k` (`gaussianGvM_dual_maxEntropy`), and non-vacuity witnesses (`theorem_t200_nonvacuous`, `theorem_t200_nonvacuous_complex`). |
| `Papers/arxiv_2101_08529/Gvm2Series.lean` | Section 3.1 | Modified Bessel series expansions for `G_r^{(2)}` and `H_r^{(2)}` (`hasSum_gvmGUnif_two`, `hasSum_gvmHUnif_two`), positive-even `ep_r` counterexamples and agreement for `r = 0` / odd `r`, large-order and Stirling `1 + O(r⁻¹)` asymptotics of `I_r(z)` (`besselI_large_order_asymp`, `besselI_large_order_isBigO`, `besselI_stirling_asymp`, `besselI_stirling_isBigO`), and rapid decay of `G_r^{(2)}` and `H_r^{(2)}` to zero. |
| `Papers/arxiv_2101_08529/Estimation.lean` | Section 3.2 | Periodogram representation and nonnegativity (`periodogram_eq_norm_sq`), Burg entropy identity (`burgEntropy_eq_kl`, Eq. (27)), trigonometric method-of-moments estimating equations (`estimatingEq_iff`, Eq. (28)), `vM` estimating equations (Example 2, Eq. (29)) and Amos monotonicity/invertibility (`example_vm_estimatingEq`, `deriv_gvmAUnif_one_pos`, `existsUnique_gvmAUnif_one_eq`), and `GvM_2` axial symmetry with axis angle `μ₁` (`gvm2_axialSymmetry_iff`, `gvm2_axialSymmetry_axis`, `gvm2_axialSymmetry_exists_iff`) and simplified estimating equations (Example 3, `example_gvm2_estimatingEq_symm`). |
| `Papers/arxiv_2101_08529/SpectralDF.lean` | Section 3.3 | Absolute summability of `GvM_k` autocovariances (`summable_norm_acvfOfSpectral_gvm`), complex and real Fourier series of `f_σ^{(k)}` (`hasSum_gvmSpectralDensity_fourier`, `gvmSpectralDensity_eq_tsum_acvf`, `gvmSpectralDensity_eq_tsum`), and uniform convergence of the integrated series for `F_σ^{(k)}` (`tendstoUniformly_gvmSpectralDF_series`, `tendstoUniformly_gvmSpectralDF_from_zero`). |

## Scope Notes

- Section 4 (`Concluding remarks`) consists of prose commentary and literature remarks without numbered mathematical theorems.
- Every formalizable definition, equation, theorem, corollary, and example in Sections 1–3 of `arxiv.tex` is formalized on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`InformationTheory.klDiv`, `InformationTheory.shannonDiffEntropy`, `ProbabilityTheory.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`, `ProbabilityTheory.gaussianProcessLaw`, `TauCeti.IsPositiveDefiniteSub`, `ProbabilityTheory.cramerRozanovMeasure`, `Real.besselI`, `Real.besselIRatio`, and `AddCircle`).

## Formalization Notes

Source: Riccardo Gatto, *Information theoretic results for stationary time series and the Gaussian-generalized von Mises time series* (`arXiv:2101.08529v1`, `arxiv.tex`).

All six items below are local discrepancies in the compiled preprint that are formally counterexampled under standard Lean axioms and cleanly repaired, with all downstream results proved in full.

---

### 1. Classical circular Shannon entropy identity (`arxiv.tex:387-389`, Section 1)

- **Printed statement**: For a circular density $f_1$ over $(-\pi, \pi]$,
  $$-\int_{-\pi}^{\pi} \log f_1(\theta)\, f_1(\theta)\,\mathrm{d}\theta = -(2\pi)^{-1} - I(f_1 \mid u_1).$$
- **Discrepancy**: The constant term should be $\log(2\pi)$, not $-(2\pi)^{-1}$, because
  $$-\int_{-\pi}^{\pi} \log f_1(\theta)\, f_1(\theta)\,\mathrm{d}\theta = -\int_{-\pi}^{\pi} \log\frac{f_1(\theta)}{(2\pi)^{-1}} f_1(\theta)\,\mathrm{d}\theta - \log\big((2\pi)^{-1}\big)\int_{-\pi}^{\pi} f_1(\theta)\,\mathrm{d}\theta = \log(2\pi) - I(f_1 \mid u_1).$$
- **Counterexample**: `Papers.arxiv_2101_08529.classicalCircularEntropy_paper_formula_counterexample` (`Papers/arxiv_2101_08529/SpectralKL.lean`) evaluates both sides at the uniform circular density $f_1 = u_1$, where the LHS equals $\log(2\pi) > 0$ while the printed RHS equals $-(2\pi)^{-1} < 0$.
- **Repair**: `Papers.arxiv_2101_08529.classicalCircularEntropy_eq_log_two_pi_sub_kl` proves $-\int_{-\pi}^{\pi} \log f_1(\theta)\, f_1(\theta)\,\mathrm{d}\theta = \log(2\pi) - I(f_1 \mid u_1)$ for every circular density $f_1$ with finite $I(f_1 \mid u_1)$.

---

### 2. Unshifted reference density $h_1$ in Theorem 1 (`arxiv.tex:670-714`, Eqs. (13)–(15))

- **Printed statement**: In Theorem 1 (Kullback–Leibler closest spectral distribution), the normalizing constant $G_0^{(k)}$ in Eqs. (13) and (15) and the ratios $A_r^{(k)}, B_r^{(k)}$ in Eq. (14) are written with the unshifted reference circular density $h_1(\theta)$ rather than the shifted density $h_1(\theta + \mu_1)$.
- **Discrepancy**: Changing variables $\alpha = \theta - \mu_1$ in the exponential tilt $\exp\big(\sum_{j=1}^k \kappa_j \cos j(\theta - \mu_j)\big) h_\sigma(\theta)$ transforms $h_1(\theta)$ to $h_1(\alpha + \mu_1)$. When $h_1$ is not invariant under translation by $\mu_1$, evaluating $G_0^{(k)}, A_r^{(k)}, B_r^{(k)}$ at the unshifted $h_1$ causes the density (13) to fail total-mass normalization $\sigma^2$ and causes the lower bound (15) to fail.
- **Counterexamples**: On the circular density $h_1(\theta) = (1 - \tfrac{1}{2}\cos\theta)/(2\pi)$ with $\sigma = 1$, $k = 1$, $\mu_1 = \pi$:
  - `Papers.arxiv_2101_08529.theorem_c100_unshifted_mass_counterexample` (`Papers/arxiv_2101_08529/SpectralEntropy.lean`) shows that at $\kappa_1 = 1$, the unshifted tilt (13) has total mass strictly different from $\sigma^2 = 1$.
  - `Papers.arxiv_2101_08529.theorem_c100_unshifted_kl_ineq_counterexample` (`Papers/arxiv_2101_08529/SpectralEntropy.lean`) exhibits $\kappa_1 > 0$ solving the unshifted moment equation (14) for $\psi_1 = -1/4$ while $g = h_1$ satisfies $\mathcal{C}_1$ and $I(h_1 \mid h_1) = 0$ is strictly smaller than the printed LHS of (15).
- **Repair**: Evaluating $G_0^{(k)}, A_r^{(k)}, B_r^{(k)}$ at the shifted density $\theta \mapsto h_1(\theta + \mu_1)$ makes Theorem 1 hold for every reference spectral density $h_\sigma$ (`Papers.arxiv_2101_08529.theorem_c100_part1` and `theorem_c100_part2` in `SpectralKL.lean`). When $h_1$ is shift-invariant by $\mu_1$ (in particular for uniform $h_1 = u_1$ in Corollary 1), the shifted and unshifted formulas coincide (`theorem_c100_of_shift_invariant`).

---

### 3. Axial symmetry of the von Mises spectral density (`arxiv.tex:860-863`, Section 2.2, Example 1, Eq. (19))

- **Printed statement**: For $\kappa_1 > 0$ and $\mu_1 \in (-\pi, \pi]$, the vM spectral distribution is axially symmetric about the origin (equivalently, the $\mathrm{GvM}_1$ time series is real-valued) iff $\mu_1 = 0$.
- **Discrepancy**: Because $\cos(\theta - \pi) = -\cos\theta$ is even in $\theta$, the value $\mu_1 = \pi \in (-\pi, \pi]$ also yields axial symmetry about the origin and real-valued autocovariances ($\sin(r\pi) = 0$ for all $r \ge 1$).
- **Counterexample**: `Papers.arxiv_2101_08529.example_vm_axialSymmetry_counterexample` (`Papers/arxiv_2101_08529/SpectralEntropy.lean`) verifies at $\sigma = 1$, $\mu_1 = \pi$, $\kappa_1 = 1$ that $f_1^{(1)}(-\theta) = f_1^{(1)}(\theta)$ for all $\theta$ and $\operatorname{Im}\psi^{(1)}(r) = 0$ for all $r \in \mathbb{Z}$, while $\mu_1 = \pi \ne 0$.
- **Repair**: `Papers.arxiv_2101_08529.example_vm_axialSymmetry_iff` proves that for $\kappa_1 > 0$ and $\mu_1 \in (-\pi, \pi]$, axial symmetry about $0$ (and equivalently $\operatorname{Im}\psi^{(1)}(r) = 0$ for all $r \ge 1$) holds iff $\mu_1 = 0 \lor \mu_1 = \pi$.

---

### 4. Double-counted `ep_r` term in the $\mathrm{GvM}_2$ Bessel series (`arxiv.tex:1149-1163`, Section 3.1, Eqs. (25)–(26))

- **Printed statement**: Equations (25) and (26) express $G_r^{(2)}(\delta, \kappa_1, \kappa_2)$ and $H_r^{(2)}(\delta, \kappa_1, \kappa_2)$ with a separate leading term $\pm I_0(\kappa_1) I_{r/2}(\kappa_2) \{\cos,\sin\}(r\delta)\, \mathrm{ep}_r$ in addition to $\sum_{j=1}^{\infty} \{\cos,\sin\}(2j\delta) I_j(\kappa_2) (I_{2j+r}(\kappa_1) \pm I_{|2j-r|}(\kappa_1))$.
- **Discrepancy**: When $r$ is positive and even, the $j = r/2 \ge 1$ summand inside $\sum_{j=1}^\infty$ already contains $I_{|2(r/2)-r|}(\kappa_1) = I_0(\kappa_1)$, so the leading $\mathrm{ep}_r$ term double-counts $\pm I_0(\kappa_1) I_{r/2}(\kappa_2) \{\cos,\sin\}(r\delta)$.
- **Counterexamples**: At $r = 2$ and $\kappa = (0, 1)$ (`Papers/arxiv_2101_08529/Gvm2Series.lean`):
  - `Papers.arxiv_2101_08529.gvmG2_paper_series_counterexample` ($\delta = 0$) shows $G_2^{(2)} = I_1(1)$ while the printed RHS of (25) equals $2 I_1(1)$.
  - `Papers.arxiv_2101_08529.gvmH2_paper_series_counterexample` ($\delta = \pi/4$) shows $H_2^{(2)} = -I_1(1)$ while the printed RHS of (26) equals $-2 I_1(1)$.
- **Repair**: Omitting the redundant $\mathrm{ep}_r$ term yields exact identities for all $r \in \mathbb{N}$ (`hasSum_gvmGUnif_two`, `gvmGUnif_two_eq_tsum`, `hasSum_gvmHUnif_two`, `gvmHUnif_two_eq_tsum`); for $r = 0$ or odd $r$, $\mathrm{ep}_r = 0$ so the printed equations hold unchanged (`gvmGUnif_two_paper_formula_of_zero_or_odd`, `gvmHUnif_two_paper_formula_of_zero_or_odd`).

---

### 5. Constant term `1` vs `σ²` in intermediate real Fourier series of $f_\sigma^{(k)}$ (`arxiv.tex:1311-1312`, Section 3.3)

- **Printed statement**: The middle line of the Fourier expansion of $f_\sigma^{(k)}(\theta)$ writes
  $$\frac{1}{2\pi}\left(1 + 2\sum_{r=1}^{\infty}\big(\operatorname{Re}\psi^{(k)}(r)\cos r\theta + \operatorname{Im}\psi^{(k)}(r)\sin r\theta\big)\right).$$
- **Discrepancy**: The $r = 0$ Fourier coefficient is $\psi^{(k)}(0) = \sigma^2$, not $1$ (the following line at `arxiv.tex:1314-1317` factors $\sigma^2/(2\pi)$ out in front of $1 + 2\sum_{r=1}^\infty \cdots$ and is correct).
- **Counterexample**: `Papers.arxiv_2101_08529.gvmSpectralDensity_paper_middle_counterexample` (`Papers/arxiv_2101_08529/SpectralDF.lean`) evaluates at $\sigma = 2$, $k = 1$, $\mu = (0)$, $\kappa = (0)$, $\theta = 0$, where $f_2^{(1)}(0) = 2/\pi$ whereas the printed middle line evaluates to $(2\pi)^{-1}$.
- **Repair**: `hasSum_gvmSpectralDensity_acvf` and `gvmSpectralDensity_eq_tsum_acvf` prove the exact real Fourier expansion with constant term $\sigma^2$, and `gvmSpectralDensity_eq_tsum` proves the final rotated form at `arxiv.tex:1314-1317`.

---

### 6. Lower integration endpoint in the spectral distribution function series (`arxiv.tex:1325-1340`, Section 3.3)

- **Printed statement**: For $F_\sigma^{(k)}(\theta) = \int_{-\pi}^{\theta} f_\sigma^{(k)}(\alpha)\,\mathrm{d}\alpha$ (note also the variable typo $\int_{-\pi}^{\alpha} \cdots \mathrm{d}\alpha$ at `arxiv.tex:1328`), the printed series at `arxiv.tex:1333-1338` is
  $$\frac{\sigma^2}{2\pi}\left(\theta + 2\sum_{r=1}^{\infty}\frac{1}{r}\Big[A_r^{(k)}\big(\sin r(\theta - \mu_1) + \sin r\mu_1\big) - B_r^{(k)}\big(\cos r(\theta - \mu_1) - \cos r\mu_1\big)\Big]\right).$$
- **Discrepancy**: Evaluating the antiderivative of the Fourier series at endpoints $0$ and $\theta$ gives $\int_0^\theta f_\sigma^{(k)}(\alpha)\,\mathrm{d}\alpha$, not $F_\sigma^{(k)}(\theta) = \int_{-\pi}^{\theta} f_\sigma^{(k)}(\alpha)\,\mathrm{d}\alpha$. Integrating from $-\pi$ to $\theta$ replaces $\theta$ with $\theta + \pi$ and evaluates the lower endpoint at $-\pi$ (introducing $(-1)^r$ signs on $\sin r\mu_1$ and $\cos r\mu_1$).
- **Counterexample**: `Papers.arxiv_2101_08529.gvmSpectralDF_paper_series_counterexample` (`Papers/arxiv_2101_08529/SpectralDF.lean`) evaluates at $k = 1$, $\sigma = 1$, $\mu = (0)$, $\kappa = (0)$, $\theta = 0$, where $F_1^{(1)}(0) = 1/2$ whereas the printed series equals $0$.
- **Repair**: `tendstoUniformly_gvmSpectralDF_series` and `tendstoUniformlyOn_gvmSpectralDF_series` prove uniform convergence of the repaired series to $F_\sigma^{(k)}(\theta) = \int_{-\pi}^{\theta} f_\sigma^{(k)}(\alpha)\,\mathrm{d}\alpha$, while `tendstoUniformly_gvmSpectralDF_from_zero` proves that the paper's printed series converges uniformly to $\int_0^{\theta} f_\sigma^{(k)}(\alpha)\,\mathrm{d}\alpha$.
