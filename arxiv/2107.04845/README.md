# Formalization of *A test for normality and independence based on characteristic function*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the formalization of Wiktor Ejsmont, Bojana Milošević, and Marko Obradović, *"A test for normality and independence based on characteristic function"* (`arXiv:2107.04845`, `main.tex`), three minor formula discrepancies in the compiled LaTeX source were identified, repaired in the formalized theorems, and refuted via compiling counterexamples in `Papers/arxiv_2107_04845/Errata.lean`.

### 1. Spherical $L^2$ Characteristic-Function Upper Bound (`main.tex` Section 3, L259–261)

- **Source statement**: In Section 3 (`main.tex` L259–261), immediately after `\eqref{pstaccalkowa}`, the paper writes:
  $$\int_{S_{n+m}} \lvert \varphi_{\mathbf{X}}(a)\varphi_{\mathbf{Y}}(b) - e^{-\frac{1}{2}} \rvert^2 \, dS_{n+m} \le (1 - e^{-\frac{1}{2}})^2 \lvert S_{n+m} \rvert.$$
- **Note**: Because $\varphi_{\mathbf{X}}(a)\varphi_{\mathbf{Y}}(b) \in \mathbb{C}$ is complex-valued with modulus at most $1$ rather than real-valued in $[e^{-1/2}, 1]$, the triangle inequality gives $\lvert \varphi_{\mathbf{X}}(a)\varphi_{\mathbf{Y}}(b) - e^{-1/2} \rvert \le 1 + e^{-1/2}$, yielding the sharp upper bound $(1 + e^{-1/2})^2 \lvert S_{n+m} \rvert$ rather than $(1 - e^{-1/2})^2 \lvert S_{n+m} \rvert$.
- **Amended theorem & counterexample**:
  - Repaired upper bound: `Papers.arxiv_2107_04845.sphere_charFun_integral_le` in `Papers/arxiv_2107_04845/Characterization.lean`.
  - Counterexample: `Papers.arxiv_2107_04845.exists_counterexample_sphere_charFun_bound` in `Papers/arxiv_2107_04845/Errata.lean` takes $m = n = 1$ with independent variables $X, Y \sim \frac{81}{100}\delta_{10/9} + \frac{19}{100}\delta_0$ (satisfying independence, nondegeneracy, and $\mathbb{E}[X^2] = \mathbb{E}[Y^2] = 1$), for which the integral over $S_2$ exceeds $\frac{256}{625}\pi > 2\pi(1 - e^{-1/2})^2$.

### 2. Prefactor in the Proof of Proposition 4.1 (`main.tex` Section 4, L325)

- **Source statement**: In the proof of Proposition 4.1 (`main.tex` L325), the paper writes:
  $$M_1 = 2\pi N \int \left\lvert \frac{1}{N^2}\sum_{i,j} e^{i(a_1 \tilde{X}_i + a_2 \tilde{X}_j)} - e^{-\frac{1}{2}} \right\rvert^2 dS_2(a, b).$$
- **Note**: By `\eqref{Mm}` (`main.tex` L302), $M_1$ is $N$ times the unnormalized surface integral over $S_2$; the factor $2\pi$ arises only after evaluating the constant term $\int_{S_2} e^{-1}\,dS_2 = 2\pi e^{-1}$ and the angular integrals $\int_0^{2\pi} \cos(x\cos\alpha + y\sin\alpha)\,d\alpha = 2\pi J_0(\sqrt{x^2+y^2})$. Thus the proposition statement `\eqref{M1}` (`main.tex` L318) is exact, whereas the intermediate display at L325 carries an extraneous factor of $2\pi$.
- **Amended theorem & counterexample**:
  - Repaired derivation: `Papers.arxiv_2107_04845.univariateTestStat_eq_besselJ` in `Papers/arxiv_2107_04845/UnivariateTest.lean`.
  - Counterexample: `Papers.arxiv_2107_04845.refute_univariateTestStat_extra_two_pi_prefactor` in `Papers/arxiv_2107_04845/Errata.lean` verifies the inequality on the standardized two-point sample $(1, -1)$ ($N = 2$, sample mean $0$, sample variance $1$).

### 3. Omitted Sample-Size Factor $N$ in the Cosine Expansion of $M_2$ (`main.tex` Section 5, L465)

- **Source statement**: In Section 5 (`main.tex` L464–466), the paper writes:
  $$M_2 = N \int \left\lvert \frac{1}{N^2}\sum_{j,k} e^{i(a_1\tilde{X}_{j1}+a_2\tilde{X}_{j2}+b_1\tilde{X}_{k1}+b_2\tilde{X}_{k2})} - e^{-\frac{1}{2}} \right\rvert^2 dS_4(a, b) = \int \Bigg(\frac{1}{N^4}\sum_{i,j,k,l}\cos(\dots) - \frac{2e^{-\frac{1}{2}}}{N^2}\sum_{i,j}\cos(\dots) + e^{-1}\Bigg) dS_4(a, b).$$
- **Note**: Expanding the squared modulus inside the integral preserves the leading sample-size factor $N$ from `\eqref{Mm}` (`main.tex` L302), which was inadvertently dropped on the second line of the display at L465.
- **Amended theorem & counterexample**:
  - Amended identity: `Papers.arxiv_2107_04845.bivariateTestStat_eq_cos_integral` in `Papers/arxiv_2107_04845/UnivariateTest.lean`.
  - Counterexample: `Papers.arxiv_2107_04845.refute_bivariate_omitted_sample_size` in `Papers/arxiv_2107_04845/Errata.lean` verifies the inequality on the standardized $2 \times 2$ sample matrix with rows $(1, 1)$ and $(-1, -1)$.

## Source & Attribution

- **Title**: *A test for normality and independence based on characteristic function*
- **Author(s)**: Wiktor Ejsmont, Bojana Milošević, Marko Obradović
- **Copyright**: Copyright © 2021 Wiktor Ejsmont, Bojana Milošević, Marko Obradović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04845 (`arXiv:2107.04845v1`); DOI: https://doi.org/10.1007/s00362-022-01365-1; Springer Mathematics Journals (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization proves all mathematical results of Wiktor Ejsmont, Bojana Milošević, and Marko Obradović, *"A test for normality and independence based on characteristic function"* (`arXiv:2107.04845`, `main.tex`), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero non-standard axioms:

1. **Characterization of multivariate normality and independence (Section 2)**:
   - Theorem 2.1 (``, `main.tex` L146–152): if $(\mathbf{X}, A)$ and $(\mathbf{Y}, B)$ are independent with positive dimensions $m, n > 0$ and at least one nondegenerate coordinate among $X_1, \dots, X_m, Y_1, \dots, Y_n$ (generalizing nondegeneracy of every coordinate), and the distribution of $\langle a, \mathbf{X} \rangle + \langle b, \mathbf{Y} \rangle + A + B$ depends only on $\lVert a \rVert^2 + \lVert b \rVert^2$, then $X_1, \dots, X_m, Y_1, \dots, Y_n$ are mutually independent and identically distributed $\mathcal{N}(0, v)$ for some $v > 0$.
   - Proposition 2.2 (``, `main.tex` L206–216): under independence, at least one nondegenerate coordinate, and at least one coordinate with unit second moment (generalizing nondegeneracy of every coordinate and $\mathbb{E}[X_i^2] = \mathbb{E}[Y_j^2] = 1$), the distribution of $\langle a, \mathbf{X} \rangle + \langle b, \mathbf{Y} \rangle$ is constant on the unit sphere $\lVert a \rVert^2 + \lVert b \rVert^2 = 1$ if and only if $X_1, \dots, X_m, Y_1, \dots, Y_n$ are i.i.d. $\mathcal{N}(0, 1)$.
2. **Spherical $L^2$ characteristic-function criterion and test statistic $M_m$ (Section 3)**:
   - Equation `\eqref{pstaccalkowa}` (`main.tex` L253–258): vanishing of $\int_{S_{m+n}} \lvert \varphi_{\mathbf{X}}(a)\varphi_{\mathbf{Y}}(b) - e^{-1/2} \rvert^2 \, dS_{m+n}$ is equivalent to pointwise equality $\varphi_{\mathbf{X}}(a)\varphi_{\mathbf{Y}}(b) = e^{-1/2}$ on $S_{m+n}$, and holds whenever $X_1, \dots, X_m, Y_1, \dots, Y_n$ are i.i.d. $\mathcal{N}(0, 1)$.
   - Repaired upper bound (`main.tex` L259–261): $\int_{S_{m+n}} \lvert \varphi_{\mathbf{X}}(a)\varphi_{\mathbf{Y}}(b) - e^{-1/2} \rvert^2 \, dS_{m+n} \le (1 + e^{-1/2})^2 \lvert S_{m+n} \rvert$.
   - Empirical test statistic $M_m$ (`\eqref{Mm}`, `main.tex` L264–308): columnwise $z$-score standardization, nonnegativity, coordinate sign-reflection invariance, and full nondegenerate columnwise affine invariance $X_{k, j} \mapsto c_j X_{k, j} + d_j$ ($c_j \ne 0$).
3. **Closed-form Bessel $J_0$ representation of $M_1$ and bivariate $M_2$ expansion (Sections 4–5)**:
   - Harmonic-addition identity $\int_0^{2\pi} \cos(x \cos\theta + y \sin\theta)\,d\theta = 2\pi J_0(\sqrt{x^2 + y^2})$ (`main.tex` L343–364).
   - Proposition 4.1 (``, `main.tex` L314–321): closed-form expression of $M_1$ in terms of the Bessel function of the first kind $J_0$.
   - Bivariate cosine expansion of $M_2$ over $S_4$ (with the omitted sample-size factor $N$ restored relative to `main.tex` L465) and invariance of $M_2$ under negating the second column (`main.tex` L529).

The Monte Carlo power tables (Tables 1–3) and benchmark density listings ($g_1$–$g_8$) in Sections 4–5 are empirical simulation material outside the scope of formalization.

## Module Inventory

All declarations reside in `namespace Papers.arxiv_2107_04845`:

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_04845/Auxiliary.lean` | Sections 2–3 (`\eqref{Mm}`, `main.tex` L133–140, L192–196, L264–308) | `concatEuclideanEquiv`, `doubleEuclideanEquiv`, `doubleSplitLeft`, `doubleSplitRight`, `signFlipEquiv`, `exp_cauchy_continuousOn_Ici`, `integral_sq_gaussianReal_zero`, `not_ae_eq_const_gaussianReal_of_pos`, `standardizeSampleVec`, `standardizeColumns`, `normalityTestStatFromStd`, `normalityTestStat`, `normalityTestStat_columnwise_affine_invariant` |
| `Papers/arxiv_2107_04845/Characterization.lean` | Sections 2–3 (``, ``, `\eqref{pstaccalkowa}`, `main.tex` L146–261) | `ejsmont_normal_characterization`, `sphere_constant_law_iff_iid_stdNormal`, `sphere_charFun_integral_eq_zero_iff`, `sphere_charFun_integral_eq_zero_of_iid_stdNormal`, `sphere_charFun_integral_le`, `exists_witness_normal_characterization` |
| `Papers/arxiv_2107_04845/UnivariateTest.lean` | Sections 4–5 (``, `main.tex` L314–364, L464–466, L529) | `integral_cos_linear_comb_eq_besselJ`, `univariateTestStat_eq_besselJ`, `univariateNormalityTestStat_eq_besselJ`, `bivariateTestStat_eq_cos_integral`, `bivariateTestStat_neg_col2`, `univariateTestStat_two_point` |
| `Papers/arxiv_2107_04845/Errata.lean` | Sections 3–5 (`main.tex` L259–261, L325, L465) | `exists_counterexample_sphere_charFun_bound`, `refute_univariateTestStat_extra_two_pi_prefactor`, `refute_bivariate_omitted_sample_size` |
| `Papers/arxiv_2107_04845.lean` | Root re-export | Imports and re-exports all four modules |

## Statement Discrepancies

Three minor formula discrepancies in `main.tex` were identified, repaired in the main formalization theorems, and explicitly shown not to hold as stated via counterexample in `Papers/arxiv_2107_04845/Errata.lean`; see `## Formalization Notes` for full details.
