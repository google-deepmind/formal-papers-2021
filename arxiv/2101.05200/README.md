# On the Power of Standard Information for Tractability for $L_2$-Approximation in the Average Case Setting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wanting Lu and Heping Wang**, *"On the power of standard information for tractability for $L_2$-approximation in the average case setting"*, `arXiv:2101.05200v1` (*Journal of Complexity* 70 (2022), 101618).

## Formalization Notes

- **Title**: *On the power of standard information for tractability for $L_2$-approximation in the average case setting*
- **Authors**: Wanting Lu, Heping Wang
- **Source**: https://arxiv.org/abs/2101.05200 (`arXiv:2101.05200v1` / `arXiv:2101.05200`); *Journal of Complexity* 70 (2022), 101618, DOI: https://doi.org/10.1016/j.jco.2021.101618

None.

## Source & Attribution

- **Title**: *On the power of standard information for tractability for $L_2$-approximation in the average case setting*
- **Author(s)**: Wanting Lu, Heping Wang
- **Copyright**: Copyright © 2022 Wanting Lu, Heping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05200 (`arXiv:2101.05200v1` / `arXiv:2101.05200`); DOI: https://doi.org/10.1016/j.jco.2021.101618; *Journal of Complexity* 70 (2022), 101618
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, intermediate lemma, remark, theorem, and corollary of `main.tex` is formalized inside `namespace Papers.arxiv_2101_05200` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conjecture hypotheses:

- **Average-case $L_2$-approximation setting (Section 2.1)**: genuine measurable domains $D_d \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), probability densities $\rho_d$ (`IsProbDensityOn`), weighted Hilbert spaces $G_d = L_2(D_d, \rho_d(x)\,dx)$ (`MeasureTheory.Lp ℝ 2 (weightedL2Measure D ρ)`), separable Banach function spaces $F_d$ with continuous point evaluations (`IsLinearFunctionSpace`, `pointEvalCLM`), zero-mean Gaussian Borel measures $\mu_d$ (`ProbabilityTheory.IsGaussian`), continuous linear embeddings $\mathrm{APP}_d : F_d \to G_d$ (`IsAvgCaseL2Setting`), nonadaptive measurable algorithms using $\Lambda^{\mathrm{all}}$ vs $\Lambda^{\mathrm{std}}$, minimal average-case errors $e^{\mathrm{avg}}(n, d; \Lambda)$, trace-class covariance operator $C_{\nu_d}$ (`covOp`) and ordered singular/eigenvalues $\lambda_{k,d}$ (`covEigenvalue`), spectral characterization $e^{\mathrm{avg}}(n, d; \Lambda^{\mathrm{all}}) = (\sum_{k > n} \lambda_{k,d})^{1/2}$ over all measurable nonlinear algorithms, and information complexity $n^\star(\varepsilon, d; \Lambda)$ for $\star \in \{\mathrm{ABS}, \mathrm{NOR}\}$.
- **Tractability hierarchies and exponents (Section 2.2)**: full definitions and asymptotic filter characterizations of algebraic (`ALG-SPT`, `ALG-PT`, `ALG-QPT`, `ALG-UWT`, `ALG-WT`, `ALG-(s,t)-WT`, `IsIntractable`) and exponential (`EXP-SPT`, `EXP-PT`, `EXP-QPT`, `EXP-UWT`, `EXP-WT`, `EXP-(s,t)-WT`) tractability, together with the four `ℝ≥0∞`-valued exponents `algSptExponent`, `algQptExponent`, `expSptExponent`, and `expQptExponent`.
- **Christoffel-weighted least squares and main complexity bounds (Section 2.3 & Section 3)**: Christoffel sampling measure $\mu_{m,d}$, empirical Gram matrix concentration via Matrix Chernoff (Lemma 3.1 and Remark 3.2), weighted least squares estimator $S_{\mathrm{X}}^m$, Carathéodory product measurability and conditional-expectation node selection, Theorem 2.1 (`avgMinError_std_le_avgMinError_all`), and Theorem 2.2 (`exists_infoComplexity_std_le_rpow_four`, `exists_infoComplexity_std_le_rpow_oversamplingScale`) together with the explicit logarithmic complexity bounds.
- **Unconditional equivalences of algebraic and exponential tractability (Sections 4–5, Theorems 2.3–2.4, Corollary 2.5)**: unconditional equivalence between $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$ for all six algebraic tractability notions (Theorems 4.1–4.5, Theorem 2.3, solving Novak–Woźniakowski Open Problems 116–118), improved standard-information error decay under geometric eigenvalue decay (Theorem 5.1, solving Open Problem 115 (1)), unconditional equivalence for all six exponential tractability notions, equality of all `SPT` and `QPT` exponents across both `ABS` and `NOR` criteria (Theorems 5.2, 5.4–5.6, Theorem 2.4, Corollary 2.5), and the exact normalized `EXP-SPT` exponent characterization solving Open Problem 115 (2) (Remark 5.3).
- **Infinite-dimensional unit-cube Gaussian witnesses**: concrete nondegenerate zero-mean Gaussian cosine processes on $F_d = C([0, 1]^d, \mathbb{R})$ (`UnitCubeContinuousSpace d`) with trivial covariance kernel, realizing both the sharp exponential-decay regime (`expCosineGaussianMeasure`, with `expSptExponent = 1`) and the intractable flat-block regime (`flatBlockGaussianMeasure`).

## Module Map

All modules live under `Papers/arxiv-2101.05200/` and are re-exported by `Papers/arxiv-2101.05200.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2101.05200/Defs.lean` | Single-dimension carriers (`weightedL2Measure`, `IsProbDensityOn`, `IsLinearFunctionSpace`, `IsAvgCaseL2Setting`), `InfoClass`, `avgAlgoError`, `avgMinError`, `initialError`, `covOp`, `covEigenvalue`, `ErrorCriterion`, `criValue`, and `infoComplexity` (Subsection 2.1). |
| `Papers/arxiv-2101.05200/TractabilityDefs.lean` | Asymptotic filter `weakTractabilityFilter`, all twelve algebraic and exponential tractability predicates, `IsIntractable`, and the four tractability exponents (Subsection 2.2). |
| `Papers/arxiv-2101.05200/SpectralComplexity.lean` | Atomlessness and infinite-dimensionality of $L_2(D_d, \rho_d(x)\,dx)$ for $d \ge 1$, ordered covariance eigenvectors `covEigenvec`, optimal projection algorithm `optimalLinearAlgo`, and exact nonlinear minimal-error identity `(2.2-0)` (Subsection 2.1). |
| `Papers/arxiv-2101.05200/ChristoffelSampling.lean` | Christoffel weight, sampling density and measure, rescaled basis, random design/Gram matrices, Matrix Chernoff tail bound (Lemma 3.1), and logarithmic oversampling conditioning (Remark 3.2). |
| `Papers/arxiv-2101.05200/WeightedLeastSquares.lean` | Weighted least squares estimator $S_{\mathrm{X}}^m$, subspace reproduction and least-squares uniqueness, conditional $L_2$ residual bound `(3.111)`, joint product measurability, and sample-node existence (Section 3). |
| `Papers/arxiv-2101.05200/ErrorComplexity.lean` | Theorem 2.1 (`avgMinError_std_le_avgMinError_all`), unconditional `.std` convergence and `(2.4-1)`, logarithmic and polynomial complexity bounds of Theorem 2.2, and Theorem 5.1 (`avgMinError_std_le_of_sqrt_covEigenvalue_le`). |
| `Papers/arxiv-2101.05200/AlgebraicTractability.lean` | Theorems 4.1–4.5 and Theorem 2.3 establishing unconditional equivalence of `ALG-SPT`, `ALG-PT`, `ALG-QPT`, `ALG-WT`, `ALG-(s,t)-WT`, and `ALG-UWT` and equality of `algSptExponent` and `algQptExponent`. |
| `Papers/arxiv-2101.05200/ExponentialTractability.lean` | Theorems 5.2, 5.4–5.6, Remark 5.3, and Theorem 2.4 establishing unconditional equivalence of `EXP-SPT`, `EXP-PT`, `EXP-QPT`, `EXP-WT`, `EXP-(s,t)-WT`, and `EXP-UWT`, equality of `expSptExponent` and `expQptExponent`, and the Open Problem 115 (2) exponent identity. |
| `Papers/arxiv-2101.05200/Witnesses.lean` | Infinite-dimensional unit-cube continuous-function space $C([0, 1]^d, \mathbb{R})$ and nondegenerate zero-mean Gaussian cosine processes `expCosineGaussianMeasure` and `flatBlockGaussianMeasure`. |
| `Papers/arxiv-2101.05200/TractabilityEquivalence.lean` | Corollary 2.5 (`full_tractability_equiv_all_std`) across both `ABS` and `NOR` criteria, plus intended-domain tractability, exponent, and intractability theorems on `expCosineGaussianMeasure` and `flatBlockGaussianMeasure`. |
