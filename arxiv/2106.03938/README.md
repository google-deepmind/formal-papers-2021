# $L^2$ Estimate for Polynomials of the Laplace Operator with Gaussian Measure

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`) of the preprint by Shaoyu Dai, Yang Liu, and Yifei Pan.

## Source & Attribution

- **Title**: *$L^2$ estimate for polynomials of the Laplace operator with Gaussian measure*
- **Author(s)**: Shaoyu Dai, Yang Liu, Yifei Pan
- **Copyright**: Copyright © 2021 Shaoyu Dai, Yang Liu, Yifei Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03938 (`arXiv:2106.03938v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Summary

- **Formalized results**: All theorems, lemmas, corollaries, and remarks proved in Sections 1–4 of `arXiv:2106.03938` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry`:
  - Section 2 functional-analytic setup ($L^2_{\mathrm{loc}}(\mathbb{R}^n)$ via `MeasureTheory.MemLpLoc`, exponentially weighted $L^2(\mathbb{R}^n, e^{-\varphi})$ via `Complex.expWeightMeasure`, distributional Laplacian and shifted Laplacian, formal adjoints $\Delta_\varphi^*$ and $(\Delta + \xi)_\varphi^*$), dual-norm solvability characterization (Lemma 2.2), and norm-square commutator identity (Lemma 2.3).
  - Section 2 Gaussian weight calculus, general weight and Euler commutator identities, squared gradient density `complexGradNormSq`, Gaussian commutator identity via integration by parts (Lemma 2.4), and shifted Laplace weighted $L^2$ estimate with bounded right inverse $R_\xi$ (Lemma 2.1).
  - Section 1 & Section 3 main theorem (Theorem 1.1) for monic polynomials $P(\Delta) = \Delta^m + a_{m-1}\Delta^{m-1} + \cdots + a_0$ ($m \ge 1$, $a_k \in \mathbb{C}$) on $\mathbb{R}^n$ ($n \ge 1$), together with explicit bounded $\mathbb{C}$-linear right inverses $Q$ (`\|Q\| \le (8n)^{-m/2}`) and $Q_0$ (`\|Q_0\| \le (8n)^{-1/2}`) on `Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))`.
  - Section 4 Remark 1 / Corollary 4.1 for scaled and translated Gaussian weights $e^{-\lambda \|x - x_0\|^2}$ ($\lambda > 0$, $x_0 \in \mathbb{R}^n$) with bound $\lambda^{-2m} (8n)^{-m}$ and corresponding bounded linear right inverse $Q_{\lambda, x_0}$.
  - Section 4 Remark 2 unweighted $L^2(\mathbb{R})$ counterexample $f \in L^2(\mathbb{R})$, explicit $C^2$ two-parameter solution family $u \notin L^2(\mathbb{R})$, and Weyl-lemma classification showing no weak solution in $L^2(\mathbb{R})$ exists.
- **Background citations in Section 1**: Two prior literature statements from Rosay (1991) (Theorem A and Corollary A on constant-coefficient linear PDEs in $L^2_{\mathrm{loc}}(\mathbb{R}^n)$ and $L^2(\Omega)$ for bounded $\Omega$) appear in Section 1 solely as historical background context and are not invoked in any proof of `arXiv:2106.03938`.
- **Standing dimension convention**: `arXiv:2106.03938` writes $\mathbb{R}^n$ with $n \ge 1$ implicitly (matching the coordinate sum $\Delta = \sum_{j=1}^n \partial_j^2$ and factor $1/(8n)$). Main estimates explicitly assume `1 ≤ n` (while Lemma 2.2 is additionally verified for all `n : ℕ` when `0 ≤ c`).

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 Preliminaries ($L^2_{\mathrm{loc}}$, $L^2(\mathbb{R}^n, e^{-\varphi})$, weak $\Delta$, $\Delta_\varphi^*$) | [WeightedAdjoint.lean](Papers/arxiv_2106_03938/WeightedAdjoint.lean) | `memLp_two_expWeightMeasure_iff_memLpLoc`, `weightedInner`, `weightedNorm`, `HasWeakLaplacian`, `HasWeakShiftedLaplacian`, `weightedLaplacianAdj`, `weightedShiftedLaplacianAdj` |
| Section 2, Lemma 2.2 | [WeightedAdjoint.lean](Papers/arxiv_2106_03938/WeightedAdjoint.lean) | `exists_weakShiftedLaplacian_le_iff`, `exists_weakShiftedLaplacian_le_iff_of_nonneg` |
| Section 2, Lemma 2.3 | [WeightedAdjoint.lean](Papers/arxiv_2106_03938/WeightedAdjoint.lean) | `shiftedCommutator_eq`, `weightedNorm_sq_weightedShiftedLaplacianAdj` |
| Section 2, Lemma 2.4 | [GaussianCommutator.lean](Papers/arxiv_2106_03938/GaussianCommutator.lean) | `gaussianWeight`, `contDiff_complexGradNormSq`, `conj_exp_mul_laplacian_conj_mul_exp_neg`, `laplacian_twistedAdj_sub_twistedAdj_laplacian_general`, `laplacian_fderiv_self`, `gaussian_commutator_eq`, `integral_gaussian_commutator_eq` |
| Section 2, Lemma 2.1 | [ShiftedGaussian.lean](Papers/arxiv_2106_03938/ShiftedGaussian.lean) | `weightedInner_gaussian_commutator_eq`, `weightedNorm_sq_weightedShiftedLaplacianAdj_gaussian`, `eight_mul_weightedNorm_sq_le_weightedShiftedLaplacianAdj_gaussian`, `exists_weakShiftedLaplacian_gaussian`, `shiftedLaplacianRightInverse`, `norm_shiftedLaplacianRightInverse_le` |
| Sections 1 & 3, Theorem 1.1, right inverses $Q, Q_0$ | [PolynomialEstimate.lean](Papers/arxiv_2106_03938/PolynomialEstimate.lean) | `polyLaplacian`, `HasWeakPolyLaplacian`, `exists_weakPolyLaplacian_gaussian`, `polyLaplacianRightInverse`, `norm_polyLaplacianRightInverse_le`, `laplacianRightInverse`, `norm_laplacianRightInverse_le`, `exists_nonzero_weakPolyLaplacian_gaussian` |
| Section 4, Remark 1 scaling calculus & Remark 2 counterexample | [Remarks.lean](Papers/arxiv_2106_03938/Remarks.lean) | `scaledGaussianWeight`, `toUnitGaussianCoord`, `fromUnitGaussianCoord`, `memLp_scaledGaussianWeight_iff`, `remark2Source`, `memLp_remark2Source`, `remark2Primitive`, `remark2Primitive_eq_of_one_le`, `hasWeakLaplacian_remark2Primitive`, `not_memLp_remark2Primitive`, `not_exists_memLp_hasWeakLaplacian_remark2Source` |
| Section 4, Remark 1 / Corollary 4.1 & $\mathbb{R}^2$ witnesses | [ScaledGaussian.lean](Papers/arxiv_2106_03938/ScaledGaussian.lean) | `rescaledMonicPoly`, `exists_weakPolyLaplacian_scaledGaussian`, `scaledPolyLaplacianRightInverse`, `norm_scaledPolyLaplacianRightInverse_le`, `exists_nonzero_weakPolyLaplacian_scaledGaussian_fin_two` |
