# An upper bound on the dimension of the Rauzy gasket

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An upper bound on the dimension of the Rauzy gasket*
- **Author(s)**: Mark Pollicott, Benedict Sewell
- **Copyright**: Copyright © 2021 Mark Pollicott, Benedict Sewell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07264 (`arXiv:2110.07264v2`, revised 2023-05-22, source file `Rauzypaper-rev-6-rerev.tex`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes every mathematical definition, lemma, proposition, and theorem of Pollicott and Sewell (*An upper bound on the dimension of the Rauzy gasket*, `arXiv:2110.07264v2`, source file `Rauzypaper-rev-6-rerev.tex`), including the main Hausdorff dimension upper bound $\dim_H(\mathcal{G}) \le 1.7415$ (Theorem 1.1) and the general infinite-matrix criterion (Theorem 2.8 / Theorem 6.2), completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 7 of the paper, the numerical verification of the criterion at $m = 9$ and $\delta = 0.7415$ is described using floating-point linear algebra and numerical summation; here that verification is replaced by a kernel-checked rational/integer sub-invariant eigenvector and tail-series certificate (`TailCert`, `CertDefs`, `CertVerify00`–`11`, `QuadVerify0`–`3`, `MergeVerify`, `NumericalCert`, `MainBound`, `Theorem11`).

## Module Map

All declarations live in `namespace Papers.arxiv_2110_07264` and are re-exported by [`Papers/arxiv_2110_07264.lean`](Papers/arxiv_2110_07264/):

- [`Papers/arxiv_2110_07264/Basic.lean`](Papers/arxiv_2110_07264/Basic.lean): Standard 2-simplex `stdSimplex3` in `EuclideanSpace ℝ (Fin 3)`, weak projectivized maps `rauzyMap` ($T_0, T_1, T_2$), word compositions `wordMap` and sub-simplices `wordSimplex` (Lemma 2.3), $S_3$ equivariance (`permVec`, `wordSimplex_perm`), and the Rauzy gasket `rauzyGasket` as the nested intersection $\bigcap_{n=0}^{\infty} \bigcup_{|\underline{i}|=n} \Delta_{\underline{i}}$ (the maximal closed invariant subset of $\Delta$).
- [`Papers/arxiv_2110_07264/TriangleEstimates.lean`](Papers/arxiv_2110_07264/TriangleEstimates.lean): Triangle area `triangleArea` / `wordArea`, diameter `wordDiam`, contraction rate $\lambda = \frac{3}{2} - \frac{1}{\sqrt{3}}$ (`lambdaConst`), area contraction bound (Lemma 3.1), derivative/monotonicity estimate for $g(t)$ (Lemma A.1, Appendix A), and diameter-area bound (Lemma 3.3).
- [`Papers/arxiv_2110_07264/CylinderEstimates.lean`](Papers/arxiv_2110_07264/CylinderEstimates.lean): Cylinder count $N(\underline{w})$ (`numCyl`), growth bounds under prepending letters (Lemma 3.6), and block diameter estimates.
- [`Papers/arxiv_2110_07264/CoverAndWords.lean`](Papers/arxiv_2110_07264/CoverAndWords.lean): Hausdorff dimension cover criterion (Lemma 4.1), canonical word representatives $\mathcal{V}_m$ (`VSet`, Definition 2.1), $S_3$-equivalence (`WordEquiv`, Remark 2.2), adjacency (`stepWord`, `WordAdj`, Definition 2.4), finite matrix $B$ (`matrixB`, Definition 2.5), sequences $a_k, b_k$ (`seqA`, `seqB`, Definition 2.6), infinite matrix $D$ (`matrixD`, Definition 2.7), and level-sum partition quantities $X_{n,\underline{v}}, X_{n,k}$ (`X_word`, `X_num`, Definitions 4.3–4.4).
- [`Papers/arxiv_2110_07264/InductiveBounds.lean`](Papers/arxiv_2110_07264/InductiveBounds.lean): Inductive inequalities for $X_{n+1,k}$ (Lemma 5.1) and $X_{n+1,\underline{v}}$ (Lemma 5.2).
- [`Papers/arxiv_2110_07264/RenewalAndMain.lean`](Papers/arxiv_2110_07264/RenewalAndMain.lean): Discrete renewal theorem for sub-additive sequences (Theorem 6.1), comparison $X_n \le C X_{n,\ostar}$ (Lemma 6.3), and strict-inequality dimension bound for $B$.
- [`Papers/arxiv_2110_07264/InfiniteMatrix.lean`](Papers/arxiv_2110_07264/InfiniteMatrix.lean): Reachability in the state graph of $B$, non-strict matrix-$B$ criterion (Theorem 6.2), and infinite matrix-$D$ criterion (Theorem 2.8).
- [`Papers/arxiv_2110_07264/TailCert.lean`](Papers/arxiv_2110_07264/TailCert.lean), `CertTree00.lean`–`CertTree11.lean`, `CertDefs.lean`, `SubTrees00.lean`–`SubTrees11.lean`, `CertVerify00.lean`–`CertVerify11.lean`, `QuadTree0A.lean`–`QuadTree3B.lean`, `QuadVerify0.lean`–`QuadVerify3.lean`, `MergedTree00.lean`–`MergedTree11.lean`, `MergeVerify.lean`, `NumericalCert.lean`: Kernel-verified integer/rational sub-invariant eigenvector data on the 9,841-state graph at $m = 9$ and tail bounds at $\delta = 1483/2000 = 0.7415$.
- [`Papers/arxiv_2110_07264/MainBound.lean`](Papers/arxiv_2110_07264/MainBound.lean): Soundness of interval-arithmetic Rauzy simplex bounds and piecewise-linear chord bounds (`maxInvRpow_le_wordWeightNat`), and bijection `equivVSet9 : Fin 9840 ≃ VSet 9` compatible with `stepWord 9`.
- [`Papers/arxiv_2110_07264/Theorem11.lean`](Papers/arxiv_2110_07264/Theorem11.lean): Sparse binary tree algebra, sub-invariance of `matrixB 9 (1483/2000)`, tail series bound, Theorem 1.1 (`dimH_rauzyGasket_le : dimH rauzyGasket ≤ ENNReal.ofReal 1.7415`), and Remark 2.2 $S_3$-orbit fiber cardinalities (`card_wordEquiv_eq_six`, `card_wordEquiv_prefix_eq`).

## Formalization Notes

- **Maximal-invariant encoding of `rauzyGasket`**: In `Papers/arxiv_2110_07264/Basic.lean`, `rauzyGasket` is defined as the nested intersection $\bigcap_{n=0}^{\infty} \bigcup_{|\underline{i}|=n} \Delta_{\underline{i}}$, which is the maximal closed invariant subset of $\Delta$ under $\bigcup_{j} T_j(\cdot)$ (`rauzyGasket_invariant`, `subset_rauzyGasket_of_invariant`). Because any invariant subset $S \subseteq \Delta$ satisfies $S \subseteq \text{rauzyGasket}$, monotonicity of Hausdorff dimension ensures that every upper bound $\dim_H(\text{rauzyGasket}) \le s$ (including Theorem 1.1, Theorem 2.8, and Theorem 6.2) holds a fortiori for the minimal nonempty closed invariant set described in Section 1 of the paper.
- **Packaging of Lemma A.1**: In `Papers/arxiv_2110_07264/TriangleEstimates.lean`, the public declaration `appendix_norm_sq_bound` exposes the inequality $f(t) \le (2 - t)^{-2\lambda}$ on $[0, 1]$ consumed by Lemma 3.3 (`wordDiam_cons_le_of_bound`). The intermediate monotonicity of $g(t) = f(t)(2-t)^{2\lambda}$ on $[0, 1]$ is established internally via the private derivative helper `hasDerivAt_appendixG`.
- **Summability guards**: In Lean/Mathlib, `tsum` (`∑'`) returns `0` for non-summable series; accordingly, `dimH_rauzyGasket_le_of_matrixD` (Theorem 2.8) and `dimH_rauzyGasket_le_of_matrixB` (Theorem 6.2) include explicit `Summable` hypotheses on the matrix-power series.
- **Exact kernel-checked certificate**: Section 7's numerical verification at $m = 9, \delta = 0.7415$ is formalized without floating-point or external-solver trust using finite rational grid/tail certificates verified inside the Lean kernel under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
