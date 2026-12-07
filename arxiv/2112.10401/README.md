# Quasi-uniform designs with optimal and near-optimal uniformity constant (`arXiv:2112.10401`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Luc Pronzato and Anatoly Zhigljavsky, *Quasi-uniform designs with optimal and near-optimal uniformity constant* (`arXiv:2112.10401`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quasi-uniform designs with optimal and near-optimal uniformity constant*
- **Author(s)**: Luc Pronzato, Anatoly Zhigljavsky
- **Copyright**: Copyright © 2023 Luc Pronzato, Anatoly Zhigljavsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10401v1 (`arXiv:2112.10401v1`); DOI: https://doi.org/10.1016/j.jat.2023.105931; Journal of Approximation Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every compiled definition, lemma, theorem, corollary, and algorithm in `mcom_PZ_hal.tex` (`arXiv:2112.10401`) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2112_10401`:

1. **Designs, optimality criteria, and uniformity constants** (`Defs.lean`, Section 1):
   - Finite $n$-point designs (`IsPointDesign`), fill-distance and separation-radius optimal values and designs (`optimalFillDistance`, `IsFDOptimalDesign`, `optimalSeparationRadius`, `IsSROptimalDesign`), existence of optimal designs on compact metric spaces, and connectedness lower bound $\rho(X_n) \ge 1$.
   - Design sequences (`IsDesignSeq`), nested design sequences (`IsNestedDesignSeq`), bijection `nestedDesignSeqEquiv`, quasi-uniformity (`IsQuasiUniform`), extended-real uniformity constants (`uniformityConstant`, `nestedUniformityConstant`), least-upper-bound characterization, and mesh-ratio optimality (`IsMROptimal`).
2. **Volume bounds and lower bound on the uniformity constant** (`VolumeBounds.lean`, Sections 1–2):
   - Volume lower bound on fill distance and Minkowski-sum volume upper bound on separation radius for arbitrary norms and additive Haar measures on finite-dimensional real normed spaces (Lemma 2.1), together with the Euclidean unit-ball formula $V_d = \pi^{d/2}/\Gamma(d/2 + 1)$.
   - Asymptotic $n^{-1/d}$ rates $c_1 n^{-1/d} \le h(\mathbf{X}_n) \le \rho\,q(\mathbf{X}_n) \le c_2 n^{-1/d}$ for quasi-uniform sequences (Corollary 2.1).
   - Universal lower bound $\limsup_{n \to \infty} \rho(\mathbf{X}_n) \ge 2$ and $\varrho(\mathbf{X}_\infty) \ge 2$ on compact sets of positive volume (Theorem 1.1), and proof that greedy packing achieves $\varrho(\mathbf{X}_\infty) = 2$ and is $\rho$-optimal.
3. **Greedy and relaxed greedy packing** (`GreedyPacking.lean`, Sections 2 & 3.1–3.2):
   - Pigeonhole bound $q(\mathbf{X}'_{n+1}) \le h(\mathbf{X}_n)$ (Lemma 2.2).
   - Greedy packing (Algorithm 1): existence on compact sets, exact separation-radius identity $q(\mathbf{X}_n) = \frac{1}{2} h(\mathbf{X}_{n-1})$ (Lemma 3.1), and approximation bounds $h(\mathbf{X}_n) \le 2 h_n^*$, $q(\mathbf{X}_n) \ge \frac{1}{2} q_n^*$, $\rho(\mathbf{X}_n) \le 2$ (Theorem 3.2).
   - Relaxed greedy packing (Algorithm 2): step-factor equivalence, closed-ball perturbation guarantee, and bounds $h(\mathbf{X}_n) \le \frac{2}{a} h_n^*$, $q(\mathbf{X}_n) \ge \frac{a}{2} q_n^*$, $\rho(\mathbf{X}_n) \le \frac{2}{a}$ (Theorem 3.6).
4. **Exact performance on $[0, 1]^2$ and $[0, 1]^4$** (`SquareGreedy.lean`, `HypercubeGreedy.lean`, Section 3.1):
   - Exact closed-form formulas for $q(\mathbf{X}_n)$, $h(\mathbf{X}_n)$, and $\rho(\mathbf{X}_n) \in \{\sqrt{2}, 2\}$ for greedy packing initialized at the center of $[0, 1]^2$ for all $n \ge 5$ (Theorem 3.3) and $[0, 1]^4$ for all $n \ge 17$, including the alternation between rescaled $\mathbb{Z}^4$ grids with centers and the truncated $D_4$ checkerboard lattice (Theorem 3.5).
5. **Finite-candidate and boundary-phobic greedy packing** (`FiniteAndBoundaryGreedy.lean`, Sections 3.3–3.4):
   - Fill-distance sandwich inequality $h_{\mathcal{X}_N}(\mathbf{X}_n) \le h_{\mathcal{X}}(\mathbf{X}_n) \le h_{\mathcal{X}_N}(\mathbf{X}_n) + h_{\mathcal{X}}(\mathcal{X}_N)$ (Lemma 3.7) and approximation guarantees for greedy packing over a finite candidate set $\mathcal{X}_N \subset \mathcal{X}$ (Theorem 3.8), including the observable lower bound $a_n$ and finite evaluation set $\mathcal{X}_{N'}$ variants.
   - Boundary-phobic greedy packing criterion $D_\beta(\mathbf{x}, \mathbf{X}_n, \mathcal{X})$ on $[0, 1]^d$, proving equivalence to relaxed greedy packing with $a = 1 / (1 + \sqrt{d}/\beta)$ and deriving the corresponding approximation bounds (Theorem 3.9).

## Module Map

- `Papers/arxiv_2112_10401.lean` — Root module re-exporting all submodules.
- `Papers/arxiv_2112_10401/Defs.lean` — Designs, FD/SR optimality, nested sequences, quasi-uniformity, and uniformity constants.
- `Papers/arxiv_2112_10401/GreedyPacking.lean` — Pigeonhole bound (Lemma 2.2), greedy packing (Algorithm 1, Lemma 3.1, Theorem 3.2), and relaxed greedy packing (Algorithm 2, Theorem 3.6).
- `Papers/arxiv_2112_10401/VolumeBounds.lean` — Volume bounds (Lemma 2.1), asymptotic decay rates (Corollary 2.1), lower bound $\limsup \rho(\mathbf{X}_n) \ge 2$ (Theorem 1.1), and MR-optimality.
- `Papers/arxiv_2112_10401/SquareGreedy.lean` — Exact cycle analysis of greedy packing on $[0, 1]^2$ (Theorem 3.3).
- `Papers/arxiv_2112_10401/HypercubeGreedy.lean` — Exact cycle analysis and $D_4$ lattice alternation of greedy packing on $[0, 1]^4$ (Theorem 3.5).
- `Papers/arxiv_2112_10401/FiniteAndBoundaryGreedy.lean` — Finite-candidate greedy packing (Lemma 3.7, Theorem 3.8) and boundary-phobic greedy packing on $[0, 1]^d$ (Theorem 3.9).

## Formalization Notes

- **Theorem 3.8 (`finiteCandidate_greedyPacking_bounds` and `finiteCandidate_greedyPacking_bounds_evalSet`)**: The source paper states the bounds in Eq. (3.1) for $1 \le n < N$ without explicitly requiring $\alpha_n = 1 - h(\mathcal{X}_N, \mathcal{X}) / h(\mathbf{X}_n, \mathcal{X}) > 0$ (stating in the proof that $\alpha_n$ reaches zero only when $\mathbf{X}_n$ exhausts $\mathcal{X}_N$ at $n = N$). However, if $h(\mathcal{X}_N, \mathcal{X}) \ge h(\mathbf{X}_n, \mathcal{X})$ for some $n < N$ (for instance when $\mathcal{X}_N$ does not yet cover $\mathcal{X}$ better than $\mathbf{X}_n$), $\alpha_n \le 0$ and $2 / \alpha_n$ is undefined or non-positive. The Lean formalization adds the explicit positivity hypothesis `0 < 1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S` (and similarly with `SN'` in `finiteCandidate_greedyPacking_bounds_evalSet`) so that the relaxation parameter $\alpha_n$ is strictly positive and $2 / \alpha_n$ is well-defined.
