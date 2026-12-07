# Climbing LP Algorithms (`arXiv:2101.00101v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Leonid A. Levin's paper *Climbing LP Algorithms* (`arXiv:2101.00101v2`, STOC 2021) under standard Lean axioms.

## Source & Attribution

- **Title**: *Climbing LP Algorithms*
- **Author(s)**: Leonid A. Levin
- **Copyright**: Copyright © 2020 Leonid A. Levin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00101 (`arXiv:2101.00101v2`); DOI: https://doi.org/10.1145/3406325.3457137; STOC 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algebraic identities, analytic progress estimates, geometric simplex characterizations, and algorithmic improvements in Sections 1–3 of `main.tex`:

1. **Dual Matrix Algorithm (DMA) setup and inclusion invariance** (Sections 1.1–1.2):
   For an $m \times n$ integer matrix $A$ with linearly independent leading $n$ rows and entries and dimension bounded by $2^l$ ($L = n l$), an entrywise nonnegative $n \times m$ matrix $B$ induces $C = B A$, $V = C^{-1}$, row weights $d = u V > \mathbf{0}$ (where $u = \sum_{k < n} a_k$), multiplier vector $b = d B \ge \mathbf{0}$ satisfying $b A = u$, and enclosing simplex $\triangleleft^B = \{x \mid C x \ge \mathbf{0} \wedge u \cdot x \le 1\}$, which contains all solutions to $A x > \mathbf{0}$, $u \cdot x < 1$ for every entrywise nonnegative $B$.
2. **Inconsistency certificates, simplex volume, and pivot dichotomy** (Sections 1.1 & 2):
   Hahn–Banach / Gordan inconsistency equivalence ($A x > \mathbf{0}$ is inconsistent iff $\exists b \ge \mathbf{0}, b \ne \mathbf{0}, b A = \mathbf{0}$), approximate residual inconsistency certificate $\|b A\|_2 < (b \cdot \overline{1}) / 4^L$, large-weight termination $b \cdot \overline{1} > 4^L$, convex-hull representation $\triangleleft^B = \mathrm{conv}\{\mathbf{0}, v_0, \dots, v_{n-1}\}$, Lebesgue volume formula $-\ln \mathrm{vol}(\triangleleft^B) = \ln(n! |\det(D C)|)$, and existence of a valid pivot $(i, j)$ whenever the barycenter $\mathbf{v} / (n + 1)$ violates $A x > \mathbf{0}$ on a feasible system.
3. **Rank-one update algebra, Sherman–Morrison inverse, rounding stability, and $O(n^3 L)$ termination** (Section 2 and Section 3, paragraphs *Inverting matrices* and *Digits.*):
   Factorization $C' = \sigma C$, determinant $\det \sigma = 1 + 1/(s^2 - 1)$, Sherman–Morrison inverse $V' = V - \frac{v_j a_i V}{(a_i \cdot v_j) s^2}$, coordinate weight ratios $\delta_k = d'_k / d_k$, closed-form gain bound $\lambda \ge (1 - 1/s^2)^{n - 1} (1 + n / (s^2 - 1))$, strict logarithmic progress $\ln \lambda > 1 / (2 n^2)$ at $s = n - 1$ ($n \ge 3$) and $s = 2$ ($n = 2$), $O(l)$-digit perturbation stability of $s$ and $t$, $O(L)$-digit rounding stability of $D B$ when $\max_k \ln \|v_k\|_2 < 4 L$, Hadamard/AM-GM upper bound $\ln(n! |\det(D C)|) < n \ln(b \cdot \overline{1}) + 3 L$, rational feasibility equivalence, and end-to-end $O(n^3 L)$ termination.
4. **Long-edge simplex cut and support sparsification** (Section 3, paragraphs *Digits.* and *Maintaining Sparsity.*):
   $4^L$ Euclidean ball containment for initial vertices $v^o_k$, long-edge cut multipliers $b_{i,j} \ge \mathbf{0}$ with $b_{i,j} A = h_{i,j}$, feasibility enclosure in $\triangleleft^{B'}$, slab thickness $O(m / \|w\|_2)$, projection volume $\mathrm{vol}(\triangleleft^B) = p \|w\|_2 / n$ and post-cut volume $O(4^L 3^n p)$, logarithmic determinant gain $> \ln \|w\|_2 - 3 L$, $O(n)$ bound on large-edge steps, and nullspace support reduction from $|S| > n$ to $|S| \le n$ preserving $b A$ and $b \ge \mathbf{0}$ (and $C = B A$ with at most $n^2$ nonzero entries overall).

## Module Map

- `Papers/arxiv-2101.00101.lean`: top-level module importing all formalization leaves.
- `Papers/arxiv-2101.00101/Defs.lean`: core definitions, initial selector $B^o$, identity $b A = u$, and simplex inclusion invariance.
- `Papers/arxiv-2101.00101/StepAlgebra.lean`: rank-one factor $\sigma$, determinant $\det \sigma$, Sherman–Morrison update $V'$, weight ratios $\delta_k$, and closed-form gain bound for $\lambda$.
- `Papers/arxiv-2101.00101/LogProgress.lean`: strict logarithmic gain $> 1/(2 n^2)$, $O(l)$-digit perturbation stability, Hadamard/AM-GM potential upper bound, and $O(n^3 L)$ step count bound.
- `Papers/arxiv-2101.00101/Inconsistency.lean`: Gordan/Farkas equivalence, approximate residual certificate $\|b A\|_2 < (b \cdot \overline{1})/4^L$, large-weight termination $b \cdot \overline{1} > 4^L$, simplex convex hull and Lebesgue volume, and pivot existence.
- `Papers/arxiv-2101.00101/Rounding.lean`: $O(L)$-digit rounding stability of $D B$ under $\max_k \ln \|v_k\|_2 < 4 L$, rational feasibility equivalence, and end-to-end DMA termination.
- `Papers/arxiv-2101.00101/LongEdgeCut.lean`: initial vertex $4^L$ norm bound, long-edge cut operators, nonnegativity, and feasibility enclosure.
- `Papers/arxiv-2101.00101/LongEdgeCutSlab.lean`: rank-two cut transition determinant, updated weight positivity, automatic $-1 \le t'$ bounds, and slab thickness bounds.
- `Papers/arxiv-2101.00101/LongEdgeCutGain.lean`: determinant ratio, logarithmic gain $> \ln \|w\|_2 - 3 L$, orthogonal projection area $p$, and $O(4^L 3^n p)$ post-cut volume bound.
- `Papers/arxiv-2101.00101/LongEdgeCutSteps.lean`: $O(n)$ step bound for large-vertex long-edge cuts and concrete non-vacuity witnesses.
- `Papers/arxiv-2101.00101/Sparsity.lean`: nullspace dimension bound $|S| - n$, maximum-ratio pivot step, simultaneous coordinate elimination, and sparse matrix representation ($|S| \le n$ per row).

## Formalization Notes

### Dimension $n = 2$ Boundary Adjustment for $s = n - 1$

- In Section 2, the parameter choice $s = n - 1$ gives $s = 1$ when $n = 2$, making $s^2 - 1 = 0$, $t = 0$, and $f(s - 1) = f(0)$ undefined. In the formalization, theorems using $s = n - 1$ (including `dma_terminates`) assume $3 \le n$, while the $n = 2$ single-step gain $> 1/(2 n^2) = 1/8$ is proved separately with $s = 2$ in `log_gainFactor_dim_two_gt`.

### Implicit Hypotheses and Conventions Clarified

- **Pivot-vs-inconsistency dichotomy (`0 < a_i · v_j`)**: When the barycenter fails $A x > \mathbf{0}$, Section 2 chooses $(i, j)$ with $a_i \cdot \mathbf{v} \le 0$ and $a_i \cdot v_j = \max_k a_i \cdot v_k$. The formalization makes the positive-pivot condition $0 < a_i \cdot v_j$ explicit in `exists_pivot_or_inconsistent_of_center_not_feasible`, showing that either such a pivot exists or $\max_k a_i \cdot v_k \le 0$ yields a dual inconsistency certificate $b \ge \mathbf{0}$, $b \ne \mathbf{0}$, $b A = \mathbf{0}$.
- **Long-edge cut overlap condition (`-1 ≤ cutExcess`)**: The Section 3 (*Digits.*) determinant-ratio and slab-width theorems include the overlap condition $-1 \le t'_{i,j}, t'_{j,i}$ (`-1 ≤ cutExcess B A i j` and `-1 ≤ cutExcess B A j i`), which is proved to hold automatically whenever $\triangleleft^B \cap \triangleleft^o$ contains a point $z$ with $u \cdot z > 0$, and in particular whenever $A x > \mathbf{0}$ is feasible (`neg_one_le_cutExcess_of_feasible`).
- **Logarithm base**: Both $\log$ and $\ln$ in the source article are formalized uniformly as the natural logarithm `Real.log`.

### Finite Indexing and Determinant Sign Conventions

- Rows and columns of the $m \times n$ matrix $A$ and $n \times m$ matrix $B$ are indexed by `Fin m` and `Fin n` ($0$-based), with the leading $n$ rows extracted via `Fin.castLE` and `initialSelector`.
- Because $C^o = B^o A$ is nonsingular with $\det(C^o)$ of either sign over $\mathbb{R}$, Lebesgue volume and logarithmic potential identities are stated with $|\det(D C)|$ (`|scaledDualDet B A|`), which coincides with $\det(D C)$ whenever $\det(C^o) > 0$ since every step transition matrix has strictly positive determinant.
