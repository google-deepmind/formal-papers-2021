# Shortened Polarization Kernels (`arXiv:2110.07351v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of Grigorii Trofimiuk, *"Shortened Polarization Kernels"* (`arXiv:2110.07351v1`), together with compiling counterexamples on genuine polarization kernels and the repaired formal statements in `Papers/arxiv_2110_07351/KernelProcessing.lean`.

### 1. Inverse-Factor Orientation in Upper-Triangular Kernel Processing (`shortening.tex:125–136`, Eqs. (12)–(13))

- **Source location**: `shortening.tex`, §II-B, lines 125–136 (Eqs. (12)–(13), `arXiv:2110.07351v1`).
- **Note**: For $\widehat{K} = T K$ with $T$ an $l \times l$ upper-unitriangular matrix and row-vector encoding $c_0^{l-1} = v_0^{l-1} K = u_0^{l-1} \widehat{K} = (u_0^{l-1} T) K$, multiplying on the right by $K^{-1}$ gives $v_0^{l-1} = u_0^{l-1} T$ rather than $v_0^{l-1} = u_0^{l-1} T^{-1}$. Consequently, Eqs. (12) and (13) require multiplying $u_0^\phi$ (resp. $\tilde{u}_0^\psi$) on the right by the leading principal submatrix $T^{(\phi)}$ (resp. $T^{(\psi)}$) rather than $(T^{-1})^{(\phi)}$ (resp. $(T^{-1})^{(\psi)}$). Whenever $T^2 \neq I$, $(T^{-1})^{(\phi)}$ and $T^{(\phi)}$ differ.
- **Counterexample**: `Papers.arxiv_2110_07351.shortening_tex_eq11_inv_orientation_discrepancy` in `Papers/arxiv_2110_07351/KernelProcessing.lean` exhibits the $3 \times 3$ upper-unitriangular matrix
  $$T_3 = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}, \qquad T_3^{-1} = \begin{pmatrix} 1 & 1 & 1 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}$$
  and $3 \times 3$ kernel $K_3$ over $\mathbb{F}_2$ on the noiseless binary channel at phase $\phi = 2$ with $u = (1, 0, 0)$ and $y = (0, 1, 0)$, proving $\widehat{\mathbf{W}}_1^{(2)}(u \mid y) = 1$ while $\mathbf{W}_1^{(2)}(u \cdot (T_3^{-1})^{(2)} \mid y) = 0$.
- **Formalized statement**: `Papers.arxiv_2110_07351.singleLayerProb_upperUnitriangular_mul` proves
  $$\widehat{\mathbf{W}}_1^{(\phi)}(u_0^\phi \mid y_0^{l-1}) = \mathbf{W}_1^{(\phi)}(u_0^\phi \cdot T^{(\phi)} \mid y_0^{l-1}).$$

### 2. Channel-Output Index Placement in Shortened Kernel Processing (`shortening.tex:133`, Eq. (13))

- **Source location**: `shortening.tex`, §II-B, line 133 (Eq. (13), `arXiv:2110.07351v1`).
- **Note**: When defining the extended channel output vector $\tilde{y}_0^{l-1}$ from $y_0^{l-t-1}$ and the deterministic zero-output symbol $w_0$ ($W(0 \mid w_0) = 1$), the prose writes $\tilde{y}_{A^{(t)}_i} = y_i$ for $i \in [\phi]$ and $\tilde{y}_j = w_0$ for $j \in \mathcal{R}_{\mathcal{P}}(K)$. Because channel outputs index **columns** of $K$ rather than rows, the $l - t$ coordinates of $y_0^{l-t-1}$ must be placed at the retained column positions $J^{(t)}_i$ for all $i \in [l - t]$ (not $A^{(t)}_i$ for $i \in [\phi]$), and the dummy symbol $w_0$ must be placed at the shortened column positions $j \in \mathcal{P}$ (not the removed row positions $\mathcal{R}_{\mathcal{P}}(K)$). Whenever $\mathcal{P} \neq \mathcal{R}_{\mathcal{P}}(K)$, row-indexed placement evaluates the channel at the wrong coordinates.
- **Counterexample**: `Papers.arxiv_2110_07351.shortening_tex_line133_row_index_discrepancy` in `Papers/arxiv_2110_07351/KernelProcessing.lean` constructs the genuine $3 \times 3$ polarization kernel
  $$K_3 = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 1 & 0 & 0 \end{pmatrix}$$
  over $\mathbb{F}_2$ (`isPolarizationKernel_counterexampleKernel3`) shortened at column $j = 0$ ($\mathcal{P} = \{0\}$, while the removed row index is $a = 2$, so $\mathcal{R}_{\{0\}}(K_3) = \{2\} \neq \mathcal{P}$). Over the noiseless binary channel at phase $\phi = 0$ with $u = (0)$ and $y = (1, 1)$, $\widetilde{\mathbf{W}}_1^{(0)}((0) \mid (1, 1)) = 1$ matches column-indexed placement ($\tilde{y}_{J_i} = y_i$, $\tilde{y}_0 = 0$) identically, whereas row-indexed placement ($\tilde{y}_{A_i} = y_i$, $\tilde{y}_2 = 0$) yields $0$.
- **Amended statements**: `Papers.arxiv_2110_07351.shortenedSingleLayerProb_eq` and `Papers.arxiv_2110_07351.reducedShortenedSingleLayerProb_eq` prove Eq. (13) using retained column indices $J^{(t)}_i$ ($i \in [l - t]$) and shortened column indices $j \in \mathcal{P}$ together with the repaired transformation factor $T^{(\psi)}$.

## Source & Attribution

- **Title**: *Shortened Polarization Kernels*
- **Author(s)**: Grigorii Trofimiuk
- **Copyright**: Copyright © 2021 Grigorii Trofimiuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07351 (`arXiv:2110.07351v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, algorithms, structural theorems, partial-distance bounds, global optimality guarantees, and recursive/shortened kernel-processing identities of Grigorii Trofimiuk, *"Shortened Polarization Kernels"* (`arXiv:2110.07351v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2110_07351` and are built directly on Mathlib matrices/linear algebra over $\mathbb{F}_2 = \mathrm{ZMod}\,2$ and `TauCeti.InformationTheory.Coding` (`LinearCode`, `shorten`, `shortenAt`, `reindex`, `hammingDist`, `hammingNorm`).

### Mathematical Scope Covered vs. Empirical Sections

- **Formalized (§II–§III-B)**:
  - Polarization kernels over $\mathbb{F}_2$, Arıkan matrices $F_t = F_1^{\otimes t}$, base-$l$ digit-reversal permutations $M^{(m)}$, polarizing transforms $G_m = M^{(m)} K^{\otimes m}$, and mixed-kernel Kronecker products (`background.tex` §II-A–II-B).
  - Kernel codes $\mathcal{C}_K^{(\phi)}$, partial distances $\mathcal{D}_i(K)$ (Eqs. (4)–(5)), partial distances profiles (PDP), error exponents $E(K)$, and invariance under equivalent row additions (`background.tex` §II-C, `shortening.tex` Proposition 1).
  - Single-coordinate shortening `ShortenSingleCoordinate` (`shortening.tex` Algorithm 1), invertibility preservation, kernel code characterization (Lemma 1, Eqs. (6)–(7), Definition 1), and single-step partial distance bounds (Lemma 2, Eqs. (14)–(15); Lemma 3; Lemma 4, Eqs. (16)–(18)).
  - Iterated multi-coordinate shortening, retained row and column index embeddings $A^{(t)}$ and $J^{(t)}$ (Eqs. (8)–(11)), permutation invariance of kernel codes and error exponents (Theorem 1), shortened kernel definition on a pattern (Definition 2), multi-coordinate partial-distance bounds (Corollary 1, Eqs. (19)–(20)), and global optimality of `FindOptimalShortening` (Algorithm 2, Eq. (21)).
  - Binary discrete memoryless channel (B-DMC) probabilities, recursive multi-layer kernel decomposition (`background.tex` Eq. (1)), successive cancellation decoding rule (Eq. (2)), single-layer kernel processing (Eq. (3)), and kernel processing under equivalent row additions and shortening (`shortening.tex` §II-B, Eqs. (12)–(13)), including formal repairs and counterexamples for two index/inverse discrepancies in `shortening.tex` §II-B (see `## Formalization Notes`).
- **Out of scope**:
  - The heuristic scaling exponent $\mu(K)$ (which the paper notes in §II-C-2 has no analytical formula beyond heuristic BEC estimation) and the numerical search tables / AWGN Monte Carlo simulation plots in `shortening.tex` §III-C (Table 1) and `numeric.tex` §IV (Figures 1–2).

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| `background.tex` §II-A–II-C (Eqs. (4)–(5)), `shortening.tex` Prop. 1, Lemma 3, Alg. 2 line 2 | `Papers/arxiv_2110_07351/Defs.lean` | `IsPolarizationKernel`, `arikanKernel`, `arikanMatrix`, `digitReversalPerm`, `kroneckerPower`, `polarTransformMatrix`, `kernelCode`, `partialDist`, `partialDistProfile`, `kernelErrorExponent`, `partialDist_le_hammingNorm`, `addRowAbove`, `kernelCode_addRowAbove`, `partialDist_addRowAbove`, `kernelErrorExponent_addRowAbove`, `IsUpperUnitriangular`, `exists_reducedKernel` |
| `shortening.tex` §II-A Alg. 1, Lemma 1 (Eqs. (6)–(7)), Def. 1; §III-A Lemma 2 (Eqs. (14)–(15)), Lemma 4 (Eqs. (16)–(18)) | `Papers/arxiv_2110_07351/SingleShortening.lean` | `lastNonzeroRowInCol`, `shortenUpperTriangular`, `shortenSingleRowOp`, `shortenSingleCoordinate`, `isUnit_shortenSingleCoordinate`, `shortened_kernel_codes_before`, `shortened_kernel_codes_from`, `IsShortenedKernelAt`, `partialDist_shortenSingle_ge_of_lt`, `partialDist_shortenSingle_eq_of_ge`, `singleModifiedRows`, `partialDist_shortenSingle_of_weight_eq_pdp` |
| `shortening.tex` §II-A Eqs. (8)–(11), Theorem 1 | `Papers/arxiv_2110_07351/MultiShortening.lean` | `shortenByList`, `retainedRowEmbOfList`, `retainedColEmbOfList`, `removedRowSetOfList`, `isUnit_shortenByList`, `shortenPattern`, `isUnit_shortenPattern`, `patternModifiedRows`, `kernelCode_shortenByList`, `kernelCode_shortenByList_perm_invariant`, `partialDist_shortenByList_perm_invariant`, `kernelErrorExponent_shortenByList_perm_invariant` |
| `shortening.tex` §II-A Def. 2, §III-A Cor. 1 (Eqs. (19)–(20)), §III-B Alg. 2 (Eq. (21)) | `Papers/arxiv_2110_07351/OptimalShortening.lean` | `retainedRowEmb`, `removedRowSet`, `IsShortenedKernelOn`, `isShortenedKernelOn_shortenPattern`, `partialDist_shortenPattern_ge`, `partialDist_shortenPattern_le_hammingNorm`, `partialDist_shortenPattern_eq_of_notMem_modified`, `errorExponentLowerBound`, `errorExponentUpperBound`, `findOptimalShortening`, `findOptimalShortening_mem`, `findOptimalShortening_optimal` |
| `background.tex` §II-B Eqs. (1)–(3), `shortening.tex` §II-B Eqs. (12)–(13), non-vacuity witnesses | `Papers/arxiv_2110_07351/KernelProcessing.lean` | `BinaryDMC`, `polarTransformProb`, `singleLayerProb`, `polarTransformProb_recursive`, `scDecision`, `mixedKernelMatrix`, `singleLayerProb_upperUnitriangular_mul`, `reducedShortenedSingleLayerProb_eq`, `shortenedSingleLayerProb_eq`, `shortening_tex_line133_row_index_discrepancy`, `shortening_tex_eq11_inv_orientation_discrepancy`, `arikanMatrix_two_shortening_witnesses` |
