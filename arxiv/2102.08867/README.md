# Hypergraph Laplacians in Diffusion Framework (`arXiv:2102.08867v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Weight Matrix Ordering in Definition 2 (Section 3.1)**:
   - **Preprint statement**: In Section 3.1 (Definition 2), the pair Laplacian between $k$-simplices and $l$-simplices ($k \ne l$) is written as
     $$\mathcal{L}_{k,l} = \begin{cases} W_l^{-1} D_{k,l}^T W_k D_{k,l} & \text{if } k < l \\ D_{l,k} W_k^{-1} D_{l,k}^T W_l & \text{if } k > l, \end{cases}$$
     where $D_{p,r}$ is an $n_r \times n_p$ matrix and $W_m$ is an $n_m \times n_m$ diagonal weight matrix.
   - **Note**: Because $D_{k,l}$ has size $n_l \times n_k$ (so $D_{k,l}^T$ has size $n_k \times n_l$), the matrix products $W_l^{-1} D_{k,l}^T W_k D_{k,l}$ ($n_l \times n_l$ multiplying $n_k \times n_l$) and $D_{l,k} W_k^{-1} D_{l,k}^T W_l$ ($n_k \times n_l$ multiplying $n_k \times n_k$) have incompatible inner matrix dimensions whenever $n_k \ne n_l$. On the paper's own 4-vertex, 5-edge simplicial complex (Figure 2, Example 4), $n_0 = 4 \ne n_1 = 5$ (`Papers.arxiv_2102_08867.errata_def_lapkk_dimension_mismatch`).
   - **Resolution**: Consistent with the Horak–Jost up and down simplicial Laplacians in Section 2.2.2 ($\mathcal{L}_i^{\mathrm{up}} = W_i^{-1} D_i^T W_{i+1} D_i$ and $\mathcal{L}_i^{\mathrm{down}} = D_{i-1} W_{i-1}^{-1} D_{i-1}^T W_i$), the indices $k$ and $l$ on $W$ are swapped so that
     $$\mathcal{L}_{k,l} = \begin{cases} W_k^{-1} D_{k,l}^T W_l D_{k,l} & \text{if } k < l \\ D_{l,k} W_l^{-1} D_{l,k}^T W_k & \text{if } k > l. \end{cases}$$
     This yields an $n_k \times n_k$ matrix for all $k \ne l$, specializes to $\mathcal{L}_k^{\mathrm{up}}$ when $l = k + 1$ and $\mathcal{L}_k^{\mathrm{down}}$ when $l = k - 1$, satisfies $W_k$-self-adjointness $W_k \mathcal{L}_{k,l} = (W_k \mathcal{L}_{k,l})^T$, and agrees with the preprint's formulas in the unweighted case $W_m = I_{n_m}$.

2. **Edge Labeling Convention in Figure 2 (Examples 4 and 8)**:
   - **Preprint statement**: In the diagram in Figure 2 (`toySimplex.png`), the edge between $v_1$ and $v_4$ is drawn with label $e_4$ and the edge between $v_3$ and $v_4$ is drawn with label $e_5$.
   - **Note**: In the explicit incidence matrices $D_{0,1}$ and $D_{1,2}$ of Example 4, row $e_4$ is $(0, 0, 1, 1)$ (corresponding to $\{v_3, v_4\}$) and row $e_5$ is $(1, 0, 0, 1)$ (corresponding to $\{v_1, v_4\}$), and every downstream matrix in Examples 4 and 8 uses this assignment.
   - **Resolution**: We follow the matrix definitions $e_4 = \{v_3, v_4\}$ and $e_5 = \{v_1, v_4\}$ in `Papers.arxiv_2102_08867.toyComplex` (see `Papers.arxiv_2102_08867.errata_fig_simpcomp_edge_swap` and `Papers.arxiv_2102_08867.toy_incidence_0_1`).

## Source & Attribution

- **Title**: *Hypergraph Laplacians in Diffusion Framework*
- **Author(s)**: Mehmet Emin Aktas, Esra Akbas
- **Copyright**: Copyright © 2021 Mehmet Emin Aktas, Esra Akbas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.08867 (`arXiv:2102.08867v1`); arXiv cs.SI, math.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, worked examples, and combinatorial properties in *Hypergraph Laplacians in Diffusion Framework* (`arXiv:2102.08867v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Graph & Simplicial Hodge Laplacian Preliminaries** (Section 2): weighted graph degree, adjacency, and Laplacian matrices $L = D - A$ (symmetry and zero row sums), simplex weight matrices $W_k$ and $W_k^{-1}$, and Horak–Jost weighted up and down simplicial Laplacians $\mathcal{L}_i^{\mathrm{up}}$ and $\mathcal{L}_i^{\mathrm{down}}$.
- **Fixed-Dimension Hypergraph Laplacians** (Section 3.1): cross-dimensional incidence matrices $D_{p,r}$ (Definition 1), fixed-dimension pair Laplacians $\mathcal{L}_{k,l}$ (Definition 2, with the dimensionally consistent weighted ordering documented in `## Formalization Notes`), fixed-dimension hypergraph Laplacians $\mathcal{L}_k$ (Definition 3), weighted self-adjointness $W_k \mathcal{L}_k = (W_k \mathcal{L}_k)^T$, unweighted symmetry, and exact combinatorial neighbor-count formulas for diagonal and off-diagonal entries.
- **Generalized Hypergraph Laplacians** (Section 3.2): cross-dimensional simplex adjacency, mediated incidence matrices $D_{p,r}^q$ (Definition 5), unification of boundary and off-boundary cases, matrix product factorizations ($q < p < r$, $p < q < r$, $p < r < q$), total incidence matrices $\mathcal{D}_{p,r}$ (Definition 6), and the graded block-matrix generalized hypergraph Laplacian $\mathcal{L}_H$ (Definition 7), together with unweighted symmetry and diagonal neighbor-count formulas.
- **Worked Examples** (Examples 4 & 8, Figure 2): explicit construction of the 4-vertex, 5-edge, 2-triangle simplicial complex and full matrix verification of all incidence matrices ($D_{0,1}, D_{0,2}, D_{1,2}$), pair Laplacians ($\mathcal{L}_{0,1}, \mathcal{L}_{0,2}, \mathcal{L}_{1,0}, \mathcal{L}_{1,2}, \mathcal{L}_{2,0}, \mathcal{L}_{2,1}$), fixed-dimension Laplacians ($\mathcal{L}_0, \mathcal{L}_1, \mathcal{L}_2$), mediated incidence matrices ($D_{0,1}^2, D_{0,2}^1, D_{1,2}^0$), total incidence matrices ($\mathcal{D}_{0,1}, \mathcal{D}_{0,2}, \mathcal{D}_{1,2}$), and the $11 \times 11$ generalized Laplacian $\mathcal{L}_H$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2102_08867.lean` | Root umbrella exporting all formalization modules |
| `Papers/arxiv_2102_08867/FixedDimLaplacian.lean` | Graph Laplacian preliminaries, $D_{p,r}$ (Definition 1), $\mathcal{L}_{k,l}$ (Definition 2), $\mathcal{L}_k$ (Definition 3), weighted self-adjointness, symmetry, and neighbor-count entry formulas |
| `Papers/arxiv_2102_08867/GeneralizedLaplacian.lean` | Cross-dimensional simplex adjacency, $D_{p,r}^q$ (Definition 5), matrix product factorizations, $\mathcal{D}_{p,r}$ (Definition 6), and $\mathcal{L}_H$ (Definition 7) |
| `Papers/arxiv_2102_08867/ToyComplexExample.lean` | Construction of Figure 2, full matrix verifications for Examples 4 and 8, and a dimensional counterexample for Definition 2 |
| `## Formalization Notes` | Statement discrepancies and formalization notes for `arXiv:2102.08867v1` |
