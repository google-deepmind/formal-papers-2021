# A Weighted State Redistribution Algorithm for Embedded Boundary Grids (`arXiv:2112.12360v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, conservation theorems, linearity preservation properties, concrete `3 × 3` cut-cell matrix verification, parallel halo stencil bounds, and multi-physics time-stepping conservation laws from *A Weighted State Redistribution Algorithm for Embedded Boundary Grids* (`arXiv:2112.12360v2`).

## Formalization Notes

### 1. Index-Order Phrasing in the Verbal Description of `A^{orig}` (Section 3.1)

- **Location**: `main.tex`, Section 3.1 (`arXiv:2112.12360v2`, prose immediately following the explicit `9 × 9` displays of `A^{orig}` and `A^{wght}`).
- **Note**: Following the explicit `9 × 9` displays of `A^{orig}` and `A^{wght}` and the volume identity `V̂ = A V` in Section 3.1 (`main.tex`), the prose states: *"In $A^{orig}$ the entries $a_{ij}$ are the inverse of cell $j$'s overlap count, if cell $i$ is in cell $j$'s neighborhood."* Under row-major indexing `(i, j)` where row `i` corresponds to neighborhood `M_i` (`(A V)_i = ∑_j a_{ij} V_j = V̂_i`), a nonzero entry at `(i, j)` occurs when cell `j` is in cell `i`'s neighborhood (`j ∈ M_i`), rather than `i ∈ M_j`.
- **Counterexample**: On the paper's own `3 × 3` cut-cell grid in Figure 3 (Section 3.1 of `main.tex`), cell `3` (index `2` in `Fin 9`) has neighborhood `M_3 = {2, 3}` while cell `2` (index `1` in `Fin 9`) has neighborhood `M_2 = {2}`, with overlap counts `N_2 = 2` and `N_3 = 1`. The literal condition `i ∈ M_j` sets `a_{2,3} = 1 / N_3 = 1` and `a_{3,2} = 0`, contradicting the paper's explicit matrix `A^{orig}` in Section 3.1 (`main.tex`, which has `a_{2,3} = 0` and `a_{3,2} = 1/2`) and violating column-stochasticity (`∑_i a_{i,3} = a_{2,3} + a_{3,3} = 2 ≠ 1`). This counterexample is formalized in `Papers.arxiv_2112_12360.verbalIndexOrder_ne_matOrig` (`Papers/arxiv_2112_12360/Benchmark3x3.lean`).
- **Resolution**: Define `(matOrig M) i j = if j ∈ M i then 1 / N_j else 0` (and correspondingly `(matWght vTarget M V) i j = beta_i / N_j` for `j ∈ M⁻_i`). With `j ∈ M i`, `matOrig` reproduces the paper's explicit `9 × 9` matrix `A^{orig}` entry-for-entry (`matOrig_nbhdFig2_eq`), satisfies `V̂ = A V` (`VhatMat_matOrig_eq`), and obeys `eᵀ A = eᵀ` (`matOrig_col_sum`).

## Source & Attribution

- **Title**: *A Weighted State Redistribution Algorithm for Embedded Boundary Grids*
- **Author(s)**: Andrew Giuliani, Ann S. Almgren, John B. Bell, Marsha J. Berger, Marc T. Henry de Frahan, Deepak Rangarajan
- **Copyright**: Copyright © 2021 Andrew Giuliani, Ann S. Almgren, John B. Bell, Marsha J. Berger, Marc T. Henry de Frahan, Deepak Rangarajan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12360v2 (`arXiv:2112.12360v2`); DOI: https://doi.org/10.1016/j.jcp.2022.111305; Journal of Computational Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - **3D & Weighted SRD Operators and Weight Bounds (`Defs.lean`)**: `CutCellGrid` structure on finite active fluid cell sets (Sections 2.1–2.3 of `main.tex`), overlap sets `W_i`, punctured sets `M⁻_i`, `W⁻_i`, overlap counts `N_i`, original 3D SRD preprocessing/postprocessing (`VhatOrig`, `centroidHatOrig`, `QhatOrig`, `qRecon`, `updateOrig`; Eqs. (1)–(6) of `main.tex`), weighted SRD blend weights `beta` and `alpha` (Section 3.1, Eqs. (8)–(12) of `main.tex`), sharp bounds `0 ≤ β_i ≤ 1` and `1 / N_i ≤ α_i ≤ 1`, and strict positivity of weighted neighborhood volumes `V̂_i > 0`.
  - **Matrix Formulation, Conservation & Linearity Preservation (`Conservation.lean`)**: redistribution matrices `matOrig` (`A^{orig}`) and `matWght` (`A^{wght}`), entry nonnegativity and unit column sums `eᵀ A = eᵀ` (Section 3.1 of `main.tex`), general nonnegative column-stochastic SRD operators (`VhatMat`, `centroidHatMat`, `QhatMat`, `updateMat`), equivalence with explicit cell-sum formulas, slope-correction matrix decomposition, centroid orthogonality `Vᵀ [Diag(x_d) Aᵀ - Aᵀ Diag(x̂_d)] σ_d = 0`, exact discrete conservation `Vᵀ U^{n+1} = Vᵀ Û` with and without reconstructed linear slopes, exact reproduction of affine states (`updateOrig_linearity_preserving`, `updateWght_linearity_preserving`), and zero-slope discrete maximum-principle bounds.
  - **Concrete `3 × 3` Cut-Cell Benchmark (`Benchmark3x3.lean`)**: exact formalization of the 9-cell cut-cell grid in Figure 3 (Section 3.1 of `main.tex`), overlap counts `[1, 2, 1, 2, 4, 2, 1, 2, 1]`, entry-by-entry verification of the explicit `9 × 9` matrices `A^{orig}` and `A^{wght}`, concrete `CutCellGrid (Fin 9)` instantiation `cutCellGridFig2`, and counterexample for the verbal index-order phrasing in Section 3.1 of `main.tex`.
  - **Parallel Halo Bounds & Multi-Physics Time-Stepping (`Applications.lean`)**: `ℓ∞` stencil-radius bounds proving the `3`-cell postprocessing halo and `5`-cell preprocessing halo (Section 4, Figure 7 of `main.tex`), discrete conservation for the compressible reacting predictor-corrector scheme (Section 5.1, Steps 1–7 of `main.tex`), and discrete conservation and interior flux telescoping for the low Mach number convective SRD update (Section 5.2, Steps 4–5 of `main.tex`).
- **Non-theorem computational simulations**: Sections 3.2 and 6 (`main.tex`) present numerical PDE simulation runs in AMReX-Hydro, PeleC (piston-bowl fuel injection), and MFIX-Exa (circulating fluidized bed) rather than formal mathematical propositions; these empirical simulations are outside the formal theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2112_12360.lean` | Top-level umbrella importing all modules below |
| `Papers/arxiv_2112_12360/Defs.lean` | `CutCellGrid`, overlap counts, original & weighted SRD definitions, weight bounds `0 ≤ α, β ≤ 1` |
| `Papers/arxiv_2112_12360/Conservation.lean` | `matOrig`, `matWght`, `eᵀ A = eᵀ`, general matrix SRD, discrete conservation, linearity preservation |
| `Papers/arxiv_2112_12360/Benchmark3x3.lean` | Figure 3 `3 × 3` grid, `9 × 9` matrix verifications, `cutCellGridFig2`, and Section 3.1 counterexample |
| `Papers/arxiv_2112_12360/Applications.lean` | Parallel `3`-cell / `5`-cell halo bounds and compressible reacting / low Mach conservation laws |
| `## Formalization Notes` | Statement discrepancy note on the verbal matrix-entry description in Section 3.1 of `main.tex` |
