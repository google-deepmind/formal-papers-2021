# Boolean Matrix Factorization via Nonnegative Auxiliary Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and theorems of
*Boolean Matrix Factorization via Nonnegative Auxiliary Optimization* (`arXiv:2106.04708v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Boolean Matrix Factorization via Nonnegative Auxiliary Optimization*
- **Author(s)**: Duc P. Truong, Erik Skau, Derek Desantis, Boian Alexandrov
- **Copyright**: Copyright © 2021 Duc P. Truong, Erik Skau, Derek Desantis, Boian Alexandrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04708 (`arXiv:2106.04708v1`); DOI: https://doi.org/10.1109/ACCESS.2021.3107189; arXiv cs.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical formulations, theorems, algorithms, rank relations, and synthetic probability
identities in `arXiv:2106.04708v1` are formalized inside `namespace Papers.arxiv_2106_04708`
under standard Lean axioms (with no additional axioms or unproved hypotheses).
Empirical benchmark evaluations on synthetic sweeps and real-world datasets (UCI Zoo, Congressional
Voting Records, LUCAP0) in Section 4 are experimental comparisons rather than mathematical
theorems; the mathematical components introduced in Section 4 (synthetic Bernoulli product entry
density and inversion in Section 4.1, Bernoulli noise flipping $+_f$ in Section 4.3, and the
Boolean/nonnegative/real rank inequalities and rank-gap lower bound in Section 4.4) are formalized
in full.

### Module Structure

- `Papers/arxiv-2106.04708/Defs.lean` — Section 1 and Section 3.1:
  - Boolean matrices via `Matrix.IsZeroOne` and entrywise nonnegative matrices via
    `Matrix.IsEntrywiseNonneg`, `boolToRealMatrix`, `matrixSupport`, and the Boolean matrix product
    `booleanMatrixMul` ($W \otimes_B H$).
  - BMF problem formulation (`IsBMFFeasible`, `bmfObjective`, `IsExactBMFSolution`), NAO / BANMF
    problem formulation (`IsAuxiliaryFeasible`, `IsNAOFeasible`, `naoObjective`,
    `IsExactNAOSolution`), and entrywise thresholding (`thresholdMatrix`).
  - **Theorem 1** (`isExactNAOSolution_mul_of_isExactBMFSolution`,
    `exists_isExactNAOSolution_of_isExactBMFSolution`): every exact BMF decomposition $(W, H)$ of
    $X = W \otimes_B H$ induces an exact NAO solution $(Y, W, H)$ with $Y = W H \in \mathbb{R}_+^{m \times n}$.
  - **Theorem 2** (`isExactBMFSolution_thresholdMatrix_of_isExactNAOSolution`): thresholding any
    exact NAO solution $(Y, W, H)$ of a Boolean matrix $X$ at $\delta = 0$ yields an exact BMF
    decomposition $(\hat{W}, \hat{H})$ with $X = \hat{W} \otimes_B \hat{H}$, establishing
    `exists_isExactBMFSolution_iff_exists_isExactNAOSolution`.
- `Papers/arxiv-2106.04708/Convergence.lean` — Section 3.2 and Section 3.2.1:
  - **Algorithm 1** (`nmfUpdateW`, `nmfUpdateH`, `nmfUpdateW_denom_pos`, `nmfUpdateH_denom_pos`,
    `clampAuxiliaryEntry`, `updateAuxiliaryY`, `banmfInit`, `banmfStep`, `banmfIter`) and
    preservation of NAO feasibility.
  - Complete proof from first principles of Lee–Seung NMF multiplicative update monotonicity
    (`naoObjective_nmfUpdateH_le`, `naoObjective_nmfUpdateW_le`, `naoObjective_nmfUpdate_le`) and
    auxiliary projection error reduction (`naoObjective_updateAuxiliaryY_le`).
  - **Theorem 3** (`naoObjective_banmfStep_le`, `antitone_naoObjective_banmfIter`,
    `tendsto_naoObjective_banmfIter`): nonincreasing property and convergence of the BANMF
    objective trajectory $\|Y_t - W_t H_t\|_F$.
  - **Algorithm 2** (`linspaceGrid`, `booleanizationGrid`, `IsGridBooleanizationOptimal`,
    `exists_isGridBooleanizationOptimal`, `isExactBMFSolution_of_isGridBooleanizationOptimal`,
    `sq_bmfObjective_eq_sum_abs`, `isGridBooleanizationOptimal_iff_sum_abs`): grid-search
    Booleanization, equivalence of Frobenius and entrywise $\ell_1$/Hamming optimality on
    `{0, 1}`-matrices, and exact recovery when $0$ belongs to the candidate threshold grids.
- `Papers/arxiv-2106.04708/Regularized.lean` — Section 3.2.2:
  - Regularized BANMF objective `regNAOObjective` using the Hadamard binary penalty
    $\frac{1}{2}\lambda \|W \odot W - W\|_F^2 + \frac{1}{2}\lambda \|H \odot H - H\|_F^2$ and exact
    solution predicate `IsExactRegNAOSolution`.
  - Regularized analogs of Theorems 1 and 2 (`isExactRegNAOSolution_mul_of_isExactBMFSolution`,
    `isExactBMFSolution_thresholdMatrix_of_isExactRegNAOSolution`,
    `exists_isExactBMFSolution_iff_exists_isExactRegNAOSolution`).
  - **Algorithm 3** (`regNmfUpdateW`, `regNmfUpdateH`, `regBanmfStep`, `regBanmfIter`), NAO
    feasibility and strict-positivity preservation, fixed-point stability on exact binary
    factorizations, and concrete NAO-feasible witnesses demonstrating that regularized updates need
    not decrease the objective (`exists_regNAOObjective_lt_regBanmfStep`,
    `exists_naoObjective_lt_regBanmfStep`).
- `Papers/arxiv-2106.04708/RankAndSynthetic.lean` — Sections 1, 4.1, 4.3, and 4.4:
  - Boolean rank `booleanRank`, canonical `PaperLib` nonnegative rank `Matrix.nonnegRank`
    (`PaperLib.LinearAlgebra.Matrix.NonnegRank`), linear rank `Matrix.rank`, the inequalities
    $\mathrm{rank}_{\mathbb{B}}(X) \le \mathrm{rank}_+(X)$
    (`booleanRank_map_toReal_le_nonnegRank`, `booleanRank_le_nonnegRank_map_toNNReal`) and
    $\mathrm{rank}(X) \le \mathrm{rank}_+(X)$ (`rank_le_nonnegRank_map_toNNReal`), and the
    rank-gap lower bound $\mathrm{rank}(X) - k \le \mathrm{rank}_+(X) - \mathrm{rank}_{\mathbb{B}}(X)$
    (`rank_sub_le_nonnegRank_sub_booleanRank`).
  - Concrete separation witnesses (`rankGapWitness3` with $\mathrm{rank}_{\mathbb{B}}(X) = 2 < 3 =
    \mathrm{rank}(X) = \mathrm{rank}_+(X)$, and the canonical `Matrix.squareSlackMatrix` with
    $\mathrm{rank}(X) = 3 < 4 = \mathrm{rank}_{\mathbb{B}}(X) = \mathrm{rank}_+(X)$) plus the
    joint non-vacuity check `joint_nonvacuity_rankGapWitness3`.
  - Synthetic Bernoulli Boolean product entry probability $1 - (1 - p_W p_H)^k$ derived on an
    arbitrary probability space (`measureReal_booleanMatrixMul_unit_eq_one`,
    `measureReal_booleanMatrixMul_apply_eq_one`), exact density inversion
    $p = \sqrt{1 - (1 - d)^{1/k}}$ (`probBooleanMulEntryOne_syntheticFactorProb`,
    `measureReal_booleanMatrixMul_apply_eq_one_of_syntheticFactorProb`), and Bernoulli noise
    flipping $+_f$ (`flipBooleanMatrix`, `measureReal_flipBooleanMatrix_unit_eq_one`,
    `measureReal_flipBooleanMatrix_apply_eq_one`).
