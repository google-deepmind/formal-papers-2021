# Constant-Sized Robust Self-Tests for States and Measurements of Unbounded Dimension (`arXiv:2103.01729v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laura Mančinska, Jitendra Prakash, and Christopher Schafhauser,
*"Constant-sized robust self-tests for states and measurements of unbounded dimension"*
(`arXiv:2103.01729v1`, compiled source `Self-testing_v17_arxiv_v1.tex`).

## Scope

Every compiled definition, construction, lemma, proposition, theorem, and corollary from
Sections 1–7 and Appendices A–B is formalized and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external-theorem axioms. This includes full
constructive and operator-algebraic proofs of the finite-group Gowers–Hatami theorem (Theorem 1.1),
the Kruglyak–Rabanovich–Samoilenko classification of projections summing to scalar multiples of the
identity (Theorem 5.1), the Gelfand–Naimark–Segal embedding (Theorem A.1), and the algebraic
Gowers–Hatami stability theorem for `\mathscr{P}_{n, x}` (Theorem 6.5).

One minor statement discrepancy in Remark 3.8 (missing the off-diagonal sum factor `2(k - 1)` when
replacing `‖p - p̃‖₁ ≤ δ` by entrywise bounds `|p(i, j | v, v)| ≤ δ`) is documented with a formal
counterexample and sharp repaired theorems in
[Formalization Notes](#formalization-notes); all downstream sections (`§4–§7`) are unaffected.

## Source & Attribution

- **Title**: *Constant-sized robust self-tests for states and measurements of unbounded dimension*
- **Author(s)**: Laura Mančinska, Jitendra Prakash, Christopher Schafhauser
- **Copyright**: Copyright © 2021 Laura Mančinska, Jitendra Prakash, Christopher Schafhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.01729 (`arXiv:2103.01729v1`); arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and its [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`Papers/arxiv-2103.01729/`)

Root umbrella module: `Papers/arxiv-2103.01729.lean`.

| Module | Sections / Contents | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | `§2`–`§3` Preliminaries, strategies, synchronous correlations | `IsDensityMatrix`, `stateSeminorm`, `schmidt_decomposition_and_uniqueness`, `QuantumStrategy`, `QuantumCorrelations`, `convex_quantumCorrelations`, `IsSynchronousCorrelation`, `correlationL1Dist` |
| `SelfTestingDefs.lean` | `§4` Local `ε`-dilations & self-testing | `IsLocalEpsDilation`, `IsLocalDilation`, `correlation_eq_of_isLocalDilation`, `SelfTests`, `RobustlySelfTests` |
| `SynchronousCorrelations.lean` | `§1`, `§3`–`§4`, App. A | `gowers_hatami_finite_group`, `approx_vectors_of_correlationL1Dist`, `synchronous_proj_strat`, `stateTrace_comm_sub_le`, `remark38_counterexample`, `approx_vectors_of_offDiag_le`, `isLocalEpsDilation_trans`, `exists_fullSchmidtRank_localDilation`, `gns_abstract_cstar_embedding` |
| `ProjectionCorrelations.lean` | `§5` Projection-sum correlations | `ProjSumSpectrum`, `krs_theorem`, `canonicalProjSumMatrices`, `canonicalProjSumStrategy`, `canonicalProjSumCorrelation`, `const_trace_projSum`, `canonicalProjSumCorrelation_table`, `simplex_vectors_iff_projSum`, `triangleProjMat`, `max_eigenvalue_projSum_tensor` |
| `AlgebraicGowersHatami.lean` | `§6.1`–`§6.5` Exact self-testing & stability | `selfTests_canonicalProjSum`, `IsApproxPolyRep`, `almost_corr_implies_approx_rep`, `tracialNullIdeal`, `isClosed_tracialNullIdeal`, `gowers_hatami_projSum` |
| `RobustnessEstimates.lean` | `§6.7`–`§6.9` Quantitative estimates | `approx_eigenvector_proj_norm_sq`, `expectation_tensor_sub_le`, `norm_tensor_sub_le`, `near_vectors_of_proj` |
| `RobustSelfTesting.lean` | `§6.10` Main robust self-testing theorem | `robustlySelfTests_canonicalProjSum` |
| `FourProjectionsRecipe.lean` | App. B Recursive construction | `tetrahedronVecs`, `tetrahedronProjMat`, `krsFourStepRecipe`, `exists_four_projections_by_recipe` |
| `FourProjectionsExample.lean` | App. B Explicit `k = 2` `5 × 5` example | `qOneMat`, `uOneMat`, `gamma1Mat`, `gamma2Mat`, `pTwoMat`, `pTwoMat_isStarProjection_trace_and_sum` |
| `Implications.lean` | `§7` Corollaries 7.1–7.3 & Introduction corollaries | `robustlySelfTests_four_projections`, `unitary_intertwiner_four_projections_canonical`, `exists_four_projections_recipe_canonical_equiv`, `oddMaxEntangledStrategy`, `robustlySelfTests_maxEntangled_odd`, `robustlySelfTests_four_projections_rank_k` |
| `DensityStrategies.lean` | `§7` Mixed strategies & purification | `DensityQuantumStrategy`, `DensityQuantumStrategy.ofPure`, `DensityQuantumStrategy.exists_pure_strategy_correlation_eq`, `densityQuantumStrategy_canonical_witness`, `densityQuantumStrategy_mixed_witness` |
| `DensityMatrixSelfTesting.lean` | `§7` Density-matrix self-testing (Eq. `(7.1)`) | `densityMatrix_selfTests_canonicalProjSum` |
| `Extremality.lean` | `§7` Extremality in `C_q(n, 2)` | `canonicalProjSumCorrelation_mem_extremePoints` |

### Reusable `PaperLib/` Library Modules

- `PaperLib.Analysis.InnerProductSpace.SchmidtDecomposition.OperatorVector`: operator–vector
  isometry `vec`, `opVec`, maximally entangled vector `φ_d`, and reduced density traces.
- `PaperLib.Analysis.InnerProductSpace.SchmidtDecomposition.Basic`: finite-dimensional Schmidt
  decomposition and uniqueness up to permutation of Schmidt coefficients.
- `PaperLib.Analysis.CStarAlgebra.FreeStarAlgebra`: free unital `⋆`-algebra on generators.
- `PaperLib.Analysis.CStarAlgebra.UniversalCStar`: universal unital `C*`-algebra on generators
  and polynomial relations, plus weak`-⋆` sequential tracial state limits.
- `PaperLib.Analysis.CStarAlgebra.MatrixQuotientLift`: Arveson/Choi–Effros unital completely
  positive lift from a `C*`-quotient into `CStarMatrix`.
- `PaperLib.Analysis.CStarAlgebra.ProjectionSum.Basic`: `IsProjectionSumFamily`, universal
  `C*`-algebra `ProjectionSumAlgebra n x`, and KRS recurrence scalars `krsScalar` / `krsDen` /
  `krsSpectrumSet`.
- `PaperLib.Analysis.CStarAlgebra.ProjectionSum.Reflection`: Kruglyak–Rabanovich–Samoilenko
  downward and upward Coxeter/reflection functors `KrsReflectDownSpace` and `KrsReflectUpSpace`.
- `PaperLib.Analysis.CStarAlgebra.ProjectionSum.Equivalence`: unitary equivalence of the
  reflection functors and tensor-product compatibility.
- `PaperLib.Analysis.CStarAlgebra.ProjectionSum.Irreducible`: canonical KRS matrix families,
  uniqueness of irreducible representations of `ProjectionSumAlgebra n x`, and
  `ProjectionSumAlgebra n x ≃⋆ₐ[ℂ] M_d(ℂ)` for `n ≥ 3`, `x ∈ Λ_n`.

## Formalization Notes

### Formalization Errata and Notes (`arXiv:2103.01729v1`)

All references below are to the compiled LaTeX source
`Self-testing_v17_arxiv_v1.tex` (`arXiv:2103.01729v1`).

### 1. Remark 3.8 (`Self-testing_v17_arxiv_v1.tex:293-295`): Off-Diagonal Entrywise Bound Factor

- **Source statement**: Remark 3.8 states that in Lemma 3.5 (`lem:approx-vectors`, L215–223) and
  Lemma 3.7 (`lem:st-app-tra`, L271–279), it is enough to replace the `ℓ¹`-distance assumption
  `‖p - p̃‖₁ ≤ δ` (for a synchronous `p̃ ∈ C_q^s(n, k)`) by the entrywise off-diagonal bound
  `|p(i, j | v, v)| ≤ δ` for all `i ≠ j` and all `v ∈ [n]`.
- **Statement discrepancy**: In the proof of Lemma 3.5(a) (L230–231) and Lemma 3.5(b),(c) (L241),
  summing the entrywise bound `|p(i, j | v, v)| ≤ δ` over `j ≠ i` yields `(k - 1) δ` for the
  one-sided sums `p_A(i|v) - p(i,i|v,v) = ∑_{j ≠ i} p(i,j|v,v)` and `p_B(i|v) - p(i,i|v,v)`, and
  `2(k - 1) δ` for `p_A(i|v) + p_B(i|v) - 2 p(i,i|v,v)`. Under `‖p - p̃‖₁ ≤ δ` the entire sum is
  bounded by `δ`, whereas under `|p(i, j | v, v)| ≤ δ` for `i ≠ j` the literal `√δ` bound in
  Lemma 3.5(a) (and `2 ℓ √δ` in Lemma 3.7) fails already for `k = 2`.
- **Formal counterexample**: `Papers.arxiv_2103_01729.remark38_counterexample` in
  `Papers/arxiv-2103.01729/SynchronousCorrelations.lean` exhibits `(n, k, δ) = (1, 2, 1/4)` with
  the maximally entangled strategy `ψ = φ₂ ∈ ℂ² ⊗ ℂ²`, Alice's computational-basis projection
  `E₀ = |e₀⟩⟨e₀|`, and Bob's Hadamard-basis projection `F₀ = |w₊⟩⟨w₊|` (`w₊ = (e₀ + e₁)/√2`),
  satisfying `|p(i, j | v, v)| ≤ 1/4 = δ` for all `i ≠ j`, while
  `‖(E₀ ⊗ I₂) ψ - (I₂ ⊗ F₀) ψ‖ = 1 / √2 > 1 / 2 = √δ`.
- **Sharp repair**: Formalized in `Papers/arxiv-2103.01729/SynchronousCorrelations.lean`:
  - `Papers.arxiv_2103_01729.approx_vectors_of_offDiag_le`: proves the sharp bounds
    `√(2(k - 1)δ)` in (a), `√((k - 1)δ)` in (b) and (c), and `(1 + √2) √((k - 1)δ)` in (d) and
    (e) (matching the `(n, k, δ) = (1, 2, 1/4)` counterexample where `√(2(k - 1)δ) = 1 / √2`).
  - `Papers.arxiv_2103_01729.stateTrace_comm_sub_le_of_offDiag_le` and
    `Papers.arxiv_2103_01729.stateTrace_comm_sub_le_of_offDiag_le_right`: prove the sharp
    commutator bounds `2 ‖W‖_len √(2(k - 1)δ)` on Alice's and Bob's subsystems.
- **Downstream impact**: None. Sections 4–7 invoke Lemma 3.5 and Lemma 3.7 solely under the
  `ℓ¹`-distance hypothesis `‖p - p̃‖₁ ≤ δ`.

### 2. Definition 4.6 (`Self-testing_v17_arxiv_v1.tex:330-332`): Strict Positivity in Robust Self-Testing

- **Source statement**: Definition 4.6 states that `p̃` robustly self-tests `S̃` if `p̃`
  self-tests `S̃` and for each `ε ≥ 0`, there exists `δ ≥ 0` such that any strategy `S`
  inducing a correlation `p` with `‖p - p̃‖₁ ≤ δ` admits `S̃` as a local `ε`-dilation.
- **Formalization note**: If `δ = 0` were allowed for `ε > 0`, the robustness clause would
  reduce to exact self-testing; in the proof of Theorem 6.10
  (`Self-testing_v17_arxiv_v1.tex:737`), the authors accordingly work with `ε > 0` and
  construct `δ > 0`. In `Papers.arxiv_2103_01729.RobustlySelfTests`, we formalize the
  non-vacuous strict-positivity quantifier (`∀ ε > 0, ∃ δ > 0, ...`) and provide
  `Papers.arxiv_2103_01729.RobustlySelfTests.exists_nonneg` showing that it implies the
  literal `ε ≥ 0`, `δ ≥ 0` quantifier (using `SelfTests` at `ε = 0`, `δ = 0`).
