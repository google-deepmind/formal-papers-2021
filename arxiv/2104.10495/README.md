# Formalization of `arXiv:2104.10495v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Olga Frolkina, *Most Cantor sets in $\mathbb{R}^N$ are in general position with respect to all projections* (`arXiv:2104.10495v2`, 2022; published in *Bulletin Polish Acad. Sci. Math.* 2022).
**Source**: `main.tex`
**Umbrella module**: `Papers.arxiv_2104_10495` (`Papers/arxiv_2104_10495.lean`)

## Source & Attribution

- **Title**: *Most Cantor sets in $\mathbb R^N$ are in general position with respect to all projections*
- **Author(s)**: Olga Frolkina
- **Copyright**: Copyright © 2021 Olga Frolkina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10495 (`arXiv:2104.10495v2`); DOI: https://doi.org/10.4064/ba221106-7-11; Bulletin Polish Acad. Sci. Math. 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Shared `PaperLib` Infrastructure Used
- `PaperLib.Topology.Hyperspace.CantorSubsets`:
  - Finitary relational independence (`Descriptive.IsIndependentFor`, `Descriptive.IsIndependentTuple`, `Descriptive.IsIndependentRel`).
  - Residuality and density of Cantor sets (`Descriptive.IsCantorSet`) in `TopologicalSpace.NonemptyCompacts X` over completely metrizable spaces without isolated points, and the Kuratowski–Mycielski theorem (`IsOpen.exists_isCantorSet_subset_and_isIndependentFor`).
  - The bundled Cantor hyperspace `TopologicalSpace.CantorSubsets X` ($\mathcal{C}(X)$) with subspace Vietoris topology, Hausdorff metric, `IsCompletelyMetrizableSpace` / `PolishSpace` / `BaireSpace` instances, comeagre/dense-$G_\delta$ restriction (`dense_setOf_of_dense_isGδ`, `mem_residual_setOf_of_mem_residual`), and uniform non-completeness witness (`not_completeSpace_cantorSubsets_real`, corresponding to `main.tex:255–256`).
- `PaperLib.SetTheory.Descriptive.CantorEngelking`: `Descriptive.IsCantorSet`, Brouwer's theorem (`Descriptive.isCantorSet_iff_nonempty_homeomorph_cantorSpace`), and `Descriptive.binaryUnitIntervalMap`.
- `PaperLib.Topology.Dimension.GeneralPosition`: `EuclideanSpace.InGeneralPosition`.

### Paper Formalization (`Papers/arxiv_2104_10495/`, all in `namespace Papers.arxiv_2104_10495`)
1. `Papers/arxiv_2104_10495/Defs.lean`:
   - Orthogonal projection fibers (`projectionFiber`), non-degenerate fibers (`nondegenerateProjectionFibers`), and bijection with nontrivial projected values (`nondegenerateProjectionFibersEquiv`).
   - Definition 3.1 (`main.tex:274–306`): `IsInGeneralPositionWrt`, `IsInGeneralPositionAllProjections` (on finite-dimensional spaces such as `EuclideanSpace ℝ (Fin N)`), and `IsInGeneralPositionFinDimProjections` (on general inner product spaces such as `lp (fun _ : ℕ ↦ ℝ) 2`).
   - Machine-checked verification of Remark 3.2 (`main.tex:308–334`) regarding the unweighted point-indexed sum formula in Cobb (1994, p. 127) (`HasLiteralPointFiberSumBound`, `not_forall_hasLiteralPointFiberSumBound_of_nontrivial`; see `## Formalization Notes`).
   - Definition 3.6 (`main.tex:415–425`): standard affine general position (`IsInAffineGeneralPosition`), equivalence with `EuclideanSpace.InGeneralPosition`, and proof that projection general position implies affine general position (`IsInGeneralPositionFinDimProjections.isInAffineGeneralPosition`, `main.tex:427–428`).
2. `Papers/arxiv_2104_10495/GramRelations.lean`:
   - Admissible parameter tuples (`IsAdmissibleArray`, `AdmissibleArray`) for Section 3.3 (`main.tex:483–502`).
   - Block difference vectors (`blockDiffVec`) and Gram-determinant rank loci (`gramRelationSet`), proving closedness (`isClosed_gramRelationSet`) and nowhere-density (`isNowhereDense_gramRelationSet`, `AdmissibleArray.isNowhereDense_relationSet`, `main.tex:503–568`).
3. `Papers/arxiv_2104_10495/CompactGeneralPosition.lean`:
   - Proposition 3.7 (`main.tex:435–471`): dense $G_\delta$ genericity of affine general position in `NonemptyCompacts (EuclideanSpace ℝ (Fin N))` (`dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_euclideanSpace`, `2 ≤ N`) and `NonemptyCompacts (lp (fun _ : ℕ ↦ ℝ) 2)` (`dense_and_isGδ_nonemptyCompacts_isInAffineGeneralPosition_lp`).
   - Hyperspace strata `AdmissibleArray.compactLocus` ($\mathcal{M}$) and `compactGeneralPositionLocus` ($\mathcal{P}$), Necessity (i)–(iv) and Sufficiency (`isIndependentFor_relationSet_iff_isInGeneralPositionFinDimProjections`, `main.tex:570–824`).
   - Theorem 3.4 (`main.tex:365–374`): `dense_and_isGδ_nonemptyCompacts_isInGeneralPositionAllProjections_euclideanSpace` (`2 ≤ N`) and `dense_and_isGδ_nonemptyCompacts_isInGeneralPositionFinDimProjections_lp`.
4. `Papers/arxiv_2104_10495/MainTheorem.lean`:
   - Main Theorem 3.3 (`main.tex:348–357`): `dense_and_isGδ_cantorSubsets_isInGeneralPositionAllProjections_euclideanSpace` (`2 ≤ N`) and `dense_and_isGδ_cantorSubsets_isInGeneralPositionFinDimProjections_lp` (plus `residual` formulations).
   - Cobb's existence theorem (`main.tex:336–341`): `exists_isCantorSet_and_isInGeneralPositionAllProjections_euclideanSpace` (`2 ≤ N`) and `exists_isCantorSet_and_isInGeneralPositionFinDimProjections_lp`.
   - Deterministic Cantor-set preservation under continuous maps with finite fibers and finitely many nontrivial fibers (`isCantorSet_image_of_finite_nontrivial_fibers`), yielding Corollary 3.5 (`main.tex:393–404`): `mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto_euclideanSpace` (`2 ≤ N`) and `mem_residual_cantorSubsets_forall_isCantorSet_orthogonalProjectionOnto_lp` (in both target-subspace and kernel-subspace forms).
   - Intended-domain joint positive witnesses (`exists_cantorSubsets_joint_witness_euclideanSpace`, `exists_cantorSubsets_joint_witness_lp`) and Zoretti's 1906 planar Cantor-graph separation counterexamples (`zorettiCantorSet`, `exists_cantorSubsets_not_cantor_projection_euclideanSpace`, `exists_cantorSubsets_not_cantor_projection_lp`, `main.tex:112–118`).

## Formalization Notes

### Verification of Remark 3.2 (Cobb 1994, p. 127) and Fiber-Indexed Sum Bound

1. **Source context (`main.tex`, `arXiv:2104.10495v2`)**:
   - In Definition 3.1 (`main.tex:301–302`), the cardinality bound on projection fibers $F(A) = (p_H|_M)^{-1}(p_H(A))$ is written with the fiber-weighted sum:
     $$\sum_{A \in M} \left(\frac{|F(A)| - 1}{|F(A)|}\right) \leqslant k,$$
     and Section 3.3 Sufficiency (`main.tex:817–819`) correspondingly uses $\sum_{A \in M} ((|F(A)| - 1)/|F(A)|) \geqslant \sum_{j=1}^s (i_j - 1) \geqslant k + 1$.
   - Remark 3.2 (`main.tex:308–334`) observes that Cobb (*Raising dimension under all projections*, Fund. Math. 144 (1994), p. 127) wrote the unweighted sum $\sum_{A \in M} (|F(A)| - 1) \leqslant k$, whereas the intended condition sums $(|F| - 1)$ over **distinct** non-degenerate fibers $F$.

2. **Mathematical analysis and machine-checked verification**:
   For $A \in M$, every non-degenerate fiber $F$ of cardinality $m = |F| \ge 2$ contains $m$ distinct points $A \in F$, each with $F(A) = F$; hence the weighted sum $\sum_{A \in M} ((|F(A)| - 1)/|F(A)|)$ equals $\sum_{F \in \mathcal{F}_{\mathrm{nd}}(H, M)} (|F| - 1)$, whereas the unweighted point-indexed sum weights each $F$ by $m(m - 1)$.

   In any real inner product space $E$ with $\dim_{\mathbb{R}} E \ge 2$ (such as $\mathbb{R}^N$ for $N \ge 2$ or $\ell_2$) and any subset $M \subseteq E$ containing at least two distinct points $x \neq y$ (for instance, any Cantor set), taking $H = \mathrm{Span}_{\mathbb{R}}\{y - x\}$ gives a nonzero proper subspace of dimension $k = \dim_{\mathbb{R}} H = 1$ with $x, y \in F(x) = F(y)$ and $|F(x)| = |F(y)| \ge 2$. When all fibers are finite and only finitely many are non-degenerate, the unweighted sum satisfies
   $$\sum_{A \in M} \bigl(|F(A)| - 1\bigr) \;\ge\; \bigl(|F(x)| - 1\bigr) + \bigl(|F(y)| - 1\bigr) \;\ge\; 1 + 1 \;=\; 2 \;>\; 1 \;=\; \dim_{\mathbb{R}} H.$$
   - In `Papers/arxiv_2104_10495/Defs.lean`:
     - `Papers.arxiv_2104_10495.HasLiteralPointFiberSumBound` formalizes the unweighted point-indexed condition discussed in Remark 3.2.
     - `Papers.arxiv_2104_10495.not_forall_hasLiteralPointFiberSumBound_of_nontrivial` proves under standard Lean axioms that whenever `2 ≤ Module.rank ℝ E` and `M.Nontrivial`, there exists a nonzero proper finite-dimensional subspace `H : Submodule ℝ E` (`H ≠ ⊥`, `H ≠ ⊤`, `FiniteDimensional ℝ H`) such that `¬ HasLiteralPointFiberSumBound H M`, with specializations `not_forall_hasLiteralPointFiberSumBound_of_isCantorSet`, `not_forall_hasLiteralPointFiberSumBound_euclideanSpace` (`2 ≤ N`), `not_forall_hasLiteralPointFiberSumBound_euclideanSpace_of_isCantorSet` (`2 ≤ N`), `not_forall_hasLiteralPointFiberSumBound_lp`, and `not_forall_hasLiteralPointFiberSumBound_lp_of_isCantorSet`.
     - `Papers.arxiv_2104_10495.IsInGeneralPositionWrt` formalizes the fiber-indexed sum bound `∑ᶠ F ∈ nondegenerateProjectionFibers H M, (F.ncard - 1) ≤ Module.finrank ℝ H` matching Definition 3.1 (`main.tex:301–302`) and Section 3.3 Necessity (iv) (`main.tex:734–754`), under which Proposition 3.7, the Section 3.3 Necessity/Sufficiency equivalence (`Papers.arxiv_2104_10495.isIndependentFor_relationSet_iff_isInGeneralPositionFinDimProjections`), Theorem 3.4, Main Theorem 3.3, Cobb's existence theorem (`main.tex:336–341`), and Corollary 3.5 all hold unconditionally under standard Lean axioms.
