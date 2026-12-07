# Generalized Larcombe-Fenessey Invariants of Matrix Powers (`arXiv:2109.10343`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Sajal Kumar Mukherjee and Sanjay
Mukherjee, *Generalized Larcombe-Fenessey invariants of matrix powers*** (`arXiv:2109.10343v1`).

## Formalization Notes

Source: Sajal Kumar Mukherjee and Sanjay Mukherjee, *Generalized Larcombe-Fenessey invariants of
matrix powers*, `arXiv:2109.10343` (DOI `10.1080/03081087.2022.2036087`).

None.

## Source & Attribution

- **Title**: *Generalized Larcombe-Fenessey invariants of matrix powers*
- **Author(s)**: Sajal Kumar Mukherjee, Sanjay Mukherjee (listed as Sajal Mukherjee, Sanjay Mukherjee
  in arXiv metadata)
- **Copyright**: Copyright © 2021 Sajal Kumar Mukherjee, Sanjay Mukherjee (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2109.10343](https://arxiv.org/abs/2109.10343)
  (`arXiv:2109.10343`); DOI:
  [10.1080/03081087.2022.2036087](https://doi.org/10.1080/03081087.2022.2036087);
  Published (`math.CO`, DOI `10.1080/03081087.2022.2036087`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind
  (Section 5 of CC BY 4.0; see
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2109_10343.lean`,
  `Papers/arxiv_2109_10343/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from the source preprint (formalization code licensed under
  Apache-2.0). No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

- **Scope**: Formalizes all formalizable definitions, theorems, propositions, lemmas, corollaries,
  examples, and remarks of **Sections 1–3** of `main.tex`
  (`arXiv:2109.10343`).
- **Generalizations**:
  - All exponents `m_1, ..., m_k` are formalized over `ℕ` (`m : Fin k → ℕ`), strictly generalizing
    positive integer exponents.
  - Theorem 1.1 (`Papers.arxiv_2109_10343.larcombe_two_by_two`), Theorem 1.2
    (`Papers.arxiv_2109_10343.larcombeFennessey_of_isAcyclic`), and the tridiagonal corollary
    (`Papers.arxiv_2109_10343.larcombeFennessey_of_isTridiagonal`) hold over an arbitrary
    commutative semiring `R` (strictly generalizing `ℝ` and integral domains) and, for
    Theorem 1.2, over any finite type `V` with `[DecidableEq V]` (removing any ordering
    restriction on `V`).
  - Theorem 1.3 (`Papers.arxiv_2109_10343.larcombeFennessey_of_triangleCondition`) requires only
    off-diagonal entries to be nonzero (`∀ i j, i ≠ j → A i j ≠ 0`), strictly generalizing
    matrices with all entries nonzero.
  - Proposition 3.1 (`Papers.arxiv_2109_10343.chainWeight_sum_smul_eq_neg`) and Lemma 3.2
    (`Papers.arxiv_2109_10343.seqChainWeight_eq_neg`) allow arbitrary integer coefficients
    (including `0`), strictly generalizing nonzero integer coefficients.

## Modules

| Module | Coverage |
|:--- |:--- |
| [`Papers/arxiv_2109_10343.lean`](Papers/arxiv_2109_10343/) | Umbrella module re-exporting all submodules |
| [`SimplicialChainDefs.lean`](Papers/arxiv_2109_10343/SimplicialChainDefs.lean) | Section 2: `SignedCell`, `orientedSimplex`, `orientedEdge`, and ordered boundary formulas |
| [`ChainWeight.lean`](Papers/arxiv_2109_10343/ChainWeight.lean) | Section 3: `chainWeight`, Proposition 3.1 (`chainWeight_sum_smul_eq_neg`), weighted sequences (`negSeq`, `seqToChain`, `seqChainWeight`), and Lemma 3.2 (`seqChainWeight_eq_neg`) |
| [`GraphComplex.lean`](Papers/arxiv_2109_10343/GraphComplex.lean) | Section 2: `graphSimplicialComplex`, `H_1(G; ℤ) ≃ₗ[ℤ] ker ∂_0`, walk/cycle pairs, darts, and `1`-cells (`cycleEdgeCells_nodup`) |
| [`AcyclicGraphHomology.lean`](Papers/arxiv_2109_10343/AcyclicGraphHomology.lean) | Sections 2–3: oriented edge/path/cycle chains (`cycleChain`, `cycleHomologyClass`) and `H_1` vanishing for acyclic graphs and trees |
| [`CompleteGraphBasis.lean`](Papers/arxiv_2109_10343/CompleteGraphBasis.lean) | Section 3: explicit triangle `ℤ`-basis `completeGraphTriangleCycleBasis` of `ker ∂_0` and `completeGraphTriangleHomologyBasis` of `H_1(K_n; ℤ)` |
| [`MatrixDigraph.lean`](Papers/arxiv_2109_10343/MatrixDigraph.lean) | Sections 1–2: `supportDigraph`, `HasNoLongDirectedCycle`, `IsAcyclicMatrix` (`2 × 2` and `Matrix.IsTridiagonal`), `reverseArrowWalk`, `walkWeight`, `listWalkWeight`, `cycleWeight` |
| [`WalkMatrixPowers.lean`](Papers/arxiv_2109_10343/WalkMatrixPowers.lean) | Sections 2–3: `pow_apply_eq_sum_walkWeight`, master walk-reversal reduction (`larcombeFennessey_of_closedWalk_weight_eq`), closed-walk arc reversal, `walkSimpleGraph` acyclicity |
| [`DigraphChainBridge.lean`](Papers/arxiv_2109_10343/DigraphChainBridge.lean) | Section 3: `matrixEdgeWeight`, loop stripping (`walkLoopWeight`, `walkNonLoopSeq`), and cycle chain-weight identities |
| [`MainTheorems.lean`](Papers/arxiv_2109_10343/MainTheorems.lean) | Sections 1 & 3: Section 3 Remark (`larcombeFennessey_of_cycleSpan`, `larcombeFennessey_of_cycleBasis`), Theorems 1.3, 1.2, 1.1, and tridiagonal corollary |
| [`Examples.lean`](Papers/arxiv_2109_10343/Examples.lean) | Section 1 Examples 1 & 2 (`borderedSymmetricMatrix`, `twoHubMatrix`, `twoHubMatrixHomologyBasis`) |
| [`Witnesses.lean`](Papers/arxiv_2109_10343/Witnesses.lean) | Non-symmetric intended-domain witnesses for all main theorems and `3 × 3` sharpness counterexample |

## Paper-to-Lean Correspondence

All paper declarations live inside `namespace Papers.arxiv_2109_10343` (canonical tridiagonality
uses `Matrix.IsTridiagonal` from `PaperLib.LinearAlgebra.Determinant.Condensation`).

| Paper Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 1, Thm. 1.1 (Larcombe `2 × 2` identity) | `larcombe_two_by_two` |
| Sec. 1, Example 1 (bordered symmetric matrix) | `borderedSymmetricMatrix`, `borderedSymmetricMatrix_triangleCondition`, `borderedSymmetricMatrix_larcombeFennessey_of_ne_zero`, `borderedSymmetricMatrix_larcombeFennessey` |
| Sec. 1, Example 2 (two-hub matrix) | `twoHubMatrix`, `twoHubMatrixHomologyBasis`, `twoHubMatrix_larcombeFennessey_via_cycleBasis`, `twoHubMatrix_larcombeFennessey` |
| Sec. 1, Def. of `D(A)` and acyclic matrix | `supportDigraph`, `HasNoLongDirectedCycle`, `IsAcyclicMatrix` |
| Sec. 1, Thm. 1.2 (acyclic matrix power invariant) | `larcombeFennessey_of_isAcyclic` |
| Sec. 1, Corollaries (`2 × 2` and tridiagonal matrices) | `isAcyclicMatrix_fin_two`, `Matrix.IsTridiagonal`, `isAcyclicMatrix_of_isTridiagonal`, `larcombe_two_by_two`, `larcombeFennessey_of_isTridiagonal` |
| Sec. 1, Thm. 1.3 (nonzero matrix with balanced triangles) | `larcombeFennessey_of_triangleCondition` |
| Sec. 2: Simplicial complex, oriented simplices, `C_q(K)`, `∂_q`, `H_q(K)` | `SignedCell`, `orientedSimplex`, `orientedSimplex_comp_perm`, `boundary_orientedSimplex_toChain`, `graphSimplicialComplex`, `simplicialHomologyOneEquivKer` |
| Sec. 2: Weighted digraph, walks, reverse, concatenation, walk weight, underlying undirected graph | `reverseArrowWalk`, `walkWeight`, `walkWeight_comp`, `listWalkWeight`, `cycleWeight`, `Digraph.toSimpleGraphInclusive` |
| Sec. 3: Chain weight `W(c_q)` | `chainWeight`, `chainWeight_zero`, `chainWeight_smul_eq_pow` |
| Sec. 3, Prop. 3.1 & Eq. (3.2) | `chainWeight_sum_smul_mul_eq`, `chainWeight_sum_smul_eq_neg`, `chainWeight_eq_neg_of_mem_span` |
| Sec. 3, Lemma 3.2 & Eq. (3.3) | `negSeq`, `seqToChain`, `seqChainWeight`, `chainWeight_mul_seqChainWeight_neg`, `seqChainWeight_eq_neg`, `seqChainWeight_eq_neg_of_seqToChain_eq_zero` |
| Sec. 3, Proof of Thm. 1.3 (triangle basis of `H_1(K_n)`) | `TriangleIdx`, `completeGraphTriangleCycle`, `completeGraphTriangleCycleBasis`, `completeGraphTriangleHomologyBasis` |
| Sec. 3, Proof of Thm. 1.2 (walk reversibility, tree underlying graph, `H_1(T) = 0`) | `mem_arrows_rev_of_closedWalk_of_hasNoLongDirectedCycle`, `walkSimpleGraph`, `walkSimpleGraph_isAcyclic_of_hasNoLongDirectedCycle`, `ker_boundary_zero_eq_bot_of_isAcyclic`, `subsingleton_simplicialHomology_one_of_isTree` |
| Sec. 3, Remark (general cycle-basis theorem) | `larcombeFennessey_of_cycleSpan`, `larcombeFennessey_of_cycleBasis` |

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_2109_10343
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2109_10343
lake exe axioms --module Papers.arxiv_2109_10343
```
