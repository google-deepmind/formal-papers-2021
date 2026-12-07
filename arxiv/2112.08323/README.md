# Weighted Composition Operators Between Weighted Hardy Spaces on Rooted Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **P. Muthukumar, Ajay K. Sharma, and Vivek Kumar**, *"Weighted composition operators between weighted Hardy spaces on rooted trees"*, `arXiv:2112.08323v1` (https://arxiv.org/abs/2112.08323).

## Formalization Notes

**Paper**: P. Muthukumar, Ajay K. Sharma, and Vivek Kumar, *"Weighted composition operators between weighted Hardy spaces on rooted trees"*, `arXiv:2112.08323v1` (https://arxiv.org/abs/2112.08323).

None.

## Source & Attribution

- **Title**: *Weighted composition operators between weighted Hardy spaces on rooted trees*
- **Author(s)**: P. Muthukumar, Ajay K. Sharma, Vivek Kumar
- **Copyright**: Copyright © 2021 P. Muthukumar, Ajay K. Sharma, Vivek Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.08323 (`arXiv:2112.08323v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, theorem, corollary, remark, and separation example in `arXiv:2112.08323v1` (Sections 1–7) is formalized inside `namespace Papers.arxiv_2112_08323` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

The concluding open problems posed by the authors at the end of Sections 6 and 7 — namely, whether isometric weighted composition operators $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$ exist for $0 < p < \infty$, and finding exact necessary-and-sufficient characterizations of bounded, compact, and isometric weighted composition operators $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$ for $0 < p, q < \infty$ — are unsolved research questions in the source paper rather than theorem claims.

## Mathematical & Architectural Overview

Rooted trees $(T, o)$ are modeled on Mathlib's `SimpleGraph V` with `[T.LocallyFinite]` and `hT : T.IsTree`, using graph distance `T.dist o x` for $|x|$. Because the paper treats the full exponent range $0 < p \le \infty$ (where $0 < p < 1$ yields a complete $p$-normed F-space and $1 \le p \le \infty$ yields a Banach space), `WeightedTreeHardy T hT o σ hσ p` ($\mathbb{T}_{\sigma,p}$) is equipped with:

- a translation-invariant metric (`MetricSpace`, `IsUniformAddGroup`, `ContinuousConstSMul ℂ`) and metric completeness (`completeSpace_of_pos`) across all $0 < p \le \infty$, so continuous linear operators are typed canonically as `WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q` and compactness is stated via Mathlib's `IsCompactOperator`; and
- `NormedAddCommGroup`, `NormedSpace ℂ`, and `CompleteSpace` instances whenever `[Fact (1 ≤ p)]`, where `quasiOpNorm` agrees with `ContinuousLinearMap.opNorm` (`quasiOpNorm_eq_norm`) and `IsNormPreserving` agrees with `Isometry` (`isNormPreserving_iff_isometry`).

Concrete intended-domain tree models are provided on the infinite rooted binary tree `(binaryTreeGraph, [])` over `List Bool` ($c_n = 2^n$, unbounded sphere cardinalities) and on the infinite ray `(rayGraph, 0)` over `ℕ` ($c_n = 1$, demonstrating sharpness of the standing unbounded-sphere hypothesis).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2112_08323.lean` | Umbrella export re-exporting all 11 modules of the formalization. |
| `Papers/arxiv_2112_08323/Defs.lean` | Level spheres `levelSphere`, sphere cardinalities `levelCard`, weights `IsWeight`, spherical $p$-means `levelMean`, `MemWeightedTreeHardy`, `hardyNorm`, `WeightedTreeHardy`, and `TreeHardy`. |
| `Papers/arxiv_2112_08323/Metric.lean` | Metric/F-space topology on $\mathbb{T}_{\sigma,p}$ ($0 < p \le \infty$), Banach space instances ($1 \le p \le \infty$), `pointIndicator`, and `normalizedPoint`. |
| `Papers/arxiv_2112_08323/Operators.lean` | Completeness (`completeSpace_of_pos`), `invWeightFun`, `tailInvWeightFun`, linear maps `weightedCompMap`, `compMap`, `mulMap`, `IsBoundedHardyOp`, `quasiOpNorm`, and `IsNormPreserving`. |
| `Papers/arxiv_2112_08323/Basic.lean` | Section 3 basic properties: exponent inclusions (`memWeightedTreeHardy_of_lt_of_not_bddAbove`, `memWeightedTreeHardy_iff_top_of_bddAbove`), weight isometric isomorphism (`weightMulLinearIsometryEquiv`), sharp growth estimate (`norm_apply_le`, `exists_ne_zero_norm_apply_eq`), bounded evaluation (`evalCLM`), `IsFunctionalBanachSpace`, and weight-inclusion criteria (`treeHardy_subset_weightedTreeHardy_iff`, `weightedTreeHardy_subset_treeHardy_iff`, `treeHardy_eq_weightedTreeHardy_iff`). |
| `Papers/arxiv_2112_08323/Bounded.lean` | Section 4 boundedness and operator norms: $\mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,p}$, $\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$, level-fiber counting (`levelImage`, `levelFiber`, `levelFiberCard`, `maxLevelFiberCard`), lower and upper bounds on $\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$, exact unweighted norm `quasiOpNorm_comp_treeHardy_rpow`, multiplication norm `quasiOpNorm_mul`, and inclusion `weightedTreeHardy_subset_iff_bddAbove_div`. |
| `Papers/arxiv_2112_08323/CompactCriteria.lean` | Section 5 sequential compactness criterion (`isCompactOperator_weightedComp_iff_tendsto_zero`, `isCompactHardyOp_weightedComp_iff_tendsto_zero`), `quasiOpNorm`-limit closure of compact operators, and compactness of $W_{\psi,\varphi}$ and $M_\psi$ into $\mathbb{T}_{\sigma_2,\infty}$. |
| `Papers/arxiv_2112_08323/Compact.lean` | Section 5 compactness of $W_{\psi,\varphi}$ and $M_\psi$ from $\mathbb{T}_{\sigma_1,\infty}$ to $\mathbb{T}_{\sigma_2,p}$, radial-tail sufficient and necessary conditions on $\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$, finite-rank radial truncations `truncMulSymbol`, and compactness of $M_\psi$ and $I$ (`isCompactHardyOp_mul_iff`, `isCompactHardyOp_id_iff`). |
| `Papers/arxiv_2112_08323/Isometric.lean` | Section 6 isometric characterizations on $\mathbb{T}_{\sigma,\infty}$ (`isNormPreserving_weightedComp_top_top_iff`, `exists_isometry_weightedComp_top_top_iff`), nonexistence of isometric $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$ ($0 < p < \infty$, `not_isNormPreserving_weightedComp_to_top`, `not_isometry_weightedComp_to_top`), and `rayGraph` sharpness (`exists_isNormPreserving_on_rayGraph`). |
| `Papers/arxiv_2112_08323/BinaryTree.lean` | Infinite rooted binary tree `(binaryTreeGraph, [])` on `List Bool` with $c_n = 2^n$ (`levelCard_binaryTreeGraph`) and geodesic ray `binaryTreeRay`. |
| `Papers/arxiv_2112_08323/ExamplesUnweighted.lean` | Section 7 factorization lemmas (`isBoundedHardyOp_weightedComp_of_mul_of_comp`, `quasiOpNorm_weightedComp_le_mul`, `isCompactHardyOp_weightedComp_of_compact_or`), unweighted Examples 1–3 on $\mathbb{T}_p$, and concrete realizations on `(binaryTreeGraph, [])`. |
| `Papers/arxiv_2112_08323/ExamplesWeighted.lean` | Section 7 weighted Examples 4–6 (compact $W_{\psi,\varphi}$ with $C_\varphi$, $M_\psi$, or both unbounded) and concrete realizations plus a non-identity surjective parent-shift isometry on `(binaryTreeGraph, [])`. |
