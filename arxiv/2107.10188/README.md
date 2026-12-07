# JEFL: Joint Embedding of Formal Proof Libraries (`arXiv:2107.10188`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, Word2Vec softmax gradient
identities, Algorithm 1 update loop, and iterative pattern-matching convergence theorem from
Qingxiang Wang and Cezary Kaliszyk, *JEFL: Joint Embedding of Formal Proof Libraries*
(`arXiv:2107.10188`). All results are proved in `namespace Papers.arxiv_2107_10188` under
standard Lean axioms.

## Source & Attribution

- **Title**: *JEFL: Joint Embedding of Formal Proof Libraries*
- **Author(s)**: Qingxiang Wang, Cezary Kaliszyk
- **Copyright**: Copyright © 2021 Qingxiang Wang, Cezary Kaliszyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10188 (`arXiv:2107.10188v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

The source paper (`main.tex`, compiled lines `1–912`) is an
algorithmic and systems-comparison paper with one formal algorithm (`alg:sgd-softmax`) and no
numbered `Theorem`/`Lemma` environments. This formalization covers all compiled mathematical
definitions, structural examples, calculus identities, operational algorithms, and the
coordinate-wise monotone convergence theorem in Sections 2, 3, and 5; Section 4's empirical
Top-N hit tables on HOL4 and HOL Light (`tab:exp1`–`tab:exp4`) and Section 5.1's qualitative
systems discussion are experimental/architectural commentary outside formal proof scope, and
the commented-out appendix (`\begin{comment}...\end{comment}`, lines `913–1138`) is excluded.

| Module | Source section(s) | Key definitions & proved results |
| :--- | :--- | :--- |
| `Papers.arxiv_2107_10188.TTTerm` | §2 (Listing 2.3, Fig. 2), §3.2 (Fig. 3, Table 1), §5 (Fig. 4) | `TTTerm`, `TTToken`, `preorder`/`inorder`/`postorder`/`leafDump`; permutation equivalence and `leafDump` projection; `preorder_injective`, `postorder_injective`, `not_inorder_injective`, `not_leafDump_injective`; `patternOf`, `constantsOf`, `instantiatePattern_patternOf`, `matchingTerms_equivalence`, `matchingTerms_constants_length_eq`, `inducedConstantPairs_nodup`; exact verifications of Figs. 2, 3, and 4 |
| `Papers.arxiv_2107_10188.Embedding` | §3.1, §3.3 (Alg. 1 `alg:sgd-softmax`) | `cosineSimilarity` (via `InnerProductGeometry.angle`), `cosineSimilarity_mem_Icc`, `setEmbedding`; `softmax` (reusing `Cslib.GameTheory.PredictionMarket.lmsrPrice 1`), `hasFDerivAt_log_softmax`, `hasDerivAt_log_softmax_update`, `concaveOn_log_softmax`; `cbowSampleLoss`, `skipGramPairLoss`, product-to-sum corpus identities, exact partial derivatives (`hasDerivAt_cbowSampleLoss_output`, `hasDerivAt_cbowSampleLoss_input`, `hasDerivAt_skipGramPairLoss_output`, `hasDerivAt_skipGramPairLoss_input`), coordinate concavity, and exact gradient-ascent equivalence of Algorithm 1 (`cbowAlgStep_eq_gradientAscent`, `skipGramPairAlgStep_eq_gradientAscent`) |
| `Papers.arxiv_2107_10188.IterativePatternMatching` | §5 (`eq:score`, `eq:heuristic`, convergence in `[0, 1]^n`) | `normFunc` (`g(x) = x / (x + 1)`), `strictMonoOn_normFunc`, `scoreStep`, `constScore`, `termScore`; `constScore_antitone`, `constScore_tendsto`, `constScore_tendsto_pi`, `scoreStep_constScoreLimit`, `le_constScoreLimit_of_isFixedPoint`, `termScore_tendsto`; concrete `TTTerm`-library heuristic weights (`termWeight_pos`, `constWeight_pos`), unconditional convergence (`libraryConstScore_tendsto`, `libraryTermScore_tendsto`), quadratic candidate-pair bound (`matchingTermPairs_card_le`), and a strictly positive limit witness on Figure 4 (`fig4_gauthier_convergence_positive_limit`) |
| `Papers.arxiv_2107_10188` | Umbrella | Re-exports `TTTerm`, `Embedding`, and `IterativePatternMatching` |

## Upstream Reuse

- `CslibFrontier.GameTheory.PredictionMarket.LMSR`: `Cslib.GameTheory.PredictionMarket.lmsrPrice`
  (used directly via `public abbrev softmax`), `lmsrCost`, `lmsrPrice_pos`, `sum_lmsrPrice`,
  `lmsrPrice_add_const`, `sub_lmsrCost_eq_mul_log_lmsrPrice`, `hasFDerivAt_lmsrCost`,
  `hasDerivAt_lmsrCost_update`, `convexOn_lmsrCost`, and `dotCLM`.
- `Mathlib`: `InnerProductGeometry.angle` / `cos_angle`, `EuclideanSpace`, `Matrix.mulVec` /
  `Matrix.updateRow`, `HasFDerivAt` / `HasDerivAt`, `ConcaveOn`, `tendsto_atTop_ciInf`, and
  `Real.sum_le_exp_of_nonneg`.

## Formalization Notes

- **Equation (1) subscript notation (`main.tex:820`)**: The compiled display in `eq:score`
  typesets the updated constant-pair score as `\text{score}_t^T(c_j)` while lines `818` and
  `819` use `\text{score}_c^0(c_j)` and `\text{score}_c^{T-1}(c_l)`. The formalization uses
  the intended constant-pair recurrence `constScore` (`score_c^T(c_j)`).
- **Algorithm 1 softmax evaluation and context multiplicity (`main.tex:502, 538, 552`)**:
  In `softmaxInnerLoop`, `softmax (N *ᵥ h)` is computed once from the pre-step output matrix
  `N`, matching both the displayed SGD update equations (`main.tex:498, 502, 519, 523`) and
  `fasttext`'s `computeOutput`. Context windows are represented as `List V` so repeated tokens
  in a window are accounted for with exact multiplicity `ctx.count u` in both
  `hasDerivAt_cbowSampleLoss_input` and `cbowAlgStep_eq_gradientAscent`, specializing to the
  displayed set-form formula via `cbowInputGrad_of_nodup_mem` when `ctx.Nodup`.
- **Skip-gram intermediate notation (`main.tex:509`)**: Line `509` prints `p(u | v)` before
  writing `\log \mathrm{softmax}(N h^T)_u` with `h = M_w` on lines `510–515`; the
  formalization follows the explicit formula with target `u` and input word `w`.
