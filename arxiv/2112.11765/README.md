# A Degree Six Inequality on Convex Quadrilaterals (`arXiv:2112.11765`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mazen Bou Khuzam, *"A Degree Six Inequality on Convex Quadrilaterals"* (`arXiv:2112.11765`, `main.tex`).

## Formalized Results

Every compiled definition, intermediate identity, lemma, corollary, remark, and theorem of `arXiv:2112.11765` is formalized in `namespace Papers.arxiv_2112_11765` on canonical oriented Euclidean polygon carriers (`Polygon P 4` and `Polygon.IsStrictlyPosConvex`) and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Paper Reference (`main.tex`) | Description | Lean Declaration (`Papers.arxiv_2112_11765`) |
|:--- |:--- |:--- |
| Figure 1 (lines 58–125) | Convex quadrilateral vertex/angle configuration & concrete witness | `exampleConvexQuad`, `exampleConvexQuad_isStrictlyPosConvex`, `exampleConvexQuad_ineq` |
| Section 1 (lines 134–138) | Pairwise distances $a, b, c, d, e, f$, sub-triangle areas $A_{ijk}$, and degree-six terms $E_{ij}$ | `sideA`–`sideF`, `area123`–`area234`, `exprE12`–`exprE24`, `quadSixSum` |
| Section 1, Theorem 1 `(1)` (lines 140–148) | $E_{12} + E_{23} + E_{34} + E_{41} \ge E_{13} + E_{24}$ (general Euclidean plane & complex plane $\mathbb{C}$) | `theorem_one`, `theorem_one_complex`, `exists_rotate_angle_le_pi` |
| Section 2 (lines 153–225) | Partition of `(2)` into $X$-, $Y$-, and $W$-terms and multiplicity-two terms | `xTerms`, `yTerms`, `wTerms`, `quadSixSum_eq_multOne_add_multTwo` |
| Section 2, Lemma 1 (lines 229–241) | Factorized trigonometric forms of the $X$-, $Y$-, and $W$-terms | `lemma_one_xTerms`, `lemma_one_yTerms`, `lemma_one_wTerms`, `lemma_one` |
| Section 3 (lines 245–333) | Linearized $P_1 + P_2$ decomposition and half-angle simplification of $P_1$ | `multTwoTerms`, `partP1`, `partP2`, `multTwoTerms_eq_partP1_add_partP2`, `partP1_eq` |
| Section 3, Identity `(3)` & Lemma 2 (lines 334–364) | $\cos\alpha + \cos\beta + \cos\gamma = 1 + 4\sin\frac{\alpha}{2}\sin\frac{\beta}{2}\sin\frac{\gamma}{2}$ and simplified multiplicity-two terms | `cos_add_cos_add_cos_of_sum_eq_pi`, `partP2_eq`, `lemma_two`, `quadSixSum_factorization` |
| Section 4, Theorem 2 `(4)` (lines 372–389, 445–499) | Non-negativity of the normalized $X, Y, W$ and $P_1 - \frac{1}{2}$ sum for $\gamma_2+\gamma_3 \le \pi$, $\gamma_3+\gamma_4 \le \pi$ | `theorem_two_lhs`, `theorem_two` |
| Section 4, Corollary 1 (lines 395–441) | Three half-angle sine bounds for $(\alpha_1-\beta_4)/2$, $(\beta_1-\alpha_2)/2$, and $(\gamma_1+\gamma_3)/2$ | `corollary_one_first`, `corollary_one_second`, `corollary_one_third`, `corollary_one` |
| Section 4, Remark `(5)` & Proof of `(1)` (lines 503–548) | Exact remainder decomposition `(5)` and proof of Theorem 1 for $\gamma_2+\gamma_3 \le \pi$, $\gamma_3+\gamma_4 \le \pi$ | `remark_five_remainder`, `theorem_two_lhs_eq`, `theorem_one_of_angle_le_pi` |

## Module Map

- `Papers/arxiv_2112_11765.lean`: top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2112_11765/Setup.lean`: geometric definitions ($a$–$f$, $A_{ijk}$, $E_{ij}$, $\alpha_i, \beta_i, \gamma_i, W, W', X, Y$), cyclic relabeling symmetries, area-sine formulas, area conservation, and linear angle identities.
- `Papers/arxiv_2112_11765/MultiplicityTerms.lean`: multiplicity-one ($X, Y, W$) and multiplicity-two ($P_1, P_2$) decompositions, Identity `(3)`, Lemma 1, and Lemma 2.
- `Papers/arxiv_2112_11765/MainInequality.lean`: Corollary 1, Theorem 2 `(4)`, Remark `(5)`, Theorem 1 `(1)` (conditional and unconditional via cyclic vertex rotation), complex-plane specialization, and Figure-1 witness.
- `## Formalization Notes`: record of an intermediate display sign typo in Section 3 (`main.tex`, line 265) and an intermediate angle subtraction order difference in Section 4 (`main.tex`, lines 432, 440, and 509).

## Scope & Verification

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero additional axioms. While `arXiv:2112.11765` fixes the Figure-1 vertex labeling so that $\gamma_2 + \gamma_3 \le \pi$ and $\gamma_3 + \gamma_4 \le \pi$ (`theorem_one_of_angle_le_pi`), `exists_rotate_angle_le_pi` shows that every strictly positively convex quadrilateral admits a cyclic relabeling satisfying both angle bounds, establishing `theorem_one` without extra labeling assumptions.

## Formalization Notes

1. **Intermediate trigonometric display sign in Section 3 (`main.tex`, line 265)**:
   - **Compiled statement**: In the intermediate trigonometric rewriting of the six multiplicity-two terms (`main.tex`, lines 252–265), the last two terms $2be A_{123} A_{134} + 2be A_{124} A_{234}$ are expanded as
     $$\frac{1}{2}(abcdef)\bigl(\cdots + \sin\gamma_1\sin\gamma_3 - \sin\gamma_2\sin\gamma_4\bigr).$$
   - **Note**: Because $2 A_{123} = ac\sin\gamma_2$, $2 A_{134} = df\sin\gamma_4$, $2 A_{124} = cd\sin\gamma_1$, and $2 A_{234} = af\sin\gamma_3$, both products enter with positive signs:
     $$2be(A_{123}A_{134} + A_{124}A_{234}) = \frac{1}{2}(abcdef)\bigl(+\sin\gamma_1\sin\gamma_3 + \sin\gamma_2\sin\gamma_4\bigr).$$
     Subsequent steps in Section 3 (`main.tex`, lines 280 and 290, defining $P_1$ and $P_2$) already use the correct $+\sin\gamma_2\sin\gamma_4$ sign, so Lemma 2 and all downstream results are unaffected.
   - **Counterexample & Formal Repair**: On the strictly positively convex quadrilateral `Papers.arxiv_2112_11765.exampleConvexQuad`, both $\sin\gamma_2 > 0$ and $\sin\gamma_4 > 0$, so $-\sin\gamma_2\sin\gamma_4 \neq +\sin\gamma_2\sin\gamma_4$ (`Papers.arxiv_2112_11765.exampleConvexQuad_erratum_265`). The corrected expansion is proved in `Papers.arxiv_2112_11765.multTwoTerms_eq_partP1_add_partP2`.

2. **Intermediate angle subtraction order in Section 4 (`main.tex`, lines 432, 440, and 509)**:
   - **Compiled statement**: In the proof of the second inequality of Corollary 1 (`main.tex`, lines 432 and 440) and the second remainder term of `(5)` (`main.tex`, line 509), the paper writes $\beta_3 - \alpha_4 = \beta_1 - \alpha_2$ and $2 \sin\frac{\beta_3}{2}\cos\frac{\alpha_4}{2}$.
   - **Note**: From $\alpha_2 + \alpha_4 = W = \beta_1 + \beta_3$, subtracting gives $\alpha_4 - \beta_3 = \beta_1 - \alpha_2$ (whereas $\beta_3 - \alpha_4 = \alpha_2 - \beta_1$). Consequently, the sum-to-product identity $\sin\frac{\alpha_4 - \beta_3}{2} + \sin\frac{\alpha_4 + \beta_3}{2} = 2\sin\frac{\alpha_4}{2}\cos\frac{\beta_3}{2}$ has $\alpha_4$ and $\beta_3$ in the opposite order (`2 * sin (α₄ / 2) * cos (β₃ / 2)`). Since both $2\sin\frac{\alpha_4}{2}\cos\frac{\beta_3}{2}$ and $2\sin\frac{\beta_3}{2}\cos\frac{\alpha_4}{2}$ are strictly positive for interior angles in $(0, \pi)$, Corollary 1, Theorem 2, and Theorem 1 all hold without change.
   - **Formal Repair**: Proved with the exact order $\alpha_4 - \beta_3 = \beta_1 - \alpha_2$ and $2\sin\frac{\alpha_4}{2}\cos\frac{\beta_3}{2}$ in `Papers.arxiv_2112_11765.angleAlpha4_sub_angleBeta3`, `Papers.arxiv_2112_11765.corollary_one_second`, `Papers.arxiv_2112_11765.remark_five_remainder`, and `Papers.arxiv_2112_11765.theorem_two_lhs_eq`.

## Source & Attribution

- **Title**: *A Degree Six Inequality on Convex Quadrilaterals*
- **Author(s)**: Mazen Bou Khuzam
- **Copyright**: Copyright © 2021 Mazen Bou Khuzam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11765 (`arXiv:2112.11765v1`); arXiv math.MG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
