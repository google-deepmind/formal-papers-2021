# A Sharp Bernstein-Type Inequality and Application to the Carleson Embedding Theorem with Matrix Weights (`arXiv:2110.10730v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the results and proofs in Daniela Kraus, Annika Moucha, and Oliver Roth, *A sharp Bernstein--type inequality and application to the Carleson embedding theorem with matrix weights* (`arXiv:2110.10730v1`).

## Formalization Notes

- **Paper**: Daniela Kraus, Annika Moucha, and Oliver Roth, *A sharp Bernstein--type inequality and application to the Carleson embedding theorem with matrix weights*, `arXiv:2110.10730v1` (`main.tex`).

### 1. Normalization Weight in the Section 3 Dyadic Extremal Decomposition

- **Compiled location**: `main.tex`, Section 3 (`\section{Remark}`), line 431.
- **Note**: For a polynomial $p(s) = \sum_{I \in \mathcal{D}} p_I(s)\,|I|$ where each $p_I$ has degree at most $2(d - 1)$ and $p_I(s) \ge 0$ for all $s \ge 0$, the displayed equivalence
  $$p(s) = p_{2d}(s) \quad \Longleftrightarrow \quad \forall_{I \in \mathcal{D}} \exists_{c(I) \ge 0} \, p_I |I| = c(I) p_{2d}$$
  holds in the forward direction ($\Longrightarrow$), which is the direction used in the subsequent sentence (line 432). However, the reverse implication ($\Longleftarrow$) omits the total-mass normalization $\sum_{I \in \mathcal{D}} c(I) = 1$: when each $p_I |I| = c(I) p_{2d}$ with $c(I) \ge 0$ and $\sum_{I \in \mathcal{D}} c(I) = \lambda \ne 1$, the sum equals $\lambda p_{2d}$ rather than $p_{2d}$ (and in particular $p(0) = 4 \lambda d^2 \ne 4 d^2 = p_{2d}(0)$).
- **Counterexample**: Fix any $d \ge 1$ and let $\mathcal{D} = \mathbb{Z} \times (\mathrm{Fin}\,1 \to \mathbb{Z})$ be the family of standard dyadic intervals in $\mathbb{R}^1$ with Lebesgue measure $|I|$. Take $I_0 = (0, 0)$ (so $|I_0| = 1$), set $p_{I_0} = \frac{1}{2} p_{2d}$ and $p_I = 0$ for $I \ne I_0$, and set $p = \frac{1}{2} p_{2d}$. Then every $p_I$ has degree $2(d - 1)$ and satisfies $p_I(s) \ge 0$ for all $s \ge 0$, $p(s) = \sum_{I \in \mathcal{D}} p_I(s)\,|I|$ and $|p(s)| \le \frac{1}{2} s^{-1}(1 + s)^{2d} \le s^{-1}(1 + s)^{2d}$ for all $s > 0$, and $p_I |I| = c(I) p_{2d}$ holds for all $I \in \mathcal{D}$ with $c(I_0) = \frac{1}{2} \ge 0$ and $c(I) = 0$ for $I \ne I_0$, yet $p \ne p_{2d}$ and $p(0) = 2d^2 \ne 4d^2 = p_{2d}(0)$. This counterexample is formalized in `Papers.arxiv_2110_10730.Polynomial.exists_dyadic_sum_multiple_ne_chebyshevPosRayPoly` (`Papers/arxiv_2110_10730/ChebyshevExtremal.lean`).
- **Resolution**: Both the one-way implication used by the authors (`Papers.arxiv_2110_10730.Polynomial.exists_nonneg_multiple_of_dyadic_tsum_eq_chebyshevPosRayPoly`) and the sharp normalized equivalence requiring $\sum_{I \in \mathcal{D}} c(I) = 1$ (`Papers.arxiv_2110_10730.Polynomial.dyadic_tsum_eq_chebyshevPosRayPoly_iff` and `Papers.arxiv_2110_10730.Polynomial.eq_chebyshevPosRayPoly_of_dyadic_tsum_iff`) are formalized in `Papers/arxiv_2110_10730/ChebyshevExtremal.lean`.

### 2. Standard Conventions in Theorem A

- **Compiled location**: `main.tex`, Theorem A, lines 337–348.
- **Note**: `main.tex:338` refers to $W$ as a "$d \times d$ matrix--valued measure" while titling Theorem A "for matrix weights" and writing $\langle W^{1/2} f \rangle_I$ with Lebesgue measure $|I|$; matching Culiuc–Treil, $W$ is formalized in `Papers/arxiv_2110_10730/CarlesonEmbedding.lean` (`MeasureTheory.carleson_embedding_matrix_weights`) as a measurable, pointwise positive semidefinite, dyadically locally integrable matrix-valued density $W : \mathbb{R}^\kappa \to M_d(\mathbb{C})$ with respect to Lebesgue measure. In `HasMatrixCarlesonEmbedI`, the extraneous typographical parenthesis in `\langle( W^{1/2} f \rangle_I` (`main.tex:343`) is read as $\langle W^{1/2} g \rangle_I$. In `HasMatrixCarlesonEmbedII`, the right-hand side is formalized as the weighted norm $A \int \|W(x)^{1/2} f(x)\|^2\,dx = A \|f\|_{L^2(W)}^2$ (clarifying the `main.tex:344` display where `(W)` is omitted on $L^2$). In `HasMatrixCarlesonTesting`, $I \subset I_0$ (`main.tex:345`) is formalized in standard harmonic-analysis convention as non-strict dyadic containment $I \subseteq I_0$ (matching the paper's Bellman-function proof).

## Source & Attribution

- **Title**: *A sharp Bernstein-type inequality and application to the Carleson embedding theorem with matrix weights*
- **Author(s)**: Daniela Kraus, Annika Moucha, Oliver Roth
- **Copyright**: Copyright © 2021 Daniela Kraus, Annika Moucha, Oliver Roth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10730v1 (`arXiv:2110.10730v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, theorem, remark, and proof argument in `main.tex` (`arXiv:2110.10730v1`) is formalized and proved with zero `sorry`s and zero extra axioms beyond standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- All declarations are isolated inside `namespace Papers.arxiv_2110_10730` across the five leaf modules in `Papers/arxiv_2110_10730/`.

## Module Overview

- `Papers/arxiv_2110_10730/FejerRiesz.lean` — Outer complex Fejér–Riesz factorization on the unit circle (`Polynomial.exists_outer_fejerRiesz_conjReverse`), Blaschke root-flip reduction to open-disk zero-free polynomials preserving unit-circle modulus and `‖g''(1)‖` (`Polynomial.exists_diskFree_preserve_circle_and_secondDeriv_one`), and the closed-disk polar-derivative sum bound (`Polynomial.norm_eval_derivative_add_polar_le_of_norm_le_one`).
- `Papers/arxiv_2110_10730/ChebyshevExtremal.lean` — Extremal Chebyshev polynomial family `Polynomial.chebyshevPosRayPoly` ($p_n$), closed-form rational and inverse-cosine representations, even-index square factorization $p_{2d} = h_d^2$ (`Polynomial.chebyshevPosRayPoly_two_mul_eq_sq`), classification of all roots of $p_{2d}$ as positive real double roots (`Polynomial.isRoot_chebyshevPosRayPoly_two_mul_pos_real_double`), finite and countable dyadic sum rigidity (`Polynomial.dyadic_tsum_eq_chebyshevPosRayPoly_iff`, `Polynomial.eq_chebyshevPosRayPoly_of_dyadic_tsum_iff`), and the Section 3 normalization counterexample (`Polynomial.exists_dyadic_sum_multiple_ne_chebyshevPosRayPoly`).
- `Papers/arxiv_2110_10730/MatrixBellman.lean` — Complex matrix Bellman quadratic-over-linear supermartingale defect (`Matrix.bellman_supermartingale_step_le`), Cramer–adjugate node polynomials (`Matrix.bellmanNodePoly`), cube leaf Cauchy–Schwarz estimates (`MeasureTheory.mul_re_inner_inv_add_smul_le_setIntegral_norm_sq`), $\varepsilon \to 0^+$ cube-average range convergence (`MeasureTheory.tendsto_mul_inv_add_smul_cubeAvg`), and $\delta \to 0^+$ resolvent approximation (`MeasureTheory.tendsto_weighted_resolvent_approx`).
- `Papers/arxiv_2110_10730/BernsteinInequality.lean` — Positive-ray Koebe map (`Complex.posKoebeFun`), degree cutoff under positive-ray rational growth (`Polynomial.coeff_eq_zero_of_norm_eval_le_inv_mul_add_one_pow`), Cayley auxiliary polynomial (`Polynomial.cayleyAuxPoly`), sharp positive-ray origin inequality (`Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound`, `Polynomial.sharp_bernstein_posRay_lemma`), general origin bounds without positivity (`Polynomial.norm_eval_zero_le_two_mul_sq_sub_of_bound`, `Polynomial.norm_eval_zero_le_exp_sq_mul_sq_of_bound`), and sharpness witness (`Polynomial.exists_poly_bound_gt_sq_without_nonneg`).
- `Papers/arxiv_2110_10730/CarlesonEmbedding.lean` — Dyadic matrix Carleson embedding and testing conditions (`MeasureTheory.HasMatrixCarlesonEmbedI`, `MeasureTheory.HasMatrixCarlesonEmbedII`, `MeasureTheory.HasMatrixCarlesonTesting`), full three-way equivalence with sharp constant $C(d) = 4 d^2$ (`MeasureTheory.carleson_embedding_matrix_weights`), and the scalar $d = 1$ specialization (`MeasureTheory.carleson_embedding_scalar_weight`).

## Source Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2110_10730.*`) |
|:--- |:--- |
| Lemma 1.1, Eqs. (1.1)–(1.2) | `Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound`, `Polynomial.re_eval_zero_le_sq_of_nonneg_of_bound`, `Polynomial.abs_eval_zero_le_sq_of_nonneg_of_bound`, `Polynomial.sharp_bernstein_posRay_lemma` |
| Extremal polynomial, Eq. (1.3) | `Polynomial.chebyshevPosRayPoly`, `Polynomial.eval_chebyshevPosRayPoly_pos_real_arccos`, `Polynomial.eval_zero_chebyshevPosRayPoly` |
| Culiuc–Treil growth bound, Eq. (1.4) | `Polynomial.norm_eval_zero_le_exp_sq_mul_sq_of_bound` |
| Theorem A & sharp $C(d) = 4d^2$ | `MeasureTheory.HasMatrixCarlesonEmbedI`, `MeasureTheory.HasMatrixCarlesonEmbedII`, `MeasureTheory.HasMatrixCarlesonTesting`, `MeasureTheory.carleson_embedding_matrix_weights` |
| Scalar case $d = 1$, $A \le 4B$ (line 355) | `MeasureTheory.carleson_embedding_scalar_weight` |
| Remark 1 & Eq. (1.5) | `Polynomial.norm_eval_zero_le_two_mul_sq_sub_of_bound`, `Polynomial.abs_eval_zero_le_two_mul_sq_sub_of_bound`, `Polynomial.exists_poly_bound_gt_sq_without_nonneg` |
| Section 3 Remark (even-index roots & dyadic rigidity) | `Polynomial.degree_chebyshevPosRayPoly_two_mul`, `Polynomial.isRoot_chebyshevPosRayPoly_two_mul_pos_real_double`, `Polynomial.exists_nonneg_multiple_of_dyadic_tsum_eq_chebyshevPosRayPoly`, `Polynomial.dyadic_tsum_eq_chebyshevPosRayPoly_iff` |
