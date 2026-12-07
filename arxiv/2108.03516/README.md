# Formalization of *A Geometric Interpretation to Fixed-Point Theory on $S_b$-Metric Spaces* (`arXiv:2108.03516v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hülya Aytimur and Nihal Taş, *A Geometric Interpretation to Fixed-Point Theory on $S_b$-Metric Spaces*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses).

## Formalization Notes

All theoretical results in Sections 1 and 2 of Hülya Aytimur and Nihal Taş, *A Geometric Interpretation to Fixed-Point Theory on $S_b$-Metric Spaces* (`arXiv:2108.03516v1`, `fixed_figure_Sb_metric.tex`) are formalized and proved in Lean 4 inside `namespace Papers.arxiv_2108_03516`. A few routine clarifications were made during formalization:

- **Domain guards for $\varphi$**: in Definitions 2.3 and 2.5, explicit positivity guards (`0 < S x x x₀` and `0 < |S x x x₁ - S x x x₂|`) keep the Jleli–Samet control function $\varphi$ on $(0, \infty)$.
- **Induced $b$-metric constant (Lemma 1.1)**: a diagonally symmetric $S_b$-metric with constant $b$ induces a $b$-metric $d(x, y) = S_b(x, x, y)$ with sharp constant $\frac{3}{2} b$ (`Papers.arxiv_2108_03516.inducedBMetric_isBMetric_three_halves_of_isSymmetric`); same-constant preservation $b$ does not hold in general (`Papers.arxiv_2108_03516.not_always_same_const_inducedBMetric`).
- **Parameter-$0$ boundary cases and hypotheses (Theorems 2.2, 2.4, and 2.5)**: the formal proofs handle $r = 0$ directly without assuming $x_1 = x_2$ (avoiding the Case 1 remarks in the source proofs), and Theorem 2.5 drops the redundant hypothesis $f(x_2) = x_2$ since $x \ne x_2$ is already part of the definition of $A_r^{S_b}(x_1, x_2)$ (`Papers.arxiv_2108_03516.exists_isFixedFigure_apolloniusCircle_not_apply_snd`).

In addition, two concrete computational examples in Section 2 contain coordinate or set identifications that differ from the stated definitions; both are documented below alongside proved characterizations and counterexamples.

### 1. Coordinate Characterizations in Example 2.1 (lines 296–445)

- **Compiled source (`arXiv:2108.03516v1`)**: `fixed_figure_Sb_metric.tex`, Section 2, Example 2.1 (lines 281–472, specifically lines 296–445).
- **Note**: Taking $X = \mathbb{R}^3$ with the usual Euclidean metric $d(u, v) = \|u - v\|_2$, $p = 3$, and $S_b(u, v, w) = (d(u, v) + d(v, w) + d(u, w))^3$ gives $S_b(u, u, v) = 8 \|u - v\|_2^3 = 8 \bigl((u_0 - v_0)^2 + (u_1 - v_1)^2 + (u_2 - v_2)^2\bigr)^{3/2}$ (`Papers.arxiv_2108_03516.euc3SbMetric`). With $x_0 = x_1 = (1, 1, 1)$ and $x_2 = (-1, -1, -1)$ (printed `$x_1 = (-1,-1,-1)$` at lines 346 and 379), the text prints six explicit coordinate formulas that disagree with the corresponding figures of `(EuclideanSpace ℝ (Fin 3), euc3SbMetric)`:
  1. **Circle ($r = 40$, lines 296–310)**: the printed set $\{ (x, y, z) : |x - 1|^3 + |y - 1|^3 + |z - 1|^3 = 5 \}$ replaces the Euclidean norm cubed by the $\ell_3$-norm cubed.
  2. **Disc ($r = 40$, lines 311–326)**: the printed set $\{ (x, y, z) : |x - 1|^3 + |y - 1|^3 + |z - 1|^3 \le 5 \}$ likewise replaces the Euclidean norm cubed by the $\ell_3$-norm cubed.
  3. **Ellipse ($r = 400$, lines 346–370)**: the printed formula uses $\le 50$ instead of $= 50$ and replaces the sum of Euclidean norms cubed by a coordinatewise sum of cubes.
  4. **Hyperbola ($r = 40$, lines 379–403)**: the printed formula uses $\le 5$ instead of $= 5$ and replaces $|S_b(u, u, x_1) - S_b(u, u, x_2)|$ by a coordinatewise difference sum.
  5. **Cassini curve ($r = 40$, lines 404–426)**: the printed formula uses $\le 5$ instead of $= 5$, omits the second factor of $8$ in $8 \cdot 8 = 64$, and replaces $S_b(u, u, x_1) S_b(u, u, x_2)$ by a coordinatewise sum of products.
  6. **Apollonius circle ($r = 40$, lines 427–445)**: the printed formula uses $\le 5$ instead of $= 5$, omits the condition $u \ne x_2$, divides $40$ by $8$ even though the factor $8$ cancels in the ratio $S_b(u, u, x_1) / S_b(u, u, x_2)$, and sums coordinatewise ratios.
- **Lean counterexamples** (`Papers/arxiv_2108_03516/MetricPowerExample.lean`):
  1. `Papers.arxiv_2108_03516.circle_euc3SbMetric_ne_printedEx1Circle`: $u = (1 + (5/2)^{1/3}, 1 + (5/2)^{1/3}, 1)$ lies in `Papers.arxiv_2108_03516.printedEx1Circle` yet satisfies `euc3SbMetric u u ex1Focus1 = 40 √2 ≠ 40`.
  2. `Papers.arxiv_2108_03516.disc_euc3SbMetric_ne_printedEx1Disc`: $u = (2, 2, 2)$ lies in `Papers.arxiv_2108_03516.printedEx1Disc` ($1 + 1 + 1 = 3 \le 5$) yet satisfies `euc3SbMetric u u ex1Focus1 = 24 √3 > 40`.
  3. `Papers.arxiv_2108_03516.ellipse_euc3SbMetric_ne_printedEx1Ellipse`: $u = (0, 0, 0)$ lies in `Papers.arxiv_2108_03516.printedEx1Ellipse` ($8 + 8 + 8 = 24 \le 50$) yet satisfies `euc3SbMetric u u ex1Focus1 + euc3SbMetric u u ex1Focus2 = 48 √3 ≠ 400`.
  4. `Papers.arxiv_2108_03516.hyperbola_euc3SbMetric_ne_printedEx1Hyperbola`: $u = (0, 0, 0)$ lies in `Papers.arxiv_2108_03516.printedEx1Hyperbola` ($0 \le 5$) yet has difference $0 \ne 40$.
  5. `Papers.arxiv_2108_03516.cassiniCurve_euc3SbMetric_ne_printedEx1Cassini`: $u = (1, 1, 1)$ lies in `Papers.arxiv_2108_03516.printedEx1Cassini` ($0 \le 5$) yet has product $0 \ne 40$.
  6. `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ne_printedEx1Apollonius` and `Papers.arxiv_2108_03516.apolloniusCircle_euc3SbMetric_ne_unguardedEx1Apollonius`: $u = (1, 1, 1) \ne (-1, -1, -1)$ lies in both the guarded and unguarded printed sets ($0 \le 5$) yet has ratio $0 \ne 40$.
- **True characterizations proved**: `Papers.arxiv_2108_03516.mem_circle_euc3SbMetric_iff`, `Papers.arxiv_2108_03516.mem_disc_euc3SbMetric_iff`, `Papers.arxiv_2108_03516.mem_ellipse_euc3SbMetric_iff`, `Papers.arxiv_2108_03516.mem_hyperbola_euc3SbMetric_iff`, `Papers.arxiv_2108_03516.mem_cassiniCurve_euc3SbMetric_iff`, and `Papers.arxiv_2108_03516.mem_apolloniusCircle_euc3SbMetric_iff`, together with nonemptiness witnesses `Papers.arxiv_2108_03516.*_euc3SbMetric_ex1_nonempty` in `Papers/arxiv_2108_03516/MetricPowerExample.lean`.

### 2. Cassini Curve in Example 2.2 (lines 818–821)

- **Compiled source (`arXiv:2108.03516v1`)**: `fixed_figure_Sb_metric.tex`, Section 2, Example 2.2 (lines 818–821).
- **Note**: On $X = [-1, 1] \cup \{-7, -\sqrt{2}, \sqrt{2}, \frac{7}{3}, 7, 8, 21\}$ equipped with $S(x, y, z) = |x - z| + |x + z - 2y|$ (for which $S(x, x, y) = 2|x - y|$) and $r = 2$, the fourth bullet states:
  $$C_2^{S_b}(-1, 1) = \{-\sqrt{2}, 0, \sqrt{2}\}.$$
  However, $S(x, x, -1) S(x, x, 1) = (2|x + 1|)(2|x - 1|) = 4 |x^2 - 1|$, so $S(x, x, -1) S(x, x, 1) = 2$ is equivalent to $|x^2 - 1| = \frac{1}{2}$, i.e., $x^2 \in \{\frac{1}{2}, \frac{3}{2}\}$. Since $\pm \sqrt{3/2} \notin X$ and $\pm 1/\sqrt{2} \in [-1, 1] \subseteq X$, the true Cassini curve at $r = 2$ is $\{-1/\sqrt{2}, 1/\sqrt{2}\}$, whereas $\{-\sqrt{2}, 0, \sqrt{2}\}$ is the Cassini curve at $r = 4$ (coming from dropping one factor of $2$, i.e., solving $2|x^2 - 1| = 2$ instead of $4|x^2 - 1| = 2$).
- **Lean counterexample** (`Papers/arxiv_2108_03516/IllustrativeExample.lean`):
  - `Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_ne_printed`: proves `Subtype.val '' cassiniCurve ex2SMetric ex2NegOne ex2PosOne 2 ≠ {-Real.sqrt 2, 0, Real.sqrt 2}`.
  - `Papers.arxiv_2108_03516.cassiniCurve_ex2SMetric_discrepancy_witnesses`: proves $0 \in \{-\sqrt{2}, 0, \sqrt{2}\}$ fails $C_2^{S_b}(-1, 1)$ (since $S(0, 0, -1) S(0, 0, 1) = 4 \ne 2$), while $1 / \sqrt{2} \in C_2^{S_b}(-1, 1)$ lies outside $\{-\sqrt{2}, 0, \sqrt{2}\}$.
- **Amended identifications proved**: `Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_eq` ($C_2^{S_b}(-1, 1) = \{-1/\sqrt{2}, 1/\sqrt{2}\}$) and `Papers.arxiv_2108_03516.image_cassiniCurve_four_ex2SMetric_eq` ($C_4^{S_b}(-1, 1) = \{-\sqrt{2}, 0, \sqrt{2}\}$), together with `Papers.arxiv_2108_03516.isFixedFigure_cassiniCurve_ex2Map` showing that `ex2Map` fixes the true Cassini curve $C_2^{S_b}(-1, 1)$.

## Source & Attribution

- **Title**: *A Geometric Interpretation to Fixed-Point Theory on $S_b$-Metric Spaces*
- **Author(s)**: Hülya Aytimur, Nihal Taş
- **Source**: https://arxiv.org/abs/2108.03516 (`arXiv:2108.03516v1`, 2021-08-07; `fixed_figure_Sb_metric.tex`)
- **Copyright**: Copyright © 2021 Hülya Aytimur and Nihal Taş (retained under CC BY 4.0; no separate copyright line is supplied in the compiled LaTeX source).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
- **Modifications**: The Lean 4 modules (`Papers/arxiv_2108_03516/*.lean`) and `README.md` are an AI-generated formalization adapted from the source preprint, including explicit domain guards and repaired coordinate/set identifications documented in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope

The formalization covers all definitions, lemmas, theorems, corollaries, and examples in Sections 1 and 2 of `fixed_figure_Sb_metric.tex` (`arXiv:2108.03516v1`). Section 3 consists solely of brief concluding prose remarks.

## Section-to-Module Mapping

| Source item (`fixed_figure_Sb_metric.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Def. 1.1 | `BMetric.IsBMetric` | `PaperLib.Topology.MetricSpace.SbMetricSpace.Basic` / `Background` |
| Def. 1.2 | `SbMetric.IsSMetric` | `PaperLib.Topology.MetricSpace.SbMetricSpace.Basic` / `Background` |
| Def. 1.3 | `SbMetric.IsSbMetric`, `SbMetric.IsSymmetric` | `PaperLib.Topology.MetricSpace.SbMetricSpace.Basic` / `Background` |
| Ex. 1.1 | `SbMetric.realSqSbMetric`, `Papers.arxiv_2108_03516.isSbMetric_four_realSqSbMetric_and_not_isSMetric` | `Background` |
| Lem. 1.1 | `Papers.arxiv_2108_03516.inducedBMetric_isBMetric_of_isSymmetric`, `Papers.arxiv_2108_03516.inducedBMetric_isBMetric_three_halves_of_isSymmetric`, `Papers.arxiv_2108_03516.not_always_same_const_inducedBMetric` | `Background` |
| Lem. 1.2 | `Papers.arxiv_2108_03516.ofBMetric_isSbMetric` | `Background` |
| Def. 1.4–1.5 | `SbMetric.circle`, `SbMetric.IsFixedFigure` | `PaperLib.Topology.MetricSpace.SbMetricSpace.FixedFigure` / `Background` |
| Def. 2.1–2.2 | `SbMetric.disc`, `SbMetric.ellipse`, `SbMetric.hyperbola`, `SbMetric.cassiniCurve`, `SbMetric.apolloniusCircle`, `SbMetric.IsFixedFigure` | `PaperLib.Topology.MetricSpace.SbMetricSpace.FixedFigure` / `Background` |
| Ex. 2.1 | `Papers.arxiv_2108_03516.metricPowSbMetric`, `Papers.arxiv_2108_03516.euc3SbMetric`, true characterizations `Papers.arxiv_2108_03516.mem_*_euc3SbMetric_iff`, nonemptiness witnesses, and six printed-formula disproofs | `MetricPowerExample` |
| Def. 2.3–2.7 | `Papers.arxiv_2108_03516.IsJleliSametDiscContraction`, `IsJleliSametEllipseContraction`, `IsJleliSametHyperbolaContraction`, `IsJleliSametCassiniContraction`, `IsJleliSametApolloniusContraction` (and `*At` variants) | `Contractions` |
| Thm. 2.1 & Cor. 2.1 | `Papers.arxiv_2108_03516.IsJleliSametDiscContractionAt.apply_center`, `IsJleliSametDiscContraction.isFixedFigure_disc`, `isFixedFigure_circle`, `isFixedFigure_disc_of_isSMetric` | `FixedFigureTheorems` |
| Thm. 2.2 & Cor. 2.2 | `Papers.arxiv_2108_03516.IsJleliSametEllipseContraction.isFixedFigure_ellipse`, `isFixedFigure_ellipse_of_isSMetric` | `FixedFigureTheorems` |
| Thm. 2.3 & Cor. 2.3 | `Papers.arxiv_2108_03516.IsJleliSametHyperbolaContraction.isFixedFigure_hyperbola`, `isFixedFigure_hyperbola_of_isSMetric` | `FixedFigureTheorems` |
| Thm. 2.4 & Cor. 2.4 | `Papers.arxiv_2108_03516.IsJleliSametCassiniContraction.isFixedFigure_cassiniCurve`, `isFixedFigure_cassiniCurve_of_isSMetric` | `FixedFigureTheorems` |
| Thm. 2.5 & Cor. 2.5 | `Papers.arxiv_2108_03516.IsJleliSametApolloniusContraction.isFixedFigure_apolloniusCircle`, `isFixedFigure_apolloniusCircle_of_isSMetric` | `FixedFigureTheorems` |
| Ex. 2.2 | `Papers.arxiv_2108_03516.ex2Space`, `Papers.arxiv_2108_03516.ex2SMetric`, `Papers.arxiv_2108_03516.ex2Map`, five contraction proofs, exact figure sets, `Papers.arxiv_2108_03516.image_cassiniCurve_ex2SMetric_ne_printed`, `Papers.arxiv_2108_03516.isFixedFigure_*_ex2Map` | `IllustrativeExample` |
