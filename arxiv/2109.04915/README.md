# Variational Problems Involving Capacity, Torsional Rigidity, Perimeter, and Measure (`arXiv:2109.04915v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michiel van den Berg and Andrea Malchiodi, *"On some variational problems involving capacity, torsional rigidity, perimeter and measure"* (`arXiv:2109.04915v2`, dated 24 January 2022; published in *Advances in Calculus of Variations*, 2022, DOI: `10.1515/acv-2021-0076`).

## Source & Attribution

- **Title**: *On some variational problems involving capacity, torsional rigidity, perimeter and measure*
- **Author(s)**: Michiel van den Berg, Andrea Malchiodi
- **Copyright**: Copyright © 2022 Michiel van den Berg, Andrea Malchiodi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04915 (`arXiv:2109.04915v2`); DOI: https://doi.org/10.1515/acv-2021-0076; *Advances in Calculus of Variations*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries in the compiled source manuscript (`main.tex`, `arXiv:2109.04915v2`, dated 24 January 2022) are formalized inside `namespace Papers.arxiv_2109_04915` on canonical `EuclideanSpace ℝ (Fin d)`, `TopologicalSpace.Opens`, `TauCeti.PDE.torsionalRigidity`, `MeasureTheory.dirichletCapacity`, `Complex.logCapacity`, and `TauCeti.perimeter` carriers.

Note on theorem numbering and formalization notes:
- In `main.tex`, the seventh and final theorem (`main.tex:772`) carries the LaTeX label ``, while `\newtheorem{theorem}{Theorem}` numbers the seven theorem environments sequentially as Theorems 1–7 (with no `\setcounter{theorem}`). The Lean identifiers `the8_*` and module filenames `Section4/Theorem8*.lean` reflect the source LaTeX label `` while formalizing Theorem 7.
- Four localized, repairable discrepancies in the literal source text (one exponent typo in Section 1 and three discrepancies in Theorem 7 (``)) are disproved with explicit counterexamples and proved in sharply repaired form; see [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2109_04915.lean`](Papers/arxiv_2109_04915/): Root export module importing all 14 paper modules.
- [`Defs.lean`](Papers/arxiv_2109_04915/Defs.lean): Dimension constants (`omega`, `tau`, `kappa`), geometric/analytic functionals (`T_paper`, `newtonCap`, `logCap`, `perim`, `G`, `H`, `G_alpha`, `H_alpha`, `ellipsoidEccentricity`), and admissible domain classes (`IsAdmissibleConvex`, `IsOpenEllipsoid`, `IsBall`, `IsInApproxEllipsoidClass`, `g_eps`, `h_eps`).
- [`BasicProperties.lean`](Papers/arxiv_2109_04915/BasicProperties.lean): Rigid-motion invariance (`TorsionalRigidity.mapOpens`), homothetic scaling (`scaleOpens`), explicit ball and ellipsoid evaluations, and eccentricity bounds (`(e30)`).
- [`VariationalContinuity.lean`](Papers/arxiv_2109_04915/VariationalContinuity.lean): Blaschke subsequence selection after translation and Hausdorff continuity of volume, torsion, Newtonian and logarithmic capacity, convex perimeter, diameter, inradius, and approximate-ellipsoid membership.
- [`Section1.lean`](Papers/arxiv_2109_04915/Section1.lean): de Saint-Venant inequality `(e8)`, repaired normalized form `(e9)` (`saintVenant_normalized_repaired`) with counterexample `main_tex_line_222_counterexample`, Newtonian capacity isoperimetric inequalities `(e16)`–`(e17)`, John's ellipsoid sandwiching `(e21)`, and unboundedness without convexity for `G`, `G_alpha`, `H`, and `H_alpha` (`(e19a)`).
- [`Section2/Theorem1.lean`](Papers/arxiv_2109_04915/Section2/Theorem1.lean): Ellipsoid integral representations and Theorem 1 (`the1`, `(e22)`).
- [`Section2/Theorem2.lean`](Papers/arxiv_2109_04915/Section2/Theorem2.lean): Theorem 2(i) ellipsoid optimality and ball uniqueness (`the2_i_*`, `(e32)`) and Theorem 2(ii) convex upper bound (`the2_ii_*`, `(e32a)`).
- [`Section2/Theorem2Eccentricity.lean`](Papers/arxiv_2109_04915/Section2/Theorem2Eccentricity.lean): Theorem 2(iii) eccentricity bound for `d ≥ 4` (`the2_iii_ellipsoid_eccentricity`, `(e33)`).
- [`Section2/Theorem3.lean`](Papers/arxiv_2109_04915/Section2/Theorem3.lean): Theorem 3 maximizer existence and aspect-ratio bound in `𝔈_d(ε)` (`the3`, `(e43)`–`(e45)`), monotonicity `g_eps_mono`, and fixed-measure scaling `the3_fixed_measure`.
- [`Section3.lean`](Papers/arxiv_2109_04915/Section3.lean): Planar explicit formula `(e67)` (`H_openEllipsoid_finTwo`), Theorem 4(i)–(iii) (`the4_i_*`, `the4_ii_*`, `the4_iii_ellipsoid_ratio`, `(e65)`–`(e66)`), and Theorem 5 (`the5`, `(e69)`–`(e71)`).
- [`Section4/Theorem6.lean`](Papers/arxiv_2109_04915/Section4/Theorem6.lean): Theorem 6(i)–(iii) for `G_alpha` in `d ≥ 3` (`the6_i_*`, `the6_ii_*`, `the6_iii_*`, `(e89)`, `(e81)`–`(e82)`).
- [`Section4/Theorem8Bounds.lean`](Papers/arxiv_2109_04915/Section4/Theorem8Bounds.lean): Sharp Theorem 7(i) (``) on `0 ≤ α ≤ 3/2` (`the8_i_*`, `(e92e)`), counterexamples `the8_i_disproof_openEllipsoid` and `the8_i_not_le_ball_of_three_div_two_lt` for `α > 3/2`, rhombus perimeter bound `(a1)`, and Theorem 7(ii) (`the8_ii_*`, `(e93)`).
- [`Section4/Theorem8Jung.lean`](Papers/arxiv_2109_04915/Section4/Theorem8Jung.lean): Planar Jung's theorem (`exists_closedBall_diam_div_sqrt_three`) and `logCap_closure_le_diam_div_sqrt_three`.
- [`Section4/Theorem8Aspect.lean`](Papers/arxiv_2109_04915/Section4/Theorem8Aspect.lean): Unconditional proof of the aspect-ratio bound `(e95)` (`the8_iii_aspect_bound`) across `0 ≤ α < 3/2`.
- [`Section4/Theorem8Existence.lean`](Papers/arxiv_2109_04915/Section4/Theorem8Existence.lean): Theorem 7(iii) (``) existence (`the8_iii`), Theorem 7(iv) supremum equality and existence (`the8_iv_sSup_eq`, `the8_iv_existence`), convex/hull repairs (`the8_iv_convex_maximizer_repair`, `the8_iv_hull_maximizer_repair`), punctured-domain disproof `the8_iv_second_sentence_disproof`, and `main_tex_line_833_disproof`.

## Formalization Notes

Source analyzed: `main.tex` (`arXiv:2109.04915v2`, dated 24 January 2022; published in *Advances in Calculus of Variations*, 2022, DOI: `10.1515/acv-2021-0076`), by Michiel van den Berg and Andrea Malchiodi.

Every item below documents a minor discrepancy in the compiled TeX source together with its counterexample theorem and sharp repair verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2109_04915`:

1. `main.tex:222` (`(e9)` denominator exponent $(d+2)/2$ vs. $(d+2)/d$).
2. `main.tex:774-778` (Theorem 7(i), ``, literal range $0 \le \alpha \le 2$ vs. sharp $0 \le \alpha \le 3/2$).
3. `main.tex:788-793` (Theorem 7(iv), ``, second sentence on arbitrary connected maximizers vs. convex/convexified maximizers).
4. `main.tex:833-835` (proof of Theorem 7(iii), ``, omitting a factor of $2$ in $r(E(2^{-1}a)) = b_2/2$, while `(e95)` itself holds unconditionally).

### 1. Normalized de Saint-Venant Exponent (`main.tex:222`)

- **Source location**: Section 1 (`main.tex:221-223`, `(e9)` commented label).
- **Literal source statement**:
  $$\frac{T(\Omega)}{|\Omega|^{(d+2)/2}} \le \frac{\tau_d}{\omega_d^{(d+2)/d}} = \frac{1}{d(d+2)\omega_d^{2/d}}.$$
- **Discrepancy**: The denominator exponent on the left-hand side is printed as $(d+2)/2$ instead of $(d+2)/d$ (the right-hand side is written with the scale-invariant exponent $(d+2)/d$). For every $d \ge 3$ and small open ball $B_R(0)$ with $R \to 0^+$, $T(B_R) / |B_R|^{(d+2)/2} = (\tau_d / \omega_d^{(d+2)/2}) R^{-(d+2)(d-2)/2} \to +\infty$, exceeding $\tau_d / \omega_d^{(d+2)/d}$.
- **Formalization**:
  - Counterexample: [`Papers.arxiv_2109_04915.main_tex_line_222_counterexample`](Papers/arxiv_2109_04915/Section1.lean) proves the existence of $R > 0$ violating the literal inequality for every $d \ge 3$.
  - Sharp repair: [`Papers.arxiv_2109_04915.saintVenant_normalized_repaired`](Papers/arxiv_2109_04915/Section1.lean) establishes the scale-invariant inequality $T(\Omega) / |\Omega|^{(d+2)/d} \le \tau_d / \omega_d^{(d+2)/d}$ for every open set $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) of finite Lebesgue measure.

### 2. Parameter Range in Theorem 7(i) (``, `main.tex:774-778`)

- **Source location**: Section 4, Theorem 7(i) (`main.tex:774-778`, ``, ``).
- **Literal source statement**: "If $0 \le \alpha \le 2$, then $\sup\{H_\alpha(\Omega) : \Omega \in \mathfrak{E}_2\} = H_\alpha(B_1)$."
- **Discrepancy**: Earlier in the paragraph (`main.tex:763`), $H_\alpha$ is introduced for $0 \le \alpha \le 3/2$. For $\alpha > 3/2$ (including $3/2 < \alpha \le 2$), $H_\alpha$ is unbounded above on planar open ellipses: along $E(R, 1)$ as $R \to +\infty$, $T(E(R,1))^{1/2} \asymp R^{1/2}$, $\mathrm{cap}(\overline{E(R,1)}) \asymp R$, $|E(R,1)|^\alpha \asymp R^\alpha$, and $P(E(R,1))^{3-2\alpha} \lesssim R^{3-2\alpha}$, giving $H_\alpha(E(R,1)) \gtrsim R^{\alpha - 3/2} \to +\infty$.
- **Formalization**:
  - Counterexamples: [`Papers.arxiv_2109_04915.the8_i_disproof_openEllipsoid`](Papers/arxiv_2109_04915/Section4/Theorem8Bounds.lean) and [`Papers.arxiv_2109_04915.the8_i_not_le_ball_of_three_div_two_lt`](Papers/arxiv_2109_04915/Section4/Theorem8Bounds.lean) refute the bound on $\mathfrak{E}_2$ for every $\alpha > 3/2$.
  - Sharp repairs: [`Papers.arxiv_2109_04915.the8_i_ellipsoid_le`](Papers/arxiv_2109_04915/Section4/Theorem8Bounds.lean), [`the8_i_ellipsoid_eq_iff`](Papers/arxiv_2109_04915/Section4/Theorem8Bounds.lean), and [`the8_i_sSup_ellipsoids`](Papers/arxiv_2109_04915/Section4/Theorem8Bounds.lean) establish Theorem 7(i) on the sharp range $0 \le \alpha \le 3/2$.

### 3. Non-Convex Maximizers in Theorem 7(iv) (``, `main.tex:788-793`)

- **Source location**: Section 4, Theorem 7(iv), second sentence (`main.tex:788-793`, ``).
- **Literal source statement**: "Any such maximiser [of $H_0$ over open, planar, connected sets $\Omega$ with $0 < |\Omega| < \infty$] is also a maximiser of \eqref{e93} for $\alpha=0$, and henceforth satisfies \eqref{e95}."
- **Discrepancy**: In $\mathbb{R}^2$, removing a finite set $F$ of points from a convex maximizer $\Omega_0$ preserves openness, connectedness, Lebesgue measure, perimeter, logarithmic capacity of closure, and torsional rigidity (via planar point removability of $H_0^1$). Thus $\Omega_1 = \Omega_0 \setminus F$ remains an open connected maximizer of $H_0$ with $0 < |\Omega_1| < \infty$. Choosing $F$ as a finite $\delta$-net of $\overline{\Omega_0}$ with $\delta = \mathrm{diam}(\Omega_0)/(4\pi^2)$ forces $\Omega_1$ to be non-convex (hence not admissible for `(e93)`) and gives $\mathrm{diam}(\Omega_1)/r(\Omega_1) \ge 4\pi^2 > 2\pi^2$, violating `(e95)` at $\alpha = 0$.
- **Formalization**:
  - Counterexample: [`Papers.arxiv_2109_04915.the8_iv_second_sentence_disproof`](Papers/arxiv_2109_04915/Section4/Theorem8Existence.lean) constructs an explicit punctured maximizer $\Omega_1$ maximizing $H_0$ among connected finite-measure planar open sets while violating convexity and `(e95)`.
  - Sharp repairs: [`Papers.arxiv_2109_04915.the8_iv_convex_maximizer_repair`](Papers/arxiv_2109_04915/Section4/Theorem8Existence.lean) proves `(e93)`-optimality and `(e95)` for any *convex* connected maximizer, and [`Papers.arxiv_2109_04915.the8_iv_hull_maximizer_repair`](Papers/arxiv_2109_04915/Section4/Theorem8Existence.lean) proves the same conclusions for the convexification $\Omega^* = \mathrm{int}(\mathrm{conv}(\Omega_0))$ of *any* connected maximizer $\Omega_0$.

### 4. Aspect-Ratio Factor in the Proof of Theorem 7(iii) (``, `main.tex:833-835`)

- **Source location**: Section 4, proof of Theorem 7(iii) (`main.tex:833-835`, ``).
- **Literal source passage**:
  $$\frac{\mathrm{diam}(\Omega)}{r(\Omega)} \le \frac{\mathrm{diam}(E(a))}{r(E(2^{-1}a))} \le \frac{2 b_1}{b_2} \le 2 \cdot 2^{4\alpha/(3-2\alpha)} \pi^2.$$
- **Discrepancy**: Since the smaller semi-axis of $E(2^{-1}a)$ is $b_2 / 2$, its inradius is $r(E(2^{-1}a)) = b_2 / 2$ rather than $b_2$, so $\mathrm{diam}(E(a)) / r(E(2^{-1}a)) = 4 b_1 / b_2 > 2 b_1 / b_2$ (missing a factor of $2$ in that intermediate step and in the resulting power of $2$ via `(e101)`). Crucially, the theorem statement `(e95)` itself ($\mathrm{diam}(\Omega_\alpha)/r(\Omega_\alpha) \le 2^{(3+2\alpha)/(3-2\alpha)}\pi^2$) remains **true** as stated on the entire range $0 \le \alpha < 3/2$.
- **Formalization**:
  - Counterexample to the intermediate ratio step: [`Papers.arxiv_2109_04915.main_tex_line_833_disproof`](Papers/arxiv_2109_04915/Section4/Theorem8Existence.lean) proves $2 b_1 / b_2 < \mathrm{diam}(E(b_1,b_2)) / r(E(b_1/2, b_2/2))$ for all $0 < b_2 \le b_1$.
  - Complete proof of Theorem 7(iii) (`(e95)`): [`Papers.arxiv_2109_04915.the8_iii_aspect_bound`](Papers/arxiv_2109_04915/Section4/Theorem8Aspect.lean) and [`Papers.arxiv_2109_04915.the8_iii`](Papers/arxiv_2109_04915/Section4/Theorem8Existence.lean) prove `(e95)` unconditionally for $0 \le \alpha < 3/2$ via the 2D de Saint-Venant inequality on $[0, 1/2]$, the 2D Steinhagen slab bound on $(1/2, 11/8]$, and John's ellipsoid + inscribed rhombus perimeter bound on $(11/8, 3/2)$, combined with planar Jung's theorem (`exists_closedBall_diam_div_sqrt_three`).
