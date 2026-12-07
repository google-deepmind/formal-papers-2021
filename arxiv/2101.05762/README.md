# Gromov–Hausdorff Distance Between Segment and Circle (`arXiv:2101.05762v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yibo Ji and Alexey A. Tuzhilin, *"Gromov–Hausdorff Distance Between Segment and Circle"* (`arXiv:2101.05762v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2101_05762`.

## Source & Attribution

- **Title**: *Gromov–Hausdorff Distance Between Segment and Circle*
- **Author(s)**: Yibo Ji, Alexey A. Tuzhilin
- **Copyright**: Copyright © 2021 Yibo Ji, Alexey A. Tuzhilin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05762 (`arXiv:2101.05762v1`); arXiv math.MG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and examples from `JiTuzhilin.tex` (`arXiv:2101.05762v1`) are formalized and proved in Lean 4 under standard Lean axioms.

## Module Structure

- `Papers/arxiv_2101_05762.lean`: top-level module importing all nine components below.
- `Papers/arxiv_2101_05762/HyperspaceAndGH.lean`: Section 2 Hausdorff hyperspace $\mathcal{H}(X)$ (`Metric.ClosedBoundeds X`), closed-correspondence distortion invariance, subspace comparison, and elementary Gromov–Hausdorff properties (`thm:HausdorfProps`, `thm:GH_simple`).
- `Papers/arxiv_2101_05762/HomogeneousAndRound.lean`: Section 3 $(b, n)$-homogeneous and round metric spaces, normed-space spheres, and Gromov–Hausdorff separation lower bounds (`thm:homoANDnot`, `cor:Gh-dist-round-nonhomo`, Examples 3.2 and 3.4).
- `Papers/arxiv_2101_05762/IntrinsicCircle.lean`: intrinsic length-metric geometry of the Euclidean unit circle $S^1 = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 = 1\}$, its isometric equivalence with $\mathbb{R}/2\pi\mathbb{Z}$, diameter $\pi$, and antipodal involution.
- `Papers/arxiv_2101_05762/NonlinearityDegree.lean`: Section 4 nonlinearity degree $c(X)$, zero-infimum normalization (`thm:LipschitzWithZero`), $\mathcal{H}(\mathbb{R})$ approximation (`thm:GHidtsToRsubs`, `cor:linearzero`), Arzelà–Ascoli compactness (`lem:ArzelaAscoli`), and attainment of $c(X)$ (`prop:Min for c exists`).
- `Papers/arxiv_2101_05762/CircleNonlinearityLowerBound.lean`: Section 4 lower bound $\frac{2}{3}(\mathrm{diam}(X) - c(Y)) \le 2\,\mathrm{d}_{\mathrm{GH}}(X, Y)$ (`lem:approximation`, `lem:alphaAssB`, `lem:alphaBssA`, `thm:circle-cvalued`).
- `Papers/arxiv_2101_05762/PlanarDistortion.lean`: Section 5 symmetric segment placement $[-\lambda/2, \lambda/2]$, planar distortion function $f(p_0, p)$, distortion domains $D_a(p_0)$, and geometric distortion criterion (`thm:geomCalc`).
- `Papers/arxiv_2101_05762/ShortAndTripleWrap.lean`: Sections 6.1–6.3 short-segment lower and upper bounds (`lem:CircleSegmentLowerBound`, `prop:0topi3`) and triple-wrap upper bound ($\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$).
- `Papers/arxiv_2101_05762/FiveSegmentAndGluing.lean`: Sections 6.4–6.6 five-segment planar correspondence (`prop:morethan5pi3`), truncated subgraph upper bound ($\pi \le \lambda \le \frac{5\pi}{3}$), and semicircle metric gluing (`prop:morethan2pi`).
- `Papers/arxiv_2101_05762/MainTheorem.lean`: Section 6 nonlinearity lower bound (`lem:leq-of-circle-and-cvalued`), middle-plateau evaluations (`prop:23pito76pi`, lines 793–803), the Main Theorem evaluating $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1)$ across all $\lambda \ge 0$ (lines 830–841), and the Section 4 unit-circle strict inequality example (lines 436–443).
