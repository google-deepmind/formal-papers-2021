# A multiplicative measure on the positive real axis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pablo Rocha's preprint *A multiplicative measure on the positive real axis* (`arXiv:2106.02784`, math.CA, 2021-06-04), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all compiled mathematical results in `main.tex` (excluding `%`-commented draft lines).

## Formalization Notes

**Source**: Pablo Rocha, *A multiplicative measure on the positive real axis*, `arXiv:2106.02784v2` (<https://arxiv.org/abs/2106.02784>, `main.tex`).

None.

## Source & Attribution

- **Title**: *A multiplicative measure on the positive real axis*
- **Author**: Pablo Rocha
- **Source**: <https://arxiv.org/abs/2106.02784> (`arXiv:2106.02784`, math.CA, Publication Date: 2021-06-04; compiled source in `main.tex` and provenance metadata in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Zero v1.0 Universal (`CC0 1.0`), canonical URL <https://creativecommons.org/publicdomain/zero/1.0/>, legal code <https://creativecommons.org/publicdomain/zero/1.0/legalcode> (public-domain dedication under which the source preprint is distributed on arXiv).
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis without warranties of any kind (see Section 4(b) of the CC0 1.0 legal code).
- **Modifications / Adaptation & Non-Endorsement Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original author is implied.

## Scope & Mathematical Construction

- **Canonical carriers**: Subsets of the positive real axis `Set.Ioi (0 : ℝ)`, extended nonnegative reals `ℝ≥0∞`, `EReal`, `MeasurableSpace (Set.Ioi (0 : ℝ))`, `MeasureTheory.OuterMeasure`, `MeasureTheory.Measure`, `NullMeasurableSet`, and the multiplicative Haar measure `TauCeti.multHaar` (`dt / t` on `(0, ∞)`). All declarations reside strictly in `namespace Papers.arxiv_2106_02784`.
- **Additive bridge**: Via `ENNReal.log` and `EReal.exp`, the multiplicative exterior measure `multOuterMeasure` induces the additive outer measure `logMultOuterMeasure` and Carathéodory measure `logMultMeasure`, whose Borel trim equals the pullback of `TauCeti.multHaar` along `Subtype.val`. The exponential integral measure $\lambda(E) = \exp(\int_E x^{-1}\,dx)$ is formulated via the Lebesgue integral `∫⁻` of `ENNReal.ofReal x⁻¹` so that sets where `x⁻¹` is non-integrable (such as `(0, 1)` and `(0, ∞)`) evaluate faithfully to `⊤`, while agreeing with `ENNReal.ofReal (Real.exp (∫ x in Subtype.val '' E, x⁻¹))` whenever `x⁻¹` is Bochner integrable.

## Section-to-Module Mapping

| Compiled Source (`main.tex`) | Module | Summary of Formalized Results |
|:--- |:--- |:--- |
| Section 2 (lines 100–296) | `Papers/arxiv_2106_02784/InfiniteProducts.lean` | Single partial products, sequential convergence, Remark 2 counterexample, Remark 3 dichotomy, Theorem 4 rearrangement invariance via `log`/`exp`, double finite products, unordered double products, and Theorems 7–8 (rearrangements and iterated products). |
| Section 3 & 4 prerequisites (lines 307–325, 344–352, 457–490, 622) | `Papers/arxiv_2106_02784/IntervalCover.lean` | Multiplicative interval length $\ell([a, b]) = b \cdot a^{-1}$, Properties 1–2 (two-interval and finite-union submultiplicativity), open enlargement, uniform fine subdivisions, and countable nonoverlapping closed-interval decomposition of open sets in `(0, ∞)`. |
| Section 3 Part 1 (lines 324–401) | `Papers/arxiv_2106_02784/OuterMeasure.lean` | Multiplicative exterior measure `multOuterMeasure`, Theorem `` (`Icc`, `Ioo`, `Ico`, `Ioc`, rays, singletons, `(0, 1)`, `univ`), Theorem `` (countable and binary submultiplicativity), Theorem `` and Corollary, and the `logMultOuterMeasure` bridge. |
| Section 3 Part 2 (lines 403–587) | `Papers/arxiv_2106_02784/Measurability.lean` | `IsMultMeasurable`, Properties `1)`–`10)` (open sets, measure-1 sets, countable unions, order-connected intervals, finite nonoverlapping interval unions, positive-distance splitting, compact/closed sets, complements, countable intersections, inner closed approximation), `multMeasurableSpace`, Borel inclusion, countable multiplicativity, Carathéodory characterization, `logMultMeasure`, and the main existence theorem `exists_multiplicative_measure`. |
| Section 4 (lines 598–634) | `Papers/arxiv_2106_02784/LebesgueComparison.lean` | `lambdaMeasure` and `TauCeti.multHaar` bridge, Borel/open agreement, $G_\delta \setminus U$ characterization, $\mu(U) = 1 \iff \lvert U\rvert_e = 0$, coincidence of `IsMultMeasurable` with `NullMeasurableSet (Subtype.val '' E) volume`, $\mu \equiv \lambda$ on all measurable sets, concrete evaluations (`[2, 6]`, `(0, 1)`, `{a}`), and a Vitali non-measurable witness. |
| Umbrella re-export | `Papers/arxiv_2106_02784.lean` | Re-exports all five modules under `Papers.arxiv_2106_02784`. |
