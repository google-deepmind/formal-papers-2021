# Computing Rational Powers of Monomial Ideals (`arXiv:2101.10462v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan
Roy, Dylan Ruff, Alexandra Seceleanu, and Tingting Tang, *"Computing rational powers of monomial
ideals"* (arXiv v1 title: *"Computing real powers of monomial ideals"*, `arXiv:2101.10462v3`,
submitted 2021-01-25, updated 2022-08-31), built on `Mathlib`, `TauCeti`, and `PaperLib` under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, lemmas, propositions, theorems, algorithms, and worked examples of
`main.tex` are formalized cleanly on canonical `MvPolynomial`
monomial ideals, ideal integral closure, rational polyhedra, and numerical semigroups, with
reconciled side conditions and example/figure witnesses recorded under
`## Formalization Notes` below.

## Source & Attribution

- **Title**: *Computing rational powers of monomial ideals* (arXiv v1 title: *Computing real powers of monomial ideals*)
- **Author(s)**: Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang
- **Copyright**: Copyright © 2021 Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.10462v3 (`arXiv:2101.10462v3`, submitted 2021-01-25, updated 2022-08-31); arXiv math.AC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

Root umbrella: [`Papers/arxiv_2101_10462.lean`](Papers/arxiv_2101_10462/). All declarations live in
`namespace Papers.arxiv_2101_10462`.

| Module | Source sections & items | Main formalized results |
| :--- | :--- | :--- |
| [`NewtonPolyhedron.lean`](Papers/arxiv_2101_10462/NewtonPolyhedron.lean) | §2, Defs 2.1–2.2, Eqs `(2.1)`–`(2.3)` | `newtonPolyhedron`, `newtonPolytope`, Minkowski decomposition `NP(I) = np(I) + ℝ₊^d`, Carathéodory representation, `isRationalPolyhedron_newtonPolyhedron` |
| [`IntegralClosure.lean`](Papers/arxiv_2101_10462/IntegralClosure.lean) | §2, Def 2.3, Rem 2.4 / Eq `(2.4)`, Lem 2.5 (1)–(3) | `isMonomialIdeal_integralClosureIdeal`, `NP(I) ∩ ℕ^d = L(overline{I})`, `NP(overline{I}) = NP(I)`, lattice distance bound `≤ d - 1` from `np(I)` |
| [`RealPowersDefs.lean`](Papers/arxiv_2101_10462/RealPowersDefs.lean) | §3, Def 3.1, Eq `(3.1)`, Lem 3.2 (1)–(2) | `realPower`, `rationalPower`, agreement with `(I^n).integralClosureIdeal` and `{y ∣ y^q ∈ overline{I^p}}`, integrally closedness |
| [`MinkowskiAlgorithm.lean`](Papers/arxiv_2101_10462/MinkowskiAlgorithm.lean) | §3 & §4.1, Rem 3.3, Lem 3.4, Thm 3.5 / Eq `(3.2)`, Rem 3.6, Alg 1, Prop 4.1 | `taxicabDist`, `unitSimplex`, `unitSimplex_eq_convexHull`, `minkowski_simplex_eq_convexHull`, `minkowskiRegion` `C(I, r)`, lattice-point finiteness, `ideal_span_minkowskiGenerators_eq_realPower` |
| [`HyperrectAlgorithm.lean`](Papers/arxiv_2101_10462/HyperrectAlgorithm.lean) | §4.2, Def 4.3, Lem 4.4, Alg 2, Prop 4.5, Alg 3 | `hyperrect`, `scaledVertices`, ceiling inclusion, correctness of Hyperrectangle and Improved Hyperrectangle algorithms |
| [`StaircaseAlgorithm.lean`](Papers/arxiv_2101_10462/StaircaseAlgorithm.lean) | §4.3, Alg 4, Prop 4.9 | `staircaseLoopRun`, `staircasePath`, `staircaseIntPath`, `staircaseExtPath`, minimal generation for `d = 1, 2` and spanning for all `d ≥ 1` |
| [`StaircaseSlices.lean`](Papers/arxiv_2101_10462/StaircaseSlices.lean) | §4.3, Prop 4.9 proof (`d > 2`) | `sliceIdeal` 2D slice decomposition (`realPower_eq_iSup_sliceIdeal`), exact correspondence with `staircaseLoopGens`, non-minimality for all `d ≥ 3` |
| [`PolyhedralFacets.lean`](Papers/arxiv_2101_10462/PolyhedralFacets.lean) | §5, Eqs `(5.1)`–`(5.2)` | `IsNonnegMatrixPresentation`, `newtonFacet`, extreme-point characterization, existence of irredundant primitive presentations, `AddSubmonoid.IsNumericalSemigroup` |
| [`JumpingNumbers.lean`](Papers/arxiv_2101_10462/JumpingNumbers.lean) | §5, Lem 5.1, `realPowerGt`, Prop 5.2, Def 5.3, Ex 5.4, Prop 5.6, Cor 5.7, Prop 5.8 | Graded-family laws, right-limit stabilization, left continuity on `ℝ₊`, step-function constancy on `(j, j']`, facet lattice-point criteria |
| [`JumpingNumbersRational.lean`](Papers/arxiv_2101_10462/JumpingNumbersRational.lean) | §5, Thm 5.9 (1)–(5) & post-theorem remarks | Rationality of all jumping numbers, realization of all distinct powers at jumping numbers, `ℕ`-scaling, vertex gcd formula, finite union of scaled facet submonoids |
| [`ExamplesAlgorithms.lean`](Papers/arxiv_2101_10462/ExamplesAlgorithms.lean) | §4, Exs 4.2, 4.6, 4.7, 4.8 | Worked calculations for `I = (x y^5, x^2 y^2, x^4 y)` at `r = 4/3`, incomparability of `C(I, 4/3)` and `hype(I, 4/3)` (and their lattice points), exact Algorithm 1–4 sets |
| [`ExamplesStaircase3D.lean`](Papers/arxiv_2101_10462/ExamplesStaircase3D.lean) | §4.3, Ex 4.10 & Figure 4 | Both the plotted ideal `(y^3, y^2 z^5, x^2 y^2, x^3 z^3)` (exact paths & 6 generators) and the prose ideal `(y^3, y^2 z^5, x^2 y^2, x^2 z^3)` (7 minimal generators, 8 Algorithm 4 outputs) |
| [`ExamplesJumping.lean`](Papers/arxiv_2101_10462/ExamplesJumping.lean) | §5, Exs 5.5 & 5.10, Eq `(5.4)` | Exact jumping-number classification for `I = (x^4, x^2 y, x y^3)` and `I = (x^9, x^4 y^3, x^2 y^5, y^8)`, facet submonoids `S2, S3, S4`, joint non-degeneracy witness, and all 34 intervals on `(0, 1]` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2101_10462/ErrataCounterexamples.lean) | Formalization note witnesses | Explicit `MvPolynomial` counterexamples and discrepancy witnesses for all items in `## Formalization Notes` |

## Formalization Notes

The following edge-case conditions, input-domain refinements, and prose-versus-figure differences
in `main.tex` (`arXiv:2101.10462v3`) are resolved explicitly in the
Lean modules and witnessed by standard-Lean-axioms theorems in
[`ErrataCounterexamples.lean`](Papers/arxiv_2101_10462/ErrataCounterexamples.lean):

1. **Zero exponent in Remark 2.4 / Eq. (2.4) (`main.tex:275-282`)**: Section 2 defines
   `0 ∈ ℕ` (`main.tex:214`), whereas Remark 2.4 writes `{x^a | x^{na} ∈ I^n for some n ∈ ℕ}`;
   permitting `n = 0` would put `1 ∈ I^0 = R` into `overline{I}` for every ideal `I`. Witnessed by
   `Papers.arxiv_2101_10462.rem_2_4_counterexample_zero_pow`; `integralClosureIdeal_eq_span_pow_mem`
   quantifies over `0 < n` (matching Definition 2.3's `n ≥ 1`).
2. **Zero ideal at exponent zero in Lemma 3.2 (`main.tex:348-355`)**:
   For `I = ⊥` and `r = 0`, `0 • NP(⊥) = ∅` gives `realPower ⊥ 0 = ⊥`, whereas
   `(⊥ ^ 0).integralClosureIdeal = ⊤` and `rationalPower ⊥ 0 1 = ⊤`. Witnessed by
   `Papers.arxiv_2101_10462.lem_3_2_counterexample_bot_zero`; `realPower_natCast_eq_integralClosureIdeal_pow`
   and `realPower_div_eq_rationalPower` require `I ≠ ⊥ ∨ n ≠ 0` and `I ≠ ⊥ ∨ p ≠ 0`, respectively.
3. **Rational-exponent hypothesis in Proposition 4.1 / Algorithm 1 (`main.tex:487-493`)**:
   Proposition 4.1 states `r ∈ ℝ_+`, whereas Algorithm 1 (`main.tex:455, 466`) and its proof via
   Theorem 3.5 (`main.tex:492`) take a rational input `r = p / q` (`0 < q`) and positive ambient
   dimension `0 < d`. `ideal_span_minkowskiGenerators_eq_realPower` assumes `0 < d`, `p : ℕ`, and
   `0 < q`.
4. **Omitted lattice point in Example 4.2 prose vs. Figure 1 (`main.tex:552-593`)**:
   The displayed list at `main.tex:553` omits `x^5 y^4`, whereas Figure 1
   (`main.tex:587, 591`) plots all 15 lattice points in `C(I, 4/3) ∩ ℕ^2` (both generate the same
   ideal since `x^4 y^2 ∣ x^5 y^4`). Witnessed by
   `Papers.arxiv_2101_10462.ex_4_3_point_five_four_mem_minkowski` and
   `minkowskiGeneratorExponents_idealEx43`.
5. **Prose vs. Figure 4 ideal in Example 4.10 (`main.tex:1152-1226`)**:
   Prose (`main.tex:1153`) and caption (`main.tex:1224`) write
   `I = (y^3, y^2 z^5, x^2 y^2, x^2 z^3)`, while TikZ Figure 4
   (`main.tex:1166-1217`) plots `I_fig = (y^3, y^2 z^5, x^2 y^2, x^3 z^3)`. Witnessed by
   `Papers.arxiv_2101_10462.ex_4_10_fig_vs_text_discrepancy`;
   [`ExamplesStaircase3D.lean`](Papers/arxiv_2101_10462/ExamplesStaircase3D.lean) formalizes both ideals in full.
6. **Strict upper convergence in Proposition 5.2 (`main.tex:1262-1272`)**:
   A non-increasing sequence `{t_n}` converging to `r` allows `t_n = r`, for which
   `realPower I r ≠ realPowerGt I r` whenever `r` is a jumping number. Witnessed by
   `Papers.arxiv_2101_10462.prop_5_2_counterexample_constant_seq`;
   `realPowerGt_eq_realPower_of_eventually` includes `∀ n, r < t n`.
7. **Proper nonzero hypothesis in Example 5.4 (`main.tex:1285-1287`)**: `0` is not a jumping
   number for `⊥` or `⊤`. Witnessed by `Papers.arxiv_2101_10462.ex_5_4_counterexample_bot_top`;
   `zero_mem_jumpingNumbers` assumes `I ≠ ⊥` and `I ≠ ⊤`.
8. **Half-space scaling `(5.1)`–`(5.2)` (`main.tex:1334-1344, 1369-1374`) and Proposition 5.8 (`main.tex:1376-1417`)**:
   Equation `(5.1)` writes `A` as `d × s` with `c ∈ ℕ^d` while indexing `s` facets `F_i` (`s × d`
   with `c : Fin s → ℕ` in Lean), and scaling `r • NP(I) = {x ∈ ℝ₊^d | A x ≥ r c}` requires
   `0 < r` (witnessed at `r = 0` by `Papers.arxiv_2101_10462.eq_5_1_counterexample_zero_scale`).
   At `r = 0`, Proposition 5.8 requires `I ≠ ⊥` and nonempty facets for `c i ≠ 0` (witnessed by
   `Papers.arxiv_2101_10462.prop_5_8_counterexample_bot_zero`), provided unconditionally for
   `0 < r` (`isJumpingNumber_tfae_of_pos`) and for `0 ≤ r` under irredundant presentations
   (`isJumpingNumber_tfae`, `exists_irredundant_nonnegMatrixPresentation`).
9. **Degenerate ideals in Theorem 5.9 (2), (4), (5) (`main.tex:1422-1465`)**:
   Neither `⊥` nor `⊤` has any jumping numbers, and `NP(⊤) = ℝ₊^d` has vertex `0` with
   `gcd = 0`. Witnessed by `Papers.arxiv_2101_10462.thm_5_9_counterexamples_bot_top`;
   [`JumpingNumbersRational.lean`](Papers/arxiv_2101_10462/JumpingNumbersRational.lean) includes `I ≠ ⊥` and `I ≠ ⊤` where
   required while keeping items (1) and (3) unconditional.
