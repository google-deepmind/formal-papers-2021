# Linearly Ordered Coarse Spaces (`arXiv:2110.01377v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Protasov, *"Linearly ordered coarse spaces"*, `arXiv:2110.01377v1`
(`https://arxiv.org/abs/2110.01377`).

## Formalization Notes

The notes below record statement and proof discrepancies identified while formalizing Igor Protasov,
*Linearly ordered coarse spaces*, `arXiv:2110.01377v1` (`main.tex`).
Each item below cites the compiled location in `arXiv:2110.01377v1`, points to a compiling
counterexample on canonical carriers in `namespace Papers.arxiv_2110_01377`, and states the
amended formulation proved in Lean 4 under standard Lean axioms.

### 1. Section 2 — Unordered-Interval Characterization of Convexity (`main.tex`, line 231)

- **Compiled statement (`arXiv:2110.01377v1`, `main.tex`, line 231)**: After defining $[a, b] =
  \{x \in X: a \le x \le b\}$ (line 228) and calling $Y \subseteq X$ convex if $[a, b] \subseteq Y$
  for all $a, b \in Y$, the text writes: *"observe that $Y$ is convex if and only if there exists
  $x \in Y$ such that $[x, y] \subseteq Y$ for each $y \in X$"*.
- **Counterexamples (`Defs.lean`)**:
  - Quantifying over all $y \in X$ rather than $y \in Y$ fails for $Y = \{0\} \subseteq \mathbb{R}$,
    which is order-convex (`Set.OrdConnected`) while $[0, 1] \not\subseteq \{0\}$
    (`Papers.arxiv_2110_01377.ordConnected_singleton_not_forall_univ_real`).
  - Using the directed interval $[x, y] = \mathrm{Icc}\, x\, y$ rather than the unordered interval
    $[\min(x, y), \max(x, y)] = \mathrm{uIcc}\, x\, y$ fails for $Y = \{0, 2\} \subseteq
    \mathbb{R}$: choosing $x = 2 \in Y$ gives $\mathrm{Icc}\, 2\, 0 = \emptyset \subseteq Y$ and
    $\mathrm{Icc}\, 2\, 2 = \{2\} \subseteq Y$, yet $1 \notin Y$ so $Y$ is not order-convex
    (`Papers.arxiv_2110_01377.not_ordConnected_pair_exists_Icc_subset_real`).
- **Amended statement (`Defs.lean`)**: For any nonempty subset $Y$ of a linearly ordered set $X$,
  $Y$ is order-connected (`Y.OrdConnected`) if and only if $\exists x \in Y,\; \forall y \in Y,\;
  \mathrm{uIcc}\, x\, y \subseteq Y$
  (`Papers.arxiv_2110_01377.ordConnected_iff_exists_uIcc_subset`).

### 2. Section 2, Example 2 — Pointwise Reflexivity $x \in \varphi(x)$ (`main.tex`, lines 287–296)

- **Compiled statement (`arXiv:2110.01377v1`, `main.tex`, lines 287–296)**: Example 2 defines $\Phi$
  as the family of all mappings $\varphi : X \to \mathcal{C}_\le$ (where $\mathcal{C}_\le$ is the
  family of bounded convex subsets of $(X, \le)$) such that $\bigcup_{x \in [a, b]} \varphi(x) \in
  \mathcal{B}_\le$ and $\{x \in X : \varphi(x) \cap [a, b] \ne \emptyset\} \in \mathcal{B}_\le$ for
  all $a, b \in X$, and states that $\{E_\varphi : \varphi \in \Phi\}$ ($E_\varphi = \{(x, y):
  y \in \varphi(x)\}$) is a base for $\uparrow \mathcal{E}_\le$.
- **Counterexample (`MaxLocallyConvex.lean`)**: Without requiring $x \in \varphi(x)$ for all
  $x \in X$, the reflection map $\varphi : \mathbb{Z} \to \mathcal{P}(\mathbb{Z})$, $\varphi(n) =
  \{-n\}$ (`Papers.arxiv_2110_01377.phiNeg`) maps every integer to a bounded convex singleton and
  satisfies both interval image and preimage boundedness conditions
  (`Papers.arxiv_2110_01377.phiNeg_satisfies_source_conditions`), yet $E_\varphi$ omits the
  diagonal away from $0$ and is not controlled in *any* order-compatible coarse structure on
  $\mathbb{Z}$ compatible with $\mathcal{B}_\le$
  (`Papers.arxiv_2110_01377.not_isControlled_relOfMap_phiNeg`).
- **Amended statement (`MaxLocallyConvex.lean`)**: Requiring $x \in \varphi(x)$ for every $x \in X$
  (`Papers.arxiv_2110_01377.IsAdmissibleConvexMap`) ensures that $\{E_\varphi : \varphi \in \Phi\}$
  (`Papers.arxiv_2110_01377.maxLocallyConvexBase`) is a coarse base for a connected, locally
  convex coarse structure $\uparrow \mathcal{E}_\le$
  (`Papers.arxiv_2110_01377.maxLocallyConvexCoarse`,
  `Papers.arxiv_2110_01377.isBase_maxLocallyConvexCoarse`) that is compatible with
  $\mathcal{B}_\le$ and maximal among all connected order-compatible coarse structures on $X$
  compatible with $\mathcal{B}_\le$
  (`Papers.arxiv_2110_01377.le_maxLocallyConvexCoarse_of_isCompatibleBornology`).

### 3. Section 2, Example 3 — Auxiliary Interval-Containment Step (`main.tex`, line 314)

- **Compiled step (`arXiv:2110.01377v1`, `main.tex`, line 314)**: On $X = \bigcup_{n > 1}
  (2^n - 1, 2^n + 1) \subseteq \mathbb{R}$ with $E_0 = \{(x, y) \in X \times X : |x - y| < 2\}$,
  the justification that $\mathcal{E}$ has no interval base writes: *"if $H \subseteq X \times X$,
  $H[x]$ is an interval for each $x \in X$ and $E_0 \subseteq H$ then $2^{n+1} \in H[2^n]$ for each
  $n > 1$"*.
- **Counterexample (`IntervalBases.lean`)**: Because the $(n + 1)$-th open block
  $(2^{n+1} - 1, 2^{n+1} + 1) \subseteq X$ already contains points strictly below $2^{n+1}$, an
  interval in $(X, \le)$ containing $E_0[2^n] = (2^n - 1, 2^n + 1)$ can terminate inside
  $(2^{n+1} - 1, 2^{n+1})$ without reaching $2^{n+1}$. Concretely, setting
  $H = \{(x, y) \in X \times X : x < 6 \implies y < 15/2\}$
  (`Papers.arxiv_2110_01377.example3Line314Rel`) gives $E_0 \subseteq H$ and every ball $H[x]$ is
  an order interval in $(X, \le)$ (either $(-\infty, 15/2)_X$ or $X$), while $2^3 = 8 \notin H[2^2]$
  (`Papers.arxiv_2110_01377.example3_line314_counterexample`,
  `Papers.arxiv_2110_01377.not_forall_mem_image_two_pow_succ`).
- **Amended proof (`IntervalBases.lean`)**: The conclusion of Example 3 holds as stated: if $H \in
  \mathcal{E}$ satisfies $E_0 \subseteq H$, then $H \subseteq E_n \cup E_0$ for some $n > 1$, so at
  $x = 2^{n+1}$ one has $H[2^{n+1}] = E_0[2^{n+1}] = (2^{n+1} - 1, 2^{n+1} + 1)$, which has neither
  a least upper bound nor a greatest lower bound in $(X, \le)$ and is not an order interval in $X$
  (`Papers.arxiv_2110_01377.not_hasGeneralIntervalBase_example3Coarse`,
  `Papers.arxiv_2110_01377.not_hasIntervalBase_example3Coarse`).

### 4. Section 4 — Right $E$-End Definition (`main.tex`, line 398), Example 4 (`main.tex`, lines 404–411), and Metric Selector Corollary (`main.tex`, lines 52, 444)

- **Compiled text (`arXiv:2110.01377v1`, `main.tex`, line 398, lines 404–411, line 52, line 444)**:
  1. Line 398 defines $a \in A$ to be a right $E$-end of $A$ if $x < a$ for each
     $x \in A \setminus E[x]$ (rather than $x \in A \setminus E[a]$).
  2. Example 4 (lines 404–411) states that for any linearly ordered coarse space $(X, \mathcal{E},
     \le)$ metrizable by a metric $d$ on $X$ and any $\varepsilon > 0$, every right-bounded subset
     $A$ of $X$ has a right $\varepsilon$-end, arguing by choosing $a_0 < a_1 < \dots$ with
     $d(a_i, a_{i+1}) > \varepsilon$ and claiming termination after finitely many steps; lines 52
     and 444 deduce a selector on the family of right-bounded subsets of a metrizable linearly
     ordered coarse space.
- **Counterexamples (`Selectors.lean` and `MetricEnds.lean`)**:
  1. For any reflexive entourage $E$ ($\Delta_X \subseteq E$), $A \setminus E[x] = \emptyset$, so
     every $a \in A$ satisfies the literal definition `IsRightEndLiteral`
     (`Papers.arxiv_2110_01377.isRightEndLiteral_of_isRefl`), contradicting both Example 5 on
     $(\mathbb{R}, \downarrow \mathcal{E}_\le)$
     (`Papers.arxiv_2110_01377.example5_fails_isRightEndLiteral`) and the proof of Theorem 3 on
     $(\mathbb{R}, \mathcal{E}_{d_{\mathbb{R}}})$
     (`Papers.arxiv_2110_01377.theorem3_proof_fails_isRightEndLiteral`).
  2. On $\mathbb{R}$, the metric $d_{\mathrm{jump}}(x, y) = |x - y| + [x \ne y]$
     (`Papers.arxiv_2110_01377.jumpMetricReal`) induces the standard order-compatible Euclidean
     coarse structure `ofPseudoMetricSpace ℝ`
     (`Papers.arxiv_2110_01377.ofPseudoMetricSpace_jumpMetricReal_eq`,
     `Papers.arxiv_2110_01377.isOrderCompatible_ofPseudoMetricSpace_jumpMetricReal`), yet the
     nonempty, bounded-above, coarsely bounded interval $A = (0, 1)$ has no right $(1/2)$-end
     (`Papers.arxiv_2110_01377.example4_counterexample_jumpMetricReal`), even though
     `rightBoundedFamily ℝ` still admits a coarse selector
     (`Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_jumpMetricReal`). Moreover, on
     $\mathrm{Lex}(\mathbb{N} \times \mathbb{N})$, `Papers.arxiv_2110_01377.stepMetricNatProd`
     induces a connected order-compatible metric coarse space in which for *every* controlled
     entourage $E$ there exists $n \in \mathbb{N}$ such that the nonempty, bounded-above, coarsely
     bounded fiber $\{n\} \times \mathbb{N}$ has no right $E$-end
     (`Papers.arxiv_2110_01377.example4_counterexample_stepMetricNatProd`).
  3. On $\mathrm{Lex}(\mathbb{N} \times \mathbb{Z})$, the metric
     `Papers.arxiv_2110_01377.boundedFiberMetricNatInt` (with fiber distance
     $\min(|i - j|, n + 1)$) induces a connected, order-compatible metrizable linearly ordered
     coarse space (`Papers.arxiv_2110_01377.isConnected_ofPseudoMetricSpace_boundedFiberMetricNatInt`,
     `Papers.arxiv_2110_01377.isOrderCompatible_ofPseudoMetricSpace_boundedFiberMetricNatInt`) in
     which `rightBoundedFamily (Lex (ℕ × ℤ))` admits *no* coarse selector at all
     (`Papers.arxiv_2110_01377.not_hasSelector_rightBoundedFamily_boundedFiberMetricNatInt`),
     directly refuting the unguarded Section 4 metric selector corollary.
- **Amended statements (`Selectors.lean` and `MetricEnds.lean`)**:
  1. Defining a right $E$-end by $a \in A$ and $\forall x \in A \setminus E[a],\; x < a$
     (`Papers.arxiv_2110_01377.IsRightEnd`) validates both Example 5
     (`Papers.arxiv_2110_01377.hasRightEnd_id_union_prod_iff_minLocallyConvexCoarse`) and
     Theorem 3 (`Papers.arxiv_2110_01377.hasSelector_of_forall_exists_isRightEnd`).
  2. Whenever `ofPseudoMetricSpace X` is order-compatible and every closed order interval
     $[a, b]$ can be covered by finitely many balls of a fixed uniform radius $r > 0$ (in
     particular, whenever every $[a, b]$ is `TotallyBounded`), `rightBoundedFamily X` admits a
     coarse selector
     (`Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_of_isOrderCompatible_of_exists_finset_cover`,
     `Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_of_isOrderCompatible_of_totallyBounded_Icc`).
  3. Whenever the metric is order-monotone ($x \le y \le z \implies d(x, y) \le d(x, z) \land
     d(y, z) \le d(x, z)$, `Papers.arxiv_2110_01377.IsOrderMonotoneMetric`) and every closed
     interval $[a, b]$ is `TotallyBounded`, `ofPseudoMetricSpace X` is order-compatible, every
     right-bounded nonempty subset admits a right $\varepsilon$-end for every $\varepsilon > 0$
     (`Papers.arxiv_2110_01377.exists_isRightEnd_of_isOrderMonotoneMetric`), and
     `rightBoundedFamily X` admits a selector
     (`Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_of_isOrderMonotoneMetric`). Both
     generalizations strictly extend the order-additive case
     (`Papers.arxiv_2110_01377.IsOrderAdditiveMetric`, which implies both conditions via
     `IsOrderAdditiveMetric.isOrderMonotoneMetric` and
     `totallyBounded_Icc_of_isOrderAdditiveMetric`), as witnessed on $\mathbb{R}$ by the
     snowflake metric `Papers.arxiv_2110_01377.sqrtMetricReal` ($d(x, y) = \sqrt{|x - y|}$), and
     specialize to $\mathbb{R}$, $\mathbb{Z}$, $\mathbb{Q}$, and arbitrary subsets $S \subseteq
     \mathbb{R}$.

## Source & Attribution

- **Title**: *Linearly ordered coarse spaces*
- **Author(s)**: Igor Protasov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.01377 (`arXiv:2110.01377v1`, `arXiv:2110.01377`); arXiv math.GN (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, theorem, example, preliminary proposition, corollary, and statement
repair from Sections 1–4 of `arXiv:2110.01377v1` is formalized and proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero unproved conjecture assumptions. Section 5 (*Comments and open questions*,
Questions 1–3) consists of survey remarks and open problems rather than proved results.

Four statement/proof discrepancies in `arXiv:2110.01377v1` — the unordered-interval convexity
observation in Section 2, pointwise reflexivity `x ∈ φ(x)` in Example 2, an auxiliary containment
claim in the proof of Example 3, and the `A \ E[a]` typo together with the missing metric/interval
hypotheses in Section 4 / Example 4 — are documented alongside compiling counterexamples and
adjusted formulations in `## Formalization Notes`.

## Module Map

Shared coarse-geometric foundations (coarse bases, asymorphisms, bornology compatibility, the
hyperballean `(exp X, exp ℰ)`, and coarse selectors) live in
`PaperLib/Topology/Coarse/Hyperballean.lean`, and Gromov asymptotic dimension lives in
`PaperLib/Topology/Coarse/AsymptoticDimension.lean`. All paper-specific declarations reside in
`namespace Papers.arxiv_2110_01377` across six modules under `Papers/arxiv_2110_01377/`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2110_01377/Defs.lean` | Discrete coarse spaces (`IsDiscrete`, `isDiscrete_iff_eq_ofBornology`), convexity characterization (`ordConnected_iff_exists_uIcc_subset`) and counterexamples, three equivalent order-compatibility formulations (`isOrderCompatible_tfae`, `IsOrderCompatible`), Theorem 1 (`isOrderCompatible_iff_isLocallyConvex`), minimum 2-selector (`twoSelectorMin`, `isSelector_twoSelectorMin`), boundedness of closed intervals (`isBounded_Icc_of_isOrderCompatible`), closed-interval base for `@orderBornology X _ _` (`isBase_Icc_orderBornology`), and Example 1 (`minLocallyConvexCoarse`). |
| `Papers/arxiv_2110_01377/MaxLocallyConvex.lean` | Example 2 (`IsAdmissibleConvexMap`, `relOfMap`, `maxLocallyConvexBase`, `maxLocallyConvexCoarse`, `isBase_maxLocallyConvexCoarse`, `le_maxLocallyConvexCoarse_of_isCompatibleBornology`), reflexivity counterexample (`phiNeg`, `not_isControlled_relOfMap_phiNeg`), and coincidence of `maxLocallyConvexCoarse ℕ` with `univLocallyFiniteCoarse` (`maxLocallyConvexCoarse_nat_eq_univLocallyFiniteCoarse`, `minLocallyConvexCoarse_lt_maxLocallyConvexCoarse_nat`). |
| `Papers/arxiv_2110_01377/IntervalBases.lean` | Example 3 (`Example3Space`, `example3Coarse`, `isLocallyConvex_example3Coarse`, `not_hasGeneralIntervalBase_example3Coarse`, `not_hasIntervalBase_example3Coarse`), counterexample to the auxiliary proof step (`example3_line314_counterexample`), and ambient open-interval-base coarse structure on `ℝ` (`example3AmbientRealCoarse`, `hasGeneralIntervalBase_example3AmbientRealCoarse`, `comap_val_example3AmbientRealCoarse`). |
| `Papers/arxiv_2110_01377/AsymptoticDim.lean` | `E`-bounded / `E`-disjoint cover formulation (`HasProtasovAsdimLE`, `hasProtasovAsdimLE_iff_forall_hasScaleColoring`), Theorem 2 (`hasProtasovAsdimLE_one_of_isOrderCompatible`, `asymptoticDim_eq_zero_or_one_of_isOrderCompatible`), discrete vanishing (`asymptoticDim_minLocallyConvexCoarse_eq_zero`), and exact evaluation `asdim(ℕ, ↑ℰ_≤) = 1` (`asymptoticDim_univLocallyFiniteCoarse`, `asymptoticDim_maxLocallyConvexCoarse_nat`). |
| `Papers/arxiv_2110_01377/Selectors.lean` | Right and left `E`-ends (`IsRightEnd`, `IsLeftEnd`, `isRightEnd_of_isGreatest`, `isLeftEnd_of_isLeast`), Theorem 3 and its left-end dual (`hasSelector_of_forall_exists_isRightEnd`, `hasSelector_of_forall_exists_isLeftEnd`), Example 5 (`hasRightEnd_id_union_prod_iff_minLocallyConvexCoarse`), and counterexamples to the literal `A \ E[x]` definition (`IsRightEndLiteral`). |
| `Papers/arxiv_2110_01377/MetricEnds.lean` | Generalized and repaired Example 4 and Section 4 metric selector theorems (`hasSelector_rightBoundedFamily_of_isOrderCompatible_of_exists_finset_cover`, `hasSelector_rightBoundedFamily_of_isOrderCompatible_of_totallyBounded_Icc`, `IsOrderMonotoneMetric`, `IsOrderAdditiveMetric`, `sqrtMetricReal`, plus specializations to `ℝ`, `ℤ`, `ℚ`, and `S : Set ℝ`), together with counterexamples (`jumpMetricReal`, `stepMetricNatProd`, and `boundedFiberMetricNatInt`) to the unguarded Example 4 and metric selector claims. |
