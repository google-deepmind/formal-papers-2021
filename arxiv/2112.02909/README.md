# Dirac-Type Results for Tilings and Coverings in Ordered Graphs (`arXiv:2112.02909`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Andrea Freschi and Andrew Treglown**, *"Dirac-type results for tilings and coverings in ordered graphs"* (`arXiv:2112.02909v2`; published in *Forum of Mathematics, Sigma* **10** (2022), e104).

## Source & Attribution

- **Title**: *Dirac-type results for tilings and coverings in ordered graphs*
- **Author(s)**: Andrea Freschi, Andrew Treglown
- **Copyright**: Copyright © 2022 Andrea Freschi, Andrew Treglown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02909 (`arXiv:2112.02909v2`, staged TeX source `main.tex`); DOI: https://doi.org/10.1017/fms.2022.92; *Forum of Mathematics, Sigma* **10** (2022), e104
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All theorems, propositions, lemmas, corollaries, claims, and examples in this directory (together with the general regularity, Komlós tiling, Lo–Markström absorbing, bottlegraph, and Balogh–Li–Treglown ordered tiling prerequisites in `PaperLib/Combinatorics/`) are proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms:

- **Perfect ordered $H$-tilings (Theorem 1.8, Section 4)**: Complete asymptotic determination of $\delta_<(H, n)$ for every ordered graph $H$ with $\chi_<(H) \geq 3$ across all three regimes — (i) $\chi_{cr}^*(H) \geq \chi_<(H)$, (ii) $\chi_{cr}^*(H) < \chi_<(H)$ with a local barrier, and (iii) $\chi_{cr}^*(H) < \chi_<(H)$ without a local barrier — combining the extremal constructions of Section 2 (`F1Graph`, `F2Graph`), the Balogh–Li–Treglown absorbing and almost-perfect tiling theorems (Theorems 1.6 and 4.1), and the novel absorbing theorem for non-local barriers (`absorbing_non_local_barrier`, Theorem 4.2).
- **Ordered and unordered vertex $H$-covers (Proposition 1.9, Theorem 1.10, Theorem 10.7)**: Asymptotic determination of the unordered cover threshold $\delta_{\mathrm{cov}}(H, n)$ and the ordered cover dichotomy governed by `HasLocalBarrier`.
- **Motivating examples and TikZ figures (Section 3, Examples 3.1–3.3, Figures 1 & 2)**: Full verification of the $4$-partite space-barrier construction for $K_{\ell, 1, \ell}$ (`not_hasPerfectOrderedTiling_example1ExtremalGraph`) and the infinite families `example2Graph` and `example3Graph` (including exact verification of Figures 1 and 2 and optimality of the bottlegraph of `example3Graph`).
- **Properties of $\chi_{cr}^*(H)$ and explicit multipartite thresholds (Section 11)**: Upper and lower class-size bounds (Propositions 11.1 and 11.2), exact formulas when the first or last part is smallest (Proposition 11.3), when $\chi_<(H) = 2$ (Proposition 11.4), and for all complete $3$-partite ordered graphs (Proposition 11.5, Claims 11.6–11.9), together with the resulting explicit $\delta_<(H, n)$ asymptotics (Theorem 11.10, `MainTheorems.lean`).
- **Tightness of the almost-perfect ordered tiling threshold (Section 12, Theorem 12.1)**: Proof that $c_<(H) = 1 - 1 / \chi_{cr}^*(H)$ for every ordered graph $H$ with $\chi_<(H) \geq 2$ (`almostPerfectOrderedTilingConst_eq_of_two_le`), including the apex-padding attainment of $c_<(H)$ without an additive degree error (`almostPerfectOrderedTilingConst_mem`).
- **Proportional $(x, H)$-tilings, piecewise-linear thresholds, and endpoint limits (Section 1.4, Sections 13–14)**: Ordered Komlós theorem (`ordered_komlos_threshold`, Theorem 1.16) and its sharpness (`ordered_komlos_threshold_sharp`), subset-ordering lemma (`exists_ordered_subsets_disjoint`, Lemma 13.1), linearity when $\chi_<(H) = 2$ (Proposition 14.1) and for small $x \leq x_0$ (Proposition 14.2), piecewise-linear formulas, continuity, and repaired piece count for monotone complete $r$-partite ordered graphs (Proposition 14.3; see `## Formalization Notes`), and endpoint limits $\lim_{x \to 1} \chi_{cr}^*(x, H) = \chi_{cr}^*(H)$ and $\lim_{x \to 0^+} \chi_{cr}^*(x, H) = \chi_<(H) - 1$.
- **Boundary & open-problem notes**:
  - Theorem 1.11 (Kühn–Osthus 2009) in Section 1.3 is expository comparison text for unordered graphs in which the source explicitly omits the definition of $\mathrm{hcf}(H) = 1$ (`main.tex`, line 344).
  - The concluding open conjecture in Section 15 (ordered Shokoufandeh–Zhao conjecture, `main.tex`, lines 2264–2269) is formalized as the `Prop` predicate `SimpleGraph.OrderedShokoufandehZhaoConjecture` in `PaperLib/Combinatorics/OrderedGraph/AlmostPerfectTiling.lean`, with conditional consequences proved under `(hconj : SimpleGraph.OrderedShokoufandehZhaoConjecture)` in `PiecewiseLinear.lean`.

## Module Map

All paper declarations reside strictly inside `namespace Papers.arxiv_2112_02909` and are exported via `Papers/arxiv_2112_02909.lean`:

| Module | Source Sections | Principal Contents |
| :--- | :--- | :--- |
| `LocalBarrier.lean` | Sec. 1.1 (Def. 1.7) | `HasLocalBarrier`, `not_hasLocalBarrier_top`, `hasLocalBarrier_orderedCompleteMultipartite` |
| `Bottlegraphs.lean` | Sec. 1.4 (Defs. 1.14–1.15), Sec. 2 (Prop. 2.6), Sec. 5 (Props. 5.1–5.2) | `IsXBottlegraph`, `orderedPropCriticalChromaticNumber`, `exists_bottlegraph_canonical_shape`, `orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one` |
| `Defs.lean` | Sec. 1.1, 1.2, 1.4, 12, 14 | `orderedTilingThreshold`, `orderedCoverThreshold`, `unorderedCoverThreshold`, `orderedPropTilingThreshold`, `almostPerfectOrderedTilingConst`, `minClassSizeAt`, `maxMinClassSize`, `maxMaxClassSize` |
| `Flexibility.lean` | Sec. 8 (Def. 8.1–Cor. 8.6) | `contractColor`, `IsFlexible`, `flexibleBaseSizes`, `exists_flexible_partition_tiling`, `exists_flexible_blowup_tiling`, `exists_fixed_prefix_card_of_not_isFlexible`, `IsFlexible.of_orderedCriticalChromaticNumber_lt` |
| `OrderedKomlos.lean` | Sec. 1.4 (Thm. 1.16), Sec. 13 (Lem. 13.1) | `exists_ordered_subsets_disjoint`, `exists_propOrderedTiling_of_isXBottlegraph`, `ordered_komlos_tiling`, `ordered_komlos_tiling_of_eq_bot` |
| `ExtremalConstructions.lean` | Sec. 1.2 (Prop. 1.9), Sec. 2 (Lems. 2.1–2.5, Cors. 2.2, 2.4, Prop. 2.6) | `F1Graph`, `F2Graph`, `F3Graph`, threshold lower bounds (Cors. 2.2, 2.4, Lem. 2.5), strong $\chi_{cr}^*(H)$ lower bound (Prop. 2.6), `unorderedCoverThreshold_bounds` |
| `Examples.lean` | Def. 1.5, Sec. 3 (Exs. 3.1–3.3), Figs. 1–2 | `IsOptimalBottlegraph`, `example1Graph` & `example1ExtremalGraph` space-barrier proof, `example2Graph`, `example3Graph` |
| `AbsorbingChains.lean` | Sec. 6, 10.1 (Claims 10.1–10.4, Remark 10.5) | `nearlyBalancedIntervals`, `deleteIntraIntervalEdges`, degree-form multipartite regularity setup, `claim1_same_cluster_chains`–`claim4_vertex_to_cluster_chains`, `exists_localBarrier_clusters_around_vertex` |
| `Absorbing.lean` | Sec. 4 (Thms. 4.1–4.2), 10.1 (Claim 10.6), 10.2 (Thm. 10.7) | `blt_absorbing_theorem` (Thm. 4.1), `finalclaim_chains` (Claim 10.6), `absorbing_non_local_barrier` (Thm. 4.2), `cover_non_local_barrier` (Thm. 10.7) |
| `MainTheorems.lean` | Sec. 1.1 (Thms. 1.6, 1.8), 1.2 (Thm. 1.10), 4, 10.2, 11 (Thm. 11.10) | `orderedTilingThreshold_asymptotics` (Thm. 1.8), `orderedCoverThreshold_asymptotics` (Thm. 1.10), explicit complete multipartite $\delta_<(H, n)$ asymptotics (Thm. 11.10) |
| `Properties.lean` | Sec. 11 (Props. 11.1–11.5, Claims 11.6–11.9) | `lowerClassBound`, `upperClassBound`, `minClassBound`, `alphaPlus`/`alphaMinus`/`alphaMin`, `threePartiteCritFormula`, `orderedCriticalChromaticNumber_orderedCompleteMultipartite_three` |
| `Tightness.lean` | Sec. 12 (Thm. 12.1) | `almostPerfectOrderedTilingConst_le_orderedCriticalChromaticNumber`, `almostPerfectOrderedTilingConst_eq_of_two_le` (Thm. 12.1) |
| `PropTilings.lean` | Sec. 1.4 (Thm. 1.16), 14.1–14.2 (Props. 14.1–14.2) | `ordered_komlos_threshold` (Thm. 1.16) & `ordered_komlos_threshold_sharp`, `orderedPropTilingThreshold_eq_of_intervalChromaticNumber_eq_two` (Prop. 14.1), `orderedPropTilingThreshold_eq_linear_of_le_cutoff` (Prop. 14.2) |
| `PiecewiseLinear.lean` | Sec. 14.3–14.4 (Prop. 14.3), 15 | `orderedPropTilingThreshold_orderedCompleteMultipartite_piece`/`_tail` (Prop. 14.3), continuity, piece-count counterexamples & `exists_piecewise_affine_partition_orderedCompleteMultipartite`, endpoint limits of $\chi_{cr}^*(x, H)$, `OrderedShokoufandehZhaoConjecture` corollaries |

Reusable paper-independent carriers and prerequisites added under `PaperLib/Combinatorics/` (each paired with a 1-to-1 `.tex` outline): `Regularity/MultipartiteDegree.lean`, `ExtremalGraphTheory/{KomlosFractional,KomlosTiling}.lean`, and `OrderedGraph/{IntervalColoring,Tiling,Bottlegraph,BaloghLiTreglown,AlmostPerfectTiling}.lean`.

## Formalization Notes

### Piece Count in Proposition 14.3 (`main.tex:2151-2161`, `arXiv:2112.02909v2`)

- **Compiled source statement (`main.tex:2160`)**: For positive integers $\ell_1 \leq \dots \leq \ell_r$ ($r \geq 2$) and the complete $r$-partite ordered graph $H$ with part sizes $\ell_1, \dots, \ell_r$ on $h = \sum_{i=1}^r \ell_i$ vertices, after stating the two piecewise formulas for $f(x, H)$ on $x \in (0, 1]$, Proposition 14.3 concludes:
  > *"In particular, for $H$ fixed, $f(x,H)$ is continuous and piecewise linear in $x$ with $r'$ pieces where $r'$ is the number of strict inequalities in $\ell_1 \leq \dots \leq \ell_r$."*
- **Mathematical note**: Both displayed formulas in Proposition 14.3 (`main.tex:2155-2159`) and the continuity of $x \mapsto f(x, H)$ on $(0, 1]$ hold exactly as stated (`orderedPropTilingThreshold_orderedCompleteMultipartite_piece`, `orderedPropTilingThreshold_orderedCompleteMultipartite_tail`, and `continuousOn_orderedPropTilingThreshold_orderedCompleteMultipartite` in `Papers/arxiv_2112_02909/PiecewiseLinear.lean`). As observed in Footnote 5 (`main.tex:2158`), the affine expression in the first bullet at $t = r - 1$ coincides identically with the tail expression $1 - \frac{h - x \ell_r}{h (r - 1)}$ in the second bullet (`pwlinear_coincides_at_pred`). Because the $t$-th regime
  $$t \ell_t - \sum_{i=1}^t \ell_i \leq \frac{1 - x}{x} h < (t + 1) \ell_{t+1} - \sum_{i=1}^{t+1} \ell_i$$
  is nonempty if and only if $\ell_t < \ell_{t+1}$ ($1 \leq t \leq r - 1$), the $t = r - 1$ regime is nonempty and merges with the nonempty tail regime $\frac{1 - x}{x} h \geq r \ell_r - h$ whenever $\ell_{r-1} < \ell_r$, yielding $r'$ maximal affine pieces. However, whenever $\ell_{r-1} = \ell_r$, the $t = r - 1$ regime is empty while the tail regime $\frac{1 - x}{x} h \geq r \ell_r - h$ remains nonempty and contributes a distinct affine piece not counted among the strict inequalities of $\ell_1 \leq \dots \leq \ell_r$, yielding $r' + 1$ maximal affine pieces rather than $r'$.
- **Verified counterexamples on genuine carriers (`Papers/arxiv_2112_02909/PiecewiseLinear.lean`)**:
  - `Papers.arxiv_2112_02909.counterexample_pwlinear_piece_count_122`: For $r = 3$ and $(\ell_1, \ell_2, \ell_3) = (1, 2, 2)$ ($H = \mathrm{orderedCompleteMultipartite}\ ![1, 2, 2]$ on $h = 5$ vertices), all hypotheses of Proposition 14.3 hold and `strictJumpCount ![1, 2, 2] = 1` ($1 < 2 = 2$), yet $f(1/2, H) = 3/5$, $f(5/6, H) = 2/3$, and $f(1, H) = 4/5$, so no single affine function $a x + b$ agrees with $f(x, H)$ on $(0, 1]$ ($2 = r' + 1$ maximal affine pieces).
  - `Papers.arxiv_2112_02909.counterexample_pwlinear_piece_count_11`: For $r = 2$ and $(\ell_1, \ell_2) = (1, 1)$, `strictJumpCount ![1, 1] = 0`, whereas $f(x, H) = x / 2$ for all $x \in (0, 1]$, giving $1 = r' + 1$ affine piece on $(0, 1]$.
- **Sharp repaired characterization (`Papers/arxiv_2112_02909/PiecewiseLinear.lean`)**:
  - `Papers.arxiv_2112_02909.affinePieceCount` defines the piece count as $1 + \#\{t \in \{1, \dots, r - 2\} : \ell_t < \ell_{t+1}\}$, and `Papers.arxiv_2112_02909.affinePieceCount_eq_strictJumpCount_or_succ` proves that this equals $r'$ when $\ell_{r-1} < \ell_r$ and $r' + 1$ when $\ell_{r-1} = \ell_r$.
  - `Papers.arxiv_2112_02909.exists_piecewise_affine_partition_orderedCompleteMultipartite` proves that $(0, 1]$ partitions into `affinePieceCount ℓ` nonempty half-open subintervals $(p_j, p_{j+1}]$ ($0 = p_0 < \dots < p_m = 1$) on which $f(\cdot, H)$ agrees with pairwise distinct affine functions $x \mapsto a_j x + b_j$ satisfying strictly increasing slopes ($a_0 < \dots < a_{m-1}$) and strictly decreasing intercepts ($b_0 > \dots > b_{m-1}$).
