# Extremal Convex Polygons Inscribed in a Given Convex Polygon

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Csenge Lili Ködmön and Zsolt Lángi,
*Extremal convex polygons inscribed in a given convex polygon* (`arXiv:2101.03061v3`,
staged source `arxiv_re_revised.tex`).

## Scope & Verification

All definitions, lemmas, propositions, theorems, algorithmic recurrences, and geometric
constructions of Sections 1–4 of the source paper (together with formal counterexamples and
repairs for every verified source discrepancy, including the refutation of Remark 7) are formalized inside
`namespace Papers.arxiv_2101_03061` on canonical `Polygon` carriers from
`PaperLib.Geometry.Polygon` and `Mathlib` Euclidean/convex geometry, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axiomatized theorems.

Where the compiled source preprint contains mathematical discrepancies (four verified items across
Sections 3.1 and 4.1, including the refutation of Remark 7 `` via
`Papers.arxiv_2101_03061.rem_circum_perim_counterexample`, with zero omitted downstream results),
the formalization includes explicit genuine-carrier counterexamples together with the sharp repaired
theorems; see `## Formalization Notes` below for details.

## Module Map

Root import: `Papers.arxiv_2101_03061` (`Papers/arxiv_2101_03061.lean`).

### Section 1: Inscribed Polygons and Cyclic Sequences
- `Papers/arxiv_2101_03061/Inscribed.lean` — Definition 1 (``,
  `IsInscribedIn`, `minInscribedArea`, `minInscribedPerimeter`), cyclic sequence `s(Q)`
  (`VertexStatus`, `cyclicSeq`), boundary-inclusion and vertex-erasure monotonicity lemmas.
- `Papers/arxiv_2101_03061/InscribedBoundary.lean` — Counterclockwise boundary parameterization
  `boundaryCoord`, subpolygon area decomposition `signedArea_subpolygon_add_sum_dropped`, and
  degeneracy for `n ≤ 4` (`minInscribedArea_eq_zero_of_le_four`).

### Section 2: Minimum-Area Inscribed Convex Polygons
- `Papers/arxiv_2101_03061/AreaDP.lean` — Cyclic independent-set dynamic program ($A^1_k, A^2_k$,
  $O(n)$ iterative solver `cyclicMaxIndepSumFast`) and decision tree (`AreaDecisionTree`,
  `optimalAreaDecisionTree`) for Remark 2 (``).
- `Papers/arxiv_2101_03061/AreaGeometry.lean` — Theorem 1 (`` parts (i)–(iii):
  `IsMinAreaInscribed.no_two_consec_openEdgeSet`,
  `IsMinAreaInscribed.adjacent_and_parallel_of_mem_openEdgeSet`,
  `IsMinAreaInscribed.exists_vertexOnly_minArea_snap`) and Remark 1 (``:
  `IsMinAreaInscribed.modify_parallel_sides`).
- `Papers/arxiv_2101_03061/AreaAlgorithm.lean` — Vertex-only reduction, exact formula
  $a(C) = \operatorname{area}(C) - \max\{A^1_{n-1}, A^2_n\}$ (`minInscribedArea_eq_sub_max_dp`),
  strict positivity for `5 ≤ n` (`minInscribedArea_pos`), full `n ≤ 4` degeneracy equivalence
  (`minInscribedArea_eq_zero_iff_le_four`), Remark 2 decision-tree characterization
  (`isMinAreaInscribed_subpolygon_iff`), and uniqueness criterion.
- `Papers/arxiv_2101_03061/AreaCombinatorics.lean` — Theorem 2 (``,
  `thm_area_combin`): full characterization of cyclic sequences realized by a unique minimum-area
  inscribed polygon for all `n ≥ 5` (including both `k = 2` and `k ≥ 3`).

### Section 3: Minimum-Perimeter Inscribed Convex Polygons
- `Papers/arxiv_2101_03061/PerimeterReflection.lean` — Affine edge reflections and Lemma 1
  (``, `IsMinPerimeterInscribed.optic_reflection_at_openEdgeSet`).
- `Papers/arxiv_2101_03061/PerimeterUnfolding.lean` — Successive reflection unfolding, exact
  vertex-count identity `m + k = n + a` (`card_vertices_add_used_eq_add_consecUsed`), and
  uniqueness for `s ≠ NN…N` (`vertexSet_eq_of_cyclicSeq_eq_of_ne_allUnused`).
- `Papers/arxiv_2101_03061/PerimeterOrbits.lean` — Unfolded billiard orbits $\Gamma(\tau)$,
  openness of the valid parameter set $I$, global unfolded perimeter lower bound, and Remark 4
  (``, `rem_alln`).
- `Papers/arxiv_2101_03061/PerimeterParity.lean` — Parity dichotomy (`unfold_parity_dichotomy`),
  Theorem 3 (``, `thm_perim_struct`), and Remark 3 (``,
  `rem_evenn`).
- `Papers/arxiv_2101_03061/PerimeterStructure.lean` — Even-$n$ boundary-limit theorem showing that
  whenever an all-$N$ minimum-perimeter polygon exists for even $n$, a minimum-perimeter polygon
  with `s(Q) ≠ NN…N` also exists (`exists_minPerimeter_ne_allUnused_of_even`).
- `Papers/arxiv_2101_03061/PerimeterRegular.lean` — Remark 5 (``): midpoint
  polygon of a regular $n$-gon is minimum-perimeter inscribed
  (`midpointPolygon_regular_isMinPerimeterInscribed`), together with the regular-pentagon area
  counterexample (`midpointPolygon_regular_five_not_isMinAreaInscribed`).
- `Papers/arxiv_2101_03061/PerimeterArcs.lean` — Admissible boundary polygonal arcs $\Gamma_{ij}$
  (`IsBoundaryArc`), shortest lengths $\Pi_{ij}$ (`minArcLength`), base cases $k = 1, 2$, and
  arc splitting/concatenation lemmas.
- `Papers/arxiv_2101_03061/PerimeterType0.lean` — Constructive $O(k)$ Type (0) unfolding solver
  (`IsType0Valid`, `type0ArcLength`) and compactness reduction (`type0_arc_reduction`).
- `Papers/arxiv_2101_03061/PerimeterArcBridge.lean` — Bidirectional reduction between closed
  boundary arcs $\Gamma_{i,i+n}$ and inscribed convex polygons, plus the all-$N$ compactness
  dichotomy (`exists_allUnused_minPerimeter_or_minArcLength_le`).
- `Papers/arxiv_2101_03061/PerimeterDP.lean` — Full $O(n^3)$ dynamic program (`perimDP`,
  `perimDP_eq_minArcLength`, `minArcLength_recurrence`), attainment of $p(C)$
  (`exists_isMinPerimeterInscribed`), $p_1(C)$ (`minUsedPerimeter`), full perimeter formula
  (`minInscribedPerimeter_eq_perimDP_and_allUnused`), even-$n$ simplification $p(C) = p_1(C)$
  (`minInscribedPerimeter_eq_minUsedPerimeter_of_even`), and Remark 6 (``,
  `PerimArcDecisionTree`, `exists_minPerimeter_cyclicSeq_iff_mem_optimalUsedPerimDecisionTree`).
- `Papers/arxiv_2101_03061/PerimeterSlots.lean` — Cyclic slot combinatorics and regular-$m$-gon
  trigonometric frame for the normal-calibration construction.
- `Papers/arxiv_2101_03061/PerimeterCalibration.lean` — Perturbed circumscribed calibration polygon
  `calPoly`, inscribed regular $m$-gon `calInner`, convexity, inscription, and cyclic-sequence
  identities.
- `Papers/arxiv_2101_03061/PerimeterCombinatorics.lean` — Theorem 4 (``,
  `thm_perim_comb`) characterizing all perimeter-realizable cyclic sequences (`NoThreeConsecUsed`)
  for `n ≥ 5`, strict uniqueness for `s ≠ NN…N`, and the explicit `n = 5` vertex-count
  counterexample (`line249_vertex_count_counterexample`).

### Section 4: Extremal Circumscribed Convex Polygons
- `Papers/arxiv_2101_03061/CircumscribedDefs.lean` — Definition 2 (``,
  `IsCircumscribedAbout`), consecutive-angle-sum hypothesis `HasConsecAngleSumGtPi` (implying
  `5 ≤ n`), and extremal objectives `maxCircumscribedPerimeter` ($P(C)$) and
  `maxCircumscribedDiameter`.
- `Papers/arxiv_2101_03061/CircumscribedRotation.lean` — Strict convexity of both the paper's
  stated side-length objective (`paperObjective_not_strictConcaveOn`) and the exact total perimeter
  variation (`perimRotation_sum_gt_two_mul`) under line rotation, plus the explicit counterexample
  to Remark 7 (``, `rem_circum_perim_counterexample`).
- `Papers/arxiv_2101_03061/CircumscribedStar.lean` — Star apexes $x_i$ (`starApex`), star hull
  $X = \operatorname{conv}\{x_1, \dots, x_n\}$ (`starHull`), containment $Q \subseteq X$
  (`IsCircumscribedAbout.hull_subset_starHull`), and upper bounds on diameter and perimeter.
- `Papers/arxiv_2101_03061/CircumscribedPerimeter.lean` — Sharp characterization showing every side
  of a maximum-perimeter circumscribed polygon contains exactly two vertices of $C$
  (`IsMaxPerimeterCircumscribed.two_vertices_on_side`), the vertex-count bound $m \le n$
  (`IsMaxPerimeterCircumscribed.vertex_count_le`), and Theorem 5 (``,
  `thm_circum_perim`).
- `Papers/arxiv_2101_03061/CircumscribedExistence.lean` — Side-deletion reduction to $m' \le n$
  sides (`exists_circumscribed_sides_contain_vertex`) and compactness attainment of both $P(C)$
  (`exists_isMaxPerimeterCircumscribed`) and maximum circumscribed diameter with $m \le n$
  (`exists_isMaxDiameterCircumscribed_le`).
- `Papers/arxiv_2101_03061/CircumscribedDiameter.lean` — Subsection 4.2 (``):
  universal star-apex characterization of diameter endpoints of $\operatorname{diam}(X)$
  (`forall_mem_starHull_eq_diam_mem_range_starApex`, `exists_starApex_dist_eq_diam_starHull`)
  and explicit realization by a circumscribed convex polygon whenever a maximizing pair is
  non-consecutive (`exists_circumscribed_diam_eq_diam_starHull_of_nonconsec`).
- `Papers/arxiv_2101_03061/CircumscribedCompleteness.lean` — Arbitrary side-count construction
  for circumscribed polygons (`exists_circumscribed_of_ge`, `arxiv_re_revised.tex:404`),
  triangular star-cap vertex containment (`IsCircumscribedAbout.vertex_mem_iUnion_starCap`), and
  star-cap convex-hull representation of maximum-diameter circumscribed polygons
  (`IsCircumscribedAbout.exists_starCap_points_eq_hull`,
  `exists_isMaxDiameterCircumscribed_eq_convexHull_starCap`, `arxiv_re_revised.tex:449`).

## Formalization Notes

This section records four mathematical discrepancies identified in the compiled LaTeX source
`arxiv_re_revised.tex` of `arXiv:2101.03061v3` (submitted
2021-01-08). Each item cites the exact compiled location, states a formal counterexample verified in
Lean 4 under standard Lean axioms and all standing assumptions of the paper, and notes the
repaired result proved in the formalization (where applicable). No downstream theorem depends on
Remark 7, so no paper results are omitted.

### 1. Vertex Count of a Minimum-Perimeter Inscribed Polygon (Section 3.1, line 249)

- **Compiled statement** (`arxiv_re_revised.tex:249`, `arXiv:2101.03061v3`):
  > *"Note that if $s(Q)$ contains exactly $k$ $U$s, then $Q$ has exactly $(n-k)$ vertices."*
- **Issue**: Each edge $p_i p_{i+1}$ of $C$ whose endpoints are both unused ($NN$) contributes one
  interior vertex of $Q$, whereas each used vertex $p_i$ ($U$) contributes one vertex of $Q$. By
  inclusion–exclusion on the cyclic sequence $s(Q)$, if $s(Q)$ has $k$ entries equal to $U$ and $a$
  consecutive pairs $UU$, then the number of $NN$ edges is $n - 2k + a$, so the vertex count $m$ of
  $Q$ satisfies $m = k + (n - 2k + a)$, i.e. $m + k = n + a$. Consequently, $m = n - k$ fails
  whenever $s(Q)$ contains two consecutive $U$s ($a > 0$), which occurs for minimum-perimeter
  inscribed polygons by Theorem 4 (``).
- **Formalized counterexample**: `Papers.arxiv_2101_03061.line249_vertex_count_counterexample`
  (`Papers/arxiv_2101_03061/PerimeterCombinatorics.lean`) constructs a strictly positively convex
  pentagon $C$ ($n = 5$) and a minimum-perimeter inscribed polygon $Q$ with cyclic sequence
  $s(Q) = NUUNU$ ($k = 3$, $a = 1$), for which $Q$ has $m = 3 \ne 2 = 5 - 3$ vertices.
  More generally, `IsMinPerimeterInscribed.card_vertices_gt_sub_used_of_consecUsed`
  (`Papers/arxiv_2101_03061/PerimeterUnfolding.lean`) proves $n - k < m$ whenever $s(Q)$ has a
  consecutive $UU$ pair.
- **Repaired identity**: `IsMinPerimeterInscribed.card_vertices_add_used_eq_add_consecUsed`
  (`Papers/arxiv_2101_03061/PerimeterUnfolding.lean`) proves the exact formula $m + k = n + a$ for
  every minimum-perimeter convex polygon $Q$ inscribed in a strictly positively convex $n$-gon $C$
  ($n \ge 5$).

### 2. Regular Midpoint Polygon Wording in Remark 5 (``, line 307)

- **Compiled statement** (`arxiv_re_revised.tex:307`, `arXiv:2101.03061v3`):
  > *"Let $C$ be a regular $n$-gon, and let $Q$ be the convex hull of the midpoints of the edges of
  > $C$. From Theorem~\ref{thm:perim_struct} and Remark~\ref{rem:alln} it follows that $Q$ is a
  > minimum area convex polygon inscribed in $C$."*
  (The subsequent proof in line 307 concludes $Q \in \mathcal{F}(C)$, i.e., minimum perimeter.)
- **Issue**: As a statement about area, the claim is false: the midpoint polygon of a regular
  $n$-gon ($n \ge 5$) is not minimum-area inscribed (for a regular $n$-gon, Theorem 1 shows every
  minimum-area inscribed polygon has vertices only at vertices of $C$ unless four consecutive
  vertices form a trapezoid, and dropping alternating vertices yields strictly smaller area).
- **Formalized counterexample**:
  `Papers.arxiv_2101_03061.midpointPolygon_regular_five_not_isMinAreaInscribed`
  (`Papers/arxiv_2101_03061/PerimeterRegular.lean`) proves for the unit regular pentagon
  $C = \mathrm{Polygon.regular}\;5\;0\;1\;0$ that its midpoint pentagon $Q$ is not minimum-area
  inscribed, since the inscribed triangle $\operatorname{conv}\{p_0, p_2, p_3\}$ has strictly
  smaller area.
- **Repaired result**: `midpointPolygon_regular_isMinPerimeterInscribed` and
  `midpointPolygon_regularOfBasis_isMinPerimeterInscribed`
  (`Papers/arxiv_2101_03061/PerimeterRegular.lean`) prove the intended conclusion $Q \in \mathcal{F}(C)$
  (minimum-perimeter inscribed) for every regular $n$-gon with $n \ge 5$.

### 3. Concavity Sign in the Proof of Theorem 5 (``, lines 434–438)

- **Compiled proof step** (`arxiv_re_revised.tex:435-436`, `arXiv:2101.03061v3`):
  > *"An elementary computation shows that $|q_i p_j| + |p_j q_{i+1}| = \frac{d_{i-1}}{\sin\beta_i}
  > + \frac{d_{i+1}}{\sin\beta_{i+1}}$. Now, let us change $Q$ by rotating $L_i$ around $p_j$. Then
  > the above expression can be regarded as a function $f(\beta_i)$, with
  > $\beta_{i+1} = \pi + \gamma_i - \beta_i$, and with the values of $d_{i-1}$, $d_{i+1}$ and
  > $\gamma_i$ fixed. By differentiating $f$, we obtain that it is a strictly concave function of
  > $\beta_i$, and its unique maximum is attained if
  > $0 = \frac{d_{i-1}\cos\beta_i}{\sin^2\beta_i} - \frac{d_{i+1}\cos\beta_{i+1}}{\sin^2\beta_{i+1}}
  > = |q_i p_j|\cot(\beta_i) - |q_{i+1} p_j|\cot(\beta_{i+1})$."*
- **Issue**: On $(0, \pi)$, $\frac{d^2}{d\beta^2}\bigl(\frac{1}{\sin\beta}\bigr) =
  \frac{1 + \cos^2\beta}{\sin^3\beta} > 0$, so $f(\beta_i)$ is **strictly convex** rather than
  strictly concave, and its critical point is a strict minimum rather than a maximum. Moreover,
  rotating $L_i$ around $p_j$ also changes the lengths of the two adjacent sides $q_{i-1}q_i$ and
  $q_{i+1}q_{i+2}$; the exact total perimeter contribution is
  $h_1 \cot(\beta_i / 2) + h_2 \cot(\beta_{i+1} / 2)$ (up to an additive constant), which is
  likewise strictly convex on $(0, \pi)$ since
  $\frac{d^2}{d\beta^2}\cot(\beta / 2) = \frac{\cos(\beta / 2)}{2\sin^3(\beta / 2)} > 0$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2101_03061.paperObjective_sum_gt_two_mul` and
    `Papers.arxiv_2101_03061.paperObjective_not_strictConcaveOn`
    (`Papers/arxiv_2101_03061/CircumscribedRotation.lean`) prove strict midpoint convexity of
    $f(\beta)$ and refute `StrictConcaveOn ℝ (Set.Ioo 0 Real.pi)` for $d_1 = d_2 = 1$, $\gamma = 0$.
  - `Papers.arxiv_2101_03061.perimRotation_sum_gt_two_mul`
    (`Papers/arxiv_2101_03061/CircumscribedRotation.lean`) proves strict midpoint convexity of the
    exact total perimeter contribution under rotation.
- **Sharp repaired characterization**: Because rotating a side containing a unique vertex $p_j$ of
  $C$ strictly increases the perimeter in at least one direction, no side of a maximum-perimeter
  circumscribed polygon can contain a unique vertex of $C$.
  `IsMaxPerimeterCircumscribed.two_vertices_on_side`
  (`Papers/arxiv_2101_03061/CircumscribedPerimeter.lean`) proves that every side of a
  maximum-perimeter convex polygon $Q$ circumscribed about $C$ contains **exactly two** vertices of
  $C$ (an entire edge of $C$). Consequently, Theorem 5 (`thm_circum_perim`) holds as stated,
  with its conditional identity (\ref{eq:circum_perim}) holding vacuously.

### 4. Non-Uniqueness of $q_{i+1}$ in Remark 7 (``, lines 443–445)

- **Compiled statement** (`arxiv_re_revised.tex:443-445`, `arXiv:2101.03061v3`):
  > *"Consider some point $q_i$ such that the line $L$ through $q_i p_j$ supports $C$. Then it can
  > be shown that $L$ contains at most one point $q_{i+1}$ satisfying the condition in
  > (\ref{eq:circum_perim}), and the coordinates of this point can be computed from the coordinates
  > of $q_i$ and the vertices of $C$ in $O(1)$ steps."*
- **Issue**: Without fixing the next sideline $L_{i+1}$ (or even among valid convex circumscribed
  polygons sharing $q_i$ and the supporting line $L$ through $q_i p_j$), the condition
  $|q_i p_j|\cot(\beta_i) = |q_{i+1} p_j|\cot(\beta_{i+1})$ does not uniquely determine $q_{i+1}$
  along $L$: changing the angle $\beta_{i+1}$ of the next supporting side through $q_{i+1}$ allows
  distinct points $q_{i+1}$ on $L$ to satisfy the same product $|q_{i+1} p_j|\cot(\beta_{i+1})$.
- **Formalized counterexample**: `Papers.arxiv_2101_03061.rem_circum_perim_counterexample`
  (`Papers/arxiv_2101_03061/CircumscribedRotation.lean`) constructs the strictly positively convex
  pentagon $C$ with vertices $(3,0), (1,3), (-2,2), (-2,-2), (1,-3)$ (satisfying the standing
  consecutive-angle-sum hypothesis `HasConsecAngleSumGtPi C`) together with two strictly positively
  convex circumscribed quadrilaterals
  $Q_1 = \bigl((3,-1), (3,1), (-2,6), (-2,-6)\bigr)$ and
  $Q_2 = \bigl((3,-1), (3,2), (-2,9/2), (-2,-6)\bigr)$.
  Both share $q_0 = (3,-1)$ and the supporting line $x = 3$ through the unique contact vertex
  $p_0 = (3,0)$ on side $0$, have distinct next vertices $Q_1(1) = (3,1) \ne (3,2) = Q_2(1)$ on
  $x = 3$, and satisfy $|q_0 p_0|\cot(\beta_0) = |q_1 p_0|\cot(\beta_1)$.
- **Dependence of subsequent results**: None (no subsequent theorem, lemma, proposition, or
  corollary in the paper depends on Remark 7, so all downstream results—including
  Subsection 4.2—are formalized unconditionally).

## Source & Attribution

- **Title**: *Extremal convex polygons inscribed in a given convex polygon*
- **Author(s)**: Csenge Lili Ködmön, Zsolt Lángi
- **Copyright**: Copyright © 2021 Csenge Lili Ködmön, Zsolt Lángi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03061 (`arXiv:2101.03061v3`); arXiv math.MG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
