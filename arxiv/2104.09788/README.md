# Formalization of *$\pi$ and Arc-Length* (`arXiv:2104.09788v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Joseph Amal Nathan's paper
*"$\pi$ and Arc-Length"* (`arXiv:2104.09788v1`, compiled LaTeX source
`pi-rnl-rev_3.tex`). All definitions, intermediate lemmas,
propositions, theorems, corollaries, and counterexamples are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms,
isolated inside `namespace Papers.arxiv_2104_09788`.

## Formalization Notes

The notes below record four minor statement discrepancies identified while formalizing the compiled
LaTeX manuscript `pi-rnl-rev_3.tex` (`arXiv:2104.09788v1`, Joseph
Amal Nathan, *"$\pi$ and Arc-Length"*). Each discrepancy is accompanied by a compiling,
`sorry`-free counterexample in `Papers/arxiv_2104_09788/Counterexamples.lean` and a strengthened
formulation in the main modules.

---

### 1. Missing Sector-Count Factor $2^n k$ in Eq. (8)

- **Source location**: `pi-rnl-rev_3.tex`, line 82
  (Eq. (8)).
- **Source statement**: For the $n$-th stage regular $2^n k$-gons inscribed in and circumscribing a
  circle of radius $r$, Eq. (8) states
  $$A_n^L + \delta_n^L = \mathcal{A} = A_n^U - \delta_n^U \quad \text{and} \quad
    \delta_n^L, \delta_n^U \le \frac{1}{2}(a_n + b_n) L_n.$$
- **Note**: Each of the $2^n k$ sectors has area deficit bounded by $\frac{1}{2}(a_n + b_n)
  L_n$ (equivalently, $\delta_n^L, \delta_n^U \le 2^n k \cdot \frac{1}{2}(a_n + b_n) L_n =
  \frac{1}{2}(a_n + b_n) P_n^L$). Without the sector-count factor $2^n k$, the right-hand side
  omits the number of sectors.
- **Counterexample (`erratum_eq_A_missing_sector_factor`)**: For $k = 4$, $r = 1$, and $n = 0$
  (inscribed and circumscribed squares of a unit circle), $A_0^U = 4$, $\mathcal{A} = \pi$,
  $L_0 = \sqrt{2}$, $a_0 = \sqrt{2} - 1$, and $b_0 = 1 - \sqrt{2}/2$, giving
  $$\delta_0^U = A_0^U - \mathcal{A} = 4 - \pi > 0.85 > 0.5 = \frac{1}{2}(a_0 + b_0) L_0.$$
- **Resolution in formalization**: `area_sandwich_bounds` and `tendsto_areas_and_nested_unique`
  in `Papers/arxiv_2104_09788/ArchimedesPolygons.lean` bound the total area gap $A_n^U - A_n^L$
  using the full perimeters $P_n^L = 2^n k L_n$ and $P_n^U = 2^n k U_n$.

---

### 2. Stage-Index Shift in Inscribed Polygon Area $A_n^L$

- **Source location**: `pi-rnl-rev_3.tex`, lines 73 and 84 (proofs of Lemma 1 and Theorem 1).
- **Source statement**: Line 73 writes that the area of the $n$-th stage inscribed polygon is
  $A_{n-1}^L = 2^n k r L_{n-1} / 4 = r P_{n-1}^L / 2$, and line 84 writes
  $A_n^L / r^2 = P_n^L / (2r)$.
- **Note**: Because the apothem of the stage-$n$ inscribed regular $2^n k$-gon is $r - b_n =
  r \cos(\pi / (2^n k))$, its true Euclidean area is
  $$A_n^L = \frac{1}{2}(r - b_n) P_n^L = 2^n k r^2 \sin\!\left(\frac{\pi}{2^n k}\right)
    \cos\!\left(\frac{\pi}{2^n k}\right).$$
  The expression $2^n k r L_{n-1} / 4 = r P_{n-1}^L / 2$ equals the stage-$n$ inscribed area
  $A_n^L$ rather than $A_{n-1}^L$ (equivalently $A_{n+1}^L = r P_n^L / 2$), and
  $A_n^L / r^2 = (1 - b_n / r) P_n^L / (2r) < P_n^L / (2r)$ while $A_{n+1}^L / r^2 = P_n^L / (2r)$.
- **Counterexample (`erratum_inscribedArea_stage_index`)**: For $k = 4$, $r = 1$, and $n = 0$
  (the inscribed square of a unit circle), $A_0^L = 2$, whereas
  $r P_0^L / 2 = 2\sqrt{2} = A_1^L$ (the inscribed regular octagon).
- **Resolution in formalization**: `inscribedArea` in `Papers/arxiv_2104_09788/ArchimedesPolygons.lean`
  is defined as the true stage-$n$ inscribed area $(r - b_n) P_n^L / 2$, `inscribedArea_succ_eq`
  proves $A_{n+1}^L = r P_n^L / 2$, `inscribedPerimeter_and_area_strictMono` proves strict
  monotonicity of $\{A_n^L\}$, `area_sandwich_bounds` proves $A_n^L < \mathcal{A} < A_n^U$ and the two
  area deficit bounds $\mathcal{A} - A_n^L, A_n^U - \mathcal{A} \le \frac{1}{2}(a_n + b_n) P_n^L$,
  and `circleArea_div_radius_sq_eq` derives
  $\mathcal{A}/r^2 = \mathrm{LUB}(\{P_n^L / (2r)\}) = \mathrm{GLB}(\{P_n^U / (2r)\}) = \pi$ from
  $A_{n+1}^L / r^2 = P_n^L / (2r)$ and $A_n^L \to \mathcal{A}$.

---

### 3. Non-Strict Inequalities on Affine Cavex Segments

- **Source location**: `pi-rnl-rev_3.tex`, lines 122–126
  (Lemma 2), lines 148–152 (Corollary 2), and lines 159–164 (Corollary 4).
- **Source statement**: Defines a "cavex segment" as a smooth section of $f(x)$ on $[c, d]$ that is
  either convex or concave, and states strict inequalities $S(\Omega) < T(\Omega)$,
  $S(\Omega_{n-1}) < S(\Omega_n)$, $T(\Omega_{n-1}) > T(\Omega_n)$,
  $S(\Omega_n) < \mathcal{L} < T(\Omega_n)$, and strict chord inequalities without
  excluding affine functions (whereas the proof of Theorem 2 at line 145 explicitly notes that on
  a straight-line segment $S(\Omega_n) = T(\Omega_n) = \mathcal{L}$).
- **Note**: In standard real analysis (`ConvexOn` / `ConcaveOn`), affine functions are both
  convex and concave, and on any cavex segment containing an affine subinterval the secant and
  tangent measures coincide with the arc-length.
- **Counterexample (`erratum_affine_cavex_non_strict`)**: On the affine cavex segment $f(x) = 0$
  on $[0, 1]$, every partition $\Omega$ satisfies $S(\Omega) = T(\Omega) = \mathcal{L} = 1$.
- **Resolution in formalization**: Both non-strict theorems for general cavex segments
  (`IsCavexOn`) and strict theorems for strictly convex or strictly concave segments
  (`IsStrictCavexOn`) are proved in
  `Papers/arxiv_2104_09788/CavexMeasures.lean`, `PartitionRefinement.lean`,
  `ArcLengthRectification.lean`, and `ArcLengthApplications.lean`. (Corollary 5 already holds
  strictly for distinct non-intersecting curves without requiring strict convexity/concavity, as
  proved in `concave_inner_curve_strictly_shorter` and `convex_inner_curve_strictly_shorter`.)

---

### 4. Mesh-Convergence Hypothesis $\mathrm{mesh}(\Omega_n) \to 0$ in Theorem 2

- **Source location**: `pi-rnl-rev_3.tex`, lines 141–146
  (Theorem 2).
- **Source statement**: Assumes an infinite strictly nested chain of partitions
  $\Omega_1 \subset \Omega_2 \subset \cdots \subset \Omega_n \subset \cdots$ of $[a, b]$ and
  concludes in the proof (line 145) that as $n \to \infty$, $x_{j-1} \to x_j$, so
  $\lim_{n \to \infty} S(\Omega_n) = \lim_{n \to \infty} T(\Omega_n) = \mathcal{L}$.
- **Note**: Strict refinement $\Omega_1 \subset \Omega_2 \subset \cdots$ alone does not
  imply $\mathrm{mesh}(\Omega_n) = \max_j (x_{n,j} - x_{n,j-1}) \to 0$; if refinements only occur
  inside a proper subinterval, the subinterval widths outside that region remain bounded away from
  zero and $\lim_{n \to \infty} S(\Omega_n) < \mathcal{L}$.
- **Counterexample (`erratum_theorem2_requires_mesh_zero`)**: On the strictly convex segment
  $f(x) = x^2$ on $[0, 1]$, the strictly nested partition sequence
  $\Omega_n = \{0 < 2^{-(n+1)} < 2^{-n} < \dots < 1/2 < 1\}$ refines strictly at every step
  ($\Omega_n \subsetneq \Omega_{n+1}$) while keeping $\mathrm{mesh}(\Omega_n) = 1/2$, and
  $\lim_{n \to \infty} S(\Omega_n) < \mathcal{L}(x^2; [0, 1])$.
- **Resolution in formalization**: `cavex_tendsto_measures_of_mesh_zero` in
  `Papers/arxiv_2104_09788/ArcLengthRectification.lean` proves $\lim_{n \to \infty} S(\Omega_n) =
  \lim_{n \to \infty} T(\Omega_n) = \mathcal{L}$ for every sequence of partitions with
  $\mathrm{mesh}(\Omega_n) \to 0$, and `cavex_arcLength_eq_sSup_sInf` establishes
  $\sup_\Omega S(\Omega) = \inf_\Omega T(\Omega) = \mathcal{L}$ over all partitions $\Omega$ of
  $[c, d]$.

## Source & Attribution

- **Title**: *$\pi$ and Arc-Length*
- **Author(s)**: Joseph Amal Nathan
- **Copyright**: Copyright © 2021 Joseph Amal Nathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.09788 (`arXiv:2104.09788v1`); Mathematics Newsletter, Vol.31 #1, March-June (2020) 26-30
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

The formalization faithfully reproduces the paper's Euclidean and real-analytic arguments on
canonical Mathlib carriers (`EuclideanSpace ℝ (Fin 2)` for the Euclidean plane,
`WithLp 1 (ℝ × ℝ)` for the Taxicab plane, `eVariationOn` / `BoundedVariationOn` for arc-length
and rectifiability, `ConvexOn` / `ConcaveOn` / `StrictConvexOn` / `StrictConcaveOn` for cavex
segments, and `MeasureTheory.volume` of `Metric.closedBall` in `EuclideanSpace ℝ (Fin 2)` for
disk area):

1. **Archimedes' Inscribed and Circumscribed Polygons (`Papers/arxiv_2104_09788/ArchimedesPolygons.lean`)**:
   - Models the $n$-th stage regular $2^n k$-gons ($k \ge 3$) inscribed in and circumscribing a
     circle of radius $r > 0$, proving the similarity scaling $L_0 \propto r$, the Pythagorean
     identities Eqs. (1)–(5), the stage recurrences Eqs. (6)–(7),
     and the cubic equation $L_n[L_n^2 - (4 - k_n^2)r^2] = 0$.
   - **Lemma 1**: `circumscribedSide_strictAnti`, `inscribedSide_strictAnti`,
     `tangentHeight_strictAnti`, `apothemDeficit_strictAnti`, `tendsto_stages_zero`,
     `inscribedPerimeter_and_area_strictMono`, `circumscribedPerimeter_and_area_strictAnti`, and
     `perimeter_ratios_indep_radius`.
   - **Theorem 1 & Corollary 1**: `area_sandwich_bounds`,
     `tendsto_areas_and_nested_unique`, `circleArea_div_radius_sq_eq`, and `circle_area_formula`
     ($\mathcal{A} = \pi r^2$).

2. **Curve Metrics, Rectifiability, and Cavex Measures (`Papers/arxiv_2104_09788/CavexMeasures.lean`)**:
   - **Definitions 1–6**: `IsSmoothGraphCurve` (Definition 1), `graphArcLength` via `eVariationOn`
     (Definition 2), `IsRectifiableGraph` via `BoundedVariationOn` and equivalence with uniform
     partition bounds `isRectifiableGraph_iff_exists_bound` (Definitions 3–4), Euclidean graph curve
     `graphCurve` on `EuclideanSpace ℝ (Fin 2)` (Definition 5), and Taxicab graph curve
     `taxicabGraphCurve` on `WithLp 1 (ℝ × ℝ)` (Definition 6).
   - **Taxicab Metric Invariance (`Fig-2.pdf`)**: `taxicabPolygonalLength_eq_of_monotoneOn` proves
     that for any monotone function $g$ on $[a, b]$, the Taxicab polygonal length equals
     $|b - a| + |g(b) - g(a)|$ independently of the partition.
   - **Lemma 2 (first assertion)**: defines `secantMeasure` $S(\Omega)$ and
     `tangentMeasure` $T(\Omega)$ via the tangent intersection coordinates `(X_j, Y_j)` and proves
     `secantMeasure_le_tangentMeasure` ($S(\Omega) \le T(\Omega)$) and
     `secantMeasure_lt_tangentMeasure` ($S(\Omega) < T(\Omega)$ when strictly cavex).

3. **Single-Point Refinements and Monotonicity (`Papers/arxiv_2104_09788/PartitionRefinement.lean`)**:
   - **Lemma 2 (second assertion)**: defines the single-point refinement
     `insertPoint` ($\Omega_k + p$), proves triangle-inequality monotonicity at the refinement point
     (`insertPoint_measures`, `insertPoint_measures_strict`), and deduces
     `measures_mono_of_refines` and `measures_strictMono_of_strictRefines` along arbitrary
     refinements $\Omega_1 \subseteq \Omega_2$.

4. **Straight-Line Limit and Rectification of Cavex Segments (`Papers/arxiv_2104_09788/ArcLengthRectification.lean`)**:
   - **Lemma 3 (`Fig-4.pdf`)**: `strictMono_angles_of_strictCavex` and
     `tendsto_secantSlope_and_tangentSlope_of_cavex` establish the strict monotonicity of secant
     and tangent inclination angles and their convergence to the tangent slope as points approach
     each other.
   - **Theorem 2**: `cavex_tendsto_measures_of_mesh_zero` and
     `cavex_arcLength_eq_sSup_sInf` prove that every cavex segment is rectifiable and
     $\sup_\Omega S(\Omega) = \inf_\Omega T(\Omega) = \mathcal{L}$.
   - **Corollaries 2–4**: `cavex_rectifiable_and_strict_sandwich` (Corollary 2),
     `cavex_arcLength_eq_sSup_secantMeasure` (Corollary 3), `chord_le_cavex_arcLength`
     and `chord_lt_strictCavex_arcLength` (Corollary 4), plus `limit_sin_div_x_eq_one`
     ($\lim_{x \to 0} \sin x / x = 1$).

5. **Arc-Length Integral, Nested Curves, and Circle Circumference (`Papers/arxiv_2104_09788/ArcLengthApplications.lean`)**:
   - **Corollary 5 (`Fig-5.pdf`)**: `concave_inner_curve_shorter`,
     `concave_inner_curve_strictly_shorter`, `convex_inner_curve_shorter`, and
     `convex_inner_curve_strictly_shorter` prove that an inner concave/convex curve between two
     common endpoints is shorter than an outer one.
   - **Corollary 6 (Eqs. (10)–(11))**: `tendsto_mvt_riemann_sum_arcLength` and
     `cavex_arcLength_integral_eq` prove convergence of Mean-Value-Theorem Riemann sums to
     $\int_c^d \sqrt{1 + [f'(x)]^2}\,dx = \mathcal{L}$.
   - **Corollary 7**: `quarterCircle_arcLength_eq`, `circle_circumference_formula`,
     and `circle_circumference_eq_sSup_sInf_perimeters` establish $\mathcal{C} = 2\pi r$ and its
     characterization as $\sup_n P_n^L = \inf_n P_n^U$.
   - **Corollary 8**: `area_ratio_eq_circumference_ratio_eq_pi` and
     `area_ratio_const_iff_circumference_ratio_const` establish $\pi = \mathcal{A}/r^2 =
     \mathcal{C}/(2r)$ and the equivalence of the two classical definitions of $\pi$.

6. **Formalization Notes and Counterexamples (`Papers/arxiv_2104_09788/Counterexamples.lean` & `## Formalization Notes`)**:
   - Documents four minor statement omissions/discrepancies in the compiled LaTeX source
     (`arXiv:2104.09788v1`) together with compiling Lean 4 counterexamples
     (`erratum_eq_A_missing_sector_factor`, `erratum_inscribedArea_stage_index`,
     `erratum_affine_cavex_non_strict`, `erratum_theorem2_requires_mesh_zero`) and strengthened
     statements.
