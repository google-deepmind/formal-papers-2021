# On Lower Estimations of Square-Linear Ratio for Plane Peano Curves (`arXiv:2103.02478v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On lower estimations of square-linear ratio for plane Peano curves* by
Evgeny Shchepin and Evgeny Mychka (`arXiv:2103.02478`, `arXiv:2103.02478v1`).

All definitions, lemmas, theorems, and companion Sierpiński–Knopp sharpness constructions are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero custom axioms and zero external megatheorems.

## Source & Attribution

- **Title**: *On lower estimations of square-linear ratio for plane Peano curves*
- **Author(s)**: Evgeny Shchepin, Evgeny Mychka
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.02478 (`arXiv:2103.02478`, formalized version `arXiv:2103.02478v1`); arXiv math.MG (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a continuous curve $f \colon [0, 1] \to \mathbb{R}^2$ mapping the unit interval onto the unit
square $[0, 1]^2$, the **square-linear ratio** (SLR) is defined by

$$\kappa(f) = \sup_{0 \le t_1 < t_2 \le 1} \frac{\|f(t_2) - f(t_1)\|^2}{t_2 - t_1},$$

modeled on the Euclidean plane `Plane := EuclideanSpace ℝ (Fin 2)` with extended-nonnegative-real
codomain `ℝ≥0∞` (`squareLinearRatio`). This formalization covers the entire compiled source paper
(Lemmas 1–4, Theorems 1–2, and the geometric configurations in Figures 1–3):

1. **Chain inequality and diameter-disk containment** (`Preliminaries.lean`):
   - **Lemma 1**: Along any strictly increasing partition $t_0 < t_1 < \dots < t_n$, the total
     squared chord sum divided by $t_n - t_0$ is bounded above by the maximum link SLR
     (`sum_norm_sq_div_le_max_link`), with equality if and only if all link SLRs coincide
     (`sum_norm_sq_div_eq_max_link_iff`). Both results hold without requiring continuity of $f$.
   - **Lemma 2**: When the maximum SLR on $[a, b]$ is attained at the endpoints $(a, b)$, the image
     $f([a, b])$ lies in the closed Euclidean disk with diameter $[f(a), f(b)]$
     (`image_Icc_subset_closedBall_of_max_endpoints`), and every interior parameter $t \in (a, b)$
     mapped onto the boundary circle splits $[a, b]$ into two subintervals each attaining the same
     maximum SLR (`eq_endpoint_slr_of_mem_sphere`).
   - **Lemma 3** (Figure 1): For any continuous surjection from $[a, b]$ onto a centrally symmetric
     convex planar body $C$ with nonempty interior, there exists a boundary point $x \in \partial C$
     whose preimage convex hull intersects the preimage of $-x$
     (`exists_frontier_antipode_mem_convexHull_preimage`), yielding antipodal points $E, F$ on
     $\partial([0, 1]^2)$ with $E_f < F_f < E^f$ (`exists_unitSquare_antipode_between_moments`).

2. **Vertex circulation and opposite-sides strict lower bound $> 4$** (`Circulate.lean`):
   - **Lemma 4**: If an unclosed continuous surjection $f \colon [0, 1] \to [0, 1]^2$ visits the
     four vertices in first-passage order $A_f < B_f < C_f < D_f$ with $\kappa(f) \le 4$, then
     consecutive vertices have unit Euclidean distance $|AB| = |BC| = |CD| = |AD| = 1$
     (`circulate_adj_sides`), the passage intervals satisfy
     $A^f < B_f \le B^f < C_f \le C^f < D_f$ (`circulate_moments_lt`, see Formalization Notes
     below), and there is an interior point $E$ on side $AD$ with $E_f < B_f$ and $C^f < E^f$
     (`circulate_exists_sideAD_point`, `circulate`). An analogous unconditional version holds for
     arbitrary (closed or unclosed) Peano curves with $\kappa(f) < 4$ (`circulate_of_lt_four`,
     `exists_standard_peano_reduction`).
   - **Theorem 1** (Figure 2): Every continuous surjection $f \colon [0, 1] \to [0, 1]^2$ carrying
     $0$ and $1$ to opposite sides of $[0, 1]^2$ satisfies $\kappa(f) > 4$
     (`four_lt_squareLinearRatio_of_areOppositeSides` and
     `exists_gt_four_pair_of_areOppositeSides`).

3. **Unconditional lower bound $> 3\frac{5}{8} = \frac{29}{8}$** (`MainBound.lean`):
   - **Theorem 2** (Figure 3): Every continuous surjection $f \colon [0, 1] \to [0, 1]^2$ admits
     $x, y \in [0, 1]$ such that $\|f(x) - f(y)\|^2 > \frac{29}{8} |x - y|$
     (`twenty_nine_eighths_lt_squareLinearRatio`, `exists_gt_three_five_eighths_pair`, and
     `exists_gt_three_five_eighths_unitInterval`).

4. **Sierpiński–Knopp curve and sharpness witnesses** (`SierpinskiKnopp.lean`, `Examples.lean`):
   - Constructs the continuous Sierpiński–Knopp curve on the right isosceles triangle of unit area
     (`sierpinskiKnoppTriangle`) and the $1$-periodic closed unit-square Peano loop
     (`sierpinskiKnoppSquareLoop`, together with its $15/16$-shift `sierpinskiKnoppShiftedLoop`
     starting and ending at $(1/2, 0)$), proving $\kappa = 4$
     (`squareLinearRatio_sierpinskiKnoppSquareLoop`,
     `squareLinearRatio_sierpinskiKnoppShiftedLoop`), unique single-point vertex moments
     $B_f = B^f = 5/16$ and $C_f = C^f = 9/16$ on the closed shifted curve, and concrete
     opposite-sides Peano witnesses (`oppositeSidesPeanoCurve`,
     `exists_peano_curve_areOppositeSides`).

## Formalization Notes

- **Lemma 4, part (2) (intra-vertex passage-moment inequalities)**: The source preprint
  (`arXiv:2103.02478v1`) prints strict inequalities throughout part (2) of Lemma 4,
  $A^f < B_f < B^f < C_f < C^f < D_f$. Whenever a vertex $V$ is visited only once by $f$, its
  first and last passage moments coincide ($V_f = V^f$), consistent with the general relation
  $V_f \le V^f$ stated immediately before Lemma 4 and with the proof of Lemma 4(2), which
  establishes the three inter-vertex strict inequalities $A^f < B_f$, $B^f < C_f$, and
  $C^f < D_f$. Accordingly, `circulate` and `circulate_moments_lt` formalize the exact chain
  $A^f < B_f \le B^f < C_f \le C^f < D_f$.
- **Theorem 2 (closed-curve and equality-case details)**: The Lean proof in `MainBound.lean`
  handles closed Peano curves directly via `circulate_of_lt_four` and explicitly rules out the
  $\frac{29}{8}$ equality configurations in subcases 2a and 2c via the diameter-disk containment of
  Lemma 2 (`refute_equality_2a`, `refute_equality_2c`).

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2103_02478/Preliminaries.lean` | Euclidean plane and unit square geometry, `pairSquareLinearRatio` and `squareLinearRatio`, passage moments, Lemma 1, Lemma 2, and Lemma 3 (Figure 1). |
| `Papers/arxiv_2103_02478/SierpinskiKnopp.lean` | Self-similar Sierpiński–Knopp triangle curve and $1$-periodic / shifted unit-square Peano curves with global pairwise SLR bound $\le 4$. |
| `Papers/arxiv_2103_02478/Examples.lean` | Exact evaluation $\kappa = 4$ on the Sierpiński–Knopp loops, corner passage-moment computations, and opposite-sides Peano curve witness. |
| `Papers/arxiv_2103_02478/Circulate.lean` | Dihedral $D_4$ normalization, Lemma 4, and Theorem 1 (Figure 2). |
| `Papers/arxiv_2103_02478/MainBound.lean` | Main unconditional lower bound $\kappa(f) > \frac{29}{8} = 3\frac{5}{8}$ (Theorem 2, Figure 3). |
| `Papers/arxiv_2103_02478.lean` | Top-level paper umbrella re-exporting all submodules. |
