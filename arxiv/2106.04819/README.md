# Contextual Recommendations and Low-Regret Cutting-Plane Algorithms (`arXiv:2106.04819v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Contextual Recommendations and Low-Regret Cutting-Plane Algorithms*
- **Author(s)**: Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider
- **Copyright**: Copyright © 2021 Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04819 (`arXiv:2106.04819v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the compiled mathematical content of Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, and Jon Schneider, *Contextual Recommendations and Low-Regret Cutting-Plane Algorithms* (`arXiv:2106.04819v1`, compiled TeX tree rooted at `main.tex` through `\end{document}`, excluding the uncompiled orphan draft `contextual-recomendation.tex`). All definitions, reductions, cutting-plane algorithms, curvature-path discretization bounds, list contextual recommendation bounds, local contextual recommendation reductions/lower bounds, and discrepancy counterexamples are formalized on `EuclideanSpace ℝ (Fin d)` using canonical convex-geometry, Haar-measure, and Steiner curvature-path primitives from `Mathlib`, `TauCeti`, and `PaperLib`.

Four minor statement/proof-step discrepancies encountered in `arXiv:2106.04819v1` were repaired cleanly in the main formalization and verified with explicit counterexamples under standard Lean axioms in `Papers.arxiv_2106_04819.ErrataCounterexamples` (documented under `## Formalization Notes` below); all theorems in the paper hold and are proved unconditionally in their repaired forms.

## Formalization Notes

All statements in *Contextual Recommendations and Low-Regret Cutting-Plane Algorithms* (`arXiv:2106.04819v1`) hold after minor repairs to four local statement/proof details listed below. Each item cites the compiled LaTeX source line, records a concrete machine-checked counterexample under standard Lean axioms in `Papers/arxiv_2106_04819/ErrataCounterexamples.lean` (alongside the joint standing-hypothesis non-vacuity witness `Papers.arxiv_2106_04819.standing_hypotheses_nonempty`), and notes how the formalization restores the intended mathematical argument without weakening any downstream result.

1. **Domain of the John-ellipsoid center `q` (`model.tex:71-73`, `thm:john`, `arXiv:2106.04819v1`)**:
   - **Compiled source claim**: `thm:john` states: *"Given $K \in \Conv_d$, there is a point $q \in K$ and an invertible linear transformation $A : \R^d \to \R^d$ such that $q + \B \subseteq A(K) \subseteq q + d\B$."* On `model.tex:75`, the John ellipsoid is correspondingly written as $E = A^{-1}(q + \B)$.
   - **Discrepancy**: In the transformed coordinates $A(K)$, $q$ is the center of the unit ball $q + \B \subseteq A(K)$, so $A^{-1}(q) \in K$ (rather than $q \in K$ itself). When $K$ is translated away from the origin and $A$ rescales it to unit radius, $q$ need not belong to $K$.
   - **Counterexample (`Papers.arxiv_2106_04819.thm_john_literal_false`)**: For the `1`-dimensional convex body $K = \{x \in \R^1 \mid x_0 \in [10, 14]\}$, any linear bijection $A(x) = a x$ sandwiching $A(K)$ between $q + [-1, 1]$ and $q + [-1, 1]$ forces $|a| = 1/2$ and $q = 12a \in \{-6, 6\} \notin [10, 14]$.
   - **Repair**: Replaced `q ∈ K` with `A.symm q ∈ K` in `Papers.arxiv_2106_04819.johns_theorem` (`CuttingPlaneGeometry.lean`).

2. **Reversed inequality direction in proof of `lem:volume-reduction` (`cutting_planes.tex:106-107`, `arXiv:2106.04819v1`)**:
   - **Compiled source claim**: In the proof of `lem:volume-reduction`, the source observes $K^+ + r\B \subseteq (K + r\B) \cap H^+(b + r)$ and then writes $\Vol(K^+ + r\B) \geq \Vol(K + r\B) - \Vol((K + r\B) \cap H^-(b + r))$.
   - **Discrepancy**: From the set inclusion $K^+ + r\B \subseteq (K + r\B) \cap H^+(b + r)$, the volume inequality goes in the opposite direction ($\leq$), which is the direction actually needed on `cutting_planes.tex:108` to upper-bound $\Vol(K^+ + r\B)$ via Approximate Grünbaum (`thm:approx_grunbaum`).
   - **Counterexample (`Papers.arxiv_2106_04819.volume_reduction_reverse_ineq_literal_false`)**: For $d = 2$, $K = \B^2$, $u = e_0$, $b = 0$, and $r = 1/64$, every hypothesis of `lem:volume-reduction` holds, yet $K^+ + r\B$ misses a nonempty open ball around $(-1/128, 649/640)$ contained inside $(K + r\B) \setminus H^-(r)$, so $\Vol(K^+ + r\B) < \Vol(K + r\B) - \Vol((K + r\B) \cap H^-(r))$.
   - **Repair**: Formalized the sound $\leq$ direction in `Convex.volumeReal_inter_halfspace_add_closedBall_le` (`PaperLib/Geometry/Convex/ApproximateGrunbaum.lean`) and `Papers.arxiv_2106_04819.near_centroid_volume_reduction` (`ShiftedCentroidRegret.lean`).

3. **Omitted logarithm in dyadic scale index (`list-contextual-selection.tex:157, 170`, `thm:low-regret-list`, `arXiv:2106.04819v1`)**:
   - **Compiled source claim**: The proof of `thm:low-regret-list` sets $j = -\lceil \width(K, v_i) / (100 d) \rceil$ (omitting a base-2 logarithm $\lg$) and then asserts $2^{-j} \leq \width(K, v_i) / (50 d)$ (together with $j \geq 0$ on `list-contextual-selection.tex:132`).
   - **Discrepancy**: Without $\lg$, whenever $0 < \width(K, v_i) / (100 d) \leq 1$, $-\lceil \width(K, v_i) / (100 d) \rceil = -1$, giving $j = -1 < 0$ and $2^{-j} = 2 > \width(K, v_i) / (50 d)$ whenever $\width(K, v_i) < 100 d$.
   - **Counterexample (`Papers.arxiv_2106_04819.list_curvature_index_literal_false`)**: For $d = 1$, $K = \B^1$, and $v = e_0$, $\width(K, v) = 2$ and $-\lceil 2 / 100 \rceil = -1 < 0$ with $2^1 = 2 > 2 / 50$.
   - **Repair**: Selected the nonnegative natural bucket index $j \in \mathbb{N}$ via the logarithmic dyadic condition $(1/2)^{j+1} \leq \width(K_t, v_i) / (50 d) < (1/2)^j$ in `Papers.arxiv_2106_04819.list_contextual_rec_regret_sq`, `list_contextual_rec_regret`, and `list_contextual_rec_regret_log` (`ListContextual.lean`).

4. **Intermediate inequality in proof of `thm:reduction-local` (`contextual-search-not-worse.tex:61-64`, `arXiv:2106.04819v1`)**:
   - **Compiled source claim**: In the proof of `thm:reduction-local`, the source writes $\langle x_t^{\mathrm{loc}} - x_t, w^* - p_t \rangle \geq \max_{x \in L_t} \langle x - x_t, w^* - p_t \rangle$.
   - **Discrepancy**: The local feedback $x_t^{\mathrm{loc}}$ is only guaranteed to maximize $\langle \cdot, w^* \rangle$ rather than $\langle \cdot, w^* - p_t \rangle$ over $L_t$. While the next displayed lower bound $\langle x_t^{\mathrm{loc}} - x_t, w^* - p_t \rangle \geq \max_{x' \in L'_t} [\langle x' - x_t, w^* \rangle]_+$ holds (because $x_t \in \arg\max_{x \in \mathcal{X}_t} \langle x, p_t \rangle$ implies $\langle x_t - x_t^{\mathrm{loc}}, p_t \rangle \geq 0$, matching line 73 of `contextual-search-not-worse.tex`), the intermediate inequality on line 62 with $w^* - p_t$ on the right-hand side can fail.
   - **Counterexample (`Papers.arxiv_2106_04819.local_feedback_diff_ineq_literal_false`)**: For $d = 1$, $w^* = (1/2)e_0$, $p = e_0$, $\mathcal{X} = L = \{-e_0, (1/2)e_0\}$, $x = x^{\mathrm{loc}} = (1/2)e_0$, and $x' = -e_0 \in L$, we have $\langle x^{\mathrm{loc}} - x, w^* - p \rangle = 0 < 3/4 = \langle x' - x, w^* - p \rangle$.
   - **Repair**: Bypassed the intermediate step and proved the downstream round inequality directly via $\langle x_t - x_t^{\mathrm{loc}}, p_t \rangle \geq 0$ in `Papers.arxiv_2106_04819.local_reduction_round_ineq` (`LocalContextualTrajectories.lean`).

## Module Structure

- `Papers/arxiv_2106_04819.lean`: Top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2106_04819/Defs.lean`: Core definitions (`unitBall`, `unitSphere`, `halfspaceCut`, `bestResponseSet`, `knowledgeSetSeq`, `IsValidStrongOracle`, `weakOracleResponse`, `cuttingPlaneRegret`, `contextualRecRegret`, `responseRegion`, `listRoundLoss`, `listRecRegret`, `IsValidLocalFeedback`, `localRecRegret`, `expectedLocalRecRegret`) and response-region partition properties (`model.tex`).
- `Papers/arxiv_2106_04819/Reduction.lean`: Deterministic and randomized reductions from contextual recommendation to adaptive strong cutting-plane algorithms (`reduction.tex`, `intro.tex`).
- `Papers/arxiv_2106_04819/CuttingPlaneGeometry.lean`: Approximate Grünbaum bound, John's ellipsoid theorem (`A.symm q ∈ K`), cone cross-section volume bound, John-ellipsoid halfspace volume ratio, and subspace John center construction (`model.tex`, `cutting_planes.tex`).
- `Papers/arxiv_2106_04819/JohnEllipsoidRegret.lean`: `exp(O(d log d))` cutting-plane algorithm querying the John ellipsoid center and its contextual recommendation instantiation (`cutting_planes.tex`, `intro.tex`).
- `Papers/arxiv_2106_04819/ShiftedCentroidRegret.lean`: Near-centroid Minkowski ball contraction lemma, `O(d log T)` shifted-centroid cutting-plane algorithm, and its contextual recommendation instantiation (`cutting_planes.tex`, `intro.tex`).
- `Papers/arxiv_2106_04819/WeakCuttingPlane.lean`: Curvature-path John variation bound, finite directional discretization, and `O(d^5 log^2 d)` randomized cutting-plane regret against adaptive weak separation oracles (`list-contextual-selection.tex`).
- `Papers/arxiv_2106_04819/ListContextual.lean`: Deterministic curvature-path list contextual recommendation algorithm of list size at most `200 d^4 + 1` and its `O(d^2)` / `O(d^2 log d)` regret bounds (`list-contextual-selection.tex`).
- `Papers/arxiv_2106_04819/LocalContextualTrajectories.lean`: Sample space, adaptive local feedback, exploratory sublist trajectories, and pathwise local-to-cutting-plane reduction inequality (`contextual-search-not-worse.tex`).
- `Papers/arxiv_2106_04819/LocalContextualReduction.lean`: Randomized reduction for local contextual recommendation and concrete `O((A / (H - 1)) * exp(O(d log d)))` and `O((A / (H - 1)) * d log T)` bounds (`contextual-search-not-worse.tex`).
- `Papers/arxiv_2106_04819/LocalContextualLowerBound.lean`: Sphere-packing adversarial instance and `min(2^Ω(d), Ω(T))` expected regret lower bound for list size at most `2^Ω(d)` (`contextual-search-not-worse.tex`).
- `Papers/arxiv_2106_04819/ErrataCounterexamples.lean`: Joint non-vacuity witness for standing problem assumptions plus machine-checked counterexamples for all logged source discrepancies.

## Theorem Correspondence

| Source label | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| `thm:intro_reduction` (`intro.tex:55`) | `Reduction.lean` | `Papers.arxiv_2106_04819.intro_reduction_to_cutting_plane` |
| `thm:approx_grunbaum` (`model.tex:62`) | `CuttingPlaneGeometry.lean` | `Papers.arxiv_2106_04819.approx_grunbaum` |
| `thm:john` (`model.tex:71`) | `CuttingPlaneGeometry.lean` | `Papers.arxiv_2106_04819.johns_theorem` |
| `lem:conelem` (`model.tex:100`) | `CuttingPlaneGeometry.lean` | `Papers.arxiv_2106_04819.cone_section_volume_bound` |
| `thm:reduction` (`reduction.tex:7`) | `Reduction.lean` | `Papers.arxiv_2106_04819.reduction_to_cutting_plane_deterministic`, `Papers.arxiv_2106_04819.reduction_to_cutting_plane` |
| `lem:expdratio` (`cutting_planes.tex:12`) | `CuttingPlaneGeometry.lean` | `Papers.arxiv_2106_04819.john_ellipsoid_halfspace_ratio` |
| `thm:expdlogd` (`cutting_planes.tex:40`) | `JohnEllipsoidRegret.lean` | `Papers.arxiv_2106_04819.john_ellipsoid_cutting_plane_regret`, `Papers.arxiv_2106_04819.john_ellipsoid_rule_cutting_plane_regret`, `Papers.arxiv_2106_04819.contextual_rec_john_ellipsoid_regret` |
| `lem:volume-reduction` (`cutting_planes.tex:93`) | `ShiftedCentroidRegret.lean` | `Papers.arxiv_2106_04819.near_centroid_volume_reduction` |
| `thm:dlogt` (`cutting_planes.tex:113`) | `ShiftedCentroidRegret.lean` | `Papers.arxiv_2106_04819.shifted_centroid_cutting_plane_regret`, `Papers.arxiv_2106_04819.shifted_centroid_rule_cutting_plane_regret`, `Papers.arxiv_2106_04819.contextual_rec_shifted_centroid_regret` |
| `lem:pathlen` (`list-contextual-selection.tex:31`) | `WeakCuttingPlane.lean` | `Papers.arxiv_2106_04819.curvaturePath_john_length_bound` |
| `lem:curve-discretization` (`list-contextual-selection.tex:51`) | `WeakCuttingPlane.lean` | `Papers.arxiv_2106_04819.curvaturePath_discretization_interior`, `Papers.arxiv_2106_04819.curvaturePath_discretization` |
| `thm:weak-cutting-plane` (`list-contextual-selection.tex:82`) | `WeakCuttingPlane.lean` | `Papers.arxiv_2106_04819.weak_cutting_plane_regret`, `Papers.arxiv_2106_04819.weak_cutting_plane_regret_log_sq` |
| `thm:low-regret-list` (`list-contextual-selection.tex:127`) | `ListContextual.lean` | `Papers.arxiv_2106_04819.list_contextual_rec_regret_sq`, `Papers.arxiv_2106_04819.list_contextual_rec_regret`, `Papers.arxiv_2106_04819.list_contextual_rec_regret_log` |
| `thm:reduction-local` (`contextual-search-not-worse.tex:19`) | `LocalContextualReduction.lean` | `Papers.arxiv_2106_04819.reduction_to_cutting_plane_local` |
| `cor:local-expdlod` (`contextual-search-not-worse.tex:25`) | `LocalContextualReduction.lean` | `Papers.arxiv_2106_04819.local_contextual_exp_d_log_d_of_cutting_plane`, `Papers.arxiv_2106_04819.local_contextual_john_ellipsoid_regret` |
| `cor:local-dlogt` (`contextual-search-not-worse.tex:29`) | `LocalContextualReduction.lean` | `Papers.arxiv_2106_04819.local_contextual_d_log_t_of_cutting_plane`, `Papers.arxiv_2106_04819.local_contextual_shifted_centroid_regret` |
| `thm:locallb` (`contextual-search-not-worse.tex:139`) | `LocalContextualLowerBound.lean` | `Papers.arxiv_2106_04819.local_contextual_lower_bound`, `Papers.arxiv_2106_04819.local_contextual_lower_bound_list_only` |
