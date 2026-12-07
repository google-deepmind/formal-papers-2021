# Directional Mean Dimension and Continuum-Wise Expansive $\mathbb{Z}^k$-Actions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastián Donoso, Lei Jin, Alejandro Maass, and Yixiao Qiao,
*"Directional mean dimension and continuum-wise expansive $\mathbb{Z}^k$-actions"*
(`arXiv:2108.06308v2`).

## Formalization Notes

### 1. Coordinate Order in Equation `(3.3)` (Section 3)

- **Source location**: `main.tex` (`arXiv:2108.06308v2`),
  Section 3, proof of Theorem 3.3 (restating Theorem 1.1), Equation `(3.3)` (line 236) and
  Cases 1–2 (lines 243–293).
- **Note**: Equation `(3.3)` defines the $\mathbb{Z}^2$-action on
  $Y = [0, 1]^\mathbb{Z} \times \mathbb{Z}$ by
  $$(m, n)(x, i) = (\sigma^m x, n + i), \qquad \forall m, n, i \in \mathbb{Z},\;
    \forall x \in [0, 1]^\mathbb{Z},$$
  extended to the one-point compactification $X = Y \cup \{\infty\}$ by fixing $\infty$. Under the
  paper's orthogonal-complement convention (lines 128, 185), for $\vec{v} = (1, 0)$ ($v_2 = 0$,
  Case 2) the orthogonal line is $\langle (1, 0) \rangle^\perp = \{0\} \times \mathbb{R}$, whose
  integer points $(0, n) \in \mathbb{Z}_1^2$ act under `(3.3)` by $(0, n)(x, i) = (x, n + i)$
  (leaving $[0, 1]^\mathbb{Z}$ fixed rather than applying $T^{(n, 0)}$ as written on line 285),
  giving $\mathrm{mdim}(X, T, \langle (1, 0) \rangle^\perp) = 0$ instead of $1$. Conversely, for
  $\vec{v} = (0, 1) \in \mathbb{S} \setminus \{(-1, 0), (1, 0)\}$ ($v_2 = 1 \neq 0$, Case 1),
  $\langle (0, 1) \rangle^\perp = \mathbb{R} \times \{0\}$ has integer points $(m, 0)$ acting by
  $(m, 0)(x, i) = (\sigma^m x, i)$, giving $\mathrm{mdim}(X, T, \langle (0, 1) \rangle^\perp) = 1$
  instead of $0$.
- **Lean counterexample**: `Papers.arxiv_2108_06308.onePointLiteralAction_swaps_axes_counterexample`
  in `Papers/arxiv_2108_06308/Discontinuity.lean` formalizes the literal action
  `onePointLiteralAction` on the compact metric space `OnePoint ((Multiplicative ℤ → I) × ℤ)` and
  proves that its directional mean dimension equals $0$ at $(1, 0)$ and $1$ at
  $(0, 1) \in \mathbb{S} \setminus \{(-1, 0), (1, 0)\}$.
- **Amended construction**: Transposing the two $\mathbb{Z}^2$ coordinates in `(3.3)` to
  $$(m, n)(z, i) = (\sigma^n z, m + i)$$
  (`Papers.arxiv_2108_06308.onePointProdAction` in `Papers/arxiv_2108_06308/OnePointShift.lean`)
  aligns the shift factor with $\langle (\pm 1, 0) \rangle^\perp = \{0\} \times \mathbb{R}$ and the
  discrete $\mathbb{Z}$-translation with $\mathbb{R} \times \{0\}$, establishing Theorem 1.1
  (`Papers.arxiv_2108_06308.thm_discontinuity` and
  `Papers.arxiv_2108_06308.not_continuous_directionalMeanDim_sphere`) verbatim as stated in
  `arXiv:2108.06308v2`.

## Source & Attribution

- **Title**: *Directional mean dimension and continuum-wise expansive $\mathbb{Z}^k$-actions*
- **Author(s)**: Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao
- **Copyright**: Copyright © 2022 Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06308 (`arXiv:2108.06308v2`);
  DOI: https://doi.org/10.1090/proc/16027; *Proceedings of the American Mathematical Society*
  (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2108.06308v2`—including
the constructive realization of arbitrary spike directional mean dimensions $\rho \in [0, +\infty]$
on $\mathbb{S} \subset \mathbb{R}^2$, the uniform finiteness of $(k - 1)$-dimensional directional
mean dimension for continuum-wise expansive $\mathbb{Z}^k$-actions, the $k = 1$ specializations to
Kato's and Mañé's finite-dimensionality theorems, and the concluding theorem on commuting
$\mathbb{Z}^{k - 1}$-actions—is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture
hypotheses.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2108_06308` across the modules
below:

| Source section (`arXiv:2108.06308v2`) | Lean module | Main results |
|:--- |:--- |:--- |
| §1 & §2.2, §2.4, §3 (continuous $\mathbb{Z}^k$-actions, continuum-wise expansiveness, $d_\Omega^T$, $\mathrm{Widim}_\varepsilon$, $\mathbb{Z}_i^k$) | `Papers/arxiv_2108_06308/Defs.lean` | `continuousVAdd_iff_continuousConstVAdd`, `IsExpansive`, `IsContinuumWiseExpansive`, `IsExpansive.isContinuumWiseExpansive`, `dynMetricSpace`, `dynWidim`, `restrictCoordHyperplane` |
| §2.4 & §3 (dynamical joins, $\mathrm{mdim}(X, \mathbb{Z}^k, T)$, $B_r(V) \cap [-N, N]^k$, $\mathrm{mdim}(X, T, V)$) | `Papers/arxiv_2108_06308/CoverJoin.lean` | `dynCoverJoin`, `meanDimCover`, `meanDim`, `tubeCube`, `directionalMeanDimWith`, `directionalMeanDim`, `directionalMeanDimCover` |
| §2.3–§2.4 (Lemma 2.1, Lemma 2.2, Fekete cube/box limits, width characterization, finite-dimensional vanishing) | `Papers/arxiv_2108_06308/BoxTiling.lean` | `coverDeg_eq_sInf_isClosed_paper`, `coverDeg_le_iff_exists_compactMetric_coveringDim_eq_paper`, `coverDeg_coverJoin_le_paper`, `tendsto_coverDeg_intCube_div`, `meanDimCover_eq_iInf_intBox`, `meanDim_eq_widim_limit`, `meanDim_eq_zero_of_hasFiniteCoveringDim` |
| §3 (Proposition 3.1 (1)–(3), coordinate hyperplane vanishing criterion) | `Papers/arxiv_2108_06308/DirectionalMeanDim.lean` | `exists_subspaceCubeVol_bounds_paper`, `infinite_latticeTube_paper`, `directionalMeanDimWith_eq_of_sqrt_div_two_lt`, `directionalMeanDim_eq_directionalMeanDimCover`, `directionalMeanDim_eq_of_topologicalSpace_eq`, `directionalMeanDim_orth_single_eq_meanDim`, `meanDim_eq_zero_of_iInf_directionalMeanDim_orth_lt_top` |
| §2.4 & §3 (full-shift mean dimension, one-point compactification `OnePoint (Z × ℤ)` and slice covers) | `Papers/arxiv_2108_06308/OnePointShift.lean` | `meanDim_eq_mulAction_meanDim`, `meanDim_fullShift_cube`, `onePointProdAction`, `onePointCover`, `exists_onePointCover_refines`, `onePoint_slice_partition` |
| §3 (Theorem 1.1 / Theorem 3.3, Cases 1 & 2 along off-axis and axis lines) | `Papers/arxiv_2108_06308/OnePointAxes.lean` | `meanDim_restrict_zero_onePoint`, `directionalMeanDim_onePoint_eq_mulAction_meanDim`, `directionalMeanDim_onePoint_eq_zero_of_ne` |
| §1 & §3 (Theorem 1.1 / Theorem 3.3 for all $\rho \in [0, +\infty]$, discontinuity on $\mathbb{S}$, Equation `(3.3)` axis-swap check) | `Papers/arxiv_2108_06308/Discontinuity.lean` | `thm_discontinuity`, `not_continuous_directionalMeanDim_sphere`, `discontinuity_witness_one`, `discontinuity_witness_top`, `onePointLiteralAction_swaps_axes_counterexample` |
| §4 (Lemma 4.1, Lemma 4.2, Lemma 4.3 (1)–(2)) | `Papers/arxiv_2108_06308/ContinuumDiameter.lean` | `dynDistMaxDiam`, `continuum_orderArc`, `exists_antitone_isClopen_iInter_eq_connectedComponent`, `prop_contexpansive_one`, `prop_contexpansive_two` |
| §4 (Lemma 4.4, Claims 1 & 2) | `Papers/arxiv_2108_06308/BoundedClosedCovers.lean` | `exists_isClosed_refinement_mesh_lt_of_connectedComponent`, `coverDeg_dynCoverJoin_le_coverOrd_of_connectedComponent`, `exists_isClosed_cover_dynMesh_lt_coverOrd_le` |
| §1 & §4 (Theorem 1.2, Kato & Mañé $k = 1$ corollaries, commuting $\mathbb{Z}^{k - 1}$-actions, torus & shift witnesses) | `Papers/arxiv_2108_06308/ContinuumExpansive.lean` | `uniform_bound_directionalMeanDim_of_isContinuumWiseExpansive`, `directionalMeanDim_lt_top_of_isContinuumWiseExpansive`, `hasFiniteCoveringDim_of_isContinuumWiseExpansive_one`, `hasFiniteCoveringDim_of_isExpansive_one`, `meanDim_lt_top_of_commute_isContinuumWiseExpansive`, `meanDim_lt_top_of_commute_isExpansive`, `catMap_torus_continuumWiseExpansive_witness` |

## Shared Prerequisite Modules (`PaperLib`)

General paper-independent foundations developed under standard Lean axioms in `PaperLib/`:

- `PaperLib.Topology.Hyperspace.OrderArc`: hyperspace of subcontinua `Subcontinua X`, Whitney
  maps, Kelley–Nadler Order Arc Theorem, and countable decreasing clopen approximations of
  connected components in compact metric spaces.
- `PaperLib.Topology.Dimension.CoverDegree` & `PaperLib.Topology.Dimension.WidthDimension`:
  cover order, cover degree, closed-cover order equivalence, compact-metric compatible-map
  characterizations, cover-degree subadditivity, and $\varepsilon$-width dimension
  $\mathrm{Widim}_\varepsilon(X, d)$.
- `PaperLib.Dynamics.Amenable.SubspaceVolume`: $h$-dimensional subspace-cube volume
  $\mathrm{vol}_h(V \cap [-N, N]^k)$ with uniform dimension-only bounds and lattice tubes
  $B_r(V) \subseteq \mathbb{Z}^k$.
- `PaperLib.Dynamics.Amenable.CubicalLowerBound`, `PaperLib.Dynamics.Amenable.FullShift`, &
  `PaperLib.Dynamics.Amenable.SturmianSubshift`: Lebesgue cubical cover-order lower bounds,
  exact mean dimension of full shifts $([0, 1]^d)^G$ and Hilbert-cube shifts $([0, 1]^\mathbb{N})^G$,
  and Sturmian cube subshifts realizing arbitrary prescribed finite mean dimensions.
