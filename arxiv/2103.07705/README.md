# Upper and lower bounds for topological indices on unicyclic graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Álvaro Martínez-Pérez and José M. Rodríguez, *"Upper and lower bounds
for topological indices on unicyclic graphs"* (`arXiv:2103.07705v1`).

## Formalization Notes

All citations refer to the compiled LaTeX source (`main.tex`, strictly before `\end{document}`)
of Álvaro Martínez-Pérez and José M. Rodríguez, *"Upper and lower bounds for topological indices
on unicyclic graphs"*, `arXiv:2103.07705v1` (`arXiv:2103.07705`, submitted 2021-03-13).

### Note

#### 1. Equality characterizations for non-strictly convex or concave functions in Theorems 4.3–4.10 (`main.tex`, lines 796–916, `arXiv:2103.07705v1`)

- **Compiled statement**: Theorems 4.3–4.6 (`t:Ifuni_minD`, `t:Ifuni_maxD`, `t:If2uni_maxD`,
  `t:If2uni_minD`, assuming $f \colon [1, \infty) \to \mathbb{R}$ is convex or concave) and
  Theorems 4.7–4.10 (`t:IIfuni_D_min`, `t:IIfuni_D_max`, `t:IIf2uni_D_max`, `t:IIf2uni_D_min`,
  assuming $f \colon [1, \infty) \to \mathbb{R}^+$ has $\log f$ convex or concave) assert that
  the respective lower or upper bound is attained *if and only if* $G \in \mathcal{H}_n^\Delta$
  or $G \in \mathcal{K}_n^\Delta$.
- **Note**: Without strict convexity or strict concavity of $f$ (respectively $\log f$),
  every graph in $\mathcal{H}_n^\Delta$ or $\mathcal{K}_n^\Delta$ attains the bound (`if`
  direction), but the converse (`only if` direction) fails. Specifically, for the affine function
  $f(t) = t$ (both convex and concave on $[1, \infty)$) and the constant function $g(t) = 1$
  ($\log g = 0$, both convex and concave on $[1, \infty)$), $I_f(G) = 2n$ and $II_g(G) = 1$ for
  *every* unicyclic graph $G$ on $n$ vertices. At $n = 6$ and $\Delta = 3$, the extremal classes
  $\mathcal{H}_6^3$ (sorted degree sequence $(3, 2, 2, 2, 2, 1)$) and $\mathcal{K}_6^3$ (sorted
  degree sequence $(3, 3, 3, 1, 1, 1)$) are disjoint, so $K_6^3 \notin \mathcal{H}_6^3$ attains
  the bounds of Theorems 4.3, 4.5, 4.7, and 4.9, while any $H \in \mathcal{H}_6^3$ attains the
  bounds of Theorems 4.4, 4.6, 4.8, and 4.10 despite $H \notin \mathcal{K}_6^3$.
- **Counterexample witnesses (`Errata.lean`)**:
  `erratum_non_strict_convex_attains_outside_classH` and
  `erratum_non_strict_convex_attains_outside_classK`.
- **Amended statements (`MaxDegreeBounds.lean`)**: Each of the eight results is formalized both
  as an unconditional convex/concave inequality with attainment on $\mathcal{H}_n^\Delta$ or
  $\mathcal{K}_n^\Delta$ (`IsUnicyclic.addVertexIndex_ge_of_convexOn_maxDegree`,
  `IsUnicyclic.addVertexIndex_le_of_convexOn_maxDegree`,
  `IsUnicyclic.addVertexIndex_le_of_concaveOn_maxDegree`,
  `IsUnicyclic.addVertexIndex_ge_of_concaveOn_maxDegree`,
  `IsUnicyclic.mulVertexIndex_ge_of_log_convexOn_maxDegree`,
  `IsUnicyclic.mulVertexIndex_le_of_log_convexOn_maxDegree`,
  `IsUnicyclic.mulVertexIndex_le_of_log_concaveOn_maxDegree`,
  `IsUnicyclic.mulVertexIndex_ge_of_log_concaveOn_maxDegree`) and as an `iff` characterization
  under `StrictConvexOn` or `StrictConcaveOn`
  (`IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassH`,
  `IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassK`,
  `IsUnicyclic.strict_addVertexIndex_max_eq_iff_inClassH`,
  `IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassK`,
  `IsUnicyclic.strict_mulVertexIndex_min_eq_iff_inClassH`,
  `IsUnicyclic.strict_mulVertexIndex_max_eq_iff_inClassK`,
  `IsUnicyclic.strict_mulVertexIndex_max_eq_iff_inClassH`,
  `IsUnicyclic.strict_mulVertexIndex_min_eq_iff_inClassK`). All concrete applications in
  Section 4 (`M_1^\alpha`, `M_1`, `F`, `ID`, `SEI_a`, `NK^*`, `NK`) use strictly convex or
  strictly concave functions, so their `iff` characterizations hold verbatim.

#### 2. Non-negative vs. positive attached path lengths in $\mathcal{H}_n^\Delta$ (`main.tex`, lines 778–780, `arXiv:2103.07705v1`)

- **Compiled statement**: For $n \ge 4$ and $3 \le \Delta \le n - 1$, $\mathcal{H}_n^\Delta$ is
  defined as the set of graphs obtained from the cycle $C_k$ with $3 \le k \le n - \Delta + 2$ by
  attaching to the same vertex of the cycle $\Delta - 2$ path graphs with lengths
  $m_1, m_2, \dots, m_{\Delta - 2} \ge 0$ satisfying $k + m_1 + m_2 + \dots + m_{\Delta - 2} = n$,
  followed by the remark that $G \in \mathcal{H}_n^\Delta$ if and only if $G$ is a unicyclic
  graph with degree sequence $\mathbf{y} = (\Delta, 2, \dots, 2, 1, \dots, 1)$.
- **Note**: Here "attaching a path of length $m_j$" means identifying one endpoint of a
  $(m_j + 1)$-vertex path (having $m_j$ edges and $m_j$ vertices outside $C_k$) with the chosen
  cycle vertex, which explains the vertex-count identity $k + \sum_{j=1}^{\Delta - 2} m_j = n$.
  However, a zero-edge path ($m_j = 0$) adds no new vertex or incident edge to the cycle vertex,
  lowering its degree below $\Delta$. (Under the alternative convention of joining a path of edge
  length $m_j$ to the cycle vertex by a new bridge edge, each branch would contribute $m_j + 1$
  vertices outside $C_k$, violating $k + \sum m_j = n$.) For $n = 5$, $\Delta = 4$, $k = 3$, and
  $(m_1, m_2) = (2, 0)$, the resulting unicyclic graph on $5$ vertices has maximum degree
  $3 \neq 4$ and sorted degree sequence $(3, 2, 2, 2, 1) \neq \mathbf{y}$.
- **Counterexample witness (`Errata.lean`)**: `erratum_zero_path_length_maxDegree_ne`.
- **Amended definition (`MaxDegreeGraphs.lean`)**: `InClassH` requires $1 \le m_j$ for each
  $j \in \{0, \dots, \Delta - 3\}$, under which `inClassH_iff_isUnicyclic_and_sortedDegSeq_eq`
  proves exact equivalence with unicyclic graphs having sorted degree sequence $\mathbf{y}$.

## Source & Attribution

- **Title**: *Upper and lower bounds for topological indices on unicyclic graphs*
- **Author(s)**: Álvaro Martínez-Pérez, José M. Rodríguez
- **Copyright**: Copyright © 2021 Álvaro Martínez-Pérez, José M. Rodríguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07705 (`arXiv:2103.07705v1`, `arXiv:2103.07705`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2103.07705v1` (`arXiv:2103.07705`, submitted 2021-03-13; Sections 1–5).
- **Discrepancies and repairs**: Two compiled-source statements in Section 4 of `arXiv:2103.07705v1` admit counterexamples and are formalized in amended form alongside compiling counterexamples in [Errata.lean](Papers/arxiv_2103_07705/Errata.lean) and `## Formalization Notes`:
  1. **Equality characterizations in Theorems 4.3–4.10 (`t:Ifuni_minD`–`t:IIf2uni_D_min`)**: The `only if` direction characterizing extremal graphs in $\mathcal{H}_n^\Delta$ or $\mathcal{K}_n^\Delta$ requires $f$ (respectively $\log \circ f$) to be strictly convex or strictly concave rather than merely convex or concave; for affine $f(t) = t$ or constant $g(t) = 1$, every unicyclic graph of maximum degree $\Delta$ attains the bound. Both the convex/concave attainment theorems and the strict-convexity/concavity `iff` characterizations are proved in [MaxDegreeBounds.lean](Papers/arxiv_2103_07705/MaxDegreeBounds.lean).
  2. **Attached path counts in $\mathcal{H}_n^\Delta$ (Section 4)**: Defining $\mathcal{H}_n^\Delta$ by attaching $\Delta - 2$ paths with $m_1, \dots, m_{\Delta - 2} \ge 0$ and $k + \sum m_i = n$ allows $m_i = 0$, which lowers the maximum degree below $\Delta$ (e.g., $n = 5, \Delta = 4, k = 3, m = (2, 0)$ gives maximum degree $3 \neq 4$). Requiring positive attached vertex counts $m_i \ge 1$ restores maximum degree $\Delta$, $k \le n - \Delta + 2$, and exact equivalence with unicyclic graphs of sorted degree sequence $\mathbf{y}$ in [MaxDegreeGraphs.lean](Papers/arxiv_2103_07705/MaxDegreeGraphs.lean).

## Module Structure & Source Correspondence

| Module | Paper sections & results | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2103_07705/Defs.lean) | Secs 1 & 3: `I_f`, `II_f`, `M_1^\alpha`, `M_1`, `F`, `ID`, `SEI_a`, `NK^*`, `NK`, `S_{2n}`, Remark 3.1, Remark 3.3 (`n = 3`) | `addVertexIndex`, `mulVertexIndex`, `inverseDegree`, `narumiKatayama`, `sortedDegSeq`, `IsInS2n`, `IsUnicyclic.sortedDegSeq_mem_S2n`, `IsUnicyclic.iso_cycleGraph_of_card_eq_three` |
| [ExtremalGraphs.lean](Papers/arxiv_2103_07705/ExtremalGraphs.lean) | Sec 3: `C_n`, `U_n^3`, degree sequences, index values, and isomorphism characterizations | `unicyclicStar`, `cycleGraph_isUnicyclic`, `unicyclicStar_isUnicyclic`, `iso_cycleGraph_iff_sortedDegSeq_eq`, `iso_unicyclicStar_iff_sortedDegSeq_eq` |
| [ConvexHelpers.lean](Papers/arxiv_2103_07705/ConvexHelpers.lean) | Secs 2–5: Schur convexity, convexity/concavity of `t^\alpha`, `t a^t`, `t \log t`, `\log t`; multiplicative & tail-split Karamata | `IsStrictSchurConvexOn`, `isStrictSchurConvexOn_sum_of_strictConvexOn`, `isStrictSchurConvexOn_rpow_sum`, `strictConvexOn_rpow_Ici_one`, `strictConvexOn_mul_rpow_Ici_one`, `strictConvexOn_mul_rpow_Ici_two`, `prod_comp_le_of_log_convexOn`, `sum_comp_le_of_convexOn_tail_eq` |
| [UnicyclicBounds.lean](Papers/arxiv_2103_07705/UnicyclicBounds.lean) | Sec 3: Lemma 3.2, Theorems 3.4–3.9, Corollaries 3.10–3.11 (`M_1^\alpha(G) = O(n)`), Theorems 3.12–3.14 | `IsUnicyclic.sortedDegSeq_majorizedBy_bounds`, `IsUnicyclic.addVertexIndex_bounds_of_convexOn`, `IsUnicyclic.mulVertexIndex_bounds_of_log_convexOn`, `IsUnicyclic.genZerothOrderRandicIndex_bounds_of_lt_zero_or_one_lt`, `IsUnicyclic.zagreb_forgotten_inverseDegree_bounds`, `genZerothOrderRandicIndex_isBigO`, `IsUnicyclic.variableSumExdegIndex_bounds`, `IsUnicyclic.mulSecondZagrebIndex_bounds`, `IsUnicyclic.narumiKatayama_bounds` |
| [MaxDegreeSeq.lean](Papers/arxiv_2103_07705/MaxDegreeSeq.lean) | Sec 4: `S_{2n}^\Delta`, `\Delta = 2` reduction, sequences `\mathbf{y}, \mathbf{z}`, Lemmas 4.1–4.2 | `IsInS2nDelta`, `IsUnicyclic.iso_cycleGraph_of_maxDegree_eq_two`, `ySeq`, `zSeq`, `IsUnicyclic.ySeq_majorizedBy_sortedDegSeq`, `IsUnicyclic.sortedDegSeq_majorizedBy_zSeq` |
| [MaxDegreeGraphs.lean](Papers/arxiv_2103_07705/MaxDegreeGraphs.lean) | Sec 4: `\mathcal{H}_n^\Delta`, `\mathcal{K}_n^\Delta`, canonical graph `K_n^\Delta`, and Case-1 uniqueness | `cycleWithAttachedPaths`, `InClassH`, `inClassH_iff_isUnicyclic_and_sortedDegSeq_eq`, `InClassK`, `graphK`, `graphK_inClassK`, `exists_inClassK`, `inClassK_iff_iso_graphK_of_case1` |
| [MaxDegreeBounds.lean](Papers/arxiv_2103_07705/MaxDegreeBounds.lean) | Sec 4: Theorems 4.3–4.14, Corollaries 4.15–4.16, and Theorems 4.17–4.22 (`I_f`, `II_f`, `M_1^\alpha`, `M_1`, `F`, `ID`, `SEI_a`, `NK^*`, `NK`) | `IsUnicyclic.addVertexIndex_ge_of_convexOn_maxDegree`, `IsUnicyclic.strict_addVertexIndex_min_eq_iff_inClassH`, `IsUnicyclic.mulVertexIndex_ge_of_log_convexOn_maxDegree`, `IsUnicyclic.genZerothOrderRandicIndex_min_of_maxDegree`, `IsUnicyclic.zagreb_forgotten_inverseDegree_min_of_maxDegree`, `IsUnicyclic.variableSumExdegIndex_min_of_maxDegree`, `IsUnicyclic.mulSecondZagrebIndex_min_of_maxDegree`, `IsUnicyclic.narumiKatayama_max_of_maxDegree` |
| [PendantBounds.lean](Papers/arxiv_2103_07705/PendantBounds.lean) | Sec 5: `S_{2n, p}`, Lemma 5.1 (`\mathbf{a} \prec \mathbf{x}_G \prec \mathbf{b}`), realizations, Theorems 5.2–5.6 | `pendantCount`, `IsInS2np`, `aSeq`, `bSeq`, `pendantMinGraph`, `pendantMaxGraph`, `majorizedBy_sortedDegSeq_of_pendantCount`, `addVertexIndex_bounds_of_convexOn_of_pendantCount`, `mulVertexIndex_bounds_of_log_convexOn_of_pendantCount`, `variableSumExdegIndex_bounds_of_pendantCount` |
| [Errata.lean](Papers/arxiv_2103_07705/Errata.lean) | Counterexamples on genuine unicyclic graphs for Section 4 statement discrepancies | `erratum_non_strict_convex_attains_outside_classH`, `erratum_non_strict_convex_attains_outside_classK`, `erratum_zero_path_length_maxDegree_ne` |
| [../arxiv-2103.07705.lean](Papers/arxiv_2103_07705/) | Umbrella module exporting all submodules | Imports all nine submodules |
