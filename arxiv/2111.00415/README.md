# Graphs with Prescribed Radius, Diameter, and Center (`arXiv:2111.00415v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Graphs with prescribed radius, diameter, and center* by Kelly Guest, Andrew Johnson, Peter Johnson, William Jones, Yuki Takahashi, and Zhichun (Joy) Zhang (`arXiv:2111.00415`, version `v1`, dated 2021-10-31; published in *International Journal of Mathematics and Computer Science*, 16(2021), No. 4).

## Formalization Notes

All line numbers and statements below refer to `GraphsPrescribed.tex` (`arXiv:2111.00415v1`, *Graphs with prescribed radius, diameter, and center*).

### 1. Zero-Radius Boundary Case in Section 2.4, Proposition 2 and Corollary 1

- **Source location**: Section 2.4, Proposition 2 and Corollary 1 (`GraphsPrescribed.tex`, lines 173–181).
- **Compiled source statement**:
  - *Proposition 2* states that if $H$ is connected with $\mathrm{rad}(H) = \mathrm{diam}(H) = z$ and $G$ is formed by attaching pairwise vertex-disjoint paths $P_t$ to the vertices of $H$ (with each vertex of $H$ serving as an endpoint of its attached path, and $G = H$ when $t = 1$), then $\mathrm{rad}(G) = z + t - 1$, $\mathrm{diam}(G) = 2(t - 1) + z$, and $C(G) \cong H$.
  - *Corollary 1* specializes Proposition 2 to $t = r - z + 1$ for all integers $r \ge z$ and $d = 2r - z$, asserting $\mathrm{rad}(G) = r$, $\mathrm{diam}(G) = d$, and $C(G) = H$.
- **Note**: When $H \cong K_1$ (one vertex), $H$ satisfies every hypothesis of Proposition 2 with $z = \mathrm{rad}(K_1) = \mathrm{diam}(K_1) = 0$. For $t \ge 2$, attaching $P_t$ produces the path $G \cong P_t$, which has $\mathrm{diam}(P_t) = t - 1 \neq 2(t - 1)$ and central subgraph of order $1$ or $2$ depending on the parity of $t$. In particular, for $t = 2$ (corresponding to $r = 1, d = 2$ in Corollary 1), $G \cong P_2$ is connected with $\mathrm{rad}(P_2) = 1$, $\mathrm{diam}(P_2) = 1 \neq 2 = 2(2 - 1) + 0$, and $C(P_2) \cong P_2 \not\cong K_1$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2111_00415.prop_two_counterexample_unit_two`](Papers/arxiv_2111_00415/StandardMethod.lean) verifies on `H = (⊥ : SimpleGraph Unit)` ($K_1$) and `t = 2` that `H` is connected with `H.radius.toNat = 0` and `H.diam = 0`, while `attachDisjointPaths H 2` is connected with `diam = 1 ≠ 2 * (2 - 1) + 0` and no graph isomorphism from its induced center to `H`.
  - Adjusted formulation: [`Papers.arxiv_2111_00415.prop_two_attachDisjointPaths`](Papers/arxiv_2111_00415/StandardMethod.lean) adds the sharp condition `1 ≤ z ∨ t = 1` (and [`Papers.arxiv_2111_00415.cor_one_attachDisjointPaths`](Papers/arxiv_2111_00415/StandardMethod.lean) adds `1 ≤ z ∨ r = z`), restoring exactness for every finite connected graph $H$ (including $K_1$ when $t = 1$, i.e. $r = z = 0$).

### 2. Concluding Construction Reference in Section 3, Theorem 1

- **Source location**: Section 3, Theorem 1 (`GraphsPrescribed.tex`, lines 202–204).
- **Compiled source statement**: After proving that for all integers $r \ge 2$ and $d$ satisfying $r < d \le 2r$ and every graph $H$ there exists a connected graph $G$ with $\mathrm{rad}(G) = r$, $\mathrm{diam}(G) = d$, and $C(G) \cong H$, the theorem concludes: `"Furthermore, G is obtainable from some graph by the method of Proposition 2."`
- **Note**: As Section 2.4 (`GraphsPrescribed.tex`, line 171) notes, the disjoint path attachment construction of Proposition 2 (`attachDisjointPaths`) is applicable only when the target center $H$ is connected: Proposition 2 attaches disjoint paths to a connected self-centered graph $B$ (`rad(B) = diam(B) = z`), yielding $C(G) \cong B$ whenever $t = 1$ or $z \ge 1$. Conversely, the proof of Lemma 1 and Theorem 1 applies the central-vertex replacement method of **Proposition 1** (`replaceVertexWith`) to the single-center base graph $X$ of Lemma 1 (Figure 5) with $n = d - r - 1$. In fact, when $(r, d) = (2, 3)$ and $H = \overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`), attaching paths to $H$ produces a disconnected graph, and no finite graph $B$ and path order $t \ge 2$—nor any finite connected self-centered graph $B$ and arbitrary $t \in \mathbb{N}$—can yield a connected graph `attachDisjointPaths B t` of radius $2$, diameter $3$, and center isomorphic to $\overline{K_2}$.
- **Counterexample and formalization**:
  - Disproofs: [`Papers.arxiv_2111_00415.not_connected_attachDisjointPaths_bot_fin_two`](Papers/arxiv_2111_00415/MainResult.lean) proves `attachDisjointPaths (⊥ : SimpleGraph (Fin 2)) t` is disconnected for all `t ≥ 1`; [`Papers.arxiv_2111_00415.thm_one_not_attachDisjointPaths_of_two_le`](Papers/arxiv_2111_00415/MainResult.lean) rules out every finite graph `B` with `t ≥ 2`; and [`Papers.arxiv_2111_00415.thm_one_not_prop_two_self_centered`](Papers/arxiv_2111_00415/MainResult.lean) rules out every finite connected self-centered graph `B` and every `t : ℕ` for `(r, d, H) = (2, 3, K̄₂)`.
  - Exact realization: [`Papers.arxiv_2111_00415.thm_one_prescribed_rad_diam_center`](Papers/arxiv_2111_00415/MainResult.lean) and [`Papers.arxiv_2111_00415.thm_one_via_prop_one`](Papers/arxiv_2111_00415/MainResult.lean) establish Theorem 1 unconditionally for every nonempty finite graph $H$ via Proposition 1 (`replaceVertexWith`) applied to `fig5Graph r (d - r - 1)`.

## Source & Attribution

- **Title**: *Graphs with prescribed radius, diameter, and center*
- **Author(s)**: Kelly Guest, Andrew Johnson, Peter Johnson, William Jones, Yuki Takahashi, Zhichun Joy Zhang
- **Copyright**: Copyright © 2021 Kelly Guest, Andrew Johnson, Peter Johnson, William Jones, Yuki Takahashi, Zhichun Joy Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00415 (`arXiv:2111.00415v1`); *Graphs with prescribed radius, diameter, and center*, *International Journal of Mathematics and Computer Science*, 16(2021), No. 4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, figure construction, lemma, proposition, theorem, corollary, and proof argument in `GraphsPrescribed.tex` (`arXiv:2111.00415v1`) and Figures 1–5 (`fig1.png`–`fig3.png`, `fig4.jpg`, `fig5.png`) is formalized on canonical `SimpleGraph` carriers from `Mathlib` and `PaperLib` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture hypotheses.

In keeping with `Mathlib`'s `SimpleGraph.Connected` (which requires a nonempty vertex type, as the center of every connected graph is nonempty), target center graphs `H : SimpleGraph W` carry `[Finite W]` and `[Nonempty W]` where required. Two minor statement discrepancies in `arXiv:2111.00415v1`—the $z = 0$ boundary case ($H \cong K_1$, $t \ge 2$) in Proposition 2 and Corollary 1, and Theorem 1's concluding cross-reference to Proposition 2 rather than Proposition 1—are documented with machine-checked counterexamples and exact adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Lean Declarations |
|:--- |:--- |:--- |
| [Extremes.lean](Papers/arxiv_2111_00415/Extremes.lean) | Sec. 1 (bounds & existence for $1 \le r \le d \le 2r$), Sec. 2.1 ($r = d$), Sec. 2.2 ($r = 1, d = 2$) | `rad_le_diam_and_diam_le_two_mul_rad`, `exists_connected_rad_diam`, `center_iso_and_rad_eq_diam_iff`, `exists_connected_rad_eq_diam_center_iso_iff`, `rad_one_diam_two_iff_exists_join`, `exists_rad_one_diam_two_center_iso_iff`, `exists_rad_one_diam_two_center_iso_iff_exists_iso_complete_fin`, `join_complete_two_cycle_four_rad_one_diam_two` |
| [StandardMethod.lean](Papers/arxiv_2111_00415/StandardMethod.lean) | Sec. 1 Fig. 1, Sec. 2.3 Prop. 1 & Figs. 2–3, Sec. 2.4 Prop. 2 & Cor. 1 | `replaceVertexWith`, `prop_one_replaceVertexWith`, `replaceVertexWith_rad_one_counterexample`, `hedetniemiGraph_spec`, `fig2BaseGraph`, `exists_fig2_center_iso`, `fig3BaseGraph`, `isEmpty_fig3BaseGraph_iso_pathGraph`, `exists_fig3_center_iso`, `isEmpty_fig3_replace_iso_hedetniemi`, `attachDisjointPaths`, `prop_two_attachDisjointPaths`, `prop_two_counterexample_unit_two`, `cor_one_attachDisjointPaths` |
| [AlternativeFamilies.lean](Papers/arxiv_2111_00415/AlternativeFamilies.lean) | Sec. 2.3 Fig. 4 ($d = r + 1$ and $d = r + \lceil r / 3 \rceil$) | `fig4RadPlusOneGraph`, `fig4RadPlusOneRayEmb`, `fig4RadPlusOneGraph_spec`, `exists_fig4RadPlusOne_center_iso`, `fig4CeilThirdGraph`, `fig4CeilThirdOuterEmb`, `nat_ceil_div_three`, `fig4CeilThirdGraph_spec`, `exists_fig4CeilThird_center_iso` |
| [MainResult.lean](Papers/arxiv_2111_00415/MainResult.lean) | Sec. 3 Fig. 5, Lemma 1, Theorem 1, & Sec. 1 full synthesis | `fig5Graph`, `eccent_fig5Graph_hub`, `eccent_fig5Graph_v11`, `eccent_fig5Graph_mid`, `toNat_radius_fig5Graph_of_lt`, `lemma_one_fig5Graph`, `prescribedCenterGraph`, `thm_one_prescribed_rad_diam_center`, `thm_one_via_prop_one`, `thm_one_not_attachDisjointPaths_of_two_le`, `thm_one_not_prop_two_self_centered`, `exists_connected_prescribed_rad_diam_center_iff`, `prescribedCenterGraph_three_five_disconnectedK1K2` |
| [../arxiv-2111.00415.lean](Papers/arxiv_2111_00415/) | Top-level re-export | Re-exports all four submodules above |

## Canonical Dependencies

The formalization builds directly on `Mathlib`'s `SimpleGraph` metric, path, cycle, sum, and isomorphism libraries (`Mathlib.Combinatorics.SimpleGraph.{Diam,Hasse,CycleGraph,Maps,Metric,Sum}`), `SimpleGraph.join` from `PaperLib.Combinatorics.StructuralDecomposition.Modular`, path/metric helpers from `PaperLib.Combinatorics.SimpleGraph.GraphBurning`, and graph-isomorphism invariance and path metric identities from `PaperLib.Combinatorics.VertexSpan.Metric`.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2111_00415'
lake exe axioms --module 'Papers.arxiv_2111_00415'
```
