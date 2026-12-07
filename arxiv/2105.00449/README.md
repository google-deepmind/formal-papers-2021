# Stability of energy landscape for Ising models (`arXiv:2105.00449v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stability of energy landscape for Ising models* from `Paper_Stability.tex` (`arXiv:2105.00449v2`, updated 2021-08-01).

## Formalization Notes

The notes below record compiled-source statement discrepancies identified during the Lean 4 formalization of Bruno Hideki Fukushima-Kimura, Akira Sakai, Hisayoshi Toyokawa, and Yuki Ueda, *Stability of energy landscape for Ising models* (`arXiv:2105.00449v2`, `Paper_Stability.tex`).

### 1. Proposition 3.6 on nonempty edgeless graphs (`Paper_Stability.tex`, Section 3.3, lines 468–487)

- **Compiled statement**: For every finite simple graph $G = (V, E)$ and every pair of spin configurations $\sigma, \tau \in \{-1, 1\}^V$,
  $$|W_{\sigma,\tau}| + |D_{\sigma,\tau}| \le \frac{(\deg G + 1)|V|}{2},$$
  where $\deg G$ denotes the maximum degree of $G$.
- **Note**: The inequality does not hold for nonempty edgeless graphs ($G = \bot$, $\deg G = 0$, $|V| \ge 1$). Choosing $\sigma \equiv +1$ and $\tau \equiv -1$ yields $|W_{\sigma,\tau}| = 0$ and $|D_{\sigma,\tau}| = |V|$, so $|W_{\sigma,\tau}| + |D_{\sigma,\tau}| = |V| > \frac{|V|}{2} = \frac{(0 + 1)|V|}{2}$. In the proof (`Paper_Stability.tex`, lines 480–486), the second branch $|D_{\sigma,\tau}| > |V|/2$ asserts
  $$(\deg G)|V| - (\deg G - 1)|D_{\sigma,\tau}| \le (\deg G)|V| - \frac{\deg G - 1}{2}|V|,$$
  which assumes $\deg G - 1 \ge 0$ (`1 ≤ G.maxDegree`) and reverses sign when $\deg G = 0$ because $-(\deg G - 1) = +1 > 0$.
- **Compiling counterexamples and exact characterization (`Papers/arxiv_2105_00449/Errata.lean`)**:
  - `edgeless_fin_one_counterexample`: on `⊥ : SimpleGraph (Fin 1)` with $\sigma \equiv \mathrm{true}$ and $\tau \equiv \mathrm{false}$, proves $|W_{\sigma,\tau}| + |D_{\sigma,\tau}| = 1 > \frac{1}{2}$.
  - `edgeless_fin_two_counterexample`: on `⊥ : SimpleGraph (Fin 2)` with $\sigma \equiv \mathrm{true}$ and $\tau \equiv \mathrm{false}$, proves $|W_{\sigma,\tau}| + |D_{\sigma,\tau}| = 2 > 1$.
  - `prop_unif_W_add_D_holds_iff`: proves that the uniform bound of Proposition 3.6 holds for all $\sigma, \tau : V \to \mathrm{Bool}$ if and only if `1 ≤ G.maxDegree ∨ IsEmpty V`.
- **Repair and downstream status (`Papers/arxiv_2105_00449/GroundStateStability.lean`)**:
  - `card_linkDiffSet_add_spinDiffSet_le_of_one_le_maxDegree` and `card_linkDiffSet_add_spinDiffSet_le` formalize Proposition 3.6 under the sharp hypothesis `1 ≤ G.maxDegree` (respectively `1 ≤ G.maxDegree ∨ IsEmpty V`).
  - Downstream Theorem 3.7 (`prob_groundState_gap_le_of_orderPreservation`) remains valid unconditionally for **all** finite simple graphs, including nonempty edgeless graphs ($G = \bot$): the $\deg G = 0$ branch is established directly by `isingEnergy_bot_groundState_sub_le`, and verified non-vacuously on `⊥ : SimpleGraph (Fin 2)` in `bot_thmop_deterministic_sanity`.

### 2. Section 4.2 lower bound (`Paper_Stability.tex`, Section 4.2, Equation (4.14), lines 883–886)

- **Compiled statement**: For the $d$-dimensional torus with $N$ vertices, invoking $R_H \ge \sqrt{\sum_b J_b^2}$ (Lemma 3.1) and Cauchy–Schwarz yields
  $$\frac{1}{\sqrt{N}} \sum_b |J_b| \le R_H.$$
- **Note**: Because a $d$-dimensional discrete torus $\prod_{k=0}^{d-1} (\mathbb{Z}/L_k\mathbb{Z})$ with $L_k \ge 3$ has $|E| = dN$ edges (rather than $N$), Lemma 3.1 combined with Cauchy–Schwarz directly yields $(dN)^{-1/2} \sum_b |J_b| \le R_H$ (`sum_abs_div_sqrt_edge_rectTorusGraph_le_totalMargin`, `sum_abs_div_sqrt_edge_le_totalMargin`). Nevertheless, the displayed inequality $N^{-1/2} \sum_b |J_b| \le R_H$ remains valid for every $d \in \mathbb{N}$ and all side lengths $L_k \ge 3$ and is proved in `Papers/arxiv_2105_00449/TorusGeneralizations.lean` (`sum_abs_div_sqrt_card_rectTorusGraph_le_totalMargin`, `sum_abs_div_sqrt_card_le_totalMargin`) via a $3d$-matching decomposition.

## Source & Attribution

- **Title**: *Stability of energy landscape for Ising models*
- **Author(s)**: Bruno Hideki Fukushima-Kimura, Akira Sakai, Hisayoshi Toyokawa, Yuki Ueda
- **Copyright**: Copyright © 2021 Bruno Hideki Fukushima-Kimura, Akira Sakai, Hisayoshi Toyokawa, Yuki Ueda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00449 (`arXiv:2105.00449v2`, updated 2021-08-01); Physica A: Statistical Mechanics and its Applications, Volume 583, 2021, 126208, ISSN 0378-4371
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & axioms**: All declarations live inside `namespace Papers.arxiv_2105_00449`. Every theorem and sanity check is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.
- **Mathematical coverage**: Every definition, lemma, proposition, theorem, corollary, and graph-family comparison from Sections 2, 3 (3.1, 3.2, 3.3, 3.4), and 4 (4.1, 4.2) of `Paper_Stability.tex` is formalized on canonical shared carriers (`SimpleGraph`, `ProbabilityTheory.isingHamiltonian`, `Combinatorics.Chessboard.kingGraph`, `SimpleGraph.piBoxProd`, `SimpleGraph.boxPower`, `ProbabilityTheory.gaussianReal`, `TauCeti.regularizedGamma`, `TauCeti.Probability.chiSquaredMeasure`, `TauCeti.Probability.foldedNormalMeasure`).
- **Formalization note & proof notes**:
  - Proposition 3.6 (Section 3.3) fails on nonempty edgeless graphs (`G.maxDegree = 0`); `card_linkDiffSet_add_spinDiffSet_le` records the sharp amended hypothesis `1 ≤ G.maxDegree ∨ IsEmpty V`, while `prob_groundState_gap_le_of_orderPreservation` (Theorem 3.7) still holds unconditionally for all finite simple graphs via `isingEnergy_bot_groundState_sub_le`. See `## Formalization Notes`.
  - Section 4.2 (Equations (4.13)–(4.14), lines 875–886) is formalized for general rectangular $d$-dimensional discrete tori $\prod_{k=0}^{d-1} (\mathbb{Z}/L_k\mathbb{Z})$ with $L_k \ge 3$ (`rectTorusGraph`) as well as the cubic specialization `torusGraph d (n + 3)`. Invoking Lemma 3.1 with Cauchy–Schwarz on $|E| = dN$ couplings directly yields $(dN)^{-1/2} \sum_b |J_b| \le R_H$ (`sum_abs_div_sqrt_edge_rectTorusGraph_le_totalMargin`), whereas the displayed inequality $N^{-1/2} \sum_b |J_b| \le R_H$ (`sum_abs_div_sqrt_card_rectTorusGraph_le_totalMargin`) holds for all $d \in \mathbb{N}$ and $L_k \ge 3$ and is proved via a $3d$-matching decomposition.
- **Non-theorem figures, tables & open problems**:
  - Section 3.4 Figure 1 (minimum binary-expansion digit plots), Section 4.1 Table 1 (numerical evaluations of the right-hand side of Theorem 4.1), and Section 4.2 Figures 3–4 (stochastic cellular automata simulations of $R_H / N$ in dimensions $1, 2, 3$) are numerical illustrations and are not separate mathematical claims.
  - Section 4.2 notes as an open problem that $\lim_{N \to \infty} R_H / N$ is conjectured to exist almost surely on the $d$-dimensional torus ($d \ge 2$); no theorem in the paper assumes this conjecture.

## Module Architecture

| File | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2105_00449/Defs.lean) | Sections 2–3 | `isingEnergy`, `totalMargin`, `graphSizeParam`, `couplingsEnergy`, `IsPerturbedWithin`, `binaryTrunc`, `IsGroundState`, `spinDiffSet`, `linkDiffSet` |
| [`OrderPreservation.lean`](Papers/arxiv_2105_00449/OrderPreservation.lean) | Sections 2, 3.1 | `sqrt_variance_le_totalMargin`, `sqrt_couplingsEnergy_le_totalMargin`, `order_preservation`, `order_preservation_binaryTrunc` |
| [`GroundStateStability.lean`](Papers/arxiv_2105_00449/GroundStateStability.lean) | Sections 3.2–3.3 | `isingEnergy_groundState_sub_le`, `prob_groundState_gap_le_of_Linfty`, `card_linkDiffSet_le_maxDegree_mul_min`, `card_linkDiffSet_add_spinDiffSet_le`, `isingEnergy_bot_groundState_sub_le`, `prob_groundState_gap_le_of_orderPreservation` |
| [`GraphExamples.lean`](Papers/arxiv_2105_00449/GraphExamples.lean) | Section 3.4 | `one_sub_regularizedGamma_antitone`, `prob_groundState_gap_le_completeGraph`, `completeGraph_bound_comparison`, `maxDegree_kingGraph_rectBoard`, `card_edgeFinset_kingGraph_rectBoard`, `kingGraph_op_sharper_than_Linfty`, `graphSizeParam_lt_starGraph_op`, `starGraph_Linfty_sharper_than_op` |
| [`TorusCompression.lean`](Papers/arxiv_2105_00449/TorusCompression.lean) | Section 4 | `ignoredVerts`, `retainedVerts`, `spliceConfig`, `abs_isingEnergy_sub_splice_le_sum_degree`, `abs_isingEnergy_cycleGraph_sub_splice_le`, `lem41_bounds`, `lem41_tendsto_ae` |
| [`OneDimTorus.lean`](Papers/arxiv_2105_00449/OneDimTorus.lean) | Section 4.1 | `gaussAbsLtProb`, `integral_card_ignoredVerts`, `integral_sq_card_ignoredVerts`, `paleyZygmund_nonneg`, `prob_cycleGraph_compression_inter`, `prob_cycleGraph_compression_pow_le`, `prob_cycleGraph_compression_pow_eventually` |
| [`TorusGeneralizations.lean`](Papers/arxiv_2105_00449/TorusGeneralizations.lean) | Section 4.2 | `rectTorusGraph`, `torusGraph`, `totalMargin_rectTorusGraph_le`, `limsup_totalMargin_rectTorusGraph_ae`, `limsup_totalMargin_torusGraph_ae`, `sum_abs_div_sqrt_edge_rectTorusGraph_le_totalMargin`, `sum_abs_div_sqrt_card_rectTorusGraph_le_totalMargin`, `sum_abs_div_sqrt_card_le_totalMargin` |
| [`Errata.lean`](Papers/arxiv_2105_00449/Errata.lean) | Section 3.3 (Proposition 3.6) | `edgeless_fin_one_counterexample`, `edgeless_fin_two_counterexample`, `prop_unif_W_add_D_holds_iff`, `bot_thmop_deterministic_sanity` |

## Source Correspondence Summary

- **Order Preservation (Section 3.1)**:
  - Lemma 3.1 (`Paper_Stability.tex:278-287`) → `sqrt_couplingsEnergy_le_totalMargin`
  - Theorem 3.2 (`Paper_Stability.tex:318-324`) → `order_preservation` (and nonnegative/binary-truncation forms `order_preservation_nonneg`, `order_preservation_binaryTrunc`)
- **Ground State Stability (Sections 3.2–3.3)**:
  - Lemma 3.3 (`Paper_Stability.tex:359-364`) → `isingEnergy_groundState_sub_le`
  - Theorem 3.4 (`Paper_Stability.tex:390-400`) → `prob_groundState_gap_le_of_Linfty`, `prob_groundState_gap_sub_le_of_Linfty`
  - Equation (3.6) (`Paper_Stability.tex:423-425`) → `isingEnergy_groundState_sub_le_link_spin`
  - Lemma 3.5 (`Paper_Stability.tex:434-440`) → `card_linkDiffSet_le_maxDegree_mul_min`
  - Proposition 3.6 (`Paper_Stability.tex:468-473`) → `card_linkDiffSet_add_spinDiffSet_le` (repaired for `1 ≤ G.maxDegree ∨ IsEmpty V`; counterexamples in `Errata.lean`)
  - Theorem 3.7 (`Paper_Stability.tex:491-496`) → `prob_groundState_gap_le_of_orderPreservation`, `prob_groundState_gap_sub_le_of_orderPreservation`
- **Graph Comparisons (Section 3.4)**:
  - Example 3.8 (`Paper_Stability.tex:530-558`) → `completeGraph_op_param_eq`, `graphSizeParam_completeGraph`, `card_linkDiffSet_completeGraph`, `card_linkDiffSet_add_spinDiffSet_completeGraph_le`, `prob_groundState_gap_le_completeGraph`, `completeGraph_bound_comparison`
  - Example 3.9 (King's graph, $N \times M$, `Paper_Stability.tex:562-581`) → `degree_kingGraph_rectBoard_corner`, `degree_kingGraph_rectBoard_side`, `degree_kingGraph_rectBoard_interior`, `maxDegree_kingGraph_rectBoard`, `card_edgeFinset_kingGraph_rectBoard`, `kingGraph_op_lt_graphSizeParam`, `kingGraph_op_sharper_than_Linfty`
  - Example 3.10 (Star graph, $S_k$, $k \ge 3$, `Paper_Stability.tex:585-598`) → `maxDegree_starGraph`, `graphSizeParam_starGraph`, `graphSizeParam_lt_starGraph_op`, `starGraph_Linfty_sharper_than_op`
- **Perturbed Graphs & Discrete Tori (Section 4)**:
  - Equation (4.12) (`Paper_Stability.tex:700-711, 849-852`) → `abs_isingEnergy_sub_splice_le_sum_degree`
  - Equation (4.5) (`Paper_Stability.tex:713-715`) → `abs_isingEnergy_cycleGraph_sub_splice_le`
  - Lemma 4.2 (`Paper_Stability.tex:718-729`) → `lem41_bounds`, `lem41_tendsto_ae`
  - Lemma 4.3 (`Paper_Stability.tex:746-755`) → `integral_card_ignoredVerts`, `integral_sq_card_ignoredVerts`
  - Theorem 4.1 (`Paper_Stability.tex:659-675`) → `prob_cycleGraph_compression_inter` (Equation (4.2)), `prob_cycleGraph_compression_pow_le`, `prob_cycleGraph_compression_pow_eventually` (Equation (4.3))
  - Section 4.2 Equations (4.13)–(4.14) (`Paper_Stability.tex:875-886`) → `rectTorusGraph`, `totalMargin_rectTorusGraph_le`, `limsup_totalMargin_rectTorusGraph_ae`, `sum_abs_div_sqrt_edge_rectTorusGraph_le_totalMargin`, `sum_abs_div_sqrt_card_rectTorusGraph_le_totalMargin` (and cubic `torusGraph` specializations `totalMargin_torusGraph_le`, `limsup_totalMargin_torusGraph_ae`, `sum_abs_div_sqrt_edge_le_totalMargin`, `sum_abs_div_sqrt_card_le_totalMargin`)

## Verification

Verified on frozen `HEAD` via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2105_00449
lake exe axioms --root Papers
```
