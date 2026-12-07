# Improving Lower Bounds for Equitable Chromatic Number (`arXiv:2106.03409v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emanuel Florentin Olariu and Cristian Frăsinaru, *"Improving Lower Bounds for Equitable Chromatic Number"*, Faculty of Computer Science, Alexandru Ioan Cuza University Iași, Technical Report TR 21-01 (`arXiv:2106.03409v1`, June 2021).

## Source & Attribution

- **Title**: *Improving Lower Bounds for Equitable Chromatic Number*
- **Author(s)**: Emanuel Florentin Olariu, Cristian Frăsinaru
- **Copyright**: Copyright © 2021 Emanuel Florentin Olariu, Cristian Frăsinaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03409 (`arXiv:2106.03409v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, background properties, integer linear programming formulations, continuous LP relaxations, Lemmas 1–3, Corollary 1 (with counterexample on $C_5$ and sharp repair), the two-stage lower-bounding algorithm, and the $k \times k$ queen's graph family are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical results**: All formal statements in Sections 1–4.1 and the theoretical lower and exact bounds for the $k \times k$ queen's graph family in Tables 1–2 are formalized and proved, together with a joint non-vacuity witness across all 12 ILP/LP model structures on `queenGraphFin 5`.
- **Empirical solver timings**: Section 4.2 reports Gurobi CPU runtimes on 33 DIMACS benchmark graphs (Tables 1–2); empirical solver timings are outside the scope of mathematical theorem proving.

## Module Structure

| Source Section | Lean Module | Key Declarations (`namespace Papers.arxiv_2106_03409`) |
| :--- | :--- | :--- |
| Sections 2–4 | `Papers/arxiv_2106_03409/Defs.lean` | `nextWeight`, `AsgnEquitableSol`, `RepGCPSol`, `RepGCPRepairedSol`, `IsEquitableIndepSet`, `SetCoverEquitableSol`, `PartialOrderBaseSol`, `PartialOrderGCPSol`, `M1PSol`, `M1PReducedSol`, `M1Sol`, `M1RelaxedSol`, `M2Sol`, `M2RelaxedSol`, `M2PSol`, `queenGraphFin` |
| Section 2 | `Papers/arxiv_2106_03409/BackgroundModels.lean` | `section2_equitable_not_monotone`, `section2_equitable_subgraph_not_monotone`, `section2_equitable_components_not_monotone`, `section2_hajnal_szemeredi`, `section2_equitable_class_card_mem_floor_ceil`, `sum_sub_nextWeight_eq`, `nonempty_asgnEquitableSol_iff_equitablyColorable`, `RepGCPSol.diag_eq_one`, `repGCPSol_counterexample_cycleGraph_five`, `exists_repGCPRepairedSol_sum_diag_eq_chromaticNumber`, `SetCoverEquitableSol.equitablyColorable_of_partition`, `EquitablyColorable.exists_setCoverEquitablePartition`, `setCoverEquitableSol_cover_four_not_equitablyColorable_four` |
| Sections 3.1–3.3 | `Papers/arxiv_2106_03409/PartialOrderingModels.lean` | `partialOrderBaseSolEquivColoring`, `PartialOrderGCPSol.chromaticNumber_le_gcpObj`, `exists_partialOrderGCPSol_obj_eq_chromaticNumber`, `lemma1_colorClass_card`, `nonempty_m1pSol_iff_nonempty_m1pReducedSol`, `nonempty_m1pSol_iff_equitablyColorable`, `lemma2_m1_bigM_valid`, `exists_m1Sol_obj_eq_maxEquitableClassCard`, `maxEquitableClassCard_le_floor_of_m1_relaxed_ub` |
| Section 3.4 | `Papers/arxiv_2106_03409/AssignmentModels.lean` | `M2Sol.isNonemptyEquitable_toColoring`, `M2Sol.obj_le_maxEquitableClassCard`, `lemma2_m2_bigM_valid`, `exists_m2Sol_obj_eq_maxEquitableClassCard`, `M2Sol.toRelaxed`, `maxEquitableClassCard_le_floor_of_m2_relaxed_ub`, `nonempty_m2pSol_iff_equitablyColorable` |
| Sections 3.5 & 4.1 | `Papers/arxiv_2106_03409/BoundsAndMethod.lean` | `nonempty_m1pSol_iff_nonempty_m2pSol`, `exists_m1Sol_obj_iff_exists_m2Sol_obj`, `lemma3_lower_bound`, `lemma3_lower_bound_of_m1_ub`, `lemma3_lower_bound_of_m2_ub`, `lemma3_lower_bound_of_m1_relaxed_ub`, `lemma3_lower_bound_of_m2_relaxed_ub`, `corollary1_counterexample_cycleGraph_five`, `corollary1_repaired_localization`, `stage1_updated_lower_bound`, `nonempty_m2Sol_self_bigM_iff`, `nonempty_m2Sol_self_bigM_iff_equitablyColorable_of_le`, `m2Sol_feasible_four_not_equitablyColorable_four`, `stage2_sequential_lower_bound`, `stage2_exact_equitableChromaticNumber_m2p`, `stage2_exact_equitableChromaticNumber_m2` |
| Section 4.2 | `Papers/arxiv_2106_03409/QueenGraphs.lean` | `maxEquitableClassCard_queenGraphFin_le`, `le_equitableChromaticNumber_queenGraphFin`, `equitableChromaticNumber_queenGraphFin_of_coprime_six`, `joint_non_vacuity_two_stage_method` |
| Umbrella | `Papers/arxiv_2106_03409.lean` | Exports all paper formalization modules under `Papers.arxiv_2106_03409` |

## Formalization Notes

1. **Section 3.5, Corollary 1 — Localization formula for $\beta_{eq}$ (`tr-template_olariu.tex:538-541`, `arXiv:2106.03409v1`)**:
   - The printed statement asserts that for $\beta_1$ equal to the maximum cardinality of an equitable color class, the optimal equitable color-class maximum cardinality $\beta_{eq}$ belongs to $\{\beta \in \mathbb{Z}^* : \lceil n / (\beta - 1) \rceil = \lceil n / \beta_1 \rceil\}$.
   - Because $\beta_{eq} = \beta_=(G) = \lceil n / \chi_=(G) \rceil$ already equals $\beta_1$, $\lceil n / (\beta_{eq} - 1) \rceil$ strictly exceeds $\lceil n / \beta_1 \rceil$ in general (and divides by zero when $\beta_{eq} = 1$). On $C_5$ (`cycleGraph 5`, $n = 5$, $\chi_=(C_5) = 3$, $\beta_1 = \beta_=(C_5) = 2$), $\lceil 5 / (2 - 1) \rceil = 5 \ne 3 = \lceil 5 / 2 \rceil$ (`Papers.arxiv_2106_03409.corollary1_counterexample_cycleGraph_five`).
   - **Repaired localization** (`Papers.arxiv_2106_03409.corollary1_repaired_localization`): for any Stage-1 upper bound $\beta_0 \ge \beta_=(G)$, $\beta_=(G) \le \lceil n / \lceil n / \beta_0 \rceil \rceil \le \beta_0$, and whenever $\beta_=(G) \ge 2$, $\lceil n / \beta_0 \rceil \le \lceil n / \beta_=(G) \rceil \le \chi_=(G) \le \lfloor (n - 1) / (\beta_=(G) - 1) \rfloor < \lceil n / (\beta_=(G) - 1) \rceil$.

2. **Section 2, Representatives model — Constraint `(7)` (`\eqref{rep2}`, `tr-template_olariu.tex:222`, `arXiv:2106.03409v1`)**:
   - The printed inequality $x_{uv} + x_{vw} \le x_{vv}$ for $u, w \in V \setminus \{v\}$ with $uv, vw \notin E$ (combining with `\eqref{rep1}`) forces $x_{vv} = 1$ for every vertex $v \in V$ (`Papers.arxiv_2106_03409.RepGCPSol.diag_eq_one`), making the objective identically $|V|$; on $C_5$ ($\chi(C_5) = 3$), every feasible `RepGCPSol` has objective $5 > 3$ (`Papers.arxiv_2106_03409.repGCPSol_counterexample_cycleGraph_five`).
   - **Repaired formulation** (`Papers.arxiv_2106_03409.RepGCPRepairedSol`): replacing `\eqref{rep2}` with the Jabrayilov–Mutzel (2018) constraints $x_{uv} \le x_{uu}$ ($uv \notin E$) and $x_{uv} + x_{uw} \le x_{uu}$ ($vw \in E$, $uv, uw \notin E$) restores exact soundness and attainment of $\chi(G)$ (`Papers.arxiv_2106_03409.RepGCPRepairedSol.chromaticNumber_le_sum_diag`, `Papers.arxiv_2106_03409.exists_repGCPRepairedSol_sum_diag_eq_chromaticNumber`).

3. **Section 2, Set-covering model — Covering vs. exact partition (`\eqref{set1}`–`\eqref{set3}`, `tr-template_olariu.tex:240-257`, `arXiv:2106.03409v1`)**:
   - With the inequality `\eqref{set1}` ($\sum_{S \ni v} x_S \ge 1$) rather than exact partitioning ($= 1$), a $p$-set cover by equitable independent sets need not induce an equitable $p$-coloring: on $K_{3,3,3}$ at $p = 4$, four overlapping independent sets of sizes $3, 2, 3, 3 \in [\lfloor 9 / 4 \rfloor, \lceil 9 / 4 \rceil]$ satisfy `(8)`–`(10)` even though $K_{3,3,3}$ is not equitably $4$-colorable (`Papers.arxiv_2106_03409.setCoverEquitableSol_cover_four_not_equitablyColorable_four`).
   - **Exact partition equivalence**: requiring exact partitioning (`= 1`) and $p$ selected sets gives exact soundness and completeness for $1 \le p \le |V|$ (`Papers.arxiv_2106_03409.SetCoverEquitableSol.equitablyColorable_of_partition`, `Papers.arxiv_2106_03409.EquitablyColorable.exists_setCoverEquitablePartition`).

4. **Section 4.1, Model `(M2)` as a $p$-equitable feasibility test (`tr-template_olariu.tex:562`, `arXiv:2106.03409v1`)**:
   - The text states that `(M2)` with $k = p$ and $M = \lceil n / p \rceil$ tests whether $G$ admits an equitable $p$-coloring. For $p > \chi_=(G)$, however, `(M2)` can remain feasible via a $u$-equitable coloring with $u < p$: on $K_{3,3,3}$ ($\chi_=(K_{3,3,3}) = 3$, $\lceil 9 / 3 \rceil = \lceil 9 / 4 \rceil = 3$), `(M2)` at $k = 4, M = 3$ is feasible while `(M2P)` at $p = 4$ is infeasible (`Papers.arxiv_2106_03409.m2Sol_feasible_four_not_equitablyColorable_four`).
   - **Sharp characterization & Stage-2 validity**: `Papers.arxiv_2106_03409.nonempty_m2Sol_self_bigM_iff` characterizes exact feasibility of `(M2)` at $k = p, M = \lceil n / p \rceil$. In the Stage-2 sequential scan $p \le \chi_=(G)$, feasibility is exact (`Papers.arxiv_2106_03409.nonempty_m2Sol_self_bigM_iff_equitablyColorable_of_le`), so Stage 2 still certifies $\chi_=(G)$ (`Papers.arxiv_2106_03409.stage2_exact_equitableChromaticNumber_m2`).
