# The Nonexistence of Expansive Actions on Suslinian Continua by Groups of Subexponential Growth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2104.06156v1`.

## Formalization Notes

Source paper: Bingbing Liang, Enhui Shi, Zhiwen Xie, and Hui Xu, *"The nonexistence of expansive
actions on Suslinian continua by groups of subexponential growth"*, `arXiv:2104.06156v1` (2021).

### 1. Nondegeneracy Hypothesis (`[Nontrivial X]`) in Theorem 1.2, Theorem 1.3, and Corollary 1.4

- **Source location (`arXiv:2104.06156v1`)**:
  Section 1, definitions (`main.tex`, lines 131–140), Theorem 1.2
  (lines 155–157), Theorem 1.3 (lines 174–177), and Corollary 1.4
  (lines 183–186); Section 3, proof of Theorem 1.3 (lines 291, 310–319).
- **Description**:
  In Section 1 (`main.tex`, line 131), a *continuum* is defined as a nonempty compact connected
  metric space, and a continuum $X$ is separately defined to be *nondegenerate* if it is not a
  single point (for instance, Lemma 2.5 at line 266 explicitly assumes *"Let $X$ be a nondegenerate
  continuum"*). At line 139, a continuous action $(X, G, \phi)$ on a compact metric space $(X, d)$
  is defined to be *expansive* if there exists $c > 0$ such that for any distinct points
  $x, y \in X$, $\sup_{g \in G} d(gx, gy) > c$.

  In Theorem 1.2, Theorem 1.3, and Corollary 1.4, $X$ is stated to be a
  *Suslinian continuum* without the adjective *nondegenerate* (whereas in `[Kato, J. Math. Soc.
  Japan 42 (1990), p. 631]`, continua are assumed nondegenerate from the outset). When $X$ is a
  one-point continuum, $X$ contains no nondegenerate subcontinua and is therefore Suslinian under
  line 132, while universal quantification over distinct pairs $x \neq y$ in line 139 holds
  vacuously for every $c > 0$; correspondingly, the proof of Theorem 1.3 (`main.tex`, lines 291
  and 310–319) selects a nondegenerate subcontinuum $A \subseteq X$ to construct a nondegenerate
  element $A_1 \in M_1$, which requires $X$ itself to be nondegenerate.
- **Lean counterexample**:
  `Papers.arxiv_2104_06156.punit_isSuslinian_and_isExpansiveAction_one` (together with
  `Papers.arxiv_2104_06156.isExpansiveActionWith_one_punit` and
  `Papers.arxiv_2104_06156.lt_sSup_dist_one_punit`) in `Papers/arxiv_2104_06156/Witnesses.lean`
  verifies on the one-point metric space `PUnit` and the finitely generated nilpotent group
  `Multiplicative ℤ` of subexponential growth that `PUnit` is a nonempty compact connected
  Suslinian metric space (`¬ Nontrivial PUnit`) and that the trivial continuous action
  `1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)` satisfies
  `Homeomorph.IsExpansiveActionWith (1 : Multiplicative ℤ →* (PUnit ≃ₜ PUnit)) 1` as well as the
  verbatim `sSup` separation condition over distinct points $x \neq y$.
- **Formalized statement**:
  Theorem 1.2 (`Papers.arxiv_2104_06156.not_isExpansive_multiplicative_int_of_isSuslinian`,
  `Papers.arxiv_2104_06156.not_isExpansiveAction_multiplicative_int_of_isSuslinian`,
  `Papers.arxiv_2104_06156.not_isTwoSidedExpansive_of_isSuslinian`), Theorem 1.3
  (`Papers.arxiv_2104_06156.not_isExpansive_of_hasSubexponentialGrowth_of_isSuslinian`,
  `Papers.arxiv_2104_06156.not_isExpansiveAction_of_hasSubexponentialGrowth_of_isSuslinian`), and
  Corollary 1.4 (`Papers.arxiv_2104_06156.not_isExpansive_of_fg_isNilpotent_of_isSuslinian`,
  `Papers.arxiv_2104_06156.not_isExpansiveAction_of_fg_isNilpotent_of_isSuslinian`) in
  `Papers/arxiv_2104_06156/MainTheorem.lean` include `[Nontrivial X]` explicitly and are proved
  unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: The nonexistence of expansive actions on Suslinian continua by groups of subexponential growth
- **Authors**: Bingbing Liang, Enhui Shi, Zhiwen Xie, Hui Xu
- **Copyright**: Copyright © 2021 Bingbing Liang, Enhui Shi, Zhiwen Xie, Hui Xu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2104.06156 (`arXiv:2104.06156v1`, 2021-04-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2104_06156/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2104.06156v1`, translating and formalizing the paper's definitions, lemmas, propositions, theorems, corollaries, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2104.06156v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Continua, Suslinian continua, subcontinuum hyperspace | `PaperLib/Topology/Connected/Suslinian.lean` | `TopologicalSpace.IsContinuum`, `TopologicalSpace.Subcontinuum`, `TopologicalSpace.IsSuslinian` |
| §1 Continuous actions & expansiveness | `PaperLib/Dynamics/Topological/ExpansiveAction.lean` | `MulAction.toHomeomorphHom`, `Homeomorph.mulActionOfHom`, `MulAction.IsExpansiveWith`, `MulAction.IsExpansive`, `Homeomorph.IsExpansiveAction` |
| §1 Word-growth function & subexponential growth | `PaperLib/GroupTheory/Amenable/Growth.lean`, `PaperLib/GroupTheory/Growth/Nilpotent.lean` | `Group.wordGrowth`, `Group.growthRate`, `Group.HasSubexponentialGrowth`, `Group.HasSubexponentialGrowth.of_fg_isNilpotent` |
| §1 Theorem 1.2 (Kato's theorem for $\mathbb{Z}$-actions) | `Papers/arxiv_2104_06156/MainTheorem.lean` | `Papers.arxiv_2104_06156.not_isExpansive_multiplicative_int_of_isSuslinian`, `Papers.arxiv_2104_06156.not_isExpansiveAction_multiplicative_int_of_isSuslinian`, `Papers.arxiv_2104_06156.not_isTwoSidedExpansive_of_isSuslinian` |
| §1 Theorem 1.3 (Main Theorem) | `Papers/arxiv_2104_06156/MainTheorem.lean` | `Papers.arxiv_2104_06156.not_isExpansive_of_hasSubexponentialGrowth_of_isSuslinian`, `Papers.arxiv_2104_06156.not_isExpansiveAction_of_hasSubexponentialGrowth_of_isSuslinian` |
| §1 Corollary 1.4 (nilpotent group actions) | `Papers/arxiv_2104_06156/MainTheorem.lean` | `Papers.arxiv_2104_06156.not_isExpansive_of_fg_isNilpotent_of_isSuslinian`, `Papers.arxiv_2104_06156.not_isExpansiveAction_of_fg_isNilpotent_of_isSuslinian` |
| §2.1 Proposition 2.1 (Meyerovitch–Tsukamoto, [MT, Lemma 4.4]) | `Papers/arxiv_2104_06156/Defs.lean`, `PaperLib/Dynamics/Topological/ExpansiveAction.lean` | `Papers.arxiv_2104_06156.exists_compatible_metricSpace_of_isExpansive`, `Papers.arxiv_2104_06156.exists_compatible_metricSpace_of_isExpansiveAction` |
| §2.2 Theorem 2.2 (Kato's characterization, [Kato, Theorem 3.4]) & Proposition 2.3 | `Papers/arxiv_2104_06156/Defs.lean`, `PaperLib/Topology/Connected/Suslinian.lean` | `Papers.arxiv_2104_06156.isCompact_katoSeq`, `Papers.arxiv_2104_06156.smul_katoSeq`, `Papers.arxiv_2104_06156.isSuslinian_iff_exists_lt_omega_one_katoSeq_eq_empty` |
| §2.3 Lemma 2.4 (Nadler's Boundary Bumping, [Nadler, Theorem 5.4]) & Lemma 2.5 | `Papers/arxiv_2104_06156/Defs.lean`, `PaperLib/Topology/Connected/Suslinian.lean` | `Papers.arxiv_2104_06156.exists_mem_frontier_connectedComponentIn_closure`, `Papers.arxiv_2104_06156.one_le_lowerBoxDim_of_isContinuum_nontrivial`, `Papers.arxiv_2104_06156.exists_pairwiseDisjoint_subcontinua_diam_ge` |
| §3 Lemma 3.1 ([Kato, Lemma 2.1]) & Lemma 3.2 ([Kato, Lemma 2.2]) | `Papers/arxiv_2104_06156/Defs.lean`, `PaperLib/Topology/Connected/Suslinian.lean` | `Papers.arxiv_2104_06156.exists_strictMono_ball_clustering`, `Papers.arxiv_2104_06156.exists_subcontinuum_inter_frontier` |
| §3 Claim A & Condition $(\Xi_\alpha)$ collar induction | `Papers/arxiv_2104_06156/Defs.lean`, `Papers/arxiv_2104_06156/CollarInduction.lean` | `Papers.arxiv_2104_06156.eventually_wordGrowth_le_rpow_third_pow`, `Papers.arxiv_2104_06156.exists_wordLength_le_card_diam_ge_of_hasSubexponentialGrowth`, `Papers.arxiv_2104_06156.IsCollarClosed`, `Papers.arxiv_2104_06156.isCollarClosed_katoDerived`, `Papers.arxiv_2104_06156.exists_mem_katoDerived_diam_ge`, `Papers.arxiv_2104_06156.exists_mem_katoSeq_diam_ge_and_isCollarClosed_of_isSuccLimit` |
| §3 Metric invariance & transfinite nonemptiness | `Papers/arxiv_2104_06156/MainTheorem.lean` | `Papers.arxiv_2104_06156.coe_image_katoDerived_eq_of_metricSpace_eq_topologicalSpace`, `Papers.arxiv_2104_06156.coe_image_katoSeq_eq_of_metricSpace_eq_topologicalSpace`, `Papers.arxiv_2104_06156.katoSeq_nonempty_of_isExpansive` |
| §4 Appendix Lemmas 4.1, 4.2, & 4.3 (Frink's Metrization Lemma, [Frink, pp. 134–135; MT, Theorem 4.1]) | `Papers/arxiv_2104_06156/Defs.lean`, `PaperLib/Dynamics/Topological/ExpansiveAction.lean` | `Papers.arxiv_2104_06156.exists_wordLength_le_dist_ge_of_isExpansiveWith`, `Papers.arxiv_2104_06156.separationPremetric_quasiUltrametric`, `Papers.arxiv_2104_06156.limsup_separationPremetric_le`, `Papers.arxiv_2104_06156.isTopologicalBasis_separationPremetric`, `Papers.arxiv_2104_06156.exists_dist_quarter_le_and_le_of_quasiUltrametric` |
| Intended-domain witnesses & hypothesis sharpness | `Papers/arxiv_2104_06156/Witnesses.lean` | `Papers.arxiv_2104_06156.exists_nonabelian_nilpotent_subexponential_nontrivial_action_isSuslinian`, `Papers.arxiv_2104_06156.exists_expansiveAction_not_isSuslinian_continuum`, `Papers.arxiv_2104_06156.exists_expansiveAction_not_connectedSpace_isSuslinian`, `Papers.arxiv_2104_06156.punit_isSuslinian_and_isExpansiveAction_one` |

## Verification Commands

```bash
lake build
lake exe runLinter \
  Papers.arxiv_2104_06156.Defs Papers.arxiv_2104_06156.CollarInduction \
  Papers.arxiv_2104_06156.MainTheorem Papers.arxiv_2104_06156.Witnesses
lake exe module-system \
  Papers.arxiv_2104_06156.Defs Papers.arxiv_2104_06156.CollarInduction \
  Papers.arxiv_2104_06156.MainTheorem Papers.arxiv_2104_06156.Witnesses
```
