# Characterization of Super-stable Matchings (`arXiv:2105.09602`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Changyong Hu and Vijay K. Garg, *Characterization of
Super-stable Matchings* (`arXiv:2105.09602`), proving all compiled definitions, algorithms,
structural theorems, complexity bounds, and polyhedral integrality results unconditionally under
standard Lean axioms.

## Source & Attribution

- **Title**: *Characterization of Super-stable Matchings*
- **Author(s)**: Changyong Hu, Vijay K. Garg
- **Copyright**: Copyright © 2021 Changyong Hu, Vijay K. Garg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09602 (`arXiv:2105.09602v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All theorems, including the cited preliminary results (Irving 1994, Manlove 2002, Birkhoff 1937,
Gusfield–Irving 1989, incremental dynamic SCC maintenance, and Kunysz 2018), are proved from first
principles inside `namespace Papers.arxiv_2105_09602` on top of `Mathlib` (notably
`Mathlib.Order.Birkhoff`, `Mathlib.Analysis.Convex.KreinMilman`, `Mathlib.Analysis.Convex.Birkhoff`,
and `Mathlib.Combinatorics.Hall.Finite`) and `CslibFrontier`
(`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound` for asymptotic `Cslib.CostIsBigO`
bounds).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2105_09602.lean` | Root re-export module for `Papers.arxiv_2105_09602` |
| `Papers/arxiv_2105_09602/Defs.lean` | `SMTIInstance`, `SMPOInstance`, super-/strong-stability, dominance, strict successors, men–women symmetry |
| `Papers/arxiv_2105_09602/RingOfSets.lean` | Finite rings of sets, Birkhoff representation (Theorem 4), chain invariance (Theorem 9), minimal-difference poset (Theorem 10) |
| `Papers/arxiv_2105_09602/Preliminaries.lean` | Irving–Manlove $O(m)$ algorithm (Theorem 1), invariant matched vertices (Theorem 2), indifference uniqueness (Lemma 3), distributive lattice and `P`-sets |
| `Papers/arxiv_2105_09602/Irreducible.lean` | Algorithm 1 (Lemmas 5–6, Theorem 7) and $O(n m^2)$ irreducible poset construction (Theorem 8) |
| `Papers/arxiv_2105_09602/IncrementalSCC.lean` | Online incremental SCC maintenance with sink-SCC resets in $O(m n)$ amortized work |
| `Papers/arxiv_2105_09602/MaximalSequenceState.lean` | Algorithm 2 state, invariants, amortization credit, and core structural lemmas (Lemmas 11–15) |
| `Papers/arxiv_2105_09602/MaximalSequence.lean` | Algorithm 2 transitions, termination, correctness (Theorem 16), and $O(m n)$ running time (Theorem 17) |
| `Papers/arxiv_2105_09602/Rotations.lean` | Rotations, exposure, Type 1 / tie-aware Type 2 precedence graph, and transitive-closure characterization (`transGen_rotEdge_iff_diffPrec`) |
| `Papers/arxiv_2105_09602/RotationPoset.lean` | $O(m n)$ rotation-poset construction algorithm and complexity proof (Theorem 18) |
| `Papers/arxiv_2105_09602/SuperStablePolytope.lean` | Integrality of `FSUSM(G)` (Theorem 19, Lemma 20, Corollaries 21–22), self-duality (Section 5.1, Lemma 23), and partial-order preferences (Section 5.2, Lemma 24) |
| `Papers/arxiv_2105_09602/StronglyStablePolytope.lean` | Direct Hall's-theorem integrality proof for `SSM(G)` (Section 5.3, Theorem 25, Lemma 26) |
| `Papers/arxiv_2105_09602/Witnesses.lean` | Concrete non-degenerate `SMTIInstance`, `SMPOInstance`, and `RingOfSets` witnesses, plus compiling witnesses for `## Formalization Notes` |

## 1:1 Coverage of Compiled Claims

Every declaration below lives inside `namespace Papers.arxiv_2105_09602` (prefix omitted for
readability). Source line numbers refer to `main.tex`
(`arXiv:2105.09602`).

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| **Theorem 1** (`main.tex:76-78`, $O(m)$ man-optimal algorithm) | `SMTIInstance.manOptimalAlg`, `SMTIInstance.manOptimalAlg_spec`, `SMTIInstance.manOptimalAlg_cost_le`, `SMTIInstance.manOptimalAlg_cost_isBigO` |
| **Theorem 2** (`thm: super-stable-vertex`, `main.tex:80-82`) | `SMTIInstance.same_matchedMen_of_isSuperStable`, `SMTIInstance.same_matchedWomen_of_isSuperStable` |
| **Lemma 3** (`lem:super-stable-diff`, `main.tex:84-86`) | `SMTIInstance.eq_of_manIndiff_isSuperStable`, `SMTIInstance.eq_of_womanIndiff_isSuperStable` |
| Dominance & distributive lattice (`main.tex:91`, §2–§3) | `SMTIInstance.strictDominates_of_dominates_ne`, `SMTIInstance.SuperStableMatching` (`DistribLattice`), `SMTIInstance.pSet_manJoin`, `SMTIInstance.pSet_manMeet` |
| **Theorem 4** (`main.tex:116-119`, Birkhoff ring of sets) | `RingOfSets.orderIsoLowerSetIrreducibles_of_empty_mem`, `RingOfSets.orderIsoNonemptyLowerSetIrreducibles`, `RingOfSets.orderIsoLowerSetJoinIrreducibles` |
| **Algorithm 1** (`alg:man-super-stable`, `main.tex:125-147`) | `SMTIInstance.reducedInstance`, `SMTIInstance.manOptimalEdgeAlg`, `SMTIInstance.manOptimalEdgeCost` |
| **Lemma 5** (`lem:super-stable-necc`, `main.tex:149-156`) | `SMTIInstance.eraseEdge_isSuperStable_reducedInstance` |
| **Lemma 6** (`lem:super-stable-suff`, `main.tex:158-163`) | `SMTIInstance.insertEdge_isSuperStable_of_reducedInstance`, `SMTIInstance.not_exists_edgeMatching_of_no_reduced` |
| **Theorem 7** (`main.tex:165-170`, $O(m)$ $(m,w)$-matching) | `SMTIInstance.manOptimalEdgeAlg_spec`, `SMTIInstance.manOptimalEdgeCost_le`, `SMTIInstance.manOptimalEdgeCost_isBigO` |
| **Theorem 8** (`main.tex:172-177`, $O(n m^2)$ irreducible poset) | `SMTIInstance.irreduciblePosetAlg`, `SMTIInstance.irreduciblePosetAlg_spec`, `SMTIInstance.irreduciblePosetCost_le`, `SMTIInstance.irreduciblePosetCost_isBigO` |
| **Theorem 9** (`main.tex:183-185`, chain diff invariance) | `RingOfSets.chainDiffs_eq_of_saturatedChain`, `RingOfSets.chainDiffSet_eq_of_saturatedChains` |
| **Theorem 10** (`main.tex:187-189`, minimal-difference poset) | `RingOfSets.orderIsoLowerSetMinimalDifferences`, `SMTIInstance.orderIsoLowerSetMinimalDiff` |
| **Algorithm 2** (`alg:seq-super-stable`, `main.tex:199-237`) | `SMTIInstance.seqInit`, `SMTIInstance.stepExpand`, `SMTIInstance.stepPrune`, `SMTIInstance.stepRotate`, `SMTIInstance.seqStep`, `SMTIInstance.seqRun`, `SMTIInstance.computeMaximalSequence` |
| **Lemma 11** (`lem:update`, `main.tex:241-246`) | `SMTIInstance.not_superBlocking_of_dominates_update` |
| **Lemma 12** (`lem:delete_dominate`, `main.tex:248-256`) | `SMTIInstance.SeqInv.not_mem_stable_of_removeEdge1` |
| **Lemma 13** (`lem:delete_equal`, `main.tex:258-263`) | `SMTIInstance.SeqInv.not_mem_stable_of_removeEdge2` |
| **Lemma 14** (`lem:strict`, `main.tex:265-272`) | `SMTIInstance.SeqInv.rotateMatching_isStrictSuccessor` |
| **Lemma 15** (`lem:necc`, `main.tex:274-281`) | `SMTIInstance.SeqInv.exists_active_sink_scc_of_ne_womanOpt`, `SMTIInstance.SeqInv.isPerfectOnSCC_of_sink_ready` |
| **Theorem 16** (`main.tex:283-288`, Algorithm 2 correctness) | `SMTIInstance.computeMaximalSequence_spec`, `SMTIInstance.computeMaximalSequence_isMaximalChain` |
| **Theorem 17** (`main.tex:291-297`, Algorithm 2 $O(m n)$) | `SMTIInstance.seqAlgCost_le`, `SMTIInstance.seqAlgCost_isBigO` |
| Section 4.3 Rotation DAG (`main.tex:299-313`) | `SMTIInstance.rotMinus`, `SMTIInstance.rotPlus`, `SMTIInstance.IsRotationExposed`, `SMTIInstance.RotEdge`, `SMTIInstance.transGen_rotEdge_iff_diffPrec` |
| **Theorem 18** (`main.tex:316-321`, $O(m n)$ rotation poset) | `SMTIInstance.buildRotationPoset`, `SMTIInstance.buildRotationPoset_spec`, `SMTIInstance.buildRotationPosetCost_le`, `SMTIInstance.buildRotationPosetCost_isBigO` |
| **Theorem 19** (`thm:susm`, `main.tex:326-337`) | `SMTIInstance.extremePoints_fractionalSuperStable`, `SMTIInstance.fractionalSuperStable_eq_convexHull` |
| **Lemma 20** (`lem:susm-equal`, `main.tex:343-353`) | `SMTIInstance.unique_minimal_and_sum_eq_one` |
| **Corollaries 21–22** (`main.tex:363-370`) | `SMTIInstance.bijection_posMen_FW_and_sum_eq_one`, `SMTIInstance.bijection_posWomen_FU_and_sum_eq_one` |
| **Lemma 23** (Self-Duality, `main.tex:395-416`) | `SMTIInstance.weak_duality_superStable`, `SMTIInstance.selfDuality_dualFeasible`, `SMTIInstance.selfDuality_obj_eq`, `SMTIInstance.selfDuality_primal_optimal`, `SMTIInstance.selfDuality_dual_optimal` |
| Section 5.2 Partial Orders & **Lemma 24** (`main.tex:418-436`) | `SMPOInstance.unique_minimal_and_sum_eq_one_po`, `SMPOInstance.extremePoints_fractionalSuperStablePO`, `SMPOInstance.fractionalSuperStablePO_eq_convexHull` |
| **Theorem 25** (`thm:ssm`, `main.tex:441-452`, Hall proof) | `SMTIInstance.extremePoints_fractionalStronglyStable`, `SMTIInstance.fractionalStronglyStable_eq_convexHull` |
| **Lemma 26** (`lem:ssm-equal`, `main.tex:462-476`) | `SMTIInstance.mem_minimal_and_sum_ge_ssm` |

## Formalization Notes

Three minor precision issues in the compiled text of `arXiv:2105.09602` (`main.tex`) were
clarified and repaired cleanly during formalization; each is accompanied by a compiling witness
theorem in `Papers/arxiv_2105_09602/Witnesses.lean` under standard Lean axioms.

1. **Theorem 4 (`main.tex:116-119`, Birkhoff representation when $\emptyset \notin \mathcal{F}$)**:
   Theorem 4 states a one-to-one correspondence between all closed subsets (lower sets) of
   $I(\mathcal{F}) = \{F(a) : a \in B\}$ and $\mathcal{F}$. That bijection requires
   $\emptyset \in \mathcal{F}$ (so that the empty lower set represents $F_0 = \emptyset$); when
   $F_0 \neq \emptyset$—which occurs for the $P$-set ring $\mathcal{F} = \{P(M) : M \in \mathcal{M}_G\}$
   whenever super-stable matchings are nonempty (`note1_empty_notMem_pSetRing`)—$F_0$ itself belongs
   to $I(\mathcal{F})$, giving one extra (empty) lower set (`note1_birkhoff_no_bijection_all_lowerSets`
   on `note1Ring = {{0}, {0, 1}}`). In `RingOfSets.lean`, we prove all three sharp statements:
   the literal bijection under $\emptyset \in \mathcal{F}$ (`orderIsoLowerSetIrreducibles_of_empty_mem`),
   the bijection with nonempty lower sets of $I(\mathcal{F})$ (`orderIsoNonemptyLowerSetIrreducibles`),
   and the standard Birkhoff bijection with all lower sets of join-irreducibles
   $I^*(\mathcal{F}) = I(\mathcal{F}) \setminus \{F_0\}$ (`orderIsoLowerSetJoinIrreducibles`).

2. **Algorithm 2 `remove-edge-2` (`main.tex:222-225`, retaining unexamined tied edges in $G_d$)**:
   Line `line:remove-edge-2` (`main.tex:223-224`) states to delete all lowest-ranked edges in
   $E_c \cup E'$ incident to any multiply-engaged woman $w \in S$. If an unexamined tied edge
   $(m_3, w) \in E'$ (with $m_3 \notin S$) is deleted from $E'$ without ever entering $G_d$, then
   $m_3$ can later skip past $w$ and form an isolated sink SCC $S'$ whose rotation yields a
   matching super-blocked by $(m_3, w)$ (`note3_naive_removeEdge2_exposes_blocking_edge` on the
   $5 \times 5$ instance `note3SMTI`). Recording a per-woman strict upper bound `banRank : B → ℕ`
   (`stepPrune` in `MaximalSequence.lean`) keeps $(m_3, w)$ in `rem` so that it enters $G_d$ while
   still barring rank $\ge \mathrm{banRank}(w)$ edges from $E_c$, making Algorithm 2 unconditionally
   sound while preserving the $O(m n)$ time bound (Theorems 16–17).

3. **Section 4.3 Type 2 rotation edges (`main.tex:304, 311`, tie-aware lower bound and $w \neq w_2$)**:
   The prose in `main.tex:304` swaps $w_{i-1}$ and $w_i$ in "$w_{i-1} \prec_{m_i} w \preceq_{m_i} w_i$"
   and does not exclude $w = w_{\mathrm{new}}$ (the partner to which $\rho$ moves $m_i$); without
   excluding $(m, w) \in \rho^+$, a rotation $\rho_2$ that later promotes $w$ above $m$ creates a
   reverse edge $(\rho_2, \rho_1)$ contradicting $\rho_1 \prec \rho_2$
   (`note2_unrestricted_rotEdge2_reverses_diffPrec` on `witnessSMTI`). In addition, `main.tex:311`
   labels only men $m$ *strictly* between $m_i$ and $m_{i-1}$ on $w_i$'s list, whereas when ties
   are present a man $m \neq m_i$ tied with $m_i$ ($m =_{w_i} m_i \prec_{w_i} m_{i-1}$) can
   super-block eliminating $\rho$ before $\rho'$, so omitting the weak lower bound misses genuine
   precedence relations (`note2_strictRotEdge2_misses_diffPrec` on `note2SMTI`). Excluding
   $(m, w) \in \rho^+$ and using the tie-aware condition $m_1 \preceq_w m \prec_w m_2$ (`RotEdge2`
   in `Rotations.lean`) yields an exact $O(m)$-edge generating DAG whose transitive closure is
   identically $(D(\mathcal{M}_G), \prec)$ (`transGen_rotEdge_iff_diffPrec`, Theorem 18).
