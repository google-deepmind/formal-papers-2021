# On the Hat Guessing Number and Guaranteed Subgraphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Bradshaw, *On the hat guessing number and guaranteed subgraphs* (`arXiv:2109.13422v2`).

## Source & Attribution

- **Title**: *Hat guessing number and guaranteed subgraphs* (compiled TeX title: *On the hat guessing number and guaranteed subgraphs*)
- **Author(s)**: Peter Bradshaw
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.13422 (`arXiv:2109.13422v2` / `arXiv:2109.13422`); arXiv math.CO (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

Every theorem, lemma, quantitative upper bound, guaranteed-subgraph corollary, and open-question implication in Sections 1–4 of `arXiv:2109.13422v2` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems. All paper-specific declarations live in `namespace Papers.«arxiv-2109.13422»` on Mathlib's `SimpleGraph V` carrier:

1. **Forbidden tree subgraphs (Section 1, Theorem 1.1; Section 2, Lemma 2.1, Theorem 2.2, and Equation (1))**:
   - Bounded-degree independent-set peeling: if $U \subseteq V(G)$ is an independent set of vertices of degree at most $r \ge 1$ and $\mathrm{HG}(G \setminus U) < \ell$ ($\ell \ge 2$), then $\mathrm{HG}(G) \le \ell^r$.
   - Combining Farnik's Lovász Local Lemma maximum-degree bound $\mathrm{HG}(G) < e t$, the $(|V(T)| - 1)$-colorability of $T$-free finite graphs, and greedy leaf extension in high-degree induced subgraphs yields the explicit bound $N(h, t) < (e t)^{2^{4 t^h} t^{4 h t^h}}$ for graphs forbidding $t$-ary trees of height $h$, and hence a uniform constant upper bound $\mathrm{HG}(G) \le N(T)$ for every finite $T$-free graph (as well as every finite forest-free graph).
2. **Bounded circumference via two-guess block decompositions and treedepth (Section 1, Theorem 1.2; Section 3, Lemmas 3.1–3.5, Equation (2), and Theorem 3.6)**:
   - Reduction of the single-guess hat guessing number $\mathrm{HG}(G)$ on an arbitrary finite graph to the modified two-guess hat guessing number $\mathrm{HG}_2(B)$ across its blocks $B$ ($\mathrm{HG}(G) \le \max_B \mathrm{HG}_2(B)$), yielding in particular $\mathrm{HG}(G) \le 16$ for all finite cactus graphs.
   - Menger/Dirac path-cycle inequality $2 \ell \le c(c - 1)$ (giving a cycle of length $> \sqrt{2 \ell}$) and depth-first search spanning tree closures, proving $\mathrm{treedepth}(G) \le \lfloor \frac{1}{2} c^2 \rfloor$ for finite $2$-vertex-connected graphs of circumference $c$.
   - Two-guess Sylvester recurrence $a_0 = 1$, $a_{n+1} = 1 + 2 \prod_{i=0}^n a_i$, Golomb's constant $\theta \in (2.5533, 2.5534)$ with $a_n \le \theta^{2^{n-1}} + \frac{1}{2} < (64/25)^{2^{n-1}} + \frac{1}{2}$, the treedepth bound $\mathrm{HG}_2(G) < a_{\mathrm{treedepth}(G)}$, and the bounded-circumference bound
     $$\mathrm{HG}(G) < \left(\frac{64}{25}\right)^{2^{\lfloor \frac{1}{2} c^2 \rfloor - 1}} + \frac{1}{2}$$
     for all $c \in \mathbb{N}$ whenever every cycle of $G$ has length at most $c$.
3. **Guaranteed subgraphs and open questions (Section 1 and Section 4, Questions 4.1–4.2)**:
   - Any indexed family of finite graphs with unbounded hat guessing number contains every finite tree (and forest) and arbitrarily long cycles as subgraphs.
   - Formalization of Question 4.1 (`ForbiddenSubgraphHatGuessingQuestion`) and Question 4.2 (`LargeGirthHatGuessingQuestion`, via `SimpleGraph.egirth` together with its equivalence on non-acyclic graphs via `SimpleGraph.girth`), the unconditional acyclic direction of Question 4.1, and the proof that an affirmative answer to Question 4.2 implies an affirmative answer to Question 4.1.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2109.13422.lean` | Top-level umbrella re-exporting all five modules |
| `Papers/arxiv_2109_13422/DegreeAndIndepSet.lean` | Coloring characterization of $\mathrm{HG}(G) < q$, $\mathrm{HG}(K_n) = n$, forest bound $\mathrm{HG}(G) \le 2$, Farnik's LLL degree bound $\mathrm{HG}(G) < e t$, Lemma 2.1 independent-set peeling, and paw-graph witness |
| `Papers/arxiv_2109_13422/ForbiddenTree.lean` | Folklore tree-chromatic bound, perfect $t$-ary trees (`perfectKaryTree`, `IsKaryTreeOfHeight`), Theorem 2.2, Equation (1), Theorem 1.1, guaranteed tree/forest subgraphs, Section 4 open questions & girth reduction, and $C_4$ claw-free witness |
| `Papers/arxiv_2109_13422/TwoGuessAndBlocks.lean` | Modified two-guess hat game (`TwoHatStrategy`, `twoHatGuessingNumber`), list-cardinality invariance, Lemmas 3.1–3.3, two-guess LLL bound, cactus bound $\mathrm{HG}(G) \le 16$, and two-triangle cactus witness |
| `Papers/arxiv_2109_13422/TreedepthAndDirac.lean` | Rooted tree height & ancestor closure $\mathrm{cl}(T)$, `treedepth`, DFS spanning trees, Lemma 3.4 (Dirac), Lemma 3.5 (treedepth $\le \frac{1}{2} c^2$), Sylvester & two-guess Sylvester sequences, Golomb's constant $\theta$, Equation (2), and $K_{2,3}$ witness |
| `Papers/arxiv_2109_13422/BoundedCircumference.lean` | He–Li single-guess treedepth bound, Theorem 3.6 ($\mathrm{HG}_2(G) < a_d$), Theorem 1.2 (all `c : ℕ` `rpow`/`floor`, natural-power, Golomb-constant, and existential forms), guaranteed cycle subgraphs, and $K_{2,3}$ / cactus witnesses |

## Source-to-Lean Correspondence

| Paper Reference | Lean Declaration(s) (`Papers.«arxiv-2109.13422»`) |
|:--- |:--- |
| Section 1, Feige's clique formula & coloring characterization | `hatGuessingNumber_completeGraph`, `hatGuessingNumber_lt_iff_forall_strategy` |
| Section 1, Forest & maximum-degree bounds | `hatGuessingNumber_le_two_of_isAcyclic`, `hatGuessingNumber_lt_exp_mul_of_forall_ncard_neighborSet_lt`, `hatGuessingNumber_lt_exp_mul_maxDegree_add_one` |
| Section 1, Guaranteed subgraphs in unbounded families | `exists_isContained_of_unbounded_hatGuessingNumber_isTree`, `exists_isCycle_length_ge_of_unbounded_hatGuessingNumber`, `exists_cycleGraph_isContained_of_unbounded_hatGuessingNumber` |
| Theorem 1.1 (`\label{thm:main}`) | `exists_hatGuessingNumber_le_of_free_isTree`, `exists_hatGuessingNumber_le_of_not_nonempty_copy` |
| Theorem 1.2 (`\label{thm:circ}`) | `hatGuessingNumber_lt_of_forall_isCycle_length_le`, `hatGuessingNumber_lt_of_circumference_le`, `hatGuessingNumber_lt_golombTheta_of_forall_isCycle_length_le`, `exists_hatGuessingNumber_le_of_forall_isCycle_length_le` |
| Lemma 2.1 (`\label{lem:IS}`) | `hatGuessingNumber_le_pow_of_isIndepSet`, `hatGuessingNumber_le_pow_of_isIndepSet_degree` |
| Theorem 2.2 (`\label{thm:t-ary}`) & Equation (1) (`\label{Nht}`) | `exists_hatGuessingNumber_lt_of_free_karyTree`, `exists_hatGuessingNumber_lt_of_free_perfectKaryTree`, `hatGuessingNumber_lt_karyTreeHatBound`, `karyTreeHatBound_le_exp_sum`, `karyTreeHatBound_lt_triple_exp`, `hatGuessingNumber_lt_triple_exp_of_free_perfectKaryTree` |
| Section 3, Two-guess game & list-cardinality invariance | `TwoHatStrategy`, `twoHatGuessingNumber`, `AdversaryWinsLists`, `AdversaryWinsTwoLists`, `adversaryWinsLists_iff_of_card_eq`, `adversaryWinsTwoLists_iff_of_card_eq` |
| Lemma 3.1 (`\label{lem:2}`) | `adversaryWinsLists_of_two_and_twoHatGuessingNumber_add_one`, `adversaryWinsLists_of_two_le_and_add_one_le` |
| Lemma 3.2 (`\label{lem:rus}`) | `hatGuessingNumber_le_of_subgraph_union_cutVertex`, `hatGuessingNumber_le_of_subgraph_union_inter_singleton` |
| Lemma 3.3 (`\label{lem:blocks}`) & cactus bound | `hatGuessingNumber_le_of_forall_isBlock`, `twoHatGuessingNumber_cycleGraph_le_sixteen`, `hatGuessingNumber_le_sixteen_of_isCactus` |
| Lemma 3.4 (`\label{lem:Dirac}`) | `exists_isCycle_sqrt_two_mul_lt_length`, `exists_isCycle_sqrt_two_mul_lt_of_hasPath`, `two_mul_length_le_circumference_mul_sub_one` |
| Lemma 3.5 (`\label{lem:td}`) | `exists_dfs_tree_le_treeClosure`, `treedepth_le_half_circumference_sq`, `treedepth_le_circumference_sq_div_two` |
| Section 3.2, He–Li bound & Equation (2) (`\label{eqn:theta}`) | `sylvesterSeq`, `hatGuessingNumber_lt_sylvesterSeq`, `twoGuessSylvesterSeq`, `golombTheta`, `golombTheta_bounds`, `twoGuessSylvesterSeq_le_golombTheta`, `twoGuessSylvesterSeq_lt_sixty_four_div_twenty_five` |
| Theorem 3.6 (`\label{thm:td}`) | `adversaryWinsTwoLists_treeClosure`, `twoHatGuessingNumber_lt_twoGuessSylvesterSeq`, `twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_le`, `twoHatGuessingNumber_lt_twoGuessSylvesterSeq_of_treedepth_eq` |
| Question 4.1 (`\label{q:H}`), Question 4.2 (`\label{q:girth}`), & girth reduction | `ForbiddenSubgraphHatGuessingQuestion`, `LargeGirthHatGuessingQuestion`, `largeGirthHatGuessingQuestion_iff_girth`, `bounded_hatGuessingNumber_of_isAcyclic`, `forbiddenSubgraphQuestion_of_largeGirthQuestion` |
