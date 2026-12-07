# A Lattice Structure for Ancestral Configurations Arising from the Relationship Between Gene Trees and Species Trees (`arXiv:2111.10456v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Egor Lappo and Noah A. Rosenberg, *"A lattice structure for ancestral
configurations arising from the relationship between gene trees and species trees"*
(`arXiv:2111.10456v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2111_10456`.

## Source & Attribution

- **Title**: *A lattice structure for ancestral configurations arising from the relationship between gene trees and species trees*
- **Author(s)**: Egor Lappo, Noah A. Rosenberg
- **Copyright**: Copyright © 2023 Egor Lappo, Noah A. Rosenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10456 (`arXiv:2111.10456v3`); DOI: https://doi.org/10.1016/j.dam.2023.09.033; arXiv `q-bio.PE` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, propositions, theorems, corollaries, concrete small-tree tables, and family
enumerations from the compiled preprint (`arXiv:2111.10456v3`, Sections 2–9) are formalized on
shared `BinaryTreeShape`, `Digraph`, and `DistribLattice` / `BoundedOrder` carriers under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or
unproved conjecture hypotheses:

- **Sections 2–3 (`Defs.lean`, `Realizations.lean`, `Basic.lean`)**: leaf-labeled rooted binary
  trees (`IsLeafLabeledTree`), bijective label matching (`HasMatchingLabels`), evolutionary
  realizations $\mathcal{R}(G, S)$ (`Realization`), node and root ancestral configurations
  $C(v, G, S, R)$, $C(v, G, S)$, $C(G, S)$, and $C(S)$, the coalescence partial order $\prec$
  (`CoalescesStep`, `ConfigLe`), the order isomorphism with downward-closed coalescence ideals
  (`rootConfigOrderIsoIdeals`), Proposition 1 (`instBoundedOrderRootConfig`,
  `instDistribLatticeRootConfig`, `root_ancestral_configs_are_bounded_lattice`), and the 6-leaf
  realizations and 10-element lattice of Figure 1 (`fig1Tree`, `fig1_realizationA_configs`,
  `fig1_realizationB_configs`, `fig1_rootConfigs_eq`).
- **Sections 4–5 (`HasseDiagrams.lean`, `BranchingCounts.lean`, `LabeledHistories.lean`,
  `SteelFormula.lean`)**: Hasse digraphs $D(L)$ and $D(S)$ (`hasseDigraph`, `treeDigraph`),
  characterization of the covering relation via single coalescences (`covBy_iff_coalescesStep`),
  lineage-count grading (`configsOfCard`, `sum_numConfigsOfCard`), subtree embeddings
  $C(S|_e) \hookrightarrow C(S)$ and $D(S|_e) \hookrightarrow D(S)$
  (`subtreeRootConfigOrderEmbedding`, `subtreeDigraphEmbedding`), Proposition 2
  (`maximalChainEquivDigraphPath`), Theorem 3 (`maximalChainEquivLabeledHistory`,
  `digraphPathEquivLabeledHistory`), Steel's hook-length formula (`steel_formula_leafCard_div`,
  `steel_formula_card_leafFinset_div`), and caterpillar / caterpillar-like families $\mathcal{C}_n$
  and $S_k$.
- **Section 6 (`SmallTreeExamples.lean`)**: concrete Hasse-diagram gradings and maximal chains for
  Figures 3 and 4, canonical nonplanar unlabeled tree shapes (`UnlabeledTreeShape`,
  `SameUnlabeledTopology`, `sameUnlabeledTopology_iff_unlabeledCanonical_eq`), invariance of
  $c(S)$ and $h(S)$ under unlabeled isomorphism, and exhaustive verification of $(c(S), h(S))$ across
  all 23 unlabeled topologies of size $3 \le n \le 7$ (Table 1) and all 23 unlabeled topologies of
  size $n = 8$ (Table 2).
- **Sections 7–8 (`DigraphProducts.lean`, `StructureTheorem.lean`, `PathInterleaving.lean`,
  `TreeFamilies.lean`)**: configuration tensor product $\otimes$ and recursive set/cardinality
  identities (`matchingAncestralConfigs_branch`, `numMatchingAncestralConfigs_branch`), digraph
  Cartesian product $\square$ (`digraphBoxProd`), caterpillar-like maximal nodes
  (`HasCaterpillarLikeMaxNode`, `hasCaterpillarLikeMaxNode_treeDigraph_iff`), $\widehat{D}$,
  $\widecheck{D}$, and $\widehat{\square}$ operators, Theorem 6 (`treeDigraphWithMax_branch_iso`,
  `treeDigraph_branch_iso`), Proposition 7 (`HatBoxTerm`, `exists_hatBoxTerm_iso_treeDigraph`),
  Proposition 8 proved via Cartesian-product path interleaving (`digraphPath_hatBox_caterpillar_card`,
  `numLabeledHistories_branch_shiftCaterpillar`, `numLabeledHistories_branch_caterpillar`), closed
  forms and Tables 3–7 for pseudocaterpillars $\mathcal{P}_n$, bicaterpillars $\mathcal{C}_{p,q}$,
  lodgepoles $\mathcal{L}_n$, modified lodgepoles $\mathcal{M}_n$, and balanced trees
  $\mathcal{B}_n$, and non-associativity of $\widehat{\square}$ (`hatBox_not_associative`,
  `not_iso_balancedTree3_modLodgepoleTree3`).
- **Section 9 (`Nonmatching.lean`, `NonmatchingPairs.lean`)**: antipodal leaves and lineages
  (`AreAntipodalLeaves`, `AreAntipodalLineages`, `HasAntipodalDescendants`), Proposition 10
  (`rootAncestralConfigs_subset_matchingAncestralConfigs`), Theorem 11 (`maxNonmatchingConfig`,
  `existsUnique_maxNonmatchingConfig`, `instDistribLatticeNonmatchingRootConfig`,
  `nonmatchingDigraphEmbedding`, `mem_rootAncestralConfigs_iff_exists_isChain`,
  `mem_rootAncestralConfigs_and_treeDigraph_adj_iff_exists_isChain`), the Figure 15 nonmatching
  8-leaf pair (`fig15_nonmatching_summary`), Corollary 12
  (`forall_numRootAncestralConfigs_le_iff_antipodalLeaves`, `antipodalLeaves_iff_same_root_split`),
  nonmatching labeled histories $H(G, S)$ and $h(G, S)$, Example 13 counterexamples and repaired
  theorems, and the Disanto–Rosenberg (2017) inequality $c(\mathcal{P}_n, \mathcal{C}_n) >
  c(\mathcal{C}_n, \mathcal{C}_n)$ for $n \ge 6$.

Two minor typographical and statement discrepancies in `arXiv:2111.10456v3` (in Section 8.4 and
Section 9, Example 13) are documented with machine-checked counterexamples and repaired theorems in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2111_10456.lean` | Top-level umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2111_10456/Defs.lean` | Leaf-labeled binary trees, subtree sets, and coalescence ideals |
| `Papers/arxiv_2111_10456/Realizations.lean` | Evolutionary realizations $\mathcal{R}(G, S)$ and node/root ancestral configurations |
| `Papers/arxiv_2111_10456/Basic.lean` | Coalescence poset $\prec$, bounded distributive lattice on $C(S)$ (Proposition 1), and Figure 1 |
| `Papers/arxiv_2111_10456/HasseDiagrams.lean` | Hasse digraphs $D(S)$, covering characterization, grading, subtree embeddings, and Proposition 2 |
| `Papers/arxiv_2111_10456/BranchingCounts.lean` | List shuffles, branching count recurrence $c(S)$, caterpillars $\mathcal{C}_n$, and families $S_k$ |
| `Papers/arxiv_2111_10456/LabeledHistories.lean` | Labeled histories $H(S)$ and bijections with maximal chains and Hasse paths (Theorem 3) |
| `Papers/arxiv_2111_10456/SteelFormula.lean` | Branching recurrence for $h(S)$ and Steel's hook-length formula |
| `Papers/arxiv_2111_10456/SmallTreeExamples.lean` | Figures 3–4, unlabeled tree isomorphism, and exhaustive Tables 1–2 ($3 \le n \le 8$) |
| `Papers/arxiv_2111_10456/DigraphProducts.lean` | Configuration tensor product $\otimes$, digraph Cartesian product $\square$, and $\widehat{D}$ / $\widecheck{D}$ / $\widehat{\square}$ |
| `Papers/arxiv_2111_10456/StructureTheorem.lean` | Recursive digraph decomposition (Theorem 6), $\widehat{\square}$-generation (Proposition 7), and caterpillar paths |
| `Papers/arxiv_2111_10456/PathInterleaving.lean` | Leaf-relabeling invariance and Cartesian-product path interleaving |
| `Papers/arxiv_2111_10456/TreeFamilies.lean` | Pseudocaterpillars, bicaterpillars, Proposition 8, lodgepoles, modified lodgepoles, balanced trees, and Tables 3–7 |
| `Papers/arxiv_2111_10456/Nonmatching.lean` | Antipodal leaves/lineages, Proposition 10, Theorem 11, Figure 15, and Corollary 12 |
| `Papers/arxiv_2111_10456/NonmatchingPairs.lean` | Node-configuration bridges, $H(G, S)$, Example 13 counterexamples/repairs, and Disanto–Rosenberg inequality |

## Formalization Notes

This section records statement and typographical discrepancies identified in the compiled preprint
Egor Lappo and Noah A. Rosenberg, *A lattice structure for ancestral configurations arising from
the relationship between gene trees and species trees*, `arXiv:2111.10456v3` (`main.tex`), together
with their machine-checked counterexamples and repaired statements in `Papers.arxiv_2111_10456`.

---

### 1. Section 8.4 (Modified Lodgepole Family): Symbol $h(\mathcal{M}_n)$ Printed in Place of $c(\mathcal{M}_n)$

- **Compiled statement (Section 8.4)**: For the modified lodgepole family $\mathcal{M}_n$, the text
  writes
  > "The number of nodes in the diagrams, or the number of root ancestral configurations, as
  > calculated by eq. (3), is $h(\mathcal{M}_n) = 3 \times 2^n - 2$. The number of paths, or
  > number of labeled histories, is $h(\mathcal{M}_n) = (2n)!!$ by eq. (1)..."
- **Discrepancy and counterexample**: The symbol $h(\mathcal{M}_n)$ (labeled-history count) is
  printed in the first sentence in place of $c(\mathcal{M}_n)$ (root ancestral configuration
  count, as correctly labeled in Table 6 immediately below). On the family `modLodgepoleTree n`
  ($\mathcal{M}_n$), the theorem
  `Papers.arxiv_2111_10456.numLabeledHistories_modLodgepoleTree_ne_numConfigs`
  (`Papers/arxiv_2111_10456/TreeFamilies.lean`) proves that for every $n \ge 1$,
  $$h(\mathcal{M}_n) = (2n)!! \neq 3 \cdot 2^n - 2.$$
- **Repaired statements**: `Papers.arxiv_2111_10456.numMatchingAncestralConfigs_modLodgepoleTree`
  proves $c(\mathcal{M}_n) = 3 \cdot 2^n - 2$, and
  `Papers.arxiv_2111_10456.numLabeledHistories_modLodgepoleTree` proves
  $h(\mathcal{M}_n) = (2n)!!$.

---

### 2. Section 9, Example 13: Root-Split Mismatch for $(\mathcal{P}_n, \mathcal{C}_n)$ ($n \ge 5$)

- **Compiled statement (Section 9, Example 13)**:
  > "The pair $(G, S) = (\mathcal{P}_n, \mathcal{C}_n)$ with $n \ge 5$ satisfies the property in
  > Corollary 12, and therefore $c(\mathcal{P}_n, \mathcal{C}_n) = c(\mathcal{P}_n, \mathcal{P}_n)$."
- **Discrepancy and counterexample**: In Section 8.1 (Equation (5)), $\mathcal{P}_n$ is defined as
  the $(n, n)$-pseudocaterpillar tree, whose root decomposes its $n$ leaves into an $(n - 2)$-leaf
  caterpillar subtree and a $2$-leaf cherry. By contrast, every caterpillar tree $S$ on $n$ leaves
  (`IsCaterpillarTree S`) has at least one single-leaf child at the root, decomposing its $n$
  leaves into subsets of sizes $n - 1$ and $1$. For all $n \ge 4$ (and in particular all $n \ge 5$),
  $\{n - 2, 2\} \neq \{n - 1, 1\}$, so no caterpillar species tree $S$ with bijectively matching
  leaf labels can share the same set of antipodal leaf pairs as $\mathcal{P}_n$. In
  `Papers/arxiv_2111_10456/NonmatchingPairs.lean`:
  - `Papers.arxiv_2111_10456.example13_caterpillar_counterexample_all_labelings` proves that for
    every $n \ge 4$ and every caterpillar species tree $S$ (`IsCaterpillarTree S`) with
    bijectively matching leaf labels to `pseudocaterpillarTree n` ($\mathcal{P}_n$), $(G, S)$ does
    not have the same antipodal leaf pairs as $(G, G)$ and satisfies the strict inequality
    $c(\mathcal{P}_n, S) < c(\mathcal{P}_n, \mathcal{P}_n) = 2(n - 2)$.
  - `Papers.arxiv_2111_10456.example13_counterexample` evaluates the canonical pair
    $(\mathcal{P}_n, \mathcal{C}_n)$ for $n \ge 5$, showing
    $c(\mathcal{P}_n, \mathcal{C}_n) = n - 2 < 2(n - 2) = c(\mathcal{P}_n, \mathcal{P}_n)$ (while
    for the relabeled caterpillar `disantoCaterpillar n` of Disanto and Rosenberg (2017) cited in
    Section 9, `numRootAncestralConfigs_pseudocaterpillarTree_disantoCaterpillar` and
    `disanto_rosenberg_pseudocaterpillar_caterpillar_gt` give
    $c(\mathcal{P}_n, S) = 2(n - 3) < 2(n - 2)$ for $n \ge 4$ and
    $c(\mathcal{P}_n, S) = 2(n - 3) > n - 1 = c(S, S)$ for $n \ge 6$).
- **Repaired statements (`Papers/arxiv_2111_10456/NonmatchingPairs.lean`)**: Both natural repairs
  for $n \ge 5$ are formalized and proved:
  1. **General $(n, p)$-pseudocaterpillars with $4 \le p \le n - 1$**:
     `Papers.arxiv_2111_10456.example13_pPseudocaterpillar_caterpillar` proves that for every
     $n \ge 5$ and $4 \le p \le n - 1$, $G = \mathrm{pPseudocaterpillar}\ n\ p$ is non-caterpillar
     ($G \neq \mathcal{C}_n$), has bijectively matching leaf labels with $\mathcal{C}_n$, shares
     the $(n - 1, 1)$ root leaf decomposition of $\mathcal{C}_n$, and satisfies Corollary 12 with
     $c(G, \mathcal{C}_n) = c(G, G) = n + p - 4$.
  2. **Nonmatching species tree partner for $\mathcal{P}_n$**:
     `Papers.arxiv_2111_10456.example13_repaired_pseudocaterpillar` proves that for every
     $n \ge 5$, pairing $G = \mathcal{P}_n$ with the nonmatching species tree
     $S_n = (\mathcal{P}_{n-2}, (n - 2, n - 1)) \neq \mathcal{P}_n$
     (`repairedPseudocaterpillarSpeciesTree n`) preserves the $(n - 2, 2)$ root leaf decomposition
     and yields $c(\mathcal{P}_n, S_n) = c(\mathcal{P}_n, \mathcal{P}_n) = 2(n - 2)$.
