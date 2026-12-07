# Asymmetric Circular Graph with Hosoya Index and Negative Continued Fractions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2105.08277v2` (*Carpathian Math. Publ.* 10 (2021), No. 3, 608–618),
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
external megatheorems and zero unproved conjecture hypotheses.

## Formalization Notes

The notes below record statement discrepancies and typographical notes encountered while formalizing
Takao Komatsu, *"Asymmetric Circular Graph with Hosoya Index and Negative Continued Fractions"*
(`arXiv:2105.08277v2`, `main.tex`), together with their Lean 4
counterexamples on finite loopless multigraphs and amended statements proved under standard Lean
axioms.

---

### 1. Vertex-Deletion Sum in Lemma 2(2) (``, `main.tex` line 297)

#### Compiled source statement
In Section 3 (`main.tex`, lines 294–301), Lemma 2 states:
1. *"If $e = u v$ is an edge of a graph $G$, then $Z(G) = Z(G - e) + Z(G - \{u, v\})$."*
2. *"If $v$ is a vertex of a graph $G$, then $Z(G) = Z(G - v) + \sum_{u v} Z(G - u v)$, where the
   summation extends over all vertices adjacent to $v$."*

#### Discrepancy and compiling counterexamples
Item (1) uses $G - e$ for edge deletion and $G - \{u, v\}$ for deleting the endpoint pair $\{u, v\}$.
In item (2), writing $G - u v$ without braces and summing unweightedly over vertices $u$ adjacent to
$v$ fails under both literal readings in the paper's loopless multigraph setting (positive integer
bond multiplicities):

- **Edge-deletion reading (`G - e`)**: Even on the connected simple $3$-vertex path
  $S_3 = D_3(1, 1, 1; 1, 1)$ at its middle vertex $v$, $Z(S_3) = 3$, whereas deleting incident
  edges gives
  $$Z(S_3 - \{v\}) + \sum_{e \in I(v)} Z(S_3 - \{e\}) = 1 + (2 + 2) = 5 \neq 3.$$
  Formalized in `Papers.arxiv_2105_08277.hosoyaIndex_pathThree_ne_edgeDeletion_sum`
  (`Papers/arxiv_2105_08277/CircularGraphs.lean`).
- **Unweighted adjacent-vertex reading (`G - {v, u}` summed over `u ~ v`)**: On the connected
  loopless $2$-vertex double-bond multigraph $D_2(1, 1; 2)$ at $v = 0$, $Z(D_2(1, 1; 2)) = 3$,
  whereas summing once per adjacent vertex $u$ gives
  $$Z(G - \{v\}) + \sum_{u \sim v} Z(G - \{v, u\}) = 1 + 1 = 2 \neq 3.$$
  Formalized in `Papers.arxiv_2105_08277.hosoyaIndex_doubleBond_ne_unweighted_neighbor_sum`
  (`Papers/arxiv_2105_08277/CircularGraphs.lean`).

#### Amended statements
`Papers/arxiv_2105_08277/CircularGraphs.lean` proves all three exact vertex-deletion identities:
- **Simple graphs**: $Z(G) = Z(G - \{v\}) + \sum_{u \sim v} Z(G - \{v, u\})$
  (`Papers.arxiv_2105_08277.hosoyaIndex_vertex_deletion_simple`).
- **Loopless multigraphs (incident-edge sum)**:
  $Z(G) = Z(G - \{v\}) + \sum_{e \in I_G(v)} Z(G - \mathrm{ends}(e))$
  (`Papers.arxiv_2105_08277.hosoyaIndex_vertex_deletion_incidence`).
- **Loopless multigraphs (multiplicity-weighted neighbor sum)**:
  $Z(G) = Z(G - \{v\}) + \sum_{u \sim v} \mu_G(v, u) \, Z(G - \{v, u\})$
  (`Papers.arxiv_2105_08277.hosoyaIndex_vertex_deletion_neighbors`).

---

### 2. Unreduced-Pair Evaluation vs. Scalar Rational Substitution in Lemma 3 (``, `main.tex` lines 443–456)

#### Compiled source statement
In Section 4 (`main.tex`, lines 443–456), Lemma 3 lets
$$A_i = \frac{P_i}{Q_i} = 1 + \cfrac{d_1}{c_1 + \ddots + \cfrac{d_i}{c_i}}$$
be a positive rational number for positive integers $c_j, d_j$, and states that for positive
integers $a_h$ ($h \neq i$) and $b_h$,
$${\rm Z}\bigl({\rm D}_n(a_0, \dots, a_{i-1}, A_i, a_{i+1}, \dots, a_{n-1}; b_1, \dots, b_{n-1})\bigr) = p_{n-1}\,,$$
*"where a positive integer $a_i$ in (\ref{pnqn}) is replaced by $A_i$."*

#### Discrepancy and compiling counterexamples
1. **Scalar substitution into (\ref{rec:pn})**: Replacing the integer parameter $a_i$ by the
   rational number $A_i = P_i / Q_i \in \mathbb{Q}$ in the scalar three-term recurrence (\ref{rec:pn})
   omits a factor of $Q_i$:
   - For $n = 2$ and interior spine index $i = 1 \ge 1$ with $a_0 = 2$, $b_1 = 1$, and branch
     $D_2(1, 2; 1)$ ($c_1 = 2, d_1 = 1$, $A_1 = 3/2$), the combined graph is the $5$-vertex path
     with $Z = 8$, whereas the scalar recurrence (\ref{rec:pn}) gives
     $p_1 = a_0 A_1 + b_1 = 2 \cdot \frac{3}{2} + 1 = 4 \neq 8$
     (`Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondWithBranch_interior_ne_continuantNum_rat`
     in `Papers/arxiv_2105_08277/RadialGraph.lean`).
   - At $n = 1$ and $i = 0$ with branch $D_2(1, 2; 1)$ ($A_0 = 3/2$), $Z = 3$ whereas
     $p_0 = A_0 = 3/2 \notin \mathbb{Z}$
     (`Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondWithBranch_head_ne_continuantNum_rat`).
2. **Fraction cancellation**: Even when evaluating (\ref{pnqn}) as numerator-denominator pairs,
   canceling $\gcd(P_i, Q_i)$ changes the numerator (as noted in Section 3 Remark (1)): on
   $D_2(2, A_1; 1)$ with branch $D_3(1, 2, 2; 2, 2)$ ($P = 10, Q = 6$, $A_1 = 5/3$), $Z = 26$,
   whereas substituting the reduced pair $(5, 3)$ yields $13 \neq 26$
   (`Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondWithBranch_ne_reduced_pair`).
3. **Index reuse**: Lemma 3 writes the same letter $i$ for both the spine attachment index
   ($0 \le \mathrm{idx} < n$, applied at $\mathrm{idx} = 0$ on lines 441, 493, and 521) and the
   continued-fraction length of the attached branch.

#### Amended statement
Decoupling the spine attachment index `idx : Fin n` from the branch length `m + 1` and evaluating
the branched continued fraction via Remark (1)'s unreduced pair arithmetic (`evalBranchedCFPair`,
replacing $(a_{\mathrm{idx}}, 1)$ with the unreduced pair $(P, Q) = (Z(H), Z(H - \{w_0\}))$) gives
the exact Hosoya index and root-deleted denominator at every spine index `0 ≤ idx < n`:
- `Papers.arxiv_2105_08277.hosoyaPair_caterpillarBondWithBranch`
- `Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondWithBranch`
- `Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondWithSubCaterpillar`

---

### 3. Minor Typographical Notes in Section 4 Examples (`main.tex` lines 458 and 528)

- **Bond-multiplicity order in prose (`main.tex` line 458)**: Line 458 writes $D_3(2, 3, 3; 3, 2)$
  in prose, whereas every diagram and continued-fraction evaluation on lines 461–539 uses
  $2 + \cfrac{2}{3 + 3/3} = \frac{30}{12}$, corresponding to bond order $(b_1, b_2) = (2, 3)$, i.e.
  $D_3(2, 3, 3; 2, 3)$ with $Z = 30$ (`hosoyaIndex_iceCrystalRadialGraph_examples`). Reversing the
  bonds to $(3, 2)$ gives $Z(D_3(2, 3, 3; 3, 2)) = 31 \neq 30$
  (`Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondGraph_swapped_ice_arm`).
- **Intermediate head term for $m = 3$ (`main.tex` line 528)**: Line 528 writes
  $4 + \cfrac{2}{3 + 3/3} + \cfrac{2}{3 + 3/3} + \cfrac{2}{3 + 3/3} = 3 + \frac{6}{12} + \frac{6}{12} + \frac{6}{12} = \frac{9504}{1728}$,
  where `3` on the right-hand side of the first equality is a typographical slip for `4`; unreduced
  addition with head `4` gives $(9504, 1728)$, whereas head `3` gives $(7776, 1728)$
  (`Papers.arxiv_2105_08277.iterUnreducedAdd_four_six_twelve` in `PointedWedge.lean`).

## Source & Attribution

- **Title**: *Asymmetric Circular Graph with Hosoya Index and Negative Continued Fractions*
- **Author(s)**: Takao Komatsu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.08277 (`arXiv:2105.08277v2` / `arXiv:2105.08277`); Carpathian Math. Publ. 10 (2021), No.3, 608--618
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, remark transformation, worked chemical/crystal example,
and proof step in `main.tex` (`arXiv:2105.08277v2`) is formalized on
Mathlib's canonical `Graph` multigraph and `SimpleGraph` carriers under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). Statement discrepancies in Lemma 2(2) and Lemma 3
(together with two minor typographical notes in Section 4's worked illustrations) are documented
with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

### Shared Multigraph Hosoya Prerequisites (`PaperLib`)
- `PaperLib.Combinatorics.MatchingEnumeration.MultigraphHosoya`: matching sets, `k`-matching
  counts $p(G, k)$, Hosoya index $Z(G)$, and vertex-saturated counts $Z_{\mathrm{sat}}(G, v)$ on
  Mathlib's `Graph α β`; identification with `SimpleGraph.hosoyaIndex`; single-edge, loop, and
  parallel-bundle deletion recurrences; and vertex-deletion neighbor/incidence expansions.
- `PaperLib.Combinatorics.MatchingEnumeration.MultigraphHosoyaWedge`: multiplicativity across
  vertex-disjoint compatible unions, factorization over `Graph.ConnectedComponent`, bilinear
  pointed-wedge amalgamation formulas at a cut vertex, and loop/multiplicity sharpness
  counterexamples.

### Paper Formalization (`Papers.arxiv_2105_08277`)
- `Papers/arxiv_2105_08277.lean`: top-level umbrella module re-exporting all six paper modules.
- `Papers/arxiv_2105_08277/ContinuedFractions.lean`: generalized and negative continued fraction
  continuant recurrences (`continuantNum`, `continuantDen`, `negContinuantNum`, `negContinuantDen`),
  equivalence with `GenContFract.convs` (`genContFractOfSeq_convs_eq`), unreduced fraction
  arithmetic (`unreducedAdd`, `unreducedSub`, `evalGenCFPair`, `evalNegCFPair`), Remark (2)
  positive continued-fraction conversion (`evalGenCFPair_remark2_eq_lucasRecSeq`), and Binet
  characteristic-root closed forms (`lucasRecSeq_eq_binet`).
- `Papers/arxiv_2105_08277/CaterpillarBond.lean`: caterpillar-bond multigraphs
  `caterpillarBondGraph` ($D_n(a_0, \dots, a_{n-1}; b_1, \dots, b_{n-1})$), Lemma 1
  (`hosoyaIndex_caterpillarBondGraph`), root-deleted denominator identity
  (`hosoyaIndex_deleteVerts_head_caterpillarBondGraph`), simple-caterpillar isomorphism and
  continued-fraction formula (`hosoyaIndex_caterpillarGraph_eq_continuantNum`,
  `coprime_continuantNum_continuantDen_one`), and path Fibonacci formula (`hosoyaIndex_pathGraph`).
- `Papers/arxiv_2105_08277/CircularGraphs.lean`: Gutman–Polansky deletion and component identities
  (Lemma 2: `hosoyaIndex_deleteEdge`, `hosoyaIndex_vertex_deletion_simple`,
  `hosoyaIndex_vertex_deletion_incidence`, `hosoyaIndex_vertex_deletion_neighbors`,
  `hosoyaIndex_prod_connectedComponents`) and multigraph counterexamples, general ring-bond
  multigraph decomposition (`hosoyaIndex_ringBondGraph_decomp`), uniform circular multigraphs
  `uniformCircularGraph` ($C_{n,a,b}$), vertex/edge preservation and caterpillar-bond reduction
  (`hosoyaIndex_uniformCircularGraph_eq_caterpillarBondGraph`), monocycle Lucas formula
  (`hosoyaIndex_cycleGraph`, `hosoyaIndex_cyclohexane`), and cyclic comb graphs (`CU_n`, `CV_n`).
- `Papers/arxiv_2105_08277/StaggeredRing.lean`: staggered non-uniform circular multigraphs
  `staggeredRingGraph` ($U_{n,m}^{(r,s)}$), ring-opening decomposition
  (`hosoyaIndex_staggeredRingGraph_decomp`), auxiliary subgraph recurrences `staggeredSubgraphSeqF`
  and `staggeredSubgraphSeqG`, Theorem 1 (`evalNegCFConst_staggeredRingGraph`,
  `hosoyaIndex_staggeredRingGraph_div_eq_negCF`, `hosoyaIndex_staggeredRingGraph_eq_binet`),
  Remark (2) positive caterpillar-bond correspondence
  (`hosoyaIndex_staggeredRingGraph_eq_remark2_caterpillarBond`), Kekulé benzene evaluation
  (`benzeneGraph`, $Z = 301$), and OEIS sequences (`A056236`, `A228569`, `A228842`, `A094433`,
  `A074601`).
- `Papers/arxiv_2105_08277/PointedWedge.lean`: unreduced branched and multidimensional continued
  fraction evaluators (`evalBranchedCFPair`, `iterUnreducedAdd`, `evalMultiDimCFPair`,
  `periodic2DCFPair`), pointed-wedge amalgamation (`pointedWedge`), bond-bundle prepending
  (`prependBondBundle`), and `m`-fold radial multigraphs (`mFoldRadialGraph`).
- `Papers/arxiv_2105_08277/RadialGraph.lean`: combined branched caterpillar-bond multigraphs
  (`caterpillarBondWithBranch`, Lemma 3 unreduced-pair formulas `hosoyaPair_caterpillarBondWithBranch`
  and `hosoyaIndex_caterpillarBondWithSubCaterpillar`, plus scalar-rational and fraction-reduction
  counterexamples), inductive branched/radial multigraphs (`BranchedGraph`, `branchedRadialGraph`),
  Theorem 2 (`hosoyaIndex_mFoldRadialGraph_caterpillarBondGraph`, `hosoyaIndex_branchedRadialGraph`),
  ice-crystal radial graphs ($m = 1, 2, 3, 8$ and general $m$), and periodic two-dimensional
  continued-fraction radial crystals (`periodicRadialCrystal`, $Z = 143118495$ at depth $3$ for
  $a_0 = b = 2$).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2105_08277`) |
|:--- |:--- |
| §1 Path Fibonacci formula $Z(S_n) = F_{n+1}$ | `hosoyaIndex_pathGraph` |
| §1–2 Monocycle Lucas formula $Z(C_n) = L_n$, $C_6$ | `hosoyaIndex_cycleGraph`, `hosoyaIndex_cycleGraph_contracted_caterpillarBond`, `hosoyaIndex_cyclohexane` |
| §1 Simple caterpillar formula `\eqref{caterpillar-cf}` | `hosoyaIndex_caterpillarGraph_eq_continuantNum`, `coprime_continuantNum_continuantDen_one` |
| §2 Continuants `\eqref{rec:pn}`–`\eqref{rec:qn}` | `continuantNum`, `continuantDen`, `genContFractOfSeq_convs_eq` |
| §2 Lemma 1 (``): $Z(D_n) = p_{n-1}$ | `caterpillarBondGraph`, `hosoyaIndex_caterpillarBondGraph`, `hosoyaIndex_deleteVerts_head_caterpillarBondGraph` |
| §2 Uniform circular $C_{n,a,b}$ & cyclic combs $CU_n, CV_n$ | `uniformCircularGraph`, `hosoyaIndex_uniformCircularGraph_eq_caterpillarBondGraph`, `hosoyaIndex_cyclicUniCombGraph`, `hosoyaIndex_cyclicCombGraph`, `hosoyaIndex_uniformCircularGraph_four_three_three` |
| §3 Lemma 2 (``): deletion & component formulas | `hosoyaIndex_deleteEdge`, `hosoyaIndex_vertex_deletion_simple`, `hosoyaIndex_vertex_deletion_incidence`, `hosoyaIndex_vertex_deletion_neighbors`, `hosoyaIndex_prod_connectedComponents` |
| §3 Theorem 1 (``): $U_{n,m}^{(r,s)}$ negative CF & Binet form | `staggeredRingGraph`, `hosoyaIndex_staggeredRingGraph_decomp`, `evalNegCFConst_staggeredRingGraph`, `hosoyaIndex_staggeredRingGraph_div_eq_negCF`, `hosoyaIndex_staggeredRingGraph_eq_binet` |
| §3 Remark (1) & Remark (2) positive $D_{2n-1}$ conversion | `unreducedAdd_remark_ex1`, `unreducedAdd_remark_ex2`, `hosoyaIndex_staggeredRingGraph_eq_remark2_caterpillarBond` |
| §3 Benzene $C_6H_6 = U_{3,1}^{(2,1)}$ & OEIS sequences | `benzeneGraph`, `hosoyaIndex_benzeneGraph`, `hosoyaIndex_benzeneGraph_binet`, `staggeredRingSeq_oeis_A056236`, `staggeredRingSeq_oeis_related` |
| §4 Lemma 3 (``): combined branched $D_n$ | `caterpillarBondWithBranch`, `hosoyaPair_caterpillarBondWithBranch`, `hosoyaIndex_caterpillarBondWithBranch`, `hosoyaIndex_caterpillarBondWithSubCaterpillar` |
| §4 Ice-crystal radial family $(18m + 12) \cdot 12^{m-1}$ | `iceCrystalRadialGraph`, `hosoyaIndex_iceCrystalRadialGraph`, `hosoyaIndex_iceCrystalRadialGraph_examples` |
| §4 Theorem 2 (``): $m$-fold radial graphs | `mFoldRadialGraph`, `hosoyaIndex_mFoldRadialGraph_caterpillarBondGraph`, `branchedRadialGraph`, `hosoyaPair_branchedRadialGraph`, `hosoyaIndex_branchedRadialGraph` |
| §4 Periodic 2D continued fraction radial crystal | `periodic2DCFPair`, `periodicRadialCrystal`, `hosoyaIndex_periodicRadialCrystal`, `hosoyaIndex_periodicRadialCrystal_two_two_three` |
