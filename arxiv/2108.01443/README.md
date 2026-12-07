# `arxiv-2108.01443`: Inertia Indices of a Complex Unit Gain Graph in Terms of Matching Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yong Lu and Qi Wu, *"Inertia indices of a complex unit gain graph in terms of matching number"* (`arXiv:2108.01443v1`, `main.tex`), developed inside `namespace Papers.arxiv_2108_01443` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Inertia indices of a complex unit gain graph in terms of matching number*
- **Author(s)**: Yong Lu, Qi Wu
- **Copyright**: Copyright © 2021 Yong Lu, Qi Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01443 (`arXiv:2108.01443v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Key Formalization Highlights

- **100% compiled coverage**: Every compiled definition, lemma, theorem, and specialization remark in `main.tex` (Sections 1–3) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: Built directly over `SimpleGraph`, `SimpleGraph.UnitGain`, `SimpleGraph.SimpleCycle`, `Matrix.IsHermitian.posInertia`/`negInertia`, `SimpleGraph.maxMatchingSize`/`matchingNumber`, `SimpleGraph.cyclomaticNumber`, `SimpleGraph.IsPendant`, and `SimpleGraph.IsUnicyclic`.
- **Natural generalizations**: Lemma 2.2, Theorem 3.1, Lemma 3.6, Lemma 3.7, and Theorems 3.8–3.11 are established without requiring connectedness (alongside `_of_connected` and `_of_isUnicyclic` theorems matching the source statements verbatim).
- **Statement discrepancies and repairs**: Lemma 2.6(c) (`c(G - x) ≤ c(G) - 2`) has a formal counterexample (`K₄ - e` at `lemma_2_6_c_counterexample`), sharp structural repairs (`lemma_2_6_c_repaired_structural`, `lemma_2_6_c_repaired`), and a theta-branch rescue (`exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint`) that restores Lemma 3.3(c) and all downstream proofs. See [`## Formalization Notes`](#formalization-notes).
- **Identifier convention**: In the compiled source paper, Section 2 runs sequentially through Lemma 2.5 (followed by Lemma 2.6) and Section 3 runs sequentially through Theorem 3.1, Lemmas 3.2–3.7, and Theorems 3.8–3.11. Lean declaration names such as `lemma_2_13`, `lemma_3_3`–`lemma_3_8`, and `theorem_3_9`–`theorem_3_12` retain the internal LaTeX label suffixes from `main.tex` for stability; the correspondence table below maps every compiled paper number to its Lean declaration(s).

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2108_01443
lake exe axioms --module Papers.arxiv_2108_01443
```

## Module Map

| File | Mathematical contents |
| :--- | :--- |
| [`Papers/arxiv_2108_01443.lean`](Papers/arxiv_2108_01443/) | Root export (`Papers.arxiv_2108_01443`) importing all eleven leaf modules |
| [`Papers/arxiv_2108_01443/Defs.lean`](Papers/arxiv_2108_01443/Defs.lean) | `unitGainInduce`, `unitGainSum`, `joinByEdge`, `joinByEdgeGain`, `posInertiaIndex`, `negInertiaIndex`, `CycleType` (Types A–E), `IsQuasiPendant`, `IsPendantCycle`, `cycleVertSet` ($O(G)$), `cycleIncidentEdgeSet` ($F(G)$), `PairwiseDisjointCycles`, `cycleQuotient` ($T_G$), `IsClassG` ($\mathfrak{G}$), and optimality predicates |
| [`Papers/arxiv_2108_01443/GraphPrelims.lean`](Papers/arxiv_2108_01443/GraphPrelims.lean) | `maxMatchingSize_eq_matchingNumber`, component additivity, Lemmas 2.1–2.3, Lemma 2.6(a)–(b), `lemma_2_6_c_counterexample`, sharp repairs, and theta-branch rescue |
| [`Papers/arxiv_2108_01443/CycleQuotient.lean`](Papers/arxiv_2108_01443/CycleQuotient.lean) | Acyclicity/bipartiteness of $T_G$, Lemma 2.4 (`lemma_2_4`), and Lemma 2.5 (`lemma_2_13`) |
| [`Papers/arxiv_2108_01443/InertiaPrelims.lean`](Papers/arxiv_2108_01443/InertiaPrelims.lean) | Lemma 2.8 (`lemma_2_8_typeA`–`lemma_2_8_typeE`, `lemma_2_8`), Lemma 2.9 (`lemma_2_9_a`–`lemma_2_9_c`), Lemma 2.10 (`lemma_2_10`), Lemma 2.11 (`lemma_2_11`), and Lemma 2.12 (`lemma_2_12`) |
| [`Papers/arxiv_2108_01443/MainBounds.lean`](Papers/arxiv_2108_01443/MainBounds.lean) | Theorem 3.1 (`theorem_3_1`), Lemma 3.2 (`lemma_3_3`, `lemma_3_3_n`), Lemma 3.3 (`lemma_3_4_a`–`lemma_3_4_c`, `lemma_3_4_n_*`), Lemma 3.4 (`lemma_3_5`, `lemma_3_5_n`), and Lemma 3.5 (`lemma_3_6`, `lemma_3_6_of_isUnicyclic`, `lemma_3_6_n`, global forcing) |
| [`Papers/arxiv_2108_01443/PendantCycles.lean`](Papers/arxiv_2108_01443/PendantCycles.lean) | Disjoint-sum optimality equivalences, `isTree_cycleQuotient_of_connected`, pendant/pendant-cycle dichotomy in $\mathfrak{G}$, and `iso_joinByEdge_of_isPendantCycle` |
| [`Papers/arxiv_2108_01443/PendantCycleReduction.lean`](Papers/arxiv_2108_01443/PendantCycleReduction.lean) | Pullback optimality equivalences and Lemma 3.6 (`lemma_3_7_a`–`lemma_3_7_f`, `lemma_3_7`) |
| [`Papers/arxiv_2108_01443/QuotientTransport.lean`](Papers/arxiv_2108_01443/QuotientTransport.lean) | Cycle, cycle-type, and cycle-quotient transport under graph isomorphisms and disjoint sums |
| [`Papers/arxiv_2108_01443/OptimalMatchings.lean`](Papers/arxiv_2108_01443/OptimalMatchings.lean) | Bridge-joined (`joinByEdge`) cycle/quotient decomposition and Lemma 3.7 (`lemma_3_8`) |
| [`Papers/arxiv_2108_01443/OptimalityCharacterization.lean`](Papers/arxiv_2108_01443/OptimalityCharacterization.lean) | Theorems 3.8–3.11 (`theorem_3_9`–`theorem_3_12` and connected variants `theorem_3_9_of_connected`–`theorem_3_12_of_connected`) |
| [`Papers/arxiv_2108_01443/SpecializationsAndWitnesses.lean`](Papers/arxiv_2108_01443/SpecializationsAndWitnesses.lean) | Remark 3.12 (simple, signed, and mixed graph specializations) and non-vacuity/sharpness witnesses |

## Source-to-Lean Correspondence

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2108_01443` | Status |
| :--- | :--- | :--- |
| Section 1 unit gain & graph ops (`main.tex:54-67`) | `unitGainInduce`, `unitGainSum`, `joinByEdge`, `joinByEdgeGain`, `posInertiaIndex`, `negInertiaIndex`, `IsQuasiPendant`, `IsPendantCycle`, `cycleVertSet`, `cycleIncidentEdgeSet`, `PairwiseDisjointCycles`, `CycleQuotientVert`, `cycleQuotient`, `IsClassG` | Formalized |
| Lemma 2.1 (`main.tex:92-94`) | `lemma_2_1` | Formalized |
| Lemma 2.2 (`main.tex:96-98`) | `lemma_2_2` | Formalized (generalized: drops connectedness of $H$) |
| Lemma 2.3 (`main.tex:100-102`) | `lemma_2_3` | Formalized |
| Lemma 2.4 (`main.tex:104-107`) | `lemma_2_4` | Formalized |
| Lemma 2.5 (`main.tex:113-118`) | `lemma_2_13` | Formalized |
| Lemma 2.6(a)–(b) (`main.tex:120-127`) | `lemma_2_6_a`, `lemma_2_6_b` | Formalized |
| Lemma 2.6(c) (`main.tex:128`) | `lemma_2_6_c_counterexample`, `lemma_2_6_c_repaired_structural`, `lemma_2_6_c_repaired`, `exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint` | Counterexample + sharp repairs + theta-branch rescue (see [`## Formalization Notes`](#formalization-notes)) |
| Definition 2.7 (`main.tex:134-149`) | `CycleType`, `walkCycleType`, `cycleType` | Formalized |
| Lemma 2.8 (`main.tex:151-165`) | `lemma_2_8_typeA`–`lemma_2_8_typeE`, `lemma_2_8` | Formalized |
| Lemma 2.9 (`main.tex:167-174`) | `lemma_2_9_a`, `lemma_2_9_b`, `lemma_2_9_c` | Formalized |
| Lemma 2.10 (`main.tex:176-178`) | `lemma_2_10` | Formalized |
| Lemma 2.11 (`main.tex:179-181`) | `lemma_2_11` | Formalized |
| Lemma 2.12 (`main.tex:182-184`) | `lemma_2_12` | Formalized |
| Theorem 3.1 (`main.tex:190-196`) | `theorem_3_1_a`, `theorem_3_1_b`, `theorem_3_1` | Formalized (generalized: drops connectedness) |
| Optimality definitions (`main.tex:231`) | `IsPLowerOptimal`, `IsPUpperOptimal`, `IsNLowerOptimal`, `IsNUpperOptimal` | Formalized |
| Lemma 3.2 (`main.tex:233-240`) | `lemma_3_3_a`, `lemma_3_3_b`, `lemma_3_3`, `lemma_3_3_n_a`, `lemma_3_3_n_b`, `lemma_3_3_n` | Formalized |
| Lemma 3.3 (`main.tex:261-269`) | `lemma_3_4_a`, `lemma_3_4_b`, `lemma_3_4_c`, `lemma_3_4_n_a`, `lemma_3_4_n_b`, `lemma_3_4_n_c` | Formalized (using theta-branch rescue for (c)) |
| Lemma 3.4 (`main.tex:281-283`) | `lemma_3_5`, `lemma_3_5_n` | Formalized |
| Lemma 3.5 (`main.tex:295-301`) | `lemma_3_6`, `lemma_3_6_of_isUnicyclic`, `lemma_3_6_n` | Formalized (arbitrary $c(G)=1$ and unicyclic) |
| Lemma 3.6 (`main.tex:312-324`) | `lemma_3_7_a`–`lemma_3_7_f`, `lemma_3_7` | Formalized (generalized; note $V(H)\cup\{u\}$ in [`## Formalization Notes`](#formalization-notes)) |
| Lemma 3.7 (`main.tex:358-361`) | `lemma_3_8` | Formalized (generalized: drops connectedness) |
| Theorem 3.8 (`main.tex:377-385`) | `theorem_3_9`, `theorem_3_9_of_connected` | Formalized (general and connected) |
| Theorem 3.9 (`main.tex:464-472`) | `theorem_3_10`, `theorem_3_10_of_connected` | Formalized (general and connected) |
| Theorem 3.10 (`main.tex:532-540`) | `theorem_3_11`, `theorem_3_11_of_connected` | Formalized (general and connected) |
| Theorem 3.11 (`main.tex:543-551`) | `theorem_3_12`, `theorem_3_12_of_connected` | Formalized (general and connected) |
| Remark 3.12 (`main.tex:553-555`) | `IsSimpleUnitGain`, `remark_simple_*`, `IsSignedUnitGain`, `remark_signed_*`, `IsMixedUnitGain`, `ofMixedDir`, `remark_mixed_*` | Formalized (simple, signed, and mixed specializations) |
| Non-vacuity and sharpness checks | `witness_cycle_typeA`–`witness_cycle_typeE`, `witness_connected_classG_th39_th311`, `witness_connected_classG_th310_th312`, `witness_connected_classG_nonOptimal` | Verified in Lean |

## Formalization Notes

### 1. Lemma 2.6(c) (`main.tex:128`, `arXiv:2108.01443v1`)

- **Compiled source claim**: Citing Wong, Ma, and Tian (*European J. Combin.* 54 (2016), 76–86), Lemma 2.6(c) states that for a simple graph $G$ and $x \in V(G)$,
  $$c(G - x) \le c(G) - 2$$
  whenever $x$ is a common vertex of distinct cycles of $G$.
- **Discrepancy**: As stated, the inequality does not hold when two distinct cycles through $x$ share an edge incident to $x$ (or otherwise leave fewer than two independent cycle-breaking cuts upon deleting $x$). Specifically, in the diamond graph $G = K_4 - e$ (`(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}`), vertex `0` has degree `2` and lies on both the $3$-cycle $0\text{–}1\text{–}2\text{–}0$ and the $4$-cycle $0\text{–}1\text{–}3\text{–}2\text{–}0$, yet
  $$c(G) = 5 - 4 + 1 = 2, \qquad G - 0 \cong K_3, \qquad c(G - 0) = 3 - 3 + 1 = 1,$$
  so $c(G - 0) = 1 \not\le 0 = c(G) - 2$.
- **Formalized counterexample (under standard Lean axioms)**:
  - `Papers.arxiv_2108_01443.lemma_2_6_c_counterexample` (`Papers/arxiv_2108_01443/GraphPrelims.lean:765`) certifies that `(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}` is nonempty and connected, has two distinct simple cycles both containing vertex `0`, has $c(G) = 2$ and $c(G - 0) = 1$, and therefore violates $c(G - 0) + 2 \le c(G)$.
- **Sharp repairs and downstream restoration**:
  - `Papers.arxiv_2108_01443.lemma_2_6_c_repaired_structural` (`Papers/arxiv_2108_01443/GraphPrelims.lean:812`) establishes $c(G - x) + 2 \le c(G)$ under the sharp structural condition that $x$ either has three neighbors in one connected component of $G - x$ or has two vertex-disjoint pairs of neighbors each connected in $G - x$.
  - `Papers.arxiv_2108_01443.lemma_2_6_c_repaired` (`Papers/arxiv_2108_01443/GraphPrelims.lean:852`) deduces $c(G - x) + 2 \le c(G)$ whenever two cycles meet at $x$ without sharing an edge incident to $x$.
  - `Papers.arxiv_2108_01443.exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint` (`Papers/arxiv_2108_01443/GraphPrelims.lean:910`) proves the theta-branch rescue lemma: whenever two distinct simple cycles $C_1 \ne C_2$ share at least one vertex, there exists a branch vertex $w \in V(C_1)$ satisfying $c(G - w) + 2 \le c(G)$.
  - Using this theta-branch lemma in `pairwiseDisjointCycles_of_isPLowerOptimal` and `pairwiseDisjointCycles_of_isPUpperOptimal` (`Papers/arxiv_2108_01443/MainBounds.lean`), Lemma 3.3(c), Lemma 3.3(c) for $n$, and all downstream results (Lemmas 3.4–3.7 and Theorems 3.8–3.11) hold without modification to their statements.

### 2. Vertex-set notation typo in Lemma 3.6(f) (`main.tex:321`, `arXiv:2108.01443v1`)

- **Compiled source text**: In Lemma 3.6(f) (`main.tex:320-321`), the statement introduces $K^{\varphi}$ as *"the induced subgraph of $G^{\varphi}$ with vertex set $V(H)\cup{x}$"*, whereas `x` is not previously bound in the lemma statement and the proof (`main.tex:354`) explicitly defines $K^{\varphi} = H^{\varphi} + u$ for the attachment vertex $u \in V(C_q)$.
- **Formalization**: `Papers.arxiv_2108_01443.lemma_3_7_f` and `Papers.arxiv_2108_01443.lemma_3_7` (`Papers/arxiv_2108_01443/PendantCycleReduction.lean`) formalize $K^{\varphi}$ on the intended vertex set `insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂))`, matching $V(H) \cup \{u\}$.
