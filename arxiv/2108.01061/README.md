# A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges (`arXiv:2108.01061v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the compiled mathematics from Nolan Faught, Mark Kempton, and Adam
Knudson, *A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges*.

## Source & Attribution

- **Title**: *A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges*
- **Authors**: Nolan Faught, Mark Kempton, Adam Knudson
- **Source**: [arXiv:2108.01061v1](https://arxiv.org/abs/2108.01061v1) (`arXiv:2108.01061v1`, dated `2021-08-02`)
- **Copyright**: Copyright © 2021 Nolan Faught, Mark Kempton, Adam Knudson (retained under the source license)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [canonical license](https://creativecommons.org/licenses/by/4.0/) and
  [full legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Distributed without warranty pursuant to Section 5 (Disclaimer of
  Warranties and Limitation of Liability) of the CC BY 4.0 license.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2108_01061/`,
  together with `README.md`, are an AI-generated formalization adapted and modified
  from the source LaTeX preprint.
- **Non-Endorsement**: No endorsement of this adapted formalization by the original authors is implied.

## Scope & Foundational Assumptions

All formalizable definitions, lemmas, propositions, theorems, and corollaries in the compiled text
of `main.tex` (Sections 1–4, excluding `%`-commented lines and
`\hidden{...}` uncompiled draft blocks) are formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero additional
axioms.

All cited prerequisite theorems from electrical-network theory, random walks, and spectral graph
theory—including cut-vertex effective-resistance additivity, tree effective-resistance equality with
graph distance, Palacios–Renom's resistance formula and normalized-Laplacian trace lower bound,
Ciardo's sharpened moment–Kemeny inequality `μ(G, v) - K(G) ≥ 1 / 2`, Rayleigh's monotonicity law,
and the general mesh–star network equivalence—are likewise proved from first principles in
`PaperLib.Combinatorics.ElectricalNetwork.{OneSum,Kemeny}` and its dependencies.

## Module Overview

| Paper Section | Compiled Results Covered | Lean Module |
|:--- |:--- |:--- |
| §1.1 Notation & Preliminaries | Lemma 1.1 (`thm:kemeny`), vertex moment, 1-sum `G₁ ⊕ᵥ G₂`, Proposition 1.4 (`prop:1sepres`) | `Papers/arxiv_2108_01061/OneSeparation.lean` |
| §2 The 1-Separation Formula | Theorem 2.1 (`thm:kem1sepformula`), Lemma 2.2 (`thm:momentmany1seps`), Theorem 2.3 (`thm:kemenymany1seps`), Corollary 2.4 (`cor:kemenymanyG1v`), chain & bouquet witnesses | `Papers/arxiv_2108_01061/OneSeparation.lean` |
| §3 Applications (Barbells & Trees) | Propositions 3.1–3.2 (`prop:someresistances`, `prop:somekemenys`), Definition 3.3 (`barbellGraph`), Theorem 3.4 (`thm:barbell`), Corollaries 3.5–3.6 (`cor:bigbarbell`, `cor:biggestbarbell`), Lemma 3.7 (`lem:pathmaxmoment`), Theorem 3.8 (`thm:pathmax`) | `Papers/arxiv_2108_01061/BarbellAndTrees.lean` |
| §4 Braess Edges & Universal Sets | Definition 4.1 (`IsBraessSet`, `IsBraessEdge`), Theorem 4.2 (`thm:kemdiff`), Corollary 4.3 (`cor:braessset`), `P₇` non-closure example, Corollary 4.4 (`cor:allbraess` via `Kₙ ⊕ Pₙ`) | `Papers/arxiv_2108_01061/BraessEdges.lean` |
| §4.1 & §4.1.1 Pendant Stars & Triplets | Theorem 4.5 (`thm:kemenykpendants`), Proposition 4.6 (`prop:meshstar`), Theorem 4.7 (`thm:starbraess`), Lemmas 4.8–4.11 (`lem:kemG`, `lem:trip1edge`, `lem:trip2edge`, `lem:tripK4`), all 5 comparison theorems, `S₄` and `P₂` counterexamples | `Papers/arxiv_2108_01061/PendantBraess.lean` |

## Highlighted Lean Declarations

All paper declarations live in `namespace Papers.arxiv_2108_01061`:

- **1-separation formulas** (`OneSeparation.lean`):
  `Papers.arxiv_2108_01061.kemenyConstant_oneSum`,
  `Papers.arxiv_2108_01061.moment_oneSumChainGraph`,
  `Papers.arxiv_2108_01061.kemenyConstant_oneSumChainGraph`,
  `Papers.arxiv_2108_01061.kemenyConstant_oneSumBouquet`.
- **Barbells and trees** (`BarbellAndTrees.lean`):
  `Papers.arxiv_2108_01061.barbellGraph`,
  `Papers.arxiv_2108_01061.barbellOneChainIso`,
  `Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_one`,
  `Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_big`,
  `Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_biggest`,
  `Papers.arxiv_2108_01061.IsTree.moment_le_pathGraph`,
  `Papers.arxiv_2108_01061.IsTree.kemenyConstant_le_pathGraph`.
- **Braess sets and `Kₙ ⊕ Pₙ`** (`BraessEdges.lean`):
  `Papers.arxiv_2108_01061.IsBraessSet`,
  `Papers.arxiv_2108_01061.IsBraessEdge`,
  `Papers.arxiv_2108_01061.kemenyConstant_oneSum_sup_sub`,
  `Papers.arxiv_2108_01061.isBraessSet_oneSum_of_pos`,
  `Papers.arxiv_2108_01061.pathGraph_seven_braessSet_witness`,
  `Papers.arxiv_2108_01061.eventually_isBraessEdge_completeOneSumPath`,
  `Papers.arxiv_2108_01061.exists_oneSum_forall_isBraessEdge`.
- **Pendant Braess thresholds and triplet comparisons** (`PendantBraess.lean`):
  `Papers.arxiv_2108_01061.kemenyConstant_oneSum_starGraph`,
  `Papers.arxiv_2108_01061.mesh_star_effectiveResistance_eq`,
  `Papers.arxiv_2108_01061.isBraessSet_oneSum_starGraph`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletTwo`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletComplete`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne_lt_two`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletTwo_lt_complete`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne_lt_complete`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase_lt_two`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase_le_complete`.

## Formalization Notes

- **Routine non-degeneracy and well-definedness guards**:
  - Formulas dividing by the edge count include an explicit positive edge-count guard (`0 < m`,
    `0 < m₁ + m₂`, `0 < ∑ mᵢ`, or `0 < m₁ + k`) to exclude the zero-edge one-vertex graph `K₁`;
    cleared-denominator variants (`four_mul_card_edgeFinset_mul_kemenyConstant`,
    `add_card_edgeFinset_mul_kemenyConstant_oneSum`,
    `sum_card_edgeFinset_mul_kemenyConstant_oneSumChainGraph`) are proved unconditionally without
    the guard.
  - Canonical formulas in Section 3 include routine parameter guards matching the paper's implicit
    conventions: `i ≠ j` for `r_{K_n}(i, j) = 2 / n` (Proposition 3.1), `1 ≤ n` / `2 ≤ n`
    (Proposition 3.2), `1 ≤ a` and `0 < m` (Theorem 3.4), and `3 ≤ n` together with `3 ∣ n` for
    integer clique/path sizes in `B(1, n / 3, n / 3, n / 3)` and
    `B(1, n / 3 + 2, n / 3 - 1, n / 3 - 1)` (Corollaries 3.5–3.6).
  - Theorem 4.7 (`Papers.arxiv_2108_01061.isBraessSet_oneSum_starGraph`) includes the explicit
    nonemptiness guard `hL_ne : L.Nonempty` (since adding the empty edge set leaves Kemeny's
    constant unchanged and cannot satisfy strict inequality).
- **Proposition 4.6 (Mesh–Star Transform)**: The full ambient network-replacement equivalence
  (replacing a unit-resistance complete subnetwork `K_n` inside an arbitrary resistor network by a
  star `S_{n+1}` with spoke resistance `1 / n`, i.e., conductance `n`) is proved in `PaperLib` as
  `ElectricalNetwork.effectiveResistance_attachStar_eq_attachMesh` and used directly in the proof of
  Theorem 4.7, while `Papers.arxiv_2108_01061.mesh_star_effectiveResistance_eq` states the
  standalone effective-resistance equality between `K_n` and `S_{n+1}`.
