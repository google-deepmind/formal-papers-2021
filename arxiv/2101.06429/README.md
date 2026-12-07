# Hypernetworks: From Posets to Geometry (`arXiv:2101.06429`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emil Saucan, *Hypernetworks: From Posets to Geometry* (`arXiv:2101.06429`).

## Formalization Notes

All source citations refer to the compiled text of Emil Saucan, *Hypernetworks: From Posets to Geometry* (`main.tex`, `arXiv:2101.06429`, dated January 15, 2021). Commented-out draft blocks (`\begin{figure}`, `\marginpar`) are excluded.

### Note

#### 1. Directed acyclic networks need not produce ranked posets (§2.2, `main.tex` line 150)

- **Source statement**: The remark states that for an oriented hypernetwork, if "there are no loops, the resulting poset is also ranked."
- **Note**: An acyclic directed network (no directed cycles) induces a canonical reachability partial order (`dagPartialOrder`), but maximal directed paths between two comparable vertices may have unequal lengths, preventing the existence of any rank function `ρ : P → ℕ`.
- **Counterexample**: [`Papers.arxiv_2101_06429.erratum_dag_not_ranked_witness`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean) constructs an acyclic `5`-vertex directed network (`0 → 1 → 2 → 4` and `0 → 3 → 4`, strictly increasing arcs) and proves that its reachability poset admits no rank function.
- **Formalization**: [`Papers.arxiv_2101_06429.dagPartialOrder_isRanked_of_arcLeveled`](Papers/arxiv_2101_06429/Posets.lean) and [`Papers.arxiv_2101_06429.dagPartialOrder_isRanked_iff_minimalCovByChain_length_eq`](Papers/arxiv_2101_06429/Posets.lean) establish ranking under an explicit arc-consistent level assignment or uniform minimal covering-chain lengths.

#### 2. Defining `Δ(P)` via covering chains fails downward closure (§2.3, `main.tex` line 157)

- **Source statement**: Defines an `$m$-simplex` of `Δ(P)` for each chain `p_0 ≺ p_1 ≺ ... ≺ p_m`, where `≺` is defined in Definition `\ref{def:p-covers-q}` (line 123) as the covering relation.
- **Note**: A subset of a covering chain need not be a covering chain, so the resulting face collection is not closed under passing to nonempty faces and fails to form a simplicial complex.
- **Counterexample**: [`Papers.arxiv_2101_06429.erratum_coveringChainComplex_not_downward_closed`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean) exhibits `{0, 1, 2}` (`0 ⋖ 1 ⋖ 2`) on `Fin 3`, whose nonempty subset `{0, 2}` is not a covering chain.
- **Formalization**: [`OrderComplexEuler.lean`](Papers/arxiv_2101_06429/OrderComplexEuler.lean) ([`Papers.arxiv_2101_06429.mem_orderComplex_iff_strict_chain`](Papers/arxiv_2101_06429/OrderComplexEuler.lean) and [`Papers.arxiv_2101_06429.posetEulerChar`](Papers/arxiv_2101_06429/OrderComplexEuler.lean)) uses the standard order complex `TauCeti.AbstractSimplicialComplex.orderComplex P` of arbitrary strictly increasing chains `p_0 < p_1 < ... < p_m`.

#### 3. Inclusive-OR phrasing for edge parallelism breaks `Ric_F` and Gauss–Bonnet (§2.4, `main.tex` line 204)

- **Source statement**: States that two edges are parallel if they share a common parent triangle *or* a common child vertex, alongside `` (`Ric_F(e) = #{t^2 > e} - #{ê : ê ∥ e} + 2`).
- **Note**: Because any two distinct edges of a common triangle share a vertex, inclusive OR treats all pairs of co-triangular edges as parallel. On the single `2`-simplex `Δ²` (`Fin 3`), every edge then has `2` parallel edges and inclusive `Ric_F(e) = 1` instead of Forman's `3`, breaking the combinatorial Gauss–Bonnet identity (`0 - 3 + 10 = 7 ≠ 1`).
- **Counterexample**: [`Papers.arxiv_2101_06429.erratum_inclusiveParallel_breaks_ricci_and_gaussBonnet`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean) proves both `incRicF {0, 1} = 1` and the failure of Gauss–Bonnet on `(⊤ : AbstractSimplicialComplex (Fin 3))`.
- **Formalization**: [`Papers.arxiv_2101_06429.IsParallel`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean) uses Forman's exclusive-OR definition (`Xor`), yielding [`Papers.arxiv_2101_06429.ricF_eq`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean) and [`Papers.arxiv_2101_06429.combinatorial_gauss_bonnet`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean).

#### 4. Constant `R_2(t) = 24` and sign typo in `eq:R0R2+` (§2.5, `main.tex` line 243)

- **Source statement**: Evaluates `eq:R0R2` (`R_2(t) = 1 + 6 B_2(t) - B_2^2(t)`) at `B_2(t) = 3` as `R_2(t) = 1 + 6·3 + 3^2 = 24`.
- **Note**: First, `1 + 6·3 + 3^2 = 28 ≠ 24`; second, `eq:R0R2` subtracts `B_2^2(t)`, giving `R_2(t) = 1 + 6·3 - 3^2 = 10`.
- **Counterexample**: [`Papers.arxiv_2101_06429.erratum_R2_constant_eq_24_false`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean).
- **Formalization**: [`Papers.arxiv_2101_06429.curvR2_eq_ten`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean) proves `curvR2 K hK t = 10` for every triangle `t ∈ F_2(K)`.

#### 5. Misindexed `F_2` sum and constant `+ 24` in `eq:Bloch-GaussBonnet+` (§2.5, `main.tex` lines 251–253)

- **Source statement**: Writes `χ(X) = ∑_{v ∈ F_0} R_0(v) - ∑_{e ∈ F_2} Ric_F(e) + 24`.
- **Note**: The middle sum runs over `F_2` instead of the edge set `F_1`, and the trailing term is constant `24` instead of `∑_{t ∈ F_2} R_2(t) = 10 |F_2|`. On `Δ²` (`Fin 3`), the literal RHS evaluates to `0 - 3 + 24 = 21 ≠ 1` (`χ(Δ²) = 1`), and even after changing `F_2` to `F_1` while keeping `+ 24` it evaluates to `0 - 9 + 24 = 15 ≠ 1`.
- **Counterexample**: [`Papers.arxiv_2101_06429.erratum_gaussBonnet_plus_false`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean).
- **Formalization**: [`Papers.arxiv_2101_06429.combinatorial_gauss_bonnet_plus`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean) and [`Papers.arxiv_2101_06429.combinatorial_gauss_bonnet`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean).

#### 6. Misindexed `F_2` sum, factor `9`, `+ ∑ deg(v)`, and `+ 24` in `eq:Bloch-GaussBonnet++` (§2.5, `main.tex` lines 259–261)

- **Source statement**: Writes `χ(X) = ∑_{v ∈ F_0} R_0(v) - ∑_{e ∈ F_2} (4 + 9·#{t > e} + ∑_{v < e} deg(v)) + 24`.
- **Note**: The middle sum again ranges over `F_2` instead of `F_1`, places `9` instead of `3` inside the per-edge triangle count, has `+ ∑_{v < e} deg(v)` instead of `- ∑_{v < e} deg(v)`, and replaces `10 |F_2|` by `24`. On `Δ²` (`Fin 3`), the literal RHS equals `0 - (4 + 9·1 + 6) + 24 = 5 ≠ 1` (and `0 - 3·(4 + 9·1 + 4) + 24 = -27 ≠ 1` with `e ∈ F_1`).
- **Counterexample**: [`Papers.arxiv_2101_06429.erratum_gaussBonnet_plusplus_false`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean).
- **Formalization**: [`Papers.arxiv_2101_06429.combinatorial_gauss_bonnet_vertex`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean) and [`Papers.arxiv_2101_06429.combinatorial_gauss_bonnet_expanded`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean).

#### 7. Constant `28 # \bar{t}` in directed Euler characteristic `χ_{I/O}` (§3, `main.tex` lines 296–301)

- **Source statement**: Writes `+ 28 # \bar{t}` at the end of the displayed `χ_{I/O}(X)` formula.
- **Note**: Carrying over `1 + 6·3 + 3^2 = 28` from `eq:R0R2+` yields `19 ≠ 1` on the oriented `2`-simplex (`Fin 3`) instead of `1` (`χ(Δ²) = 1`).
- **Counterexample**: [`Papers.arxiv_2101_06429.erratum_directedEulerChar_28_false`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean).
- **Formalization**: [`Papers.arxiv_2101_06429.DirectedComplex.directedEulerChar`](Papers/arxiv_2101_06429/DirectedEuler.lean) uses `+ 10 # \bar{t}`, proved unconditionally equal to `D.plumbedComplex.eulerChar` in [`Papers.arxiv_2101_06429.DirectedComplex.directedEulerChar_eq_plumbedComplex_eulerChar`](Papers/arxiv_2101_06429/DirectedEuler.lean) and equal to `D.complex.eulerChar` when all `2`-simplices are selected in [`Papers.arxiv_2101_06429.DirectedComplex.directedEulerChar_eq_full_eulerChar`](Papers/arxiv_2101_06429/DirectedEuler.lean).

### Minor Notational Notes

- **Line 106 & line 180 (`n`-simplex vs `(n - 1)`-simplex)**: A finite complete graph `K_n` on `n` vertices is the `1`-skeleton of the standard `(n - 1)`-simplex (`hypernodeGraph_eq_oneSkeleton_hypernodeSimplex` in [`Hypernetworks.lean`](Papers/arxiv_2101_06429/Hypernetworks.lean)).
- **Line 145 (`F_i = |P_j|`)**: Typographical subscript mismatch for `F_j = |P_j|` (`rankLevelCard` in [`Posets.lean`](Papers/arxiv_2101_06429/Posets.lean)).
- **Line 189 (`Δ(P^2)`)**: Typographical notation for the `2`-skeleton `Δ^2(P)` defined earlier in the same sentence (`orderComplexTwoSkeleton` in [`OrderComplexEuler.lean`](Papers/arxiv_2101_06429/OrderComplexEuler.lean)).
- **Line 217 (`f ∈ F_2` vs `R_2(t)`)**: Typographical summation index mismatch `∑_{f ∈ F_2} R_2(t)` for `∑_{t ∈ F_2} R_2(t)` (`combinatorial_gauss_bonnet` in [`FormanGaussBonnet.lean`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean)).

## Source & Attribution

- **Title**: *Hypernetworks: From Posets to Geometry*
- **Author(s)**: Emil Saucan
- **Copyright**: Copyright © 2021 Emil Saucan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06429 (`arXiv:2101.06429v1`); arXiv math.AT (2021), submitted January 16, 2021 (manuscript dated January 15, 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, observations, and combinatorial/topological formulas from `main.tex` (Sections 2.1–2.5 and Section 3) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Seven statement discrepancies identified in the source preprint are amended in the main Lean statements and accompanied by compiling counterexamples on genuine mathematical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean) and `## Formalization Notes`.

## Module Overview

| Section | Source topics | Lean module |
|:--- |:--- |:--- |
| §2.1 | Hypernetworks, hypernode cliques (`K_n`), primal graph, clique & base complexes | [`Hypernetworks.lean`](Papers/arxiv_2101_06429/Hypernetworks.lean) |
| §2.2 | Covering relation (`CovBy`), rank functions, uniqueness, powerset & DAG posets | [`Posets.lean`](Papers/arxiv_2101_06429/Posets.lean) |
| §2.3 | Order complex `Δ(P)`, `χ(P)`, `χ_g(P)`, `χ_g ≠ χ`, barycentric subdivision invariance, `2`-skeleton, model invariance | [`OrderComplexEuler.lean`](Papers/arxiv_2101_06429/OrderComplexEuler.lean) |
| §2.4–§2.5 | Forman XOR parallelism, `Ric_F`, `A_0`/`B_2`, `R_0`/`R_2`, combinatorial Gauss–Bonnet | [`FormanGaussBonnet.lean`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean) |
| §3 | Directed `2`-complexes, plumbed subcomplexes, `I/O` degrees, repaired directed Euler characteristic `χ_{I/O}` | [`DirectedEuler.lean`](Papers/arxiv_2101_06429/DirectedEuler.lean) |
| — | Disproofs on genuine carriers for the seven source statement discrepancies | [`ErrataCounterexamples.lean`](Papers/arxiv_2101_06429/ErrataCounterexamples.lean) |
| All | Umbrella module re-exporting all sections | [`../arxiv-2101.06429.lean`](Papers/arxiv_2101_06429/) |

## Highlighted Declarations

- [`Papers.arxiv_2101_06429.Hypernetwork.hypernodeGraph_eq_oneSkeleton_hypernodeSimplex`](Papers/arxiv_2101_06429/Hypernetworks.lean): identifies each hypernode's complete graph with the `1`-skeleton of its full simplex.
- [`Papers.arxiv_2101_06429.IsRankFunction.eq_of_finite`](Papers/arxiv_2101_06429/Posets.lean) and [`Papers.arxiv_2101_06429.dagPartialOrder_isRanked_iff_minimalCovByChain_length_eq`](Papers/arxiv_2101_06429/Posets.lean): proves uniqueness of rank functions on finite partial orders and characterizes ranking of acyclic directed reachability posets.
- [`Papers.arxiv_2101_06429.posetEulerChar_eq_cw`](Papers/arxiv_2101_06429/OrderComplexEuler.lean), [`Papers.arxiv_2101_06429.posetEulerChar_face_eq_eulerChar`](Papers/arxiv_2101_06429/OrderComplexEuler.lean), and [`Papers.arxiv_2101_06429.Hypernetwork.eulerChar_models_eq`](Papers/arxiv_2101_06429/OrderComplexEuler.lean): bridges `χ(Δ(P))` to the CW Euler characteristic of its geometric realization and proves model invariance across `H.baseComplex`, `H.supportedComplex`, `Face H.baseComplex`, `Δ(Face H.baseComplex)`, and CW realizations.
- [`Papers.arxiv_2101_06429.exists_gradedEulerChar_ne_posetEulerChar`](Papers/arxiv_2101_06429/OrderComplexEuler.lean): witnesses `χ_g(P) ≠ χ(P)` on `Fin 2`.
- [`Papers.arxiv_2101_06429.ricF_eq`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean) and [`Papers.arxiv_2101_06429.ricF_eq_augmentedFormanLengthLe_three`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean): derives the closed-form Forman–Ricci formula `4 + 3·#{t > e} - (deg u + deg v)` from XOR parallelism and links it to `SimpleGraph.augmentedFormanLengthLe 3`.
- [`Papers.arxiv_2101_06429.combinatorial_gauss_bonnet`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean), [`Papers.arxiv_2101_06429.combinatorial_gauss_bonnet_plus`](Papers/arxiv_2101_06429/FormanGaussBonnet.lean), [`Papers.arxiv_2101_06429.DirectedComplex.directedEulerChar_eq_plumbedComplex_eulerChar`](Papers/arxiv_2101_06429/DirectedEuler.lean), and [`Papers.arxiv_2101_06429.DirectedComplex.directedEulerChar_eq_full_eulerChar`](Papers/arxiv_2101_06429/DirectedEuler.lean): proves the repaired undirected and directed combinatorial Gauss–Bonnet Euler formulas.
