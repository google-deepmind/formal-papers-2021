# `ℓ`-Covering `k`-Hypergraphs Are Quasi-Eulerian (`arXiv:2101.11165v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mateja Šajna and Andrew Wagner, *"$\ell$-covering $k$-hypergraphs are
quasi-eulerian"* (`arXiv:2101.11165v1`, submitted `2021-01-26`), built on canonical
`MultiHypergraph V E` (`PaperLib.Combinatorics.Hypergraph.MultiHypergraph`) and `Graph α β`
(`Mathlib.Combinatorics.Graph.Basic`) carriers inside `namespace Papers.arxiv_2101_11165`.

## Formalization Notes

Notes below refer to the compiled LaTeX source `main.tex` of
Mateja Šajna and Andrew Wagner, *"$\ell$-covering $k$-hypergraphs are quasi-eulerian"*
(`arXiv:2101.11165v1`, submitted `2021-01-26`).

### 1. Small-Order Corollary (`Corollary 3.4`, `main.tex:180-187`, `arXiv:2101.11165v1`)

- **Compiled statement (`main.tex:180`)**:
  *"Let $H$ be a $2$-covering $k$-hypergraph of order $n$. If $n \le 2k - 3$ or $(k, n) = (4, 6)$,
  then $H$ is eulerian."*
- **Observation**:
  In Section 2 (`main.tex:63, 98`), an $\ell$-covering $k$-hypergraph is defined as a non-empty
  $k$-uniform hypergraph (at least $1$ hyperedge) in which every $\ell$-subset of vertices lies in
  at least one hyperedge, and a closed trail has length at least $2$ (`main.tex:107, 404`). For
  $n = k \ge 4$ (so $n = k \le 2k - 3$), the hypergraph consisting of a single hyperedge containing
  all $k$ vertices is a non-empty $2$-covering $k$-hypergraph of order $n \le 2k - 3$, yet has
  $|E(H)| = 1$ and therefore is neither empty nor admits a closed trail. In the proof of
  `Corollary 3.4` (`main.tex:184`), the case $n \le 2k - 3$ invokes
  `Lemma 3.3`, which explicitly assumes $|E(H)| \ge 2$ (`main.tex:165`), and
  every downstream application of `Corollary 3.4` in `Theorem 5.1`
  (`main.tex:316, 318`) already assumes $|E(H)| \ge 2$ (`main.tex:312`). (By contrast, the
  $(k, n) = (4, 6)$ branch automatically implies $|E(H)| \ge 3$ since $\binom{6}{2} = 15 > 2 \cdot
  \binom{4}{2}$.)
- **Formalization**:
  - `Papers.arxiv_2101_11165.admitsEulerTour_of_isLCovering_two_smallCases` and
    `Papers.arxiv_2101_11165.isEulerian_of_isLCovering_two_smallCases` include the explicit
    hypothesis `hm : 2 ≤ #H.edges` (alongside
    `Papers.arxiv_2101_11165.three_le_card_edges_of_isLCovering_two_four_six` for the
    `(k, #H.verts) = (4, 6)` branch).
  - `Papers.arxiv_2101_11165.exists_counterexample_smallCases_without_two_le_edges` exhibits the
    single-edge `4`-uniform hypergraph on `Fin 4` satisfying `H.IsLCovering 2 4`,
    `#H.verts = 4 ≤ 2 * 4 - 3`, `#H.edges = 1`, and `¬ H.IsEulerian`.
  - Note also that the abstract (`main.tex:44`) summarizes the main result without repeating the
    $|E(H)| \ge 2$ side condition stated in `Theorem 1.2` (`main.tex:78,
    400`).

## Source & Attribution

- **Title**: *$\ell$-covering $k$-hypergraphs are quasi-eulerian*
- **Author(s)**: Mateja Šajna, Andrew Wagner
- **Copyright**: Copyright © 2021 Mateja Šajna, Andrew Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11165 (`arXiv:2101.11165v1`, `arXiv:2101.11165`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `MultiHypergraph.CoveringHypergraphsEulerianHypothesis` (`PaperLib.Combinatorics.Hypergraph.Eulerian`), representing the unrefereed companion preprint M. Šajna and A. Wagner, *"Covering hypergraphs are eulerian"*, `arXiv:2101.04561` (2021) for the `ℓ = k - 1` (`s = 1`) branch in `admitsEulerTour_iff_two_le_card_edges_of_isLCovering_pred`, `isEulerian_iff_two_le_card_edges_of_isLCovering_pred`, `isQuasiEulerian_iff_two_le_card_edges`, and `admitsEulerFamily_iff_two_le_card_edges`.

## Scope and External Prerequisites

- **Unconditional `2 ≤ ℓ ≤ k - 2` (`s ≥ 2`) main characterization**:
  - Every `2`-covering `k`-hypergraph (`4 ≤ k`) with at least `2` hyperedges is quasi-Eulerian
    (`isQuasiEulerian_of_isLCovering_two`, `admitsEulerFamily_of_isLCovering_two`), and for all
    `2 ≤ ℓ` and `ℓ + 2 ≤ k`, an `ℓ`-covering `k`-hypergraph `H` is quasi-Eulerian (equivalently,
    admits an Euler family) if and only if `2 ≤ #H.edges`
    (`isQuasiEulerian_iff_two_le_card_edges_of_le_sub_two`,
    `admitsEulerFamily_iff_two_le_card_edges_of_le_sub_two`).
  - These theorems depend strictly on standard Lean axioms (`propext`, `Classical.choice`,
    `Quot.sound`): Lovász's parity `(g, f)`-factor theorem (`Graph.hasGFParityFactor_iff_lovasz`,
    L. Lovász, *"The factorization of graphs II"*, *Acta Math. Acad. Sci. Hungar.* **23** (1972),
    223–246, Theorem (2.2)) and Tutte's multigraph `f`-factor theorem (`Graph.hasFFactor_of_tutte`)
    in `PaperLib.Combinatorics.GraphFactor.LovaszParityFactor` are proved unconditionally under
    standard Lean axioms via Tutte's `1`-factor theorem on Lovász's gadget graph.
  - All Section 2 hypergraph Euler-tour/Euler-family definitions and the cited Bahmanian–Šajna
    incidence-graph theorem (`MultiHypergraph.isQuasiEulerian_iff_exists_leviGraph_le`,
    `MultiHypergraph.isEulerian_iff_exists_leviGraph_le`, M. A. Bahmanian and M. Šajna, *Electron.
    J. Combin.* **24** (2017), #P3.30, Theorem 2.18) in
    `PaperLib.Combinatorics.Hypergraph.Eulerian`, as well as all Section 3 technical lemmas in
    `Papers/arxiv_2101_11165/SmallCasesAndLemmas.lean`, are proved purely under standard Lean
    axioms.
- **Conditional `ℓ = k - 1` (`s = 1`) branch of the full `2 ≤ ℓ < k` theorem**:
  - In `arXiv:2101.11165` (`Theorem 1.1`, `main.tex:69-71`), the boundary case
    `ℓ = k - 1` (`k ≥ 3`) is cited from the companion preprint M. Šajna and A. Wagner,
    *"Covering hypergraphs are eulerian"*, `arXiv:2101.04561` (2021). Because `arXiv:2101.04561`
    is cited as an unrefereed preprint, it is represented explicitly as the named `Prop` hypothesis
    `MultiHypergraph.CoveringHypergraphsEulerianHypothesis` in
    `admitsEulerTour_iff_two_le_card_edges_of_isLCovering_pred`,
    `isEulerian_iff_two_le_card_edges_of_isLCovering_pred`,
    `isQuasiEulerian_iff_two_le_card_edges`, and `admitsEulerFamily_iff_two_le_card_edges`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2101_11165/SmallCasesAndLemmas.lean` | Section 3 (`Lemma 3.1`, `Lemma 3.2`, `Lemma 3.3`, `Corollary 3.4` with explicit `2 ≤ #H.edges` hypothesis and single-edge counterexample, and `Lemma 3.5`), proved under standard Lean axioms. |
| `Papers/arxiv_2101_11165/SufficientCondition.lean` | Section 4 (`augmentedLeviGraph`, `augmentedLeviDelete`, component/isolated-vertex bridges to `H.deleteEdges X`, and `Proposition 4.2` via Lovász's `(g, f)`-parity factor theorem). |
| `Papers/arxiv_2101_11165/MainTheorem.lean` | Section 5 (`Theorem 5.1`, vertex/hyperedge shrinkage `shrunkHypergraph`, `Theorem 1.1`, unconditional `ℓ + 2 ≤ k` main theorem, full `2 ≤ ℓ < k` `Theorem 1.2`, and concrete `K_5^{(4)}` witness). |

See `## Formalization Notes` for statement notes on `Corollary 3.4` in
`arXiv:2101.11165`.
