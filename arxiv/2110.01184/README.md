# *Book free 3-Uniform Hypergraphs* (`arXiv:2110.01184v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX in `main.tex` (`arXiv:2110.01184v2`, *Book free 3-uniform hypergraphs*). Each discrepancy is shown not to hold as written by a verified theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2110_01184/Counterexamples.lean` and repaired in the corresponding formalization modules.

### 1. Proof of Claim 7 (`main.tex:218-232`): `k - 1` Berge Triangles per Hyperedge in Linear Hypergraphs

- **Source statement**: Inside the proof of Claim 7 (`main.tex:225-232`), the paper asserts that in the linear $B_k$-free subhypergraph $H'_b$, the number of Berge triangles sitting on a hyperedge $e$ is at most $k - 1$, concluding that deleting one unmarked edge per triangle leaves $|E(H''_b)| \ge \frac{|E(H'_b)|}{k}$ hyperedges and applying Theorem 3 with $\epsilon' = \frac{\epsilon}{6k^2 - 8k}$ (`main.tex:164, 230`).
- **Note**: Two distinct Berge triangles sitting on a pair $\{a, b\} \subseteq e$ in a linear $3$-uniform hypergraph can share one of their side hyperedges while using distinct third hyperedges, so $k$ Berge triangles on $\{a, b\}$ do not necessarily yield $k$ edge-disjoint pages of a $B_k$. Specifically, the $7$-vertex $4$-edge linear hypergraph on `Fin 7` with edges `{{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {1, 4, 6}}` is linear and $B_2$-free (having only $4 < 5$ hyperedges), yet supports $2 = k > k - 1$ Berge triangles on the pair $\{0, 1\}$ of $\{0, 1, 2\}$ (sharing `{0, 3, 4}`).
- **Formalization**: Viewing the two side hyperedges on $a$ and $b$ for each witness vertex as a two-matching map (at most $2$ witness vertices per hyperedge through $a$ or $b$) gives the upper bound of $2k - 2$ Berge triangles per pair of $e$, hence at most $3(2k - 2) = 6k - 6$ Berge triangles on $e$. This yields $|E(H''_b)| \ge \frac{|E(H'_b)|}{6k - 5}$ in place of $\frac{|E(H'_b)|}{k}$, and Theorem 3 is applied with $\epsilon' = \frac{\epsilon}{(6k - 8)(6k - 5)}$ in place of $\frac{\epsilon}{6k^2 - 8k}$ (`main.tex:164, 230`).
  - Explicit witness and padded arbitrary-order disproof proved in `Papers.arxiv_2110_01184.sevenVertexLinearWitness`, `Papers.arxiv_2110_01184.sevenVertexLinearWitness_two_bergeTriangles`, and `Papers.arxiv_2110_01184.lemma_seven_intermediate_disproof`.
  - Repaired `(6k - 5)` extraction proved in `Papers.arxiv_2110_01184.exists_isBergeFree_cycleGraph_three_of_isLinear_isBergeFree_bookGraph`.
  - Repaired Claim 7 and Theorem 4 bounds proved in `Papers.arxiv_2110_01184.lemma_seven_blueRich_threshold`, `Papers.arxiv_2110_01184.lemma_seven_blueRich_fn_threshold`, `Papers.arxiv_2110_01184.lemma_seven_blueRich_unconditional`, `Papers.arxiv_2110_01184.theorem_four_repaired_threshold`, `Papers.arxiv_2110_01184.theorem_four_repaired_fn_threshold`, and `Papers.arxiv_2110_01184.theorem_four_book_free_bound`.

### 2. Extremal Construction Vertex Count (`main.tex:122`, Figure 1)

- **Source statement**: "Take a complete bipartite graph with color classes of size $\lceil n/4 \rceil$ and $\lfloor n/4 \rfloor$ respectively. ... Construct a graph by doubling each vertex and replacing each edge with two hyperedges as shown below (Figure 1). ... With this, the number of hyperedges is $2 \times \frac{n^2}{16} = \frac{n^2}{8}$."
- **Note**: Doubling $\lceil n/4 \rceil + \lfloor n/4 \rfloor$ vertices produces $n + 1$ vertices whenever $n \equiv 1 \pmod{4}$ (for instance, at $n = 5$, $\lceil 5/4 \rceil = 2$ and $\lfloor 5/4 \rfloor = 1$ give $6 > 5$ vertices and $2 \cdot 2 \cdot 1 = 4 > 25/8$ hyperedges), and the hyperedge count equals $n^2 / 8$ only when $4 \mid n$.
- **Formalization**:
  - Disproved in `Papers.arxiv_2110_01184.extremal_construction_vertex_count_disproof`.
  - Repaired on `Fin n` using part sizes $a = \lfloor n/4 \rfloor$ and $b = \lfloor (n - 2a)/2 \rfloor$ ($2a + 2b \le n$) via `TauCeti.UniformHypergraph.doubledBipartiteThreeFin`, proving $n^2 \le 8\,\mathrm{ex}_3(n, B_k) + 2n + 3$ in `Papers.arxiv_2110_01184.sq_le_eight_mul_bergeExtremalNumber_three_bookGraph`.

## Source & Attribution

- **Title**: *Book free 3-uniform hypergraphs*
- **Author(s)**: Debarun Ghosh, Ervin Győri, Judit Nagy-György, Addisu Paulos, Chuanqi Xiao, Oscar Zamora
- **Copyright**: Copyright © 2021 Debarun Ghosh, Ervin Győri, Judit Nagy-György, Addisu Paulos, Chuanqi Xiao, Oscar Zamora (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01184 (`arXiv:2110.01184v2`); DOI: https://doi.org/10.1016/j.disc.2023.113828; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies all mathematical definitions, intermediate claims, main asymptotic theorem
$$\mathrm{ex}_3(n, B_k) = \frac{n^2}{8}(1 + o(1)) \qquad (k \ge 2),$$
extremal constructions, and open conjecture definition in `main.tex` (`arXiv:2110.01184v2`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axiomatic assumptions.

Two intermediate/construction details in `arXiv:2110.01184v2` require minor quantitative corrections in order to hold verbatim:
1. the `k - 1` Berge-triangle intermediate bound inside the proof of Claim 7 (`main.tex:218-232`) and the resulting `6k^2 - 8k` denominator in `n₁(k, ε)` (`main.tex:164, 230`), repaired via the `(6k - 5)` two-matching extraction and `(6k - 8)(6k - 5)` denominator, and
2. the `⌈n/4⌉ + ⌊n/4⌋` doubled-vertex count for `n ≡ 1 (mod 4)` (`main.tex:122`, Figure 1), repaired on `Fin n` via `a = ⌊n/4⌋` and `b = ⌊(n - 2a)/2⌋`.

Both details are formally verified and repaired under standard Lean axioms; see `## Formalization Notes` for exact details. Conjecture 1 (`main.tex:241-243`) is formalized as the open predicate `Papers.arxiv_2110_01184.BergeBookConjecture`, and Section 4 (Acknowledgements, `main.tex:244-245`) contains grant acknowledgments only. (`Counterexamples.lean` also retains supplementary negative results `theorem_three_literal_strong_disproof`, `theorem_three_literal_disproof`, `lemma_seven_literal_disproof`, and `theorem_four_literal_disproof` for stricter/v1-era formulations.)

## Module Architecture

- **Shared combinatorics foundations**:
  - `PaperLib/Combinatorics/ExtremalGraphTheory/BookGraph.lean`: canonical $k$-book graph `SimpleGraph.bookGraph`, `bookSize`, and the Edwards–Khadžiivanov–Nikiforov theorem.
  - `PaperLib/Combinatorics/Hypergraph/Berge.lean`, `LinearBerge.lean`, `Linear.lean`: `TauCeti.UniformHypergraph`, `IsBergeFree`, `IsLinear`, `bergeExtremalNumber`, `linearBergeExtremalNumber`, and bounded-codegree linear extraction.
  - `PaperLib/Combinatorics/Hypergraph/BergeTriangle.lean`: Győri's Berge-triangle bound (`8 * #H.edges ≤ |V|^2`), doubled complete bipartite construction (`doubledBipartiteThreeFin`), Ruzsa–Szemerédi linear upper bound (`ruzsa_szemeredi_linear_berge_triangle`), and Behrend lower bound (`behrend_linear_berge_triangle_lower_bound`).
- **Paper modules (`namespace Papers.arxiv_2110_01184`)**:
  - `Papers.arxiv_2110_01184`: top-level module exporting all paper submodules.
  - [`Defs.lean`](Papers/arxiv_2110_01184/Defs.lean): `IsBergeFamilyFree`, `bergeFamilyExtremalNumber`, `containsBerge_bookGraph_iff`, `shadowGraph`, `redShadowGraph`, `blueShadowGraph`, `redRichSubhypergraph` ($H_r$), `blueRichSubhypergraph` ($H_b$), `card_edges_redRich_add_blueRich`, Section 1 theorems (`edwards_khadziivanov_nikiforov`, `gyori_berge_triangle_bound`), and `BergeBookConjecture`.
  - [`RedHyperedges.lean`](Papers/arxiv_2110_01184/RedHyperedges.lean): two-matching independent-set theorem (`exists_subset_disjoint_maps_card_ge`), shadow double-counting, and Claim 5 (`lemma_five_redRich_le`, `lemma_five_redRich_real_le`).
  - [`BlueHyperedges.lean`](Papers/arxiv_2110_01184/BlueHyperedges.lean): Claim 6 (`codegree_blueRich_le`), linear and Berge-$C_3$-free extraction with the `(6k - 8)` and `(6k - 5)` factors, and repaired Claim 7 (`lemma_seven_blueRich_threshold`, `lemma_seven_blueRich_fn_threshold`, `lemma_seven_blueRich_unconditional`).
  - [`Counterexamples.lean`](Papers/arxiv_2110_01184/Counterexamples.lean): formal disproofs and adjusted formulations for Claim 7's intermediate bound and Figure 1's vertex count, Figure 1 book-free lower bounds (`sq_le_eight_mul_bergeExtremalNumber_three_bookGraph`), and supplementary threshold/equality disproofs.
  - [`MainResults.lean`](Papers/arxiv_2110_01184/MainResults.lean): repaired Theorem 4 (`theorem_four_repaired_threshold`, `theorem_four_repaired_fn_threshold`, `theorem_four_book_free_bound`, `theorem_four_extremal_upper_bound`), the main asymptotic equality (`tendsto_bergeExtremalNumber_bookGraph_div`, `bergeExtremalNumber_bookGraph_asymptotic`), and joint non-vacuity witnesses (`bookGraph_extremal_joint_nonvacuity`, `bookGraph_two_nonempty_red_and_blue_witness`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2110_01184` |
|:--- |:--- |
| Abstract asymptotic equality (`main.tex:82-84`) | `tendsto_bergeExtremalNumber_bookGraph_div`, `bergeExtremalNumber_bookGraph_asymptotic` |
| Berge $k$-book $B_k$, $\mathrm{ex}_r(n, \mathcal{F})$ (`main.tex:87, 102`) | `containsBerge_bookGraph_iff`, `IsBergeFamilyFree`, `bergeFamilyExtremalNumber` |
| Theorem 1 (`main.tex:96-98`) | `edwards_khadziivanov_nikiforov`, `edwards_khadziivanov_nikiforov_edge` |
| Theorem 2, Győri (`main.tex:106-108`) | `gyori_berge_triangle_bound`, `gyori_berge_triangle_extremal` |
| Theorem 3 (`main.tex:111-113`) | `theorem_three_ruzsa_szemeredi` |
| Theorem 4 (`main.tex:117-121, 235-237`) | `theorem_four_repaired_threshold`, `theorem_four_repaired_fn_threshold`, `theorem_four_book_free_bound`, `theorem_four_extremal_upper_bound` |
| Sharpness construction & Figure 1 (`main.tex:122-157`) | `extremal_construction_vertex_count_disproof`, `isBergeFree_doubledBipartiteThreeFin_bookGraph`, `bergeExtremalNumber_three_bookGraph_ge`, `sq_le_eight_mul_bergeExtremalNumber_three_bookGraph` |
| 2-shadow red/blue split (`main.tex:165-167`) | `shadowGraph`, `redShadowGraph`, `blueShadowGraph`, `redRichSubhypergraph`, `blueRichSubhypergraph`, `card_edges_redRich_add_blueRich` |
| Claim 5 (`main.tex:169-189`) | `lemma_five_redRich_le`, `lemma_five_redRich_real_le` |
| Claim 6 (`main.tex:193-214`) | `codegree_blueRich_le` |
| Claim 7 (`main.tex:217-232`) | `sevenVertexLinearWitness`, `lemma_seven_intermediate_disproof`, `lemma_seven_blueRich_threshold`, `lemma_seven_blueRich_fn_threshold`, `lemma_seven_blueRich_unconditional` |
| Conjecture 1 (`main.tex:241-243`) | `BergeBookConjecture`, `bergeBookConjecture_iff` |
