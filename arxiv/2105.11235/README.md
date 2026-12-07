# Coloring Squares of Planar Graphs with Small Maximum Degree (`arXiv:2105.11235v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Theorem 1 and all structural and discharging arguments from Mateusz Krzyziński, Paweł Rzążewski, and Szymon Tur, *"Coloring squares of planar graphs with small maximum degree"* (`arXiv:2105.11235v1`, 2021-05-24).

## Formalization Notes

Discrepancies between the compiled LaTeX source of Mateusz Krzyziński, Paweł Rzążewski, and Szymon Tur, *"Coloring squares of planar graphs with small maximum degree"* (`arXiv:2105.11235v1`, 2021-05-24), and the statements verified in Lean 4. Every counterexample and amended statement below compiles under standard Lean axioms in [ErrataExamples.lean](Papers/arxiv_2105_11235/ErrataExamples.lean) and [ForbiddenConfigs.lean](Papers/arxiv_2105_11235/ForbiddenConfigs.lean).

### 1. Reduction to `Δ ≥ 6` via Zhu and Bu (`main.tex:121`)

- **Compiled source**: Section 3 (`main.tex:121`) asserts: *"Observe that by the already mentioned result by Zhu and Bu [20] we can safely assume that $\Delta \geq 6$."* Table 1 (`intro.tex:55–56`) quotes Zhu and Bu's bound for $\Delta \le 5$ as $\chi_2(G) \le 20$.
- **Note**: For $\Delta = 4$ and $\Delta = 5$, the bound $\chi_2(G) \le 20$ does not imply $\chi_2(G) \le 3\Delta + 4$, since $3 \cdot 4 + 4 = 16 < 20$ and $3 \cdot 5 + 4 = 19 < 20$ (nor do the other bounds summarized in Table 1 provide $\chi_2(G) \le 16$ at $\Delta = 4$ or $\chi_2(G) \le 19$ at $\Delta = 5$; Thomassen's bound $\chi_2(G) \le 7$ covers only $\Delta \le 3$).
- **Counterexample (`ErrataExamples.lean`)**: `zhuBu_le_twenty_not_implies_three_mul_add_four` (`¬ 20 ≤ 3 * 4 + 4 ∧ ¬ 20 ≤ 3 * 5 + 4`) and `zhuBu_bound_not_implies_of_le_five`.
- **Resolution (`MainTheorem.lean`)**: Rather than invoking Zhu and Bu for $\Delta \le 5$, all low-degree regimes are proved directly under standard Lean axioms: `colorable_graphPower_two_of_le_three` ($\Delta \le 3$ via the greedy $\Delta^2 + 1$ bound), `colorable_graphPower_two_of_eq_four` ($\Delta = 4$ via Brooks' theorem and the triangle-free planar Euler bound), and `no_isMinimalCounterexample_of_eq_five` / `colorable_graphPower_two_of_eq_five` ($\Delta = 5$ via reducible configurations and modified discharging). Together with `no_isMinimalCounterexample_of_six_le` for $6 \le \Delta$, this establishes `main_theorem` unconditionally for every $\Delta : \mathbb{N}$.

### 2. Missing `deg(v) ≠ 4` guard in Claim 1.8 (`forbidden_configurations.tex:107–112`)

- **Compiled source**: Claim 1.8 (`forbidden_configurations.tex:107–109`) states: *"If $v$ is a $7^-$ vertex and all faces incident to $v$ are 3-faces, then $v$ is not incident to a weird 3-face."* Its proof (`forbidden_configurations.tex:110–112`) deduces from Claim 1.7 that $v$ has no $4$-vertex neighbor and concludes that $v$ is incident to no weird $3$-face.
- **Note**: Claim 1.7 rules out a $4$-vertex *neighbor* of $v$, not $v$ itself being a $4$-vertex. If $\deg(v) = 4$ and all neighbors of $v$ have degree at least $8$ (and all incident faces are $3$-faces), then every $3$-face incident to $v$ is itself weird with $v$ as its $4$-vertex. In Section 3.2, Claim 1.8 is only invoked at $\deg(v) \in \{6, 7\}$, where $\deg(v) \ne 4$ holds.
- **Counterexample (`ErrataExamples.lean`)**: `noweirdface_counterexample` constructs an explicit $34$-vertex finite triangulation `noweirdfaceGraph` (`Fin 34`, maximum degree `12 ≥ 6`) with rotation system `noweirdfaceRot` that is Wagner-planar, $2$-vertex-connected (Claim 1.1), and satisfies all local structural Claims 1.2 through 1.7, while vertex `0` has $\deg(0) = 4 \le 7$, is incident exclusively to $3$-faces, and lies on weird $3$-faces.
- **Amended statement (`ForbiddenConfigs.lean` / `ErrataExamples.lean`)**: `IsMinimalCounterexample.no_weird_face_of_all_three_faces` adds `(hv4 : G.degree v ≠ 4)` (also stated with `5 ≤ G.degree v` in `repaired_noweirdface_of_five_le`), which suffices directly in `finalChargeV_nonneg_of_degree_six` and `finalChargeV_nonneg_of_degree_seven`.

### 3. Missing `deg(v) ≠ 4` guard in Claim 1.9 (`forbidden_configurations.tex:114–120`)

- **Compiled source**: Claim 1.9 (`forbidden_configurations.tex:114–117`) states: *"Let $v$ be a $7^-$ vertex and let $\mathbf{f}$ be a fan centered at $v$. If $\mathbf{f}$ contains a weird 3-face $f$, then $f$ is an outer face of $\mathbf{f}$ and the 4-vertex of $f$ is an outer vertex of $\mathbf{f}$."* Its proof (`forbidden_configurations.tex:118–120`) applies Claim 1.7 to exclude a $4$-vertex at a non-outer vertex of $\mathbf{f}$.
- **Note**: As in Claim 1.8, Claim 1.7 prevents any *neighbor* of $v$ in a fan of length $\ge 2$ from having degree $4$, but does not rule out $\deg(v) = 4$. If $\deg(v) = 4$ and $\mathbf{f}$ contains at least three $3$-faces with neighbors of degree $\ge 8$, any interior $3$-face of $\mathbf{f}$ is weird with $v$ as its $4$-vertex, giving a counterexample to both the outer-face conclusion and the outer-vertex conclusion. In Section 3.2, Claim 1.9 is only used for $\deg(v) \in \{6, 7\}$.
- **Counterexample (`ErrataExamples.lean`)**: `weirdouter_counterexample` constructs an explicit $38$-vertex finite planar graph `weirdouterGraph` (`Fin 38`, maximum degree `14 ≥ 6`) with rotation system `weirdouterRot` (`70` $3$-faces and one $4$-face `[0, 2, 10, 1]`) that is Wagner-planar, $2$-vertex-connected (Claim 1.1), and satisfies Claims 1.2 through 1.7, yet vertex `0` has $\deg(0) = 4 \le 7$ and a length-$3$ fan `[0, 2, 3], [0, 3, 4], [0, 4, 1]` whose middle $3$-face `[0, 3, 4]` (dart `(0, 3)`) is weird and whose $4$-vertex `0` is not an outer vertex of the fan.
- **Amended statement (`ForbiddenConfigs.lean` / `ErrataExamples.lean`)**: `IsMinimalCounterexample.weird_face_outer_of_fan` adds `(hv4 : G.degree v ≠ 4)` (also stated with `5 ≤ G.degree v` in `repaired_weirdouter_of_five_le`), matching all uses in Section 3.2.

## Source & Attribution

- **Title**: *Coloring squares of planar graphs with small maximum degree*
- **Author(s)**: Mateusz Krzyziński, Paweł Rzążewski, Szymon Tur
- **Copyright**: Copyright © 2021 Mateusz Krzyziński, Paweł Rzążewski, Szymon Tur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.11235 (`arXiv:2105.11235v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Main theorem (`Theorem 1`)**: Proved in full in `Papers.arxiv_2105_11235.main_theorem` (`Papers/arxiv_2105_11235/MainTheorem.lean`) for every finite simple graph `G` and every maximum degree `Δ : ℕ`, showing `(G.graphPower 2).chromaticNumber ≤ (3 * G.maxDegree + 4 : ℕ)` for topologically planar graphs (together with Wagner-planar, Kuratowski-planar, and straight-line planar forms).
- **All 14 forbidden-configuration claims (`Claim 1.1`–`Claim 1.14`) and discharging (`R1`–`R6`)**: Formalized in `ForbiddenConfigs.lean` and `Discharging.lean` for `6 ≤ Δ`, with low-degree regimes (`Δ ≤ 3`, `Δ = 4`, `Δ = 5`) proved directly in `MainTheorem.lean` under standard Lean axioms.
- **Wegner's conjecture (`intro.tex`)**: Defined as the open-conjecture predicate `PaperLib.SimpleGraph.WegnerConjecture` (via `PaperLib.SimpleGraph.wegnerBound` and `PaperLib.SimpleGraph.SatisfiesWegnerBound`) in `PaperLib/Combinatorics/SimpleGraph/WegnerConjecture.lean`, alongside unconditional bounds (`Δ + 1 ≤ χ(G²) ≤ Δ² + 1`, `Δ ≤ 2`, acyclic graphs) and concrete models (`C_5`, `K_4`, and non-planar sharpness `K_{6,6}`).
- **Expository material**: The literature-comparison summary (`Table 1` and `fig:results_plot`) in Section 1 of the paper is descriptive background rather than a proved theorem; the three compiled-source discrepancies in the reduction (`Δ ≤ 5`) and Claims 1.8 / 1.9 are documented with compiling counterexamples and repairs in `## Formalization Notes`.

## Module Map

- `Papers.arxiv_2105_11235` (`Papers/arxiv_2105_11235.lean`) — top-level umbrella module exporting all paper submodules.
- [Defs.lean](Papers/arxiv_2105_11235/Defs.lean) — distance-2 adjacency (`distLeTwo`), `IsMinimalCounterexample`, `FaceOrbit`, `faceLen`, `IsWeirdFace`, `IsBadNeighbor`, `IsVeryBadNeighbor`, and charge transfers (`transferVF`, `transferFV`, `transferVV`, `finalChargeV`, `finalChargeF`).
- [Recoloring.lean](Papers/arxiv_2105_11235/Recoloring.lean) — distance-2 coloring equivalence, blocked-color savings identities, greedy 1- and 2-vertex recoloring, and cutvertex coloring gluing.
- [PlanarSurgery.lean](Papers/arxiv_2105_11235/PlanarSurgery.lean) — minor-based planarity preservation under vertex/edge deletions and star edge additions, Euler's initial-charge identity (`-8`), and `Fan` decompositions.
- [ForbiddenConfigs.lean](Papers/arxiv_2105_11235/ForbiddenConfigs.lean) — all 14 structural claims (`clm:2connected` through `5v_4f_adj`) of Section 3.1.
- [Discharging.lean](Papers/arxiv_2105_11235/Discharging.lean) — charge conservation, vertex final charges (`deg = 3, 4, 5, 6, 7, ≥ 8`), face final charges (`deg = 3, 4, ≥ 5`), and the discharging contradiction.
- [MainTheorem.lean](Papers/arxiv_2105_11235/MainTheorem.lean) — unified proof of `main_theorem` combining `6 ≤ Δ` discharging with unconditional proofs for `Δ ≤ 3`, `Δ = 4` (via Brooks' theorem and the triangle-free planar Euler bound), and `Δ = 5` (via reducible configurations and modified discharging).
- [ErrataExamples.lean](Papers/arxiv_2105_11235/ErrataExamples.lean) — explicit counterexamples and amended statements for the compiled-source discrepancies in `arXiv:2105.11235v1`.
- [WegnerConjecture.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/WegnerConjecture.lean) — reusable `PaperLib` formalization of Wegner's bound, `WegnerConjecture`, degree bounds, unconditional base cases, and sharpness examples.
