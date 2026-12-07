# Faster 3-coloring of small-diameter graphs (`arXiv:2104.13860`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Michał Dębski, Marta Piecyk, and Paweł Rzążewski,
*"Faster 3-coloring of small-diameter graphs"* (`arXiv:2104.13860`).

All theorems, propositions, lemmas, claims, and corollaries in the compiled source preprint
(`main.tex`) are proved completely with zero `sorry`, zero `admit`,
zero `native_decide`, and zero custom axioms, unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Faster 3-coloring of small-diameter graphs*
- **Author(s)**: Michał Dębski, Marta Piecyk, Paweł Rzążewski
- **Copyright**: Copyright © 2021 M. Dębski, M. Piecyk, and P. Rzążewski (from `\Copyright{M. D\k{e}bski, M. Piecyk, and P. Rz\k{a}\.zewski}` in `main.tex:226`)
- **Source**: https://arxiv.org/abs/2104.13860 (`arXiv:2104.13860v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Theorem Mapping

All declarations live in `namespace Papers.arxiv_2104_13860` and are re-exported by
`Papers/arxiv_2104_13860.lean`.

The computational complexity model uses multi-tape Turing machines and explicit-stack recursion
schemes from `CslibFrontier` (`P`, `DecidableInTimeO`, `ComputableInPolyTime`,
`StackRecursion.Scheme`, `NativeCertificate`) together with `Mathlib`'s `SimpleGraph`, `ediam`,
and probability/analysis libraries.

| Source claim (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2104_13860.*`) | Module | Summary |
| :--- | :--- | :--- | :--- |
| Theorem (`thm:MSdiam2`, L307) | `thm_MSdiam2` | `Diam3Algorithm` | `List 3-Coloring` on diameter-2 graphs in `2^{O(n^{1/2} log^{1/2} n)}` time |
| Theorem (`thm:diam3`, L353) | `thm_diam3` | `Diam3Algorithm` | `List 3-Coloring` on diameter-3 graphs in `2^{O(n^{2/3} log^{2/3} n)}` time |
| Theorem (`thm:main`, L371) | `thm_main`, `thm_main_le` | `Diam2Algorithm` | `List 3-Coloring` on diameter-2 (and diameter `≤ 2`) graphs in `2^{O(n^{1/3} log^2 n)}` time |
| Theorem (`thm:edwards`, L426) | `thm_edwards` | `Edwards` | Polynomial-time solver for `List Coloring` with arbitrary `ℕ`-lists of size `≤ 2` via 2-SAT |
| Proposition (`prop:distance`, L446) | `prop_distance`, `prop_distance_H`, `prop_distance_diam_four_counterexample` | `LayerStructure` | In a reduced diameter-`≤ 3` instance, any `u, v ∈ V₂ ∪ V₃` have distance `≤ d` in `G[V₂ ∪ V₃]` or intersect `V₂` (plus diameter-4 sharpness counterexample) |
| Corollary (`cor:neighborhoods`, L466) | `cor_neighborhoods`, `cor_neighborhoods_H` | `LayerStructure` | For every `v ∈ V₃` in a reduced diameter-`d` (`d ∈ {2, 3}`) instance, `N_{G[V₂ ∪ V₃]}^{≤ d-1}[v]` dominates `V₃` |
| Theorem (`thm:sec3`, L478) | `thm_sec3`, `thm_diam3_general_eq`, `thm_diam3_general_le` | `Diam3Algorithm` | Unified `2^{O(n^{(d-1)/d} log^{(d-1)/d} n)}` algorithm for `d ∈ {2, 3}` (and general `H` with `(P1)` + distinct neighborhoods) |
| Theorem (`thm_chernoff`, L516) | `thm_chernoff` | `Chernoff` | McDiarmid's Chernoff bound for independent `[0, 1]`-valued random variables |
| Corollary (`cor_chernoff`, L534) | `cor_chernoff`, `cor_chernoff_upper`, `cor_chernoff_lower` | `Chernoff` | Upper and lower Chernoff tail bounds using upper/lower mean bounds |
| Lemma (`lemma_technical`, L560) | `lemma_technical`, `lemma_technical_general`, `lemma_technical_closed` | `TechnicalLemma` | Existence of `S ⊆ A, S̃ ⊆ V \ A` of size `≤ K n^{1/3} log n` whose closure `S ∪ S̃ ∪ (N(S) ∩ N(S̃))` dominates `≥ n / 6` (resp. `n / (2q)`) vertices |
| Claim (`claim_manyThreats`, L602) | `claim_manyThreats`, `claim_manyThreats_general` | `TechnicalLemma` | Existence of `S̃ ⊆ N(v_a)` of size `≤ 200 n^{1/3} log n` with `≥ |A|/2` vertices `w ∈ A` threatened by `≥ 8 n^{2/3} log n` vertices of `A` |
| Claim (`claim_Domination`, L656) | `claim_Domination` | `TechnicalLemma` | Existence of `S ⊆ A` of size `≤ 2 n^{1/3}` such that `S ∪ S̃ ∪ (N(S) ∩ N(S̃))` dominates `≥ |A|/2` vertices of `A` |
| Family `ℋ` classification (L776–789) | `inFamilyH_classification` | `FamilyH` | Every finite connected `H` with `(P1)` has `|V(H)| ≤ 2` or is isomorphic to `C_k`, `P_k`, `oneLoopPath k`, or `P*_k` |
| Distance-splitting observation (L791–796) | `hasListHomomorphism_split_of_edist_gt`, `hasListHomomorphism_deleteVertex_iff` | `FamilyH` | Splitting `(G, L)` into `(G, L_x)` and `(G, L_y)` when `dist_H(x, y) > diam(G)` |
| Section 5.1 Theorem 1 (L799–807) | `thm_ext_diam2` | `Extensions` | Diameter-2 `List H-Coloring` trichotomy for `H ∈ ℋ` (`P`, `2^{O(n^{1/3} log^2 n)}`, `2^{O(n^{1/2} log^{1/2} n)}`) |
| Section 5.1 Theorem 2 (L809–816) | `thm_ext_diam3` | `Extensions` | Diameter-3 `List H-Coloring` dichotomy for `H ∈ ℋ` (`P` vs `2^{O(n^{2/3} log^{2/3} n)}`) |
| Joint non-vacuity witnesses | `nondegenerate_joint_witnesses` | `Extensions` | Unconditional non-degenerate witnesses inhabiting the hypotheses of the main theorems |

## Module Structure

- `Papers/arxiv_2104_13860/Defs.lean`: Target graphs with optional loops (`LoopGraph`, `K3`, `cycle`, `path`, `oneLoopPath`, `twoLoopPath`), properties `(P1)`–`(P3)`, family `ℋ` (`InFamilyH`), list homomorphisms, reduction rule `(R1)`, layers (`layerOne`, `layerTwo`, `layerHigh`), bitstring encodings (`FinListGraph`, `RawInstance`, `ListHColoringDiamEq`, `ListHColoringDiamLe`).
- `Papers/arxiv_2104_13860/LayerStructure.lean`: Rule `(R1)` invariance, vertex contraction preserving diameter `≤ 2`, `prop_distance`, `cor_neighborhoods`, and diameter-4 sharpness counterexample.
- `Papers/arxiv_2104_13860/Chernoff.lean`: McDiarmid's Chernoff bound (`thm_chernoff`) and two-sided corollary (`cor_chernoff`) proved from `CslibFrontier.Probability.Chernoff`.
- `Papers/arxiv_2104_13860/TechnicalLemma.lean`: Finite product-space probabilistic method proving `claim_manyThreats`, `claim_Domination`, and `lemma_technical` (plus its general `q`-color form for Section 4 and Section 5.1).
- `Papers/arxiv_2104_13860/Edwards.lean`: Polynomial-time 2-SAT reduction (`thm_edwards`), raw graph/diameter checkers (`rawCheckDiamLe`, `rawCheckDiamEq`), and polynomial-time `(R1)` closure (`rawReduceR1`).
- `Papers/arxiv_2104_13860/PolyTimeSolvers.lean`: Polynomial-time solvers for `|V(H)| ≤ 2`, `C_4`, `P_k`, and `oneLoopPath k` (via 2-SAT reduction and zigzag encoding).
- `Papers/arxiv_2104_13860/Diam3Primitives.lean`: Branching recurrence `branchPhi`, Section 3 raw primitives, explicit-stack recursion scheme `diam3Scheme`, and polynomial-time transition certificates.
- `Papers/arxiv_2104_13860/Diam3Rules.lean`: Soundness and measure-drop proofs for Section 3 Case A (high-degree branching) and Case B (ball enumeration).
- `Papers/arxiv_2104_13860/Diam3Algorithm.lean`: Inductive `Eval` bound and complexity proofs of `thm_diam3_general_eq`, `thm_diam3_general_le`, `thm_sec3`, `thm_MSdiam2`, and `thm_diam3`.
- `Papers/arxiv_2104_13860/Diam2Recurrence.lean`: Section 4 potential function `diam2H`, fuel exponent `diam2FuelExp`, and recurrence inequalities for rules `(B0)`–`(B4)`.
- `Papers/arxiv_2104_13860/Diam2Branching.lean`: Raw vertex-pair contraction (`rawContractPair`), branching-rule selectors (`rawB1Vertex`, `rawB2Vertex`, `rawB3First`, `rawB3Second`), `(B4)` base-`B` tuple decoders, and polynomial-time certificates.
- `Papers/arxiv_2104_13860/Diam2Rules.lean`: Soundness and progress proofs for Section 4 rules `(B0)`–`(B3)` and `(P2)` common-neighborhood bounds.
- `Papers/arxiv_2104_13860/Diam2RuleB4.lean`: Soundness and `1/(2q)`-drop proof for Section 4 rule `(B4)` via `lemma_technical_general`.
- `Papers/arxiv_2104_13860/Diam2Scheme.lean`: Explicit-stack recursion scheme `diam2Scheme` and polynomial-time transition certificates.
- `Papers/arxiv_2104_13860/Diam2Algorithm.lean`: Inductive `Eval` bound and complexity proofs of `thm_diam2_p123_eq`, `thm_diam2_p123_le`, `thm_main`, and `thm_main_le`.
- `Papers/arxiv_2104_13860/FamilyH.lean`: Classification of `ℋ` (`inFamilyH_classification`), distance-splitting (`hasListHomomorphism_split_of_edist_gt`), isomorphism transfer (`mem_P_of_iso`), and polynomial-time solvers for long cycles and two-loop paths.
- `Papers/arxiv_2104_13860/Extensions.lean`: Properties `(P1)`–`(P3)` and distinct neighborhoods for `C_3, C_5, C_6, C_7, P*_3, P*_4`, Section 5.1 dichotomy theorems (`thm_ext_diam2`, `thm_ext_diam3`), and `nondegenerate_joint_witnesses`.
- `Papers/arxiv_2104_13860.lean`: Package entrypoint re-exporting all 17 submodules.
