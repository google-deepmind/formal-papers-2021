# The Complexity of Dependency Detection and Discovery in Relational Databases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Complexity of Dependency Detection and Discovery in Relational Databases* by Thomas Bläsius, Tobias Friedrich, and Martin Schirneck (`arXiv:2103.13331`, DOI: https://doi.org/10.1016/j.tcs.2021.11.020), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *The Complexity of Dependency Detection and Discovery in Relational Databases*
- **Author(s)**: Thomas Bläsius, Tobias Friedrich, Martin Schirneck
- **Copyright**: Copyright © 2022 Thomas Bläsius, Tobias Friedrich, Martin Schirneck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.13331v1 (`arXiv:2103.13331v1`); DOI: https://doi.org/10.1016/j.tcs.2021.11.020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the parameterized detection complexity and parsimonious enumeration complexity of unique column combinations (UCCs), functional dependencies (FDs), and inclusion dependencies (INDs) in relational databases on multi-tape Turing machines (`Cslib.Complexity` and `PaperLib`), together with the underlying `W[2]`-completeness of `HittingSet` and `WS[2]` and `W[3]`-completeness of `WA3NS` (the `W[3]` case of the Downey–Fellows Antimonotone Collapse Theorem). Two minor edge-case boundary conditions in the enumeration equivalence of Theorem 3(i)–(iii) (empty hyperedges `∅ ∈ E(H)`) and the database-size-additive conjunction of Lemma 12 (empty right database `s^{(1)} = ∅` at `X = ∅`) are analyzed and resolved in `## Formalization Notes` below.

### Module Map

- `Papers/arxiv_2103_13331/Defs.lean`: Relational schemas, records, databases, difference hypergraphs, punctured difference hypergraphs, UCCs, **Observation 5** (`Papers.arxiv_2103_13331.RelDatabase.obs_UCCs_and_transversals`), FDs, INDs, partial order `≼` (`Papers.arxiv_2103_13331.INDMapLe`), indicator functions, and all decision and enumeration problem definitions.
- `Papers/arxiv_2103_13331/UCCReductions.lean`: **Lemma 6** (`Papers.arxiv_2103_13331.lem_hs_to_unique`) and **Lemma 7** (`Papers.arxiv_2103_13331.lem_unique_to_fdfixed`, `Papers.arxiv_2103_13331.lem_fdfixed_to_fd`, `Papers.arxiv_2103_13331.lem_unique_to_fd`).
- `Papers/arxiv_2103_13331/UCCAndFDDetection.lean`: **Lemma 8** (`Papers.arxiv_2103_13331.lem_fd_to_ws2`), at-most-`k` FD reductions, and **Theorem 1** (`Papers.arxiv_2103_13331.thm_unique_fd_W2`).
- `Papers/arxiv_2103_13331/UCCAndFDDiscovery.lean`: **Lemma 9** (`Papers.arxiv_2103_13331.lem_parsimonious_transHyp_union`), empty-hyperedge boundary analysis (`Papers.arxiv_2103_13331.not_exists_bij_enumUnique_transHyp_of_empty_mem`), and **Theorem 3** (`Papers.arxiv_2103_13331.thm_equiv_transHyp`).
- `Papers/arxiv_2103_13331/INDMembership.lean`: **Lemma 10** (`Papers.arxiv_2103_13331.lem_ind_with_or_without_mapping`) and **Lemma 11** (`Papers.arxiv_2103_13331.lem_ind_to_wans_without_mapping`).
- `Papers/arxiv_2103_13331/INDDetection.lean`: **Lemma 12** (`Papers.arxiv_2103_13331.lem_ind_hardness_conjunction` and `Papers.arxiv_2103_13331.not_exists_size_additive_conjunction_of_empty_right`), **Lemma 13** (`Papers.arxiv_2103_13331.lem_ind_hardness_DNF`), and **Theorem 2** (`Papers.arxiv_2103_13331.thm_ind_W3`).
- `Papers/arxiv_2103_13331/INDDiscovery.lean`: **Lemma 14** (`Papers.arxiv_2103_13331.lem_enum_ind_transversal_hard`) and **Theorem 4** (`Papers.arxiv_2103_13331.thm_enum_ind`).
- `Papers/arxiv_2103_13331.lean`: Top-level public export module.

### Shared `PaperLib` Foundations Added

- `PaperLib/Combinatorics/Hypergraph/Minimization.lean`: Sperner minimization `min(H)` and transversal invariance `Tr(min(H)) = Tr(H)`.
- `PaperLib/Computability/Complexity/ParsimoniousEnumeration.lean`: Enumeration problems, parsimonious reductions (`PaperLib.Complexity.EnumParsimoniousReducible`, `PaperLib.Complexity.EnumParsimoniousEquiv`), and canonical sorted-list binary encodings for `Finset ℕ` and `Finset (ℕ × ℕ)`.
- `PaperLib/Computability/ParameterizedComplexity/WeftCertificate.lean`: Capped polynomial-time wire depths and wefts, bounded-weft Kleene override certificates, and refutation dualities across weft levels.
- `PaperLib/Computability/ParameterizedComplexity/HittingSet.lean`: `W[2]`-completeness of `HittingSet` and `WS[2]`.
- `PaperLib/Computability/ParameterizedComplexity/AntimonotoneThreeSAT.lean`: `W[3]`-completeness of `WA3NS` (Downey–Fellows Antimonotone Collapse for `W[3]`).

## Main Results Correspondence

| Paper Result | Lean Declaration |
| :--- | :--- |
| Theorem 1 (`thm:unique_fd_W[2]`) | `Papers.arxiv_2103_13331.thm_unique_fd_W2` |
| Theorem 2 (`thm:ind_W[3]`) | `Papers.arxiv_2103_13331.thm_ind_W3` |
| Theorem 3 (`thm:equiv_transHyp`) | `Papers.arxiv_2103_13331.thm_equiv_transHyp` |
| Theorem 4 (`thm:enum_ind`) | `Papers.arxiv_2103_13331.thm_enum_ind` |
| Observation 5 (`obs:UCCs_and_transversals`) | `Papers.arxiv_2103_13331.RelDatabase.obs_UCCs_and_transversals` |
| Lemma 6 (`lem:hs_to_unique`) | `Papers.arxiv_2103_13331.lem_hs_to_unique` |
| Lemma 7(i) (`case:unique_to_fdfixed`) | `Papers.arxiv_2103_13331.lem_unique_to_fdfixed` |
| Lemma 7(ii) (`case:fdfixed_to_fd`) | `Papers.arxiv_2103_13331.lem_fdfixed_to_fd` |
| Lemma 8 (`lem:fd_to_ws2`) | `Papers.arxiv_2103_13331.lem_fd_to_ws2` |
| Lemma 9 (`lem:parsimonious_transHyp_union`) | `Papers.arxiv_2103_13331.lem_parsimonious_transHyp_union` |
| Lemma 10 (`lem:ind-with-or-without-mapping`) | `Papers.arxiv_2103_13331.lem_ind_with_or_without_mapping` |
| Lemma 11 (`lem:ind-to-wans-without-mapping`) | `Papers.arxiv_2103_13331.lem_ind_to_wans_without_mapping` |
| Lemma 12 (`lem:ind-hardness_conjunction`) | `Papers.arxiv_2103_13331.lem_ind_hardness_conjunction` |
| Lemma 13 (`lem:ind-hardness_DNF`) | `Papers.arxiv_2103_13331.lem_ind_hardness_DNF` |
| Lemma 14 (`lem:enum_ind_transversal_hard`) | `Papers.arxiv_2103_13331.lem_enum_ind_transversal_hard` |

## Formalization Notes

1. **Empty hyperedges in Theorem 3(i)–(iii) (`thm:equiv_transHyp`, `dependencies_journal.tex:393-401`, and `lem:hs_to_unique`, `dependencies_journal.tex:894-933`, `arXiv:2103.13331`).** Section 2.1 (`dependencies_journal.tex:443-446`) permits a hypergraph `(V, H)` to contain the empty hyperedge `∅ ∈ H`, in which case `Tr(H) = ∅`. Section 2.2 (`dependencies_journal.tex:473-500`) defines a database `r` over a non-empty finite schema `R` as a finite set of records without duplicate rows, so `R` itself is always a unique column combination and `EnumUnique(r)` always contains at least one minimal UCC (`Papers.arxiv_2103_13331.enumUnique_nonempty`). Consequently, when `∅ ∈ H`, no bijection exists between `EnumUnique(r)` and `Tr(H)`, as shown under standard Lean axioms in `Papers.arxiv_2103_13331.not_exists_bij_enumUnique_transHyp_of_empty_mem` (with non-vacuity witness `Papers.arxiv_2103_13331.empty_edge_hypergraph_witness`). In the Lemma 6 construction, an empty edge `E_i = ∅` produces a record identical to the all-zero row `r_0`. For decision problems, Lemma 6 (`Papers.arxiv_2103_13331.lem_hs_to_unique`) and Theorem 1 (`Papers.arxiv_2103_13331.thm_unique_fd_W2`) hold unconditionally on all hypergraphs by mapping instances with `∅ ∈ H` to a fixed no-instance. For enumeration, `EnumFDfixed ≡_pars TransHyp` (`Papers.arxiv_2103_13331.enumFDfixed_equiv_transHyp`), `EnumUnique ≤_pars TransHyp` (`Papers.arxiv_2103_13331.enumUnique_parsimonious_transHyp`), `EnumUnique ≤_pars EnumFDfixed` (`Papers.arxiv_2103_13331.enumUnique_parsimonious_enumFDfixed`), and `EnumFD ≡_pars TransHypUnion` (`Papers.arxiv_2103_13331.lem_parsimonious_transHyp_union`) all hold unconditionally on all inputs, and full three-way parsimonious equivalence with `EnumUnique` is established on the standard domain of hypergraphs without empty edges and feasible fixed-RHS FD inputs (`Papers.arxiv_2103_13331.enumUnique_equiv_transHypNonempty`, `Papers.arxiv_2103_13331.enumUnique_equiv_enumFDfixedFeasible`, `Papers.arxiv_2103_13331.thm_equiv_transHyp`).

2. **Empty right database at `X = ∅` in Lemma 12 (`lem:ind-hardness_conjunction`, `dependencies_journal.tex:1608-1641`, `arXiv:2103.13331`).** Lemma 12 states that for any two same-schema database pairs `(r^{(1)}, s^{(1)})` and `(r^{(2)}, s^{(2)})` over `R`, there exists a pair `(r, s)` over `R` with `|r| = |r^{(1)}| + |r^{(2)}|`, `|s| = |s^{(1)}| + |s^{(2)}|`, and indicator `f_{(r, s)} = f^{(1)} ∧ f^{(2)}`. When `r^{(1)} ≠ ∅`, `s^{(1)} = ∅`, and `s^{(2)} ≠ ∅`, the empty column set `X = ∅` is not an inclusion dependency in `(r^{(1)}, ∅)` (`f^{(1)}(∅) = 0`), whereas any pair `(r, s)` satisfying `|s| = |s^{(1)}| + |s^{(2)}| ≥ 1` has `s ≠ ∅` and therefore satisfies `r[∅] ⊆ s[∅]` (`f_{(r, s)}(∅) = 1 ≠ 0`), because value disjointness separates rows only on non-empty attribute sets `X ≠ ∅`. This boundary case is proved under standard Lean axioms in `Papers.arxiv_2103_13331.not_exists_size_additive_conjunction_of_empty_right` (with non-vacuity witness `Papers.arxiv_2103_13331.lemma12_empty_right_boundary_witness`). In `Papers.arxiv_2103_13331.lem_ind_hardness_conjunction`, the value-shifted union `Papers.arxiv_2103_13331.conjSameSchemaDBPair` is proved to satisfy exact size-additivity together with `f_{(r, s)}(X) = f^{(1)}(X) ∧ f^{(2)}(X)` unconditionally for all non-empty `X ⊆ R` (`X.Nonempty`), and for all `X ⊆ R` (including `X = ∅`) whenever `s^{(1)} ≠ ∅ ∧ s^{(2)} ≠ ∅`. Because Lemma 13 (`Papers.arxiv_2103_13331.lem_ind_hardness_DNF`) produces non-empty `s` on every non-empty DNF and empty DNFs are handled directly in `Papers.arxiv_2103_13331.wa3nsToSameSchemaDBPair`, both Theorem 2 (`Papers.arxiv_2103_13331.thm_ind_W3`) and Theorem 4 (`Papers.arxiv_2103_13331.thm_enum_ind`) hold unconditionally.
