# Duality and Tangles of Set Separations (`arXiv:2109.08398v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
*Duality and tangles of set separations*, `arXiv:2109.08398v2` (2021).

## Formalization Notes

The notes below record the discrepancies between the compiled LaTeX source
`DualityASS.tex` (`arXiv:2109.08398v2`) and the repaired Lean 4
formalizations in `Papers/arxiv_2109_08398/`, each accompanied by a compiling counterexample on a
genuine domain object satisfying all standing assumptions of the paper.

### 1. Section 2 (`Prelim`, line 225): Partial Order on Set Separations

- **Source text**: Line 225 defines `(A, B) ≤ (C, D)` by `A ⊆ C` and `D ⊆ C` (repeating `C` in the
  second conjunct).
- **Intended mathematical condition**: `A ⊆ C` and `D ⊆ B`.
- **Counterexamples**: On `SetSeparation (Fin 2)`, the literal predicate
  `Papers.arxiv_2109_08398.literalPrelimLE` fails reflexivity on `({0}, univ)`
  (`erratum_order_literal_fails_refl` in `ErrataWitnesses.lean`) and fails antisymmetry on
  `((univ, ∅), (univ, {0}))` (`erratum_order_literal_fails_antisymm`).
- **Formalization**: Formalized with `A ⊆ C ∧ D ⊆ B` via `Combinatorics.SetSeparation.instSeparationLattice`
  (`repairedPrelimLE_iff`).

### 2. Section 2 (`Prelim`, line 227): Supremum and Infimum of Set Separations

- **Source text**: Line 227 writes that `(A, B)` and `(C, D)` have supremum `(A ∪ B, C ∩ D)` and
  infimum `(A ∩ B, C ∪ D)`.
- **Intended mathematical operations**: `(A ∪ C, B ∩ D)` for supremum and `(A ∩ C, B ∪ D)` for
  infimum.
- **Counterexamples**: On `SetSeparation (Fin 2)`, the literal expressions `literalPrelimSup` and
  `literalPrelimInf` fail idempotence on `({0}, {1})` (`erratum_sup_literal_fails_idemp`,
  `erratum_inf_literal_fails_idemp`) and disagree with the least upper bound of `({0}, {1})` and
  `({0}, univ)` (`erratum_sup_literal_fails_lub` in `ErrataWitnesses.lean`).
- **Formalization**: Formalized with `(A ∪ C, B ∩ D)` and `(A ∩ C, B ∪ D)` in
  `Combinatorics.SetSeparation.instSeparationLattice` (`repaired_sup_inf_idemp`).

### 3. Section 4.1 (`lem:set_shift_order_fn`, lines 400–422): Missing Overlap Correction Term

- **Source text**: Lemma `lem:set_shift_order_fn` (`DualityASS.tex`, lines 403–406) states
  `|A, B|_X = |E(A_B^▷, B)| + |E(B_A^▷, A)| - |E(A_B^▷ ∩ B_A^▷, X)| / 2 - |E(Y, A ∩ B)| / 2`.
- **Note**: In the sum rearrangement (lines 413–419), vertices `x ∈ A ∩ B` adjacent to tied
  vertices `y ∈ A_B^▷ ∩ B_A^▷` contribute `+ |N(y)|` from the first two sums while subtracting
  `|N(y)| / 2` in the third sum AND `|N(y) ∩ A ∩ B| / 2` in the fourth sum; when `y` is tied and
  incident to `x ∈ A ∩ B`, the edge `xy` is counted once in `|E(A_B^▷, B)| + |E(B_A^▷, A)|` (it
  contributes `1 + 1 - 1/2 - 1/2 = 1` instead of the actual `fiberOrder` contribution `1/2`, off
  by `- |E(A ∩ B, A_B^▷ ∩ B_A^▷)| / 2`).
- **Counterexample**: On `K_{4,4}` (`k44Graph`) with `k44OverlapWitnessSep = ({0, 1, 2}, {1, 2, 3})`,
  `leftOrder k44Graph k44OverlapWitnessSep = 8`, whereas `literalSetShiftOrderRHS` evaluates to
  `12` (`erratum_set_shift_order_fn_k44_fails` in `SetSeparationTangles.lean`).
- **Formalization**: `leftOrder_eq_cut_identity` includes `- |E(A ∩ B, A_B^▷ ∩ B_A^▷)| / 2`. Note that
  `lem:set_fixed_shift_order` (`rightOrder_shiftRight_le`, `leftOrder_shiftLeft_le`) remains true as
  stated because dropping the nonpositive missing term `- |E(A ∩ B, A_B^▷ ∩ B_A^▷)| / 2` preserves
  the upper bound.

## Source & Attribution

- **Title**: *Duality and tangles of set separations*
- **Author(s)**: Reinhard Diestel, Christian Elbracht, Joshua Erde, Maximilian Teegen
- **Copyright**: Copyright © 2021 Reinhard Diestel, Christian Elbracht, Joshua Erde, Maximilian
  Teegen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.08398 (`arXiv:2109.08398`, formalized from
  `arXiv:2109.08398v2`); arXiv math.CO (2021).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

All formalizable compiled mathematical definitions, lemmas, propositions, theorems, and
corollaries from `DualityASS.tex` (`arXiv:2109.08398v2`,
Sections 2–5) are formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

- **Shared mathematical foundations**: Abstract separation systems (`Combinatorics.SeparationOrder`,
  `Combinatorics.SeparationLattice`, `Combinatorics.IsSubmodular`, `Combinatorics.sublevel`,
  `Combinatorics.IsStructurallySubmodular`) and set/partition universes with incidence order
  functions (`Combinatorics.SetSeparation`, `Combinatorics.SetPartition`,
  `Combinatorics.IsSetTangle`, `Combinatorics.IsRegularProfile`, `Combinatorics.IsPartitionTangle`,
  `Combinatorics.fiberOrder`, `Combinatorics.incidenceOrder`,
  `Combinatorics.partitionIncidenceOrder`) live in
  `PaperLib/Combinatorics/SeparationSystem/Basic.lean` and
  `PaperLib/Combinatorics/SeparationSystem/SetSeparation.lean`, alongside `Mathlib`'s
  `SimpleGraph` and `completeBipartiteGraph`.
- **Non-theorem exposition**: Motivational introduction (Section 1), open discussion remarks,
  and figure illustrations (`bdry`, `chain diagram`, `fig:innerproduct`) are expository rather
  than formal claims; their underlying boundary/inner-product mathematics is formalized in
  `HomologyInnerProduct.lean`.
- **Non-isolated vertices in edge-transfer**: Section 4.2–4.3 edge-to-vertex transfers include
  the graph-non-isolation hypothesis `∀ x, (leftNeighbors G x).Nonempty` (following the
  connectedness assumption in Section 4.2 prose), with sharpness witnesses on `K_{3,3} ⊔ {x₀}`.
- **Statement discrepancies**: Literal source discrepancies in Section 2 (`Prelim` lines 225,
  227) and Section 4.1 (`lem:set_shift_order_fn`, missing overlap correction term) are
  documented—with repaired Lean statements and compiling counterexamples on genuine carriers—in
  `## Formalization Notes`.

## Module Map

| Module | Coverage (`DualityASS.tex`, `arXiv:2109.08398v2`) |
|:--- |:--- |
| `Papers/arxiv_2109_08398.lean` | Root umbrella importing all nine paper modules |
| [`DualityBasics.lean`](Papers/arxiv_2109_08398/DualityBasics.lean) | Section 3.1–3.3: bipartite duality `(*)`, partition dualization `(**)`, separation dualization `(***)` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2109_08398/ErrataWitnesses.lean) | Section 2 (`Prelim` lines 225, 227) counterexamples on `Fin 2` and `K_{4,4}` setup |
| [`SetSeparationTangles.lean`](Papers/arxiv_2109_08398/SetSeparationTangles.lean) | Section 4.1: shifts `(·)▷`/`(·)◁`, `lem:order_submodular`, `lem:set_shift_order_fn` (repaired + counterexample), `lem:set_fixed_shift_order`, `thm:shifttangle_set`, `thm:double_shift_set`, `K_{4,4}` witness |
| [`EdgeShifts.lean`](Papers/arxiv_2109_08398/EdgeShifts.lean) | Section 4.2 setup: `edgeIncident`, `edgeOrder`, `lem:edge_submod`, `(·)^E`, `(·)^◀`/`(·)^▶`, `X ↔ Y` swap symmetry |
| [`EdgeLocalMoves.lean`](Papers/arxiv_2109_08398/EdgeLocalMoves.lean) | Section 4.2 lemmas: `lem:shift_hom`, `lem:order_shift`, `lem:move_over`, `lem:minimal_induced`, `lem:set_edge_decrease`, `lem:move_to_middle` |
| [`EdgeTangles.lean`](Papers/arxiv_2109_08398/EdgeTangles.lean) | Section 4.2 main theorems: `prop:edges_to_vtx`, `prop:vtx_to_edges`, `cor:double_shift`, `thm:shifttangle_weaker`, `thm:double_shift_weaker`, `K_{4,4}` & `K_{3,3} ⊔ {x₀}` witnesses |
| [`Generalizations.lean`](Papers/arxiv_2109_08398/Generalizations.lean) | Section 4.3: `thm:shiftprofile`, `thm:double_shift_profile`, push-forward inclusion (line 801), `thm:shift_bipart`, `thm:double_shift_bipart`, `K_{4,4}` & `K_{3,2}` witnesses |
| [`EdgeProfileTangles.lean`](Papers/arxiv_2109_08398/EdgeProfileTangles.lean) | Section 4.3 edge profiles: `prop:edges_to_vtx_profiles`, `prop:vtx_to_edges_profiles`, `K_{4,4}` & `K_{3,3} ⊔ {x₀}` witnesses |
| [`HomologyInnerProduct.lean`](Papers/arxiv_2109_08398/HomologyInnerProduct.lean) | Section 5.1–5.2: chain/cochain maps, Prop. `vs`, `lem:symmetry`, `lem:innerproduct` (`QuotOneChain` & `RealQuotOneChain`), `sepNorm`, structural submodularity (line 986) |
