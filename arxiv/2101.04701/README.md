# Frequency-Constrained Edge Coloring of Hypergraphs (`arXiv:2101.04701v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Frequency-Constrained Edge Coloring of Hypergraphs*
- **Author(s)**: Saeed Shaebani, Meysam Alishahi
- **Copyright**: Copyright © 2021 Saeed Shaebani, Meysam Alishahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04701 (`arXiv:2101.04701v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers every mathematical definition, construction, theorem, remark,
example, and proposition in the compiled preprint `Frequency.tex`
(`arXiv:2101.04701v2`, submitted 2025-08-08, updated 2025-08-11). All declarations in
`Papers/arxiv_2101_04701/` live strictly inside `namespace Papers.arxiv_2101_04701` and are
proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
using shared canonical carriers (`Hypergraph`, `Hypergraph.Colorable`,
`Hypergraph.chromaticNumber`, `Hypergraph.EquitablyColorable`, `Hypergraph.colorabilityDefect`,
`Hypergraph.equitableColorabilityDefect`, `Hypergraph.kneserHypergraph`,
`Hypergraph.completeUniform`, `Hypergraph.IsMatching`, `ZMod.SignedPoset`, and
`Multiplicative (ZMod r)`).

Standing mathematical conventions of the paper are made explicit as binders where required
(`V(H).Finite` and `H.HasNonemptyEdges` for finite hypergraphs with nonempty hyperedges in
Theorems 1–3; `1 ≤ k`, `2 ≤ r`, and `r * k ≤ n` in Proposition 1). The prime base case of
Theorem 1 (``) is proved via `PaperLib.Combinatorics.Hypergraph.SimplicialTucker`
(`ZMod.exists_chain_of_equivariant_labeling`), and Theorem 3 (``) builds on
`PaperLib.Combinatorics.Hypergraph.EquitableDefect`
(`Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber`).

## Formalization Notes

None.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [ZpVec.lean](Papers/arxiv_2101_04701/ZpVec.lean) | Sec. 2 (`Frequency.tex`, L136–146) | `ZpVec`, `ZpVec.levelSet`, `ZpVec.Subvec`, `ZpVec.alt`, `ZpVec.firstNonzeroVal`, `ZpVec.paperExampleVec`, `ZpVec.alt_paperExampleVec` |
| [HypergraphDefs.lean](Papers/arxiv_2101_04701/HypergraphDefs.lean) | Sec. 1–3 (`Frequency.tex`, L105–155, L247–248) | `chromaticNumber_eq_top_of_singleton_edge`, `altNumAt`, `altNum`, `mem_completeUniform_fin_edgeSet_iff`, `altNum_completeUniform_le`, `altNum_completeUniform_eq` |
| [MatchingDefs.lean](Papers/arxiv_2101_04701/MatchingDefs.lean) | Sec. 1 (`Frequency.tex`, L110–126) | `IsSizeMatching`, `IsColorFreq`, `IsMatchingColoring`, `isMatchingColoring_iff_forall_nonempty_matching`, `IsTauAdmissible`, `matchingChromaticNum`, `exists_min_isMatchingColoring_of_isTauAdmissible` |
| [MatchingUpperBounds.lean](Papers/arxiv_2101_04701/MatchingUpperBounds.lean) | Sec. 4 (`Frequency.tex`, L391–403) | `badMatchingPartition`, `minBlockIndex`, `matchingChromaticNum_completeUniform_le_nonempty`, `matchingChromaticNum_completeUniform_le` |
| [KneserChromaticBridge.lean](Papers/arxiv_2101_04701/KneserChromaticBridge.lean) | Sec. 1–2 (`Frequency.tex`, L125, L158–161, L177–185) | `matchingChromaticNum_const_eq_chromaticNum_kneser`, `chromaticNum_kneserHypergraph_ge_of_prime`, `monoUnionHypergraph`, `combineZpZqVec` |
| [AlishahiHajiabolhassan.lean](Papers/arxiv_2101_04701/AlishahiHajiabolhassan.lean) | Sec. 2 Theorem 1 (``) | `chromaticNum_kneserHypergraph_ge` |
| [MatchingChromatic.lean](Papers/arxiv_2101_04701/MatchingChromatic.lean) | Sec. 2 Theorem 2 (``), Remark, L231–236 | `hatchHypergraph`, `matchingChromaticNum_ge`, `matchingChromaticNum_ge_of_isTauAdmissible`, `remark_kneser_special_case`, `chromaticNum_kneserHypergraph_ge_of_matching`, `matchingChromaticNum_ge_nonempty` |
| [EquitableColorability.lean](Papers/arxiv_2101_04701/EquitableColorability.lean) | Sec. 3 Theorem 3 (``), L252–348 | `kneser_lovasz_chromaticNumber`, `erdos_alonFranklLovasz_chromaticNumber`, `colorabilityDefect_le_order_sub_altNum`, `hatchHypergraph_equitableColorabilityDefect_ge`, `matchingChromaticNum_ge_ecd`, `matchingChromaticNum_ge_ecd_of_isTauAdmissible`, `matchingChromaticNum_ge_ecd_nonempty`, `ceil_equitableColorabilityDefect_div_le_chromaticNumber_of_matching` |
| [Sharpness.lean](Papers/arxiv_2101_04701/Sharpness.lean) | Sec. 4 Proposition 1 (`Frequency.tex`, L353–403), Witnesses | `completeUniform_order_sub_altNum_eq_equitableDefect`, `matchingChromaticNum_completeUniform_eq_altNum`, `matchingChromaticNum_completeUniform_eq_equitableDefect`, `matchingChromaticNum_completeUniform_sharpness`, `witnessTau`, `joint_witness_infinite_colors`, `witnessFinTau`, `joint_witness_finite_colors` |
| [../arxiv-2101.04701.lean](Papers/arxiv_2101_04701/) | Root export umbrella | Re-exports all 9 paper modules |
