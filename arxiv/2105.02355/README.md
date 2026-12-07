# A Note on Homological Systems (`arXiv:2105.02355v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A note on homological systems* by Jesús Efrén Pérez Terrazas (`arXiv:2105.02355v1`), formalized in `namespace Papers.arxiv_2105_02355` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A note on homological systems*
- **Author(s)**: Jesús Efrén Pérez Terrazas
- **Copyright**: Copyright © 2021 Jesús Efrén Pérez Terrazas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02355 (`arXiv:2105.02355`, version `arXiv:2105.02355v1`); arXiv math.RT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, remarks, propositions, and corollaries in `main.tex` (lines 1–311 up to `\end{document}`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Uncompiled draft text appearing after `\end{document}` (lines 312–399 of `main.tex`) is not part of the compiled paper.

While the paper states its standing context for an Artin $R$-algebra $\Lambda$ over a commutative Artinian ring $R$, the Lean formalization establishes:

1. The height function $h : \Omega \to \mathbb{N}$ for arbitrary finite preordered sets $(\Omega, \le)$ via antisymmetrization $\Omega / {\sim}$, together with its minimal-element recursive characterization and exact range $\{1, \dots, a\}$.
2. Homological systems $(\Delta; \Omega, \le)$ in `FGModuleCat.{v} Λ`, $\Delta$-filtrations, closure properties of $\mathfrak{F}(\Delta)$, and height-ordered rearrangement of $\Delta$-filtrations over any ring $\Lambda$.
3. Uniqueness of descending $h$-filtrations and factor multiplicities, additivity of $\ell_\omega$ and $\ell$ on short exact sequences, and closure of $\mathfrak{F}(\Delta)$ under direct summands (retracts) over any left Artinian ring $\Lambda$ — together with the direct specialization to any Artin $R$-algebra (`isStableUnderRetracts_deltaFilteredSubcategory_of_artinAlgebra`) and a concrete non-commutative Artin $k$-algebra instantiation on $2 \times 2$ upper-triangular matrices (`UpperTriangularTwo k`).

## Module Map

- `Papers/arxiv_2105_02355.lean`: Umbrella module re-exporting the formalization.
- `Papers/arxiv_2105_02355/Height.lean`: Poset height (`posetHeight`), preorder height (`preorderHeight`), recursive minimal-element characterizations, order-theoretic properties (``), and maximum height (`preorderMaxHeight`).
- `Papers/arxiv_2105_02355/Trace.lean`: Trace submodule $\mathrm{tr}_L(N)$ (`traceSubmodule`), vanishing-homomorphism bounds, and direct-sum and quotient decompositions.
- `Papers/arxiv_2105_02355/Filtration.lean`: Homological systems (`IsHomologicalSystem`), `Hom`/`Ext^1` vanishing by height (``), short exact splitting, $\Delta$-filtrations (`DeltaFiltration`), $\mathfrak{F}(\Delta)$ (`deltaFilteredSubcategory`), closure under zero objects, isomorphisms, and extensions, and factor multiplicities $\ell_\omega(F)$.
- `Papers/arxiv_2105_02355/Arrangement.lean`: Adjacent transposition of height-inverted factors (`DeltaFiltration.swapAdjacent`) and rearrangement to non-increasing factor heights (`exists_deltaFiltration_antitone_height`, `exists_deltaFiltration_height_ge`; Proposition ``).
- `Papers/arxiv_2105_02355/HeightFiltration.lean`: Descending $h$-filtrations (`HeightFiltration`), existence (`exists_heightFiltration_of_deltaFiltration`, `exists_heightFiltration`), and uniqueness of filtration steps and slice multiplicities (`heightFiltration_step_eq`, `heightFiltration_mult_eq`; Proposition ``).
- `Papers/arxiv_2105_02355/Additivity.lean`: Well-definedness of $\ell_\omega(M)$ (`deltaMultiplicity`) and $\ell(M)$ (`deltaLength`), additivity along short exact sequences, and closure of $\mathfrak{F}(\Delta)$ under direct summands and retracts (`isDeltaFiltered_of_iso_biprod`, `isDeltaFiltered_of_retract`, `instIsStableUnderRetractsDeltaFilteredSubcategory`, `isStableUnderRetracts_deltaFilteredSubcategory_of_artinAlgebra`; Corollary ``).
- `Papers/arxiv_2105_02355/UpperTriangular.lean`: Concrete instantiation of `IsHomologicalSystem` on the non-commutative Artin $k$-algebra of $2 \times 2$ upper-triangular matrices over any field $k$, with non-vanishing $\mathrm{Ext}^1_\Lambda(\Delta_0, \Delta_1) \neq 0$ and an indecomposable projective $\Delta$-filtered module of $\Delta$-length $2$.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2105_02355` |
| :--- | :--- |
| Definition 1 (`main.tex:88-106`, homological system HS1–HS4) | `IsHomologicalSystem` |
| Definition 2 (`main.tex:108-119`, $\Delta$-filtrations and $\mathfrak{F}(\Delta)$) | `DeltaFiltration`, `IsDeltaFiltered`, `deltaFilteredSubcategory`, `isDeltaFiltered_of_isZero`, `isDeltaFiltered_of_iso`, `isDeltaFiltered_of_shortExact`, `instContainsZeroDeltaFilteredSubcategory`, `instIsClosedUnderIsomorphismsDeltaFilteredSubcategory`, `instIsClosedUnderExtensionsDeltaFilteredSubcategory` |
| Definition 3 (`main.tex:131-142`, height functions $h'$ and $h$) | `posetHeight`, `posetHeight_eq_one_iff`, `posetHeight_eq_succ_iff`, `posetHeight_eq_succ_iff_isMin`, `preorderHeight`, `preorderMaxHeight`, `mem_range_preorderHeight_iff` |
| Remark `` (`main.tex:145-158`) | `preorderHeight_lt_of_le_of_not_le`, `not_le_of_preorderHeight_lt`, `IsHomologicalSystem.subsingleton_hom_of_height_gt`, `IsHomologicalSystem.hom_eq_zero_of_height_gt`, `IsHomologicalSystem.subsingleton_ext_of_height_ge`, `IsHomologicalSystem.ext_eq_zero_of_height_ge` |
| Definition 4 (`main.tex:161-168`, $\ell(F)$ and $\ell_\omega(F)$) | `DeltaFiltration.length`, `DeltaFiltration.multiplicity`, `DeltaFiltration.sum_multiplicity_eq_length` |
| Proposition `` (`main.tex:171-182`) | `exists_submodule_swap_of_height_lt`, `DeltaFiltration.swapAdjacent`, `exists_deltaFiltration_antitone_height`, `exists_deltaFiltration_height_ge` |
| Trace submodule (`main.tex:207-210`) | `traceSubmodule`, `mem_traceSubmodule_iff`, `traceSubmodule_isCompl`, `traceSubmoduleProdEquiv` |
| Proposition `` (`main.tex:213-223`, $h$-filtrations) | `HeightFiltration`, `exists_heightFiltration_of_deltaFiltration`, `exists_heightFiltration`, `heightFiltration_step_eq`, `heightFiltration_mult_eq` |
| Corollary `` (1) (`main.tex:242-246`) | `deltaFiltration_multiplicity_eq`, `deltaFiltration_length_eq`, `deltaMultiplicity`, `deltaLength`, `deltaMultiplicity_eq_of_iso`, `deltaLength_eq_of_iso` |
| Corollary `` (2) (`main.tex:247-250`) | `deltaMultiplicity_eq_add_of_exact`, `deltaLength_eq_add_of_exact`, `deltaMultiplicity_eq_add_of_shortExact`, `deltaLength_eq_add_of_shortExact` |
| Corollary `` (3) (`main.tex:251-252`) | `isDeltaFiltered_of_linearEquiv_prod`, `isDeltaFiltered_of_iso_biprod`, `isDeltaFiltered_of_isCompl`, `isDeltaFiltered_of_retract`, `instIsStableUnderRetractsDeltaFilteredSubcategory`, `isStableUnderRetracts_deltaFilteredSubcategory_of_artinAlgebra` |

## Formalization Notes

- **Title**: *A note on homological systems*
- **Author**: Jesús Efrén Pérez Terrazas
- **Source**: `arXiv:2105.02355v1` (`main.tex`, compiled lines 1–311)
