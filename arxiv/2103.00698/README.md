# Anick Type Automorphisms and New Irreducible Representations of Leavitt Path Algebras (`arXiv:2103.00698`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Shigeru Kuroda and Tran Giang Nam,
*Anick type automorphisms and new irreducible representations of Leavitt path algebras*
(`arXiv:2103.00698`, *Journal of Noncommutative Geometry*, DOI `10.4171/jncg/489`).

## Source & Attribution

- **Title**: *Anick type automorphisms and new irreducible representations of Leavitt path algebras*
- **Author(s)**: Shigeru Kuroda, Tran Giang Nam
- **Copyright**: Copyright © 2023 Shigeru Kuroda, Tran Giang Nam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.00698v1 (`arXiv:2103.00698v1`); DOI: https://doi.org/10.4171/jncg/489; Journal of Noncommutative Geometry
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Notes

* **Source discrepancy (Theorem 3.1(2))**: In Theorem 3.1(2)
  (`main.tex:377`), the printed statement
  reads `$\mathrm{End}_K(V_{[p]}) \cong K$`, omitting the subscript $L_K(E)$. On $R_2$, this literal
  printed statement is refuted in
  `Papers.arxiv_2103_00698.isEmpty_chenModule_linearEnd_ringEquiv_weightedRoseTwo`
  ([`ChenModules.lean`](Papers/arxiv_2103_00698/ChenModules.lean)), and the intended theorem
  $\mathrm{End}_{L_K(E)}(V_{[p]}) \cong_K K$ is proved in
  `Papers.arxiv_2103_00698.chenModuleEndAlgEquiv` and
  `Papers.arxiv_2103_00698.chenModuleUnitalEndAlgEquiv`. See [Formalization Notes](#formalization-notes).
* **Minor typographical note (`main.tex:564–565`)**: At `main.tex:564–565`, the text defining
  $\equiv_{f, c}$ writes `$A_{R_n}(e_1, e_n)$` before referring to the same subalgebra as
  `$A_{R_n}(e_1, e_2)$` in Theorem 3.8 (`main.tex:572`). Both [`Defs.lean`](Papers/arxiv_2103_00698/Defs.lean)
  (`anickRoseSubalgebra`) and [`ClassificationAndExamples.lean`](Papers/arxiv_2103_00698/ClassificationAndExamples.lean)
  (`anickModSetoid`) consistently formalize $A_{R_n}(e_1, e_2)$.

## Module Map & Paper Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2103_00698`, stated directly
on shared canonical carriers (`Quiver.RowFiniteLeavittPathAlgebra`, `Quiver.WeightedRoseQuiver`,
`Quiver.InfinitePath`, `Quiver.Path.IsPrimitiveClosed`, `Quiver.Path.IsCyclicRotation`,
`Unitization`, and `Algebra.TwistModule`).

### Section 2: Anick Type Automorphisms of Leavitt Path Algebras

| Source Claim (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 `SCP(E)` (L111–112), Def 2.1 (L118–128) | [`Defs.lean`](Papers/arxiv_2103_00698/Defs.lean) | `isPrimitiveClosed_iff_ne_loopPow`, `BundledSimpleClosedPath`, `cyclicRotationSetoid` |
| Theorem 2.2(i)–(ii) (L137–257) | [`MatrixEndomorphisms.lean`](Papers/arxiv_2103_00698/MatrixEndomorphisms.lean) | `matrixEndomorphism`, `existsUnique_matrixEndomorphism`, `vertex_mul_matrixEndomorphism_entries_eq`, `matrixEndomorphism_comp_swap_eq_id`, `matrixEndomorphism_surjective`, `matrixEndomorphism_injective`, `matrixAutomorphism`, `matrixAutomorphism_symm` |
| Corollary 2.3(i)–(ii) (L261–278) | [`AnickAutomorphisms.lean`](Papers/arxiv_2103_00698/AnickAutomorphisms.lean) | `unitMatrixEndomorphism`, `existsUnique_unitMatrixEndomorphism`, `unitMatrixAutomorphism`, `unitMatrixAutomorphism_symm` |
| Examples 2.4 (L279–283) | [`AnickAutomorphisms.lean`](Papers/arxiv_2103_00698/AnickAutomorphisms.lean) | `roseOneGhostMatrixUnit`, `roseOneExampleEndo`, `not_bijective_roseOneExampleEndo`, `roseOneExampleEndo_entry_ne` |
| Corollary 2.5 (L287–306) | [`AnickAutomorphisms.lean`](Papers/arxiv_2103_00698/AnickAutomorphisms.lean) | `anickSubalgebra` ([`Defs.lean`](Papers/arxiv_2103_00698/Defs.lean)), `anickAutomorphism`, `anickAutomorphism_symm`, `anickAutomorphism_eq_self_of_mem`, `existsUnique_anickAutomorphism` |
| Proposition 2.6 (L309–327) | [`AnickAutomorphisms.lean`](Papers/arxiv_2103_00698/AnickAutomorphisms.lean) | `LeavittAlgebraOneN` ([`Defs.lean`](Papers/arxiv_2103_00698/Defs.lean)), `leavittAlgebraOneNAlgEquivOfPos`, `leavittAlgebraOneNAlgEquiv` |
| Notation 2.7 (L329–337) & Corollary 2.8 (L338–350) | [`AnickAutomorphisms.lean`](Papers/arxiv_2103_00698/AnickAutomorphisms.lean) | `anickRoseSubalgebra` ([`Defs.lean`](Papers/arxiv_2103_00698/Defs.lean)), `anickRoseAutomorphism`, `anickRoseAutomorphism_symm`, `anickRoseAutomorphism_zero`, `existsUnique_anickRoseAutomorphism` |

### Section 3: New Irreducible Representations of $L_K(R_n)$

| Source Claim (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Theorem 3.1(1)–(3) (L364–389, incl. L377 repair) & non-FP | [`ChenModules.lean`](Papers/arxiv_2103_00698/ChenModules.lean) | `ChenModule`, `isSimpleModule_chenModule`, `isSimpleModule_chenModule_unital`, `chenModuleEndAlgEquiv`, `chenModuleUnitalEndAlgEquiv`, `isEmpty_chenModule_linearEnd_ringEquiv_weightedRoseTwo`, `nonempty_chenModule_linearEquiv_iff_tailEquiv`, `nonempty_chenModule_unitalLinearEquiv_iff_tailEquiv`, `not_finitePresentation_chenModule_of_isIrrational`, `roseIrrationalRay`, `not_finitePresentation_chenModule_roseIrrationalRay` |
| Theorem 3.2 (L398–441) & Remark 3.3(1)–(3) (L445–459) | [`SimpleClosedBasis.lean`](Papers/arxiv_2103_00698/SimpleClosedBasis.lean), [`SimpleClosedModules.lean`](Papers/arxiv_2103_00698/SimpleClosedModules.lean) | `SimpleClosedModule`, `evalClosedPathVal_mem_leftMul_iff_dvd`, `exists_distinctRay_rep_simpleClosedModule`, `isSimpleModule_simpleClosedModule`, `simpleClosedQuotEquiv`, `simpleClosedEndAlgEquiv`, `nonempty_simpleClosedModule_linearEquiv_iff`, `nonempty_simpleClosedModule_linearEquiv_iff_cyclicRotationSetoid`, `simpleClosedOneSubXEquivChen`, `simpleClosedQuotientOneSubXEquivChen` |
| Notation 3.4 $C_s(R_n)$ (L461–463) | [`Defs.lean`](Papers/arxiv_2103_00698/Defs.lean) | `IsSpecialClosedPath`, `SpecialClosedPath`, `eq_of_isSpecialClosedPath_of_isCyclicRotation` |
| Lemma 3.5(1)–(2) (L469–486) | [`TwistedSimpleModules.lean`](Papers/arxiv_2103_00698/TwistedSimpleModules.lean) | `TwistedSimpleClosedModule`, `realPath_smul_twistedSimpleClosedModule`, `ghostPath_loopPow_smul_twistedSimpleClosedGen` |
| Theorem 3.6(1)–(5) (L487–553) & FP (L578) | [`TwistedSimpleModules.lean`](Papers/arxiv_2103_00698/TwistedSimpleModules.lean) | `isSimpleModule_twistedSimpleClosedModule`, `nonempty_twistedSimpleClosedModule_linearEquiv_iff`, `nonempty_twistedSimpleClosedModule_linearEquiv_simpleClosed_iff_same`, `twistedSimpleClosedEndAlgEquiv`, `twistedSimpleClosedQuotEquiv`, `finitePresentation_simpleClosedModule`, `finitePresentation_twistedSimpleClosedModule` |
| Examples 3.7(1)–(5) (L557–562) | [`ClassificationAndExamples.lean`](Papers/arxiv_2103_00698/ClassificationAndExamples.lean) | `isSpecialClosedPath_weightedRoseTwo_iff`, `isSpecialClosedPath_weightedRoseTwo_iff_cases`, `mem_anickRoseSubalgebra_two_iff`, `aeval_petalOne_injective`, `polyPetalOne_ne_mul_one_sub_specialClosed`, `nonempty_twistedSimpleClosedModule_polyPetalOne_linearEquiv_iff`, `petalOne_mul_ghost_petalTwo_sub_petalOne`, `petalOne_ne_mul_ghost_petalTwo`, `nonempty_twistedSimpleClosedModule_petalOne_equiv_mul_ghost_petalTwo` |
| Relation $\equiv_{f,c}$ (L564–565) & Theorem 3.8 (L569–582) | [`ClassificationAndExamples.lean`](Papers/arxiv_2103_00698/ClassificationAndExamples.lean) | `anickModSetoid`, `irrationalTailSetoid`, `RoseSimpleFamilyIndex`, `roseSimpleModule`, `isSimpleModule_roseSimpleModule`, `nonempty_roseSimpleModule_linearEquiv_iff`, `roseSampleIrrationalIndex`, `roseSampleSimpleClosedIndex`, `roseSampleTwistedIndex`, `roseSample_branches_nonIso` |

### Reusable `PaperLib` Supporting Leaves

The paper formalization builds on reusable quiver and graph-algebra modules in `PaperLib/`:

* [`PaperLib.Algebra.WeightedGraphAlgebra.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/WeightedGraphAlgebra/Basic.lean)
  and [`PaperLib.Algebra.WeightedGraphAlgebra.Unital`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/WeightedGraphAlgebra/Unital.lean)
  (row-finite Leavitt path algebras, finite-vertex unital and $K$-algebra instances, corner algebras,
  and closed-path polynomial evaluation).
* [`PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.ArbitraryReduction`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/WeightedGraphAlgebra/NoExitCycle/ArbitraryReduction.lean)
  (unconditional Reduction Theorem for arbitrary quivers).
* [`PaperLib.Combinatorics.Quiver.InfinitePath`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Quiver/InfinitePath.lean),
  [`PaperLib.Combinatorics.Quiver.PrimitivePath.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Quiver/PrimitivePath/Basic.lean),
  and [`PaperLib.Combinatorics.Quiver.PrimitivePath.TailEquiv`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Quiver/PrimitivePath/TailEquiv.lean)
  (infinite rays, primitive closed paths, cyclic rotations, and tail equivalence).
* [`PaperLib.RepresentationTheory.AlgebraRepresentation.OuterTwist`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/AlgebraRepresentation/OuterTwist.lean)
  (modules twisted by algebra automorphisms).

## Formalization Notes

This document records verified mathematical discrepancies in the compiled LaTeX source
`main.tex`
(`arXiv:2103.00698`, published in *Journal of Noncommutative Geometry*, DOI `10.4171/jncg/489`).

### 1. Theorem 3.1(2) (`main.tex:377`) — Missing Subscript in Endomorphism Algebra

* **Location**: Theorem 3.1(2), `main.tex:377`.
* **Compiled statement**:
  > (2) $\mathrm{End}_K(V_{[p]}) \cong K$;
* **Discrepancy**: In the proof and intended mathematical content (Chen's theorem on irreducible
  representations of Leavitt path algebras), the endomorphism ring under consideration is the ring
  of **left $L_K(E)$-module endomorphisms** $\mathrm{End}_{L_K(E)}(V_{[p]})$, not the ring of all
  $K$-linear endomorphisms $\mathrm{End}_K(V_{[p]})$. Whenever the tail-equivalence class $[p]$
  has cardinality at least $2$ (for instance, on the rose with two petals $R_2$, where $[p]$ is
  countably infinite), $\dim_K(V_{[p]}) \ge 2$, so $\mathrm{End}_K(V_{[p]})$ is a noncommutative
  ring containing nontrivial idempotents and cannot be isomorphic as a ring to the field $K$.
* **Formal counterexample (under standard Lean axioms)**:
  - `Papers.arxiv_2103_00698.isEmpty_chenModule_linearEnd_ringEquiv_weightedRoseTwo`
    ([`ChenModules.lean`](Papers/arxiv_2103_00698/ChenModules.lean)): for any field $K$ and any infinite ray $p$ in $R_2$
    (`WeightedRoseQuiver 2`), there is no ring isomorphism $\mathrm{End}_K(V_{[p]}) \simeq+* K$,
    verified via an explicit nontrivial rank-one idempotent projector on $V_{[p]}$.
* **Sharp repair**:
  - `Papers.arxiv_2103_00698.chenModuleEndAlgEquiv` ([`ChenModules.lean`](Papers/arxiv_2103_00698/ChenModules.lean)):
    $\mathrm{End}_{L_K(E)}(V_{[p]}) \simeq_K K$ over the canonical unitization
    `LPAUnitization K V` for an arbitrary field $K$ and arbitrary quiver $V$.
  - `Papers.arxiv_2103_00698.chenModuleUnitalEndAlgEquiv` ([`ChenModules.lean`](Papers/arxiv_2103_00698/ChenModules.lean)):
    $\mathrm{End}_{L_K(E)}(V_{[p]}) \simeq_K K$ over unital `RowFiniteLeavittPathAlgebra K V`
    when `[Finite V]`.
  - All downstream results in Sections 3 (Theorem 3.2, Remark 3.3, Theorem 3.6, Examples 3.7,
    Theorem 3.8) remain valid and are completely formalized.
