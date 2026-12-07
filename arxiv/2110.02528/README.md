# Algebras and Relational Frames for Gödel Modal Logic and Some of Its Extensions (`arXiv:2110.02528`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite algebraic and relational duality theory for Gödel modal logic
and its Dunn, Fischer Servi, FSD, and Boolean-modal (`W`) extensions.

## Formalization Notes

The notes below record the five statement discrepancies encountered while formalizing the compiled
LaTeX source `Capitulov2_6.tex` (`arXiv:2110.02528`, submitted
2021-10-06, compiled lines `1–2158`) of Flaminio, Godo, Menchón, and Rodriguez, *Algebras and
relational frames for Gödel modal logic and some of its extensions*. Each item cites the exact
compiled source lines, gives a compiling finite counterexample on genuine Gödel algebras or forest
frames in [`ErrataWitnesses.lean`](Papers/arxiv_2110_02528/ErrataWitnesses.lean), and points to the sharpened/repaired
formalization.

### 1. Section 3, Proposition `\ref{prop:basic}`(2): Emptiness of $\Diamond^{-1}(f)$

- **Source location**: `Capitulov2_6.tex`, lines 112 (definition of *co-filter*, requiring
  a nonempty subset) and 273–284 (``, item (2)).
- **Note**: Item (2) states that for every GAO $({\bf A}, \Box, \Diamond)$ and every prime
  filter $f$ of ${\bf A}$, $\Diamond^{-1}(f)$ is a co-filter. However, when $\Diamond\top \notin f$
  (for instance, when $\Diamond x = \bot$ for all $x$), $\Diamond^{-1}(f)$ is empty and therefore
  fails the nonemptiness condition in the definition of a co-filter (line 112). Note that the
  upward-closure and join-primality laws of a co-filter do hold unconditionally.
- **Formal Lean counterexample**: [`ErrataWitnesses.lean`](Papers/arxiv_2110_02528/ErrataWitnesses.lean) defines the
  two-element Gödel algebra `erratum1Algebra` on `Fin 2` with `box _ = ⊤` and `diamond _ = ⊥`
  (`erratum1_isGodelAlgebra`) and proves `erratum_propBasic_not_isCoFilter` (for the principal
  prime filter `↑⊤`, `diamondPreimage` is empty and fails `IsCoFilter`); a 3-element witness also
  appears in `Representation.lean` (`exists_isPrime_not_isCoFilter_diamondPreimage`).
- **Formalized sharp statement**: [`Representation.lean`](Papers/arxiv_2110_02528/Representation.lean) proves the
  unconditional laws `diamondPreimage_isCoFilterLaws` and the exact equivalence
  `diamondPreimage_isCoFilter_iff : IsCoFilter A (diamondPreimage A P) ↔ diamond ⊤ ∈ P`.

### 2. Section 5, Example `\ref{figFSnotD}` (``): Swapped Prime-Filter Labels

- **Source location**: `Capitulov2_6.tex`, lines 1354–1366 (following Figures
  `\ref{figFSnotD}` and `\ref{figTree1}`).
- **Note**: Line 1354 defines $z = {\uparrow}c$ and $k = {\uparrow}d$ for the two
  incomparable intermediate elements $c, d$ of the 6-element algebra ${\bf A}$ in Figure
  `\ref{figFSnotD}` (line 1247 defines $\Box d = \top$, $\Box c = a$, $\Diamond c = c$,
  $\Diamond d = c$). Under this assignment, the pair sets displayed at lines 1357 ($R_\Box$),
  1361 ($R_\Diamond$), and 1365 ($R = R_\Box \cap R_\Diamond$) exchange the roles of $z$ and $k$:
  since $\Box d = \top$, $(y, k)$ belongs to $R_\Box$ and $R$ while $(y, z)$ does not (because
  $\Box c = a \in y = {\uparrow}b$ is false); similarly, $z = {\uparrow}c$ satisfies
  $\Diamond({\uparrow}c) = \{c\} \subseteq z$ while $k = {\uparrow}d$ has $c \notin k$, so
  $(z, z) \in R_\Diamond$ and $(k, k) \notin R_\Diamond$.
- **Formal Lean counterexample**: [`ErrataWitnesses.lean`](Papers/arxiv_2110_02528/ErrataWitnesses.lean) proves
  `erratum_figFSnotD_boxRel_discrepancy`, `erratum_figFSnotD_diamondRel_discrepancy`, and
  `erratum_figFSnotD_rel_discrepancy` directly on `FigFSnotD` with `pfZ = ↑c` and `pfK = ↑d`.
- **Formalized sharp statement**: [`SeparatingExamples.lean`](Papers/arxiv_2110_02528/SeparatingExamples.lean) proves the
  exact canonical relation pair sets `FigFSnotD.canonicalBoxRel_iff`,
  `FigFSnotD.canonicalDiamondRel_iff`, and `FigFSnotD.canonicalRel_iff`, and verifies
  `FigFSnotD.isFSForestFrame_canonicalRel` and `FigFSnotD.canonicalBoxRel_eq_geRel_comp_canonicalRel`.

### 3. Section 6.1, Proposition `\ref{FSP1}`: Frame Recovery Up to `fsClose`

- **Source location**: `Capitulov2_6.tex`, lines 1471–1479 (``).
- **Note**: Proposition `\ref{FSP1}` claims that for every finite FS-forest frame
  $F = ({\bf X}, R)$, the canonical frame $({\bf F_{G(X)}}, R_{G'(F)})$ of its complex FS-GAO
  ${\bf G}'(F)$ is isomorphic to $({\bf X}, R)$. Because the box operator of ${\bf G}'(F)$ uses
  ${\geq} \circ R$ and the diamond operator uses $R$, Lemma `\ref{key}` and Proposition
  `\ref{FSP2}` imply that $({\bf F_{G(X)}}, R_{G'(F)})$ is isomorphic to
  $({\bf X}, R')$ where $R' = ({\geq} \circ R) \cap (R \circ {\leq})$ (`fsClose R`), which strictly
  contains $R$ whenever $R$ is not already saturated under `fsClose`.
- **Formal Lean counterexample**: [`ErrataWitnesses.lean`](Papers/arxiv_2110_02528/ErrataWitnesses.lean) constructs the
  two-element FS-forest frame `(Fin 2, erratum3Rel)` where `erratum3Rel x y ↔ ¬ (x = 1 ∧ y = 1)`
  (`erratum3Rel_isFSForestFrame`), proves that its canonical relation is universal on
  `LowerSet (Fin 2)` (`erratum3_canonicalRel_all`), and concludes `erratum_fsp1_not_iso`.
- **Formalized sharp statement**: [`SingleRelationFrames.lean`](Papers/arxiv_2110_02528/SingleRelationFrames.lean) proves
  that the canonical frame is an FS-forest frame (`isFSForestFrame_canonicalRel_fsComplexAlgebra`),
  constructs the isomorphism `RelFrameIso (fsClose R) canonicalRel` (`fsCloseIsoCanonical`), and
  recovers isomorphism with `R` whenever `R = fsClose R` (`fs_iso_canonical_of_fsClose_eq`).

### 4. Section 6.2, Proposition `\ref{CJP2}`(iii): `(FS2)` for `cjClose R`

- **Source location**: `Capitulov2_6.tex`, lines 1623–1643 (``, item (iii), and
  the remark at line 1652).
- **Note**: Item (iii) states that for every CJ-forest frame $F = ({\bf X}, R)$, the
  relation $R' = (R \circ {\geq}) \cap (R \circ {\leq})$ (`cjClose R`) satisfies `(FS2)`
  ($(R' \circ {\geq}) \subseteq ({\geq} \circ R')$). The proof at line 1641 inadvertently writes
  $(R' \circ {\geq}) \subseteq (R' \circ {\geq})$ instead of $({\geq} \circ R')$, and `(FS2)` can
  indeed fail when $R$ itself fails `(FS2)`. Note that the structural remark at line 1652 (that
  $({\bf X}, R')$ is a basic frame) remains unconditionally true via the pair
  $(R \circ {\geq}, R \circ {\leq})$, since $R'$ equals their intersection by definition.
- **Formal Lean counterexample**: [`ErrataWitnesses.lean`](Papers/arxiv_2110_02528/ErrataWitnesses.lean) constructs the
  two-element CJ-forest frame `(Fin 2, erratum4Rel)` with `erratum4Rel _ y ↔ y = 1`
  (`erratum4Rel_isCJForestFrame`) and proves `erratum_cjp2_iii_not_fs2 : ¬ HasFS2 erratum4RelPrime`.
- **Formalized sharp statement**: [`SingleRelationFrames.lean`](Papers/arxiv_2110_02528/SingleRelationFrames.lean) proves
  `hasFS2_cjClose_of_hasFS2` (requiring `(FS2)` on `R`) and `isBasicFrame_cjClose` (recovering
  the basic-frame conclusion at line 1652 unconditionally).

### 5. Section 6.3, Proposition at Line 1753: FSD Frame Recovery Up to `fsClose`

- **Source location**: `Capitulov2_6.tex`, lines 1753–1755.
- **Note**: The proposition states that for every finite FSD-forest frame $F = ({\bf X}, R)$,
  the canonical frame $({\bf F_{G(X)}}, R_{G(F)})$ of ${\bf G}(F)$ is isomorphic to $({\bf X}, R)$.
  As in Proposition `\ref{FSP1}` and Proposition `\ref{CJP1}`, the canonical frame recovers
  $({\bf X}, R')$ with $R' = ({\geq} \circ R) \cap (R \circ {\leq}) = (R \circ {\geq}) \cap (R \circ {\leq})$
  (`fsClose R = cjClose R`), which need not equal $R$ even on FSD-forest frames.
- **Formal Lean counterexample**: [`ErrataWitnesses.lean`](Papers/arxiv_2110_02528/ErrataWitnesses.lean) constructs the
  three-element FSD-forest frame `(Fin 3, erratum5Rel)` with `erratum5Rel` given by
  `{(0, 0), (0, 1), (1, 0), (1, 2), (2, 2)}` (`erratum5Rel_isFSDForestFrame`), shows that `1`
  becomes self-related in the canonical frame (`erratum5_canonicalRel_one_one`) because
  `LowerSet.toSpectrumDual 1` is preserved by every order automorphism of `Fin 3`, and proves
  `erratum_fsd_not_iso`.
- **Formalized sharp statement**: [`SingleRelationFrames.lean`](Papers/arxiv_2110_02528/SingleRelationFrames.lean) proves
  that the canonical frame is an FSD-forest frame (`isFSDForestFrame_canonicalRel_fsd`), constructs
  the isomorphism `fsd_fsClose_iso_canonical` between `(X, fsClose R)` and the canonical frame,
  and recovers `(X, R)` whenever `R = fsClose R` (`fsd_iso_canonical_of_fsClose_eq`).

### Minor Notation Notes

- At `Capitulov2_6.tex`, line 1508 (Corollary after Proposition `\ref{FSP2}`), the text writes
  `${\bf G}'(F') = {\bf G}(F)$` where `${\bf G}'(F)$` is intended (matching line 1468).
- At `Capitulov2_6.tex`, line 1773 (Corollary in Subsection 6.3), the text writes
  `${\bf G}'(F') = {\bf G}(F)$` where `${\bf G}(F')$` is intended (matching Proposition at line
  1759(iv) and Subsection 6.3 notation).
Both corollaries are formalized with their intended operators in
[`SingleRelationFrames.lean`](Papers/arxiv_2110_02528/SingleRelationFrames.lean) (`fsComplexAlgebra_fsClose_eq` and
`fsdComplexAlgebra_fsClose_eq`).

## Source & Attribution

- **Title**: *Algebras and relational frames for G\"{o}del modal logic and some of its extensions*
- **Author(s)**: Tommaso Flaminio, Lluis Godo, Paula Menchón, Ricardo O. Rodriguez
- **Copyright**: Copyright © 2021 Tommaso Flaminio, Lluis Godo, Paula Menchón, Ricardo O. Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02528 (`arXiv:2110.02528v3`); arXiv math.LO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope & statement discrepancies**: Every formalizable definition, example, lemma, proposition, theorem, and corollary in Sections 2–6 of `Capitulov2_6.tex` (`arXiv:2110.02528`, submitted 2021-10-06, compiled lines 1–2158; trailing post-`\end{document}` lines excluded) is formalized inside `namespace Papers.arxiv_2110_02528`. Five compiled statements exhibit mathematical discrepancies relative to their stated hypotheses or prime-filter indexing (four repaired under sharp hypotheses/closures with explicit finite counterexamples on genuine Gödel algebras and forest frames, plus one label swap in the canonical relations of Figure `figFSnotD`); these are documented upfront in `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_2110_02528/ErrataWitnesses.lean):
  1. Section 3, Proposition `\ref{prop:basic}`(2) (`diamondPreimage` is a co-filter iff `diamond ⊤ ∈ P`).
  2. Section 5, Example `\ref{figFSnotD}` (lines 1357, 1361, 1365 swap `z = ↑c` and `k = ↑d`).
  3. Section 6.1, Proposition `\ref{FSP1}` (`(X, R)` need not equal `(X, fsClose R)`, so the canonical frame is isomorphic to `(X, fsClose R)` and recovers `(X, R)` iff `R = fsClose R`).
  4. Section 6.2, Proposition `\ref{CJP2}`(iii) (`cjClose R` satisfies `(FS2)` iff `R` itself satisfies `(FS2)`).
  5. Section 6.3, Proposition at line 1753 (canonical frame of an FSD-forest frame `(X, R)` is isomorphic to `(X, fsClose R)` and recovers `(X, R)` iff `R = fsClose R`).

## Upstream & Supporting Libraries

This formalization builds directly on `Mathlib` and canonical `PaperLib` theories:

- `Mathlib.Order.UpperLower.CompleteLattice` (`LowerSet`), `Mathlib.Order.Heyting.Hom` (`HeytingHom`), `Mathlib.Order.Birkhoff` (`SupIrred`), `Mathlib.Logic.Relation` (`Relation.Comp`)
- [`PaperLib/Logic/NonClassical/GodelAlgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/NonClassical/GodelAlgebra.lean): `HeytingAlgebra.IsGodelAlgebra`, subforest Heyting implication and Boolean elements (`LowerSet.coe_himp_eq_compl_upperClosure`, `LowerSet.isCompl_iff_isUpperSet`), `LowerSet.isGodelAlgebra_iff_isForestPoset`, `HeytingSpectrum.isForestPoset_orderDual`, and finite Gödel–forest duality (`HeytingAlgebra.lowerSetReprOrderIso`, `LowerSet.orderIsoSpectrumDual`)
- [`PaperLib/Logic/NonClassical/HeytingModalAlgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/NonClassical/HeytingModalAlgebra.lean): `HeytingModalAlgebra`, `HeytingModalHom`, `HeytingModalEquiv`, `HeytingModalAlgebra.IsDunn`, `HeytingModalAlgebra.IsFischerServi`, and `ModalAlgebra.toHeytingModalAlgebra`
- `PaperLib.Logic.NonClassical.EsakiaDuality`, `PaperLib.Logic.NonClassical.ModalAlgebra`, `PaperLib.Order.Extension.ForestPoset`, and `PaperLib.Order.UpperLower.Functoriality`

## Module Organization & Paper Mapping

| Paper Module | Source Sections / Labels | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2110_02528.lean`](Papers/arxiv_2110_02528/) | Umbrella re-export | Imports all 8 formalization modules |
| [`Defs.lean`](Papers/arxiv_2110_02528/Defs.lean) | Sec. 2–5, Sec. 6.4 definitions | `IsCoFilter`, `canonicalBoxRel`, `canonicalDiamondRel`, `canonicalRel`, `lowerBoxOp`, `lowerDiamondOp`, `complexHeytingModalAlgebra`, `IsForestFrame`, `IsORFrame`, `IsPalmigianoFrame`, `IsBasicFrame`, `IsFSForestFrame`, `IsCJForestFrame`, `IsFSDForestFrame`, `IsWForestFrame`, `TwoRelFrameIso`, `RelFrameIso`, `booleanElements`, `IsWModal` |
| [`Representation.lean`](Papers/arxiv_2110_02528/Representation.lean) | Sec. 2 (`\ref{lemma1}`, `\ref{example1}`) & Sec. 3 (`\ref{prop:basic}`–`\ref{corollarySubclass}`) | `isCoFilter_compl_ideal`, `isPrime_iff_isCoFilter`, `isPrime_iff_exists_principal_supIrred`, `lemma1_reprOrderIso`, `FreeGodel1`, `boxPreimage_isFilter`, `diamondPreimage_isCoFilter_iff`, `canonicalForestFrame_isForestFrame`, `toLowerSetSpectrum_box`, `toLowerSetSpectrum_diamond`, `canonReprEquiv`, `repr_mem_of_isoClosed` |
| [`TwoRelationFrames.lean`](Papers/arxiv_2110_02528/TwoRelationFrames.lean) | Sec. 4 (`\ref{remMA}`–`\ref{EXPForest}`, Figs. 2–5) | `hasMonoFirst_iff_geRel_comp_eq`, `hasAntiFirst_iff_leRel_comp_eq`, `isForestFrame_orClose`, `complexHeytingModalAlgebra_orClose_eq`, `IsORFrame.isForestFrame`, `isORFrame_orClose`, `OrExPoset`, `exOr_isForestFrame`, `not_isORFrame_exOr`, `IsForestFrame.isPalmigianoFrame`, `isForestFrame_pClose`, `PTreePoset`, `exP_isPalmigianoFrame`, `not_isForestFrame_exP`, `hasOR1_iff_forall`, `hasOR2_iff_forall`, `hasP1_iff_forall`, `hasP2_iff_forall` |
| [`DunnAndFischerServi.lean`](Papers/arxiv_2110_02528/DunnAndFischerServi.lean) | Sec. 5 (`\ref{bool}`–`\ref{keyD1}`) | `mem_booleanElements_box_and_diamond_of_isDunn`, `dunn2_iff_fs1`, `canonicalRel_isBasicFrame`, `dunn1_iff_canonicalBoxRel_eq`, `dunn2_iff_canonicalDiamondRel_eq`, `fs2_iff_canonicalBoxRel_eq`, `dunnReprEquiv`, `fsComplexAlgebra`, `isFischerServi_fsComplexAlgebra`, `fsReprEquiv`, `forestFrameIsoCanonical`, `keyD1_dunn1`, `keyD1_dunn2`, `keyD1_fs2` |
| [`SeparatingExamples.lean`](Papers/arxiv_2110_02528/SeparatingExamples.lean) | Sec. 5 examples (`\ref{figDnotFS}`, `\ref{figFSnotD}`, `\ref{figTree1}`) | `figDnotFSAlgebra`, `figDnotFS_isDunn`, `figDnotFS_isWModal`, `figDnotFS_not_fs2`, `FigFSnotD`, `FigFSnotD.isFischerServi`, `FigFSnotD.not_dunn1`, `FigFSnotD.canonicalRel_iff`, `FigFSnotD.isFSForestFrame_canonicalRel`, `exists_godel_isDunn_not_isFischerServi`, `exists_godel_isFischerServi_not_isDunn` |
| [`SingleRelationFrames.lean`](Papers/arxiv_2110_02528/SingleRelationFrames.lean) | Sec. 6.1–6.3 (`\ref{newxx}`, `\ref{FSP1}`, `\ref{FSP2}`, `\ref{CJcond}`, `\ref{CJP2}`, `\ref{CJP1}`, lines 1508, 1659, 1753–1773) | `fsClose`, `cjClose`, `hasFS1_iff_comp_eq`, `hasFS2_iff_comp_eq`, `fsCloseIsoCanonical`, `fs_iso_canonical_of_fsClose_eq`, `isFSForestFrame_fsClose`, `fsComplexAlgebra_fsClose_eq`, `hasCJ1_iff_comp_eq`, `hasCJ2_iff_comp_eq`, `cjComplexAlgebra`, `isDunn_cjComplexAlgebra`, `hasFS2_cjClose_of_hasFS2`, `cjCloseIsoCanonical`, `isFSDForestFrame_iff_fs_and_cj`, `hasFSD_iff_comp_eq`, `fsClose_eq_cjClose_of_fsd`, `fsd_fsClose_iso_canonical` |
| [`WFramesAndComparison.lean`](Papers/arxiv_2110_02528/WFramesAndComparison.lean) | Sec. 6.4–6.5 (`\ref{remCJW}`, `\ref{defWGAO}`, line 1938, `\ref{propFinal}`) | `hasW1_and_hasW2_iff_comp_eq`, `wForest_comp_identities`, `IsWForestFrame.isCJForestFrame`, `wClose`, `isFSDForestFrame_wClose`, `isWModal_complexAlgebra_of_isWForestFrame`, `isWForestFrame_canonicalRel_of_isWModal`, `exists_isCJForestFrame_not_isWForestFrame`, `exists_isWForestFrame_not_isFSForestFrame`, `exists_wForestFrame_wClose_not_iso`, `propFinal_i`–`propFinal_v`, `propFinal` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2110_02528/ErrataWitnesses.lean) | Discrepancy counterexamples | `erratum_propBasic_not_isCoFilter`, `erratum_figFSnotD_boxRel_discrepancy`, `erratum_figFSnotD_diamondRel_discrepancy`, `erratum_figFSnotD_rel_discrepancy`, `erratum_fsp1_not_iso`, `erratum_cjp2_iii_not_fs2`, `erratum_fsd_not_iso` |
