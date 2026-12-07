# Span of the Jones polynomials of certain v-adequate virtual links (`arXiv:2101.05999v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Minori Okamura and Keiichi Sakai, *Span of the Jones polynomials of certain v-adequate virtual links*, `arXiv:2101.05999v2`.

## Source & Attribution

- **Title**: *Span of the Jones polynomials of certain v-adequate virtual links*
- **Author(s)**: Minori Okamura, Keiichi Sakai
- **Copyright**: Copyright © 2021 Minori Okamura, Keiichi Sakai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05999 (`arXiv:2101.05999`, version `arXiv:2101.05999v2`, updated 2021-03-25); DOI: https://doi.org/10.1142/S0218216521500012; Journal of Knot Theory and Its Ramifications, Volume 30 (2021), No. 01, 2150001
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, theorems, corollaries, remarks, and concrete examples in the compiled paper `arXiv:2101.05999v2` (`V-Adequate_revision.tex` and its included source files `2-1_Bracket.tex`, `2-2_Turaev.tex`, `3_VAdequate.tex`, `4-1_spanAdequate.tex`, `4-2_spanVadequate.tex`, together with the diagram specifications in `AB-splice.tex`, `Atom.tex`, `coloredBands.tex`, `Atom_Ex.tex`, `image_admissible_2.tex`, `Pseudo-adequate_H.tex`, and `sA_j-1_sA_j.tex`). All declarations live inside `namespace Papers.arxiv_2101_05999` on canonical `TauCeti.PDCode` and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

A local sign slip in the proof of Corollary 4.4 of `arXiv:2101.05999v2` (`4-1_spanAdequate.tex`, lines 79–83, writing $\mathrm{span}\langle D' \rangle = \mathrm{span}\langle D \rangle - 6$ instead of $\mathrm{span}\langle D' \rangle = \mathrm{span}\langle D \rangle + 6$), a multi-circle refinement in the admissibility hypothesis of Theorem 4.3, and the standing non-empty link convention (`0 < D.componentCount`) are documented in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section / Topic | Lean Module | Key Declarations |
| --- | --- | --- |
| §2.1 Kauffman bracket, generalized Reidemeister moves, classical span mod 4 (Lemma 2.1) | [`BracketAndSpan.lean`](Papers/arxiv_2101_05999/BracketAndSpan.lean) | `IsVirtualMove`, `VirtualEquiv`, `OrientedVirtualEquiv`, `IsClassicalLink`, `four_dvd_kauffmanSpread_of_isPlanar`, `IsClassicalLink.four_dvd_kauffmanSpread`, `stateTerm`, `kauffmanSpread_le_sub_stateTerm` |
| §2.2 Turaev surface (twisted fat frame), cellular Euler characteristic (Lemma 2.6), orientability (Remarks 2.2–2.5); Remark 3.2 adequacy via $\partial F(D)$; Section 4 (Theorem 4.1) refined KMT bound | [`TuraevSurface.lean`](Papers/arxiv_2101_05999/TuraevSurface.lean) | `TuraevFlag`, `TuraevVertex`, `TuraevEdge`, `TuraevBoundaryCircle`, `turaevVertexEquiv`, `turaevEdgeEquiv`, `turaevBoundaryEquiv`, `turaevEulerChar`, `allALoopCount_add_allBLoopCount_eq`, `isAdequate_iff_four_turaevBoundaryCircle_distinct`, `IsOrientableTuraev`, `IsAlternating.turaevFlagE_eq_untwisted`, `IsAlternating.isOrientableTuraev`, `IsPlanar.isOrientableTuraev`, `not_isOrientableTuraev_unorientableOneCrossingPDCode`, `kauffmanSpread_le_turaevBound`, `VirtualEquiv.kauffmanSpread_le_turaevBound` |
| Section 3, Section 4 (Lemma 4.7) State flips `s_A(S)`, `s_B(S)` & multi-crossing loop bounds | [`StateFlips.lean`](Papers/arxiv_2101_05999/StateFlips.lean) | `flipCrossingState`, `allAFlipState`, `allBFlipState`, `stateLoopCount_allAFlipState_le`, `stateLoopCount_allAFlipState_le_add_sub_one` |
| Section 3, Section 4 (proof of Theorem 4.3) Admissible connecting arcs & flip criteria | [`AdmissibleArc.lean`](Papers/arxiv_2101_05999/AdmissibleArc.lean) | `admissibleSlot`, `IsAdmissibleArc`, `not_sameCycle_admissibleSlot_iff_sameCycle_smoothingTurn`, `isAdmissibleArc_of_card_circlesAt_eq_one_iff_forall_orbit`, `isAdmissibleArc_iff_stateLoopCount_flipCrossingState_le`, `IsPlanar.isAdmissibleArc_iff_card_circlesAt_eq_two` |
| Section 3, Section 4 (proof of Theorem 4.3) Real-crossing virtualization & virtual-circle locality | [`Virtualization.lean`](Papers/arxiv_2101_05999/Virtualization.lean) | `virtualizeCrossing`, `componentCount_virtualizeCrossing`, `stateLoopCount_virtualizeCrossing_add_one_of_card_circlesAt_eq_two`, `turaevEulerChar_virtualizeCrossing_add_one`, `virtualCrossingCircles`, `isAdmissibleArc_virtualizeCrossing_of_not_mem_virtualCrossingCircles` |
| Section 4 (Corollary 4.4) Automatic admissibility for planar adequate virtualizations | [`PlanarVirtualization.lean`](Papers/arxiv_2101_05999/PlanarVirtualization.lean) | `virtLoopCount_le_stateLoopCount_of_isPlanar`, `IsPlanar.isAdmissibleArc_virtualizeCrossing_true`, `IsPlanar.isAdmissibleArc_virtualizeCrossing_false` |
| Section 3, Section 4 (Theorems 4.2–4.3, Corollary 4.4, Remark 4.5) Pseudo-adequacy, v-adequacy, equality in refined KMT bound, Kishino span formula, classical corollaries & Corollary 4.4 sign-slip verification | [`PseudoAdequate.lean`](Papers/arxiv_2101_05999/PseudoAdequate.lean) | `IsPseudoAdequate`, `IsVAdequate`, `IsVPseudoAdequate`, `isAdequate_iff_forall_stateLoopCount_flipCrossingState_lt`, `IsPseudoAdequate.kauffmanSpread_eq_turaevBound`, `kauffmanSpread_virtualizeCrossing_eq_turaevBound`, `kauffmanSpread_virtualizeCrossing_add_six`, `not_kauffmanSpread_virtualizeCrossing_sub_six`, `not_isClassicalLink_virtualizeCrossing_of_isPlanar_of_isAdequate`, `not_isClassicalLink_of_eq_relabel_virtualizeCrossing`, `kauffmanSpread_virtualizeCrossing_of_isAlternating_of_isReduced`, `virtualizeCrossing_hopfLinkPDCode_not_classical`, `virtualizeCrossing_rightHandedTrefoilPDCode_not_classical` |
| Section 3 (Example 3.4) & Section 4 (Example 4.6) Infinite families `H_n` and `H'_n` | [`InfiniteFamily.lean`](Papers/arxiv_2101_05999/InfiniteFamily.lean) | `familyH`, `familyHPrime`, `familyHPrime_zero_eq_hopfLinkPDCode`, `familyHPrime_allALoopCount`, `familyHPrime_allBLoopCount`, `isPlanar_familyHPrime_zero`, `isAlternating_familyHPrime_zero`, `isReduced_familyHPrime_zero`, `isAdequate_familyHPrime_zero`, `virtualizeCrossing_familyHPrime`, `familyH_stateLoopCount_eq_one`, `isPseudoAdequate_familyH`, `not_isAdequate_familyH`, `isVPseudoAdequate_familyH`, `isPseudoAdequate_familyHPrime`, `not_isAdequate_familyHPrime`, `kauffmanSpread_familyH`, `kauffmanSpread_familyH_eq_turaevBound_via_vPseudoAdequate`, `not_isClassicalLink_familyH`, `not_isClassicalLink_familyH_of_odd` |

## Formalization Notes

### 1. Sign slip in the proof of Corollary 4.4 (`4-1_spanAdequate.tex`, `arXiv:2101.05999v2`)

#### Source location
`arXiv:2101.05999v2`, Section 4 (`4-1_spanAdequate.tex`, lines 74–83, proof of Corollary 4.4).

#### Description
Let $D'$ be an adequate classical link diagram with $c(D')$ real crossings and let $D$ be obtained from $D'$ by replacing one real crossing with a virtual crossing, so that $c(D') = c(D) + 1$, $\sharp D'(s_A) = \sharp D(s_A) + 1$, $\sharp D'(s_B) = \sharp D(s_B) + 1$, and $\chi(D') = \chi(D) + 1$ (as correctly stated in lines 74–75 of `4-1_spanAdequate.tex`). When substituting these relations into $\mathrm{span}\langle D' \rangle = 4c(D') + 2(\chi(D') - 2)$, the displayed calculation in lines 79–83 writes $c(D) - 1$ and $\chi(D) - 1$ instead of $c(D) + 1$ and $\chi(D) + 1$:
$$\mathrm{span}\langle D' \rangle = 4(c(D) - 1) + 2(\chi(D) - 1 - 2) = 4c(D) + 2(\chi(D) - 2) - 6 = \mathrm{span}\langle D \rangle - 6.$$
Since $c(D') = c(D) + 1$ and $\chi(D') = \chi(D) + 1$, the true identity is
$$\mathrm{span}\langle D' \rangle = 4(c(D) + 1) + 2(\chi(D) + 1 - 2) = 4c(D) + 2(\chi(D) - 2) + 6 = \mathrm{span}\langle D \rangle + 6.$$
The final deduction of Corollary 4.4—that $4 \nmid \mathrm{span}\langle D \rangle$ and hence $D$ cannot represent any classical link—remains valid because $4 \mid \mathrm{span}\langle D' \rangle$ and $6 \equiv 2 \pmod 4$.

#### Lean formalization
- **Disproof theorem** ([`PseudoAdequate.lean`](Papers/arxiv_2101_05999/PseudoAdequate.lean)): `Papers.arxiv_2101_05999.not_kauffmanSpread_virtualizeCrossing_sub_six` disproves the universal `- 6` identity under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Counterexample witness** ([`PseudoAdequate.lean`](Papers/arxiv_2101_05999/PseudoAdequate.lean)): `Papers.arxiv_2101_05999.virtualizeCrossing_hopfLinkPDCode_not_classical` instantiates $D'$ as the canonical 2-crossing positive Hopf link `TauCeti.PDCode.OrientedPDCode.hopfLinkPDCode.toPDCode` (planar and adequate) and virtualizes crossing `1` to obtain $D$, proving $D'.\mathrm{kauffmanSpread} = 8$ and $D.\mathrm{kauffmanSpread} = 2$ (satisfying $8 = 2 + 6 \neq 2 - 6$). Similarly, `Papers.arxiv_2101_05999.virtualizeCrossing_rightHandedTrefoilPDCode_not_classical` witnesses $12 = 6 + 6 \neq 6 - 6$ on the right-handed trefoil.
- **Repaired theorem** ([`PseudoAdequate.lean`](Papers/arxiv_2101_05999/PseudoAdequate.lean)): `Papers.arxiv_2101_05999.kauffmanSpread_virtualizeCrossing_add_six` proves `D'.kauffmanSpread = (virtualizeCrossing D' p).kauffmanSpread + 6` for every planar adequate `D' : PDCode (n + 1)` and crossing `p : Fin (n + 1)`, from which `Papers.arxiv_2101_05999.not_isClassicalLink_virtualizeCrossing_of_isPlanar_of_isAdequate` and `Papers.arxiv_2101_05999.not_isClassicalLink_of_eq_relabel_virtualizeCrossing` deduce `¬ IsClassicalLink D`.

### 2. Multi-circle refinement in Theorem 4.3 (`4-1_spanAdequate.tex` / `4-2_spanVadequate.tex`, `arXiv:2101.05999v2`)

#### Source location
`arXiv:2101.05999v2`, Section 4 (Theorem 4.3 and its proof).

#### Description
In Theorem 4.3, $D$ is obtained from a pseudo-adequate diagram $D'$ by replacing a real crossing $p$ with a virtual crossing $vp$. The manuscript refers to a single component $C_A$ of $D(s_A)$ (respectively, $C_B$ of $D(s_B)$) containing $vp$, and requires every connecting arc touching $C_A$ (respectively, $C_B$) to be admissible. Whenever $D'$ is adequate (or, more generally, whenever the two local smoothed arcs at $p$ in $D'(s_A)$ or $D'(s_B)$ lie on two distinct circles), virtualizing $p$ merges those two circles into a single circle passing through $vp$. However, when $D'$ is merely pseudo-adequate and not adequate, a single smoothed circle of $D'(s_A)$ (or $D'(s_B)$) can pass through $p$ twice, in which case virtualizing $p$ splits that circle into two distinct components of $D(s_A)$ (or $D(s_B)$) meeting $vp$.

#### Lean formalization
To cover both the adequate and non-adequate pseudo-adequate cases uniformly without weakening the theorem, [`Virtualization.lean`](Papers/arxiv_2101_05999/Virtualization.lean) defines `Papers.arxiv_2101_05999.virtualCrossingCircles D' p s` as the finite set of smoothed circles of `(virtualizeCrossing D' p)(s)` incident to the virtualized crossing $vp$ (which has cardinality at most 2, and cardinality 1 whenever $p$ meets two distinct circles of $D'(s)$, in particular whenever $D'$ is adequate). The formalized Theorem 4.3 (`Papers.arxiv_2101_05999.kauffmanSpread_virtualizeCrossing_eq_turaevBound` and `Papers.arxiv_2101_05999.isPseudoAdequate_virtualizeCrossing_of_forall_mem_virtualCrossingCircles` in [`PseudoAdequate.lean`](Papers/arxiv_2101_05999/PseudoAdequate.lean)) quantifies the admissibility hypothesis over all `C ∈ virtualCrossingCircles D' p s` for $s \in \{s_A, s_B\}$.

### 3. Standing non-empty diagram convention (`2-1_Bracket.tex`, `arXiv:2101.05999v2`)

Throughout the paper, link diagrams are implicitly assumed to have at least one component (so that $\sharp D(s) - 1 \ge 0$ in the Kauffman bracket expansion). Because `TauCeti.PDCode 0` admits the empty 0-component diagram (`componentCount = 0`, where `kauffmanSpread = 0 > -4 = 4 * 0 + 2 * (0 - 2)`), the formalizations of Theorems 4.1 and 4.2 and Lemma 4.7 state the explicit guard `0 < D.componentCount`.
