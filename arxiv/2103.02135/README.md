# `arxiv-2103.02135`: Combinatorial Proofs of the Ramanujan-Type Congruences Modulo 3

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of
Robert X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences modulo 3*,
Discrete Mathematics (2022), `arXiv:2103.02135` (`main.tex`).
All declarations reside strictly in `namespace Papers.arxiv_2103_02135`.

## Source & Attribution

- **Title**: *Combinatorial proofs of the Ramanujan type congruences modulo 3*
- **Author(s)**: Robert X.J. Hao
- **Copyright**: Copyright © 2022 Robert X.J. Hao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02135 (`arXiv:2103.02135v1`); DOI: https://doi.org/10.1016/j.disc.2022.112809; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Umbrella module: [`Papers.arxiv_2103_02135`](Papers/arxiv_2103_02135/). All names below lie in
`Papers.arxiv_2103_02135`.

1. [`VRRankDefs.lean`](Papers/arxiv_2103_02135/VRRankDefs.lean) — Partition families $V_{t,k}$ (`MultipleParts`,
   `VElement`), $V_R$-rank (`vrRankOfVElement`, `vrRank`), the order-3 operator $\widehat{O}$
   (`oHat`, `oHatEquiv`, `oHat_cube`), and distinctness of the three $V_R$-ranks modulo $3$
   (`vrRankOfVElement_oHat_distinct`, `oHat_ne_self`).
2. [`VRRank.lean`](Papers/arxiv_2103_02135/VRRank.lean) — Orbit `Finpartition` machinery (`orbitSetoid`,
   `orbitFinpartition`, `vrOrbitEquiv`, `vrOrbitPartition`), the $V_R$-rank
   orbit/congruence/equidistribution theorems (`hlw_zz_orbits`, `hlw_zz_congruence`,
   `hlw_zz_equidistribution`), and Example `\ref{example-1}` on $V_{1,4}^{83}$ (`IsStaircase`,
   `V14Tail`, `staircase_sum_mod_three_ne_two`, `example1_v14`, `v14_nonvacuous_witness`).
3. [`VRRankRemarks.lean`](Papers/arxiv_2103_02135/VRRankRemarks.lean) — Section 5 Remarks 5.2–5.3: the head cyclic-shift
   map $O$ (`cyclicShift`, `cyclicShiftEquiv`, `cyclicShift_eq_self_iff`,
   `remark_cyclicShift_orbits`), generalized $V_{R_g,k}$ spaces (`VGenElement`, `oHatGen`,
   `remark_general_hlw_zz`), and a non-vacuous odd-part witness (`vgen_nonvacuous_witness`).
4. [`TwoCoreStaircase.lean`](Papers/arxiv_2103_02135/TwoCoreStaircase.lean) — Section 3: 2-core staircase
   characterization (`youngDiagram_isCore_two_iff_exists_staircase`), `StaircasePartition`,
   staircase generating-function count (`card_staircasePartition_choose_two`), triangular mod-3
   obstruction (`staircase_choose_two_mod_three_ne_two`), and Figure `\ref{fig:1}` conjugate
   verification (`figure1_conjugate_example`).
5. [`TwoCoreQuotient.lean`](Papers/arxiv_2103_02135/TwoCoreQuotient.lean) — Section 3: part-doubling equivalence
   (`twoScaleEquiv`), the 2-core / 2-quotient bijection $\Phi$ (`twoCoreQuotientEquiv`), and the
   concrete example $\Phi(4 + 4 + 2 + 2 + 1) = (1, 2, 6 + 4)$ (`twoCoreQuotient_example`).
6. [`WrightTopRows.lean`](Papers/arxiv_2103_02135/WrightTopRows.lean) — Section 5: top-row peeling/prepending on Young
   diagrams (`prependTopRows`, `dropTopRows`, `prependSplitEquiv`), even-part partitions (`evens`),
   and strictly antitone `Fin`-tuple parameterizations (`distinctsEquivStrictPos`,
   `oddDistinctsEquivStrictAnti`, `distinctsEquivStrictAnti`, `boolProdDistinctsEquivStrictAnti`).
7. [`WrightCore.lean`](Papers/arxiv_2103_02135/WrightCore.lean) — Section 5: unified Frobenius and top-row-prepending core
   bijection (`wrightDiagramEquiv`, `coreWrightEquiv`, `coreWrightEquiv_weight`).
8. [`WrightBijection.lean`](Papers/arxiv_2103_02135/WrightBijection.lean) — Section 5: Seo–Yee modified Wright bijection
   $\varphi_m$ (`modifiedWrightEquiv`) with numerical witness (`modifiedWrightEquiv_example`), and
   standard Wright bijection $\Phi_W$ (`standardWrightBoolEquiv`, `standardWrightEquiv`).
9. [`DesignatedDefs.lean`](Papers/arxiv_2103_02135/DesignatedDefs.lean) — Section 3: partitions with designated summands
   ($\mathcal{PD}$, `DesignatedPartition`), `MultGeTwoPartition`, `DistinctMultThree` with
   `distinctMultThreeEquivDistincts`, `V25Tail`, bijection $\Delta$ (`pdSplitEquiv`), and
   bijection $\Psi$ (`multGeTwoEquiv`).
10. [`DesignatedSummands.lean`](Papers/arxiv_2103_02135/DesignatedSummands.lean) — Section 3: Lemma `\ref{Theta}`
    (`lambdaPdEquiv`), congruence $pd(3n + 2) \equiv 0 \pmod{3}$ (`pd_orbits_mod_three`,
    `pd_congruence_mod_three`, `pd_equidistribution_mod_three`), $n = 88$ verification
    (`pd_example_88`), and $pd(5) = 15 = 5 \cdot 3$ (`pd_card_five`, `pd_nonvacuous_five`).
11. [`TwoColorEven.lean`](Papers/arxiv_2103_02135/TwoColorEven.lean) — Section 4: two-color partitions with even second
    color ($\mathcal{A}$, `TwoColorEvenPartition`), splitting (`twoColorSplitEquiv`), Lemma
    `\ref{Lambda}` (`lambdaAEquiv`), and congruence $a(3n + 2) \equiv 0 \pmod{3}$
    (`twoColorEven_orbits_mod_three`, `twoColorEven_congruence_mod_three`,
    `twoColorEven_equidistribution_mod_three`).
12. [`TwoColorEvenExamples.lean`](Papers/arxiv_2103_02135/TwoColorEvenExamples.lean) — Section 4: convolution formula
    (`card_twoColorEvenPartition`), $n = 2$ enumeration (`twoColorEven_card_two`,
    `twoColorEven_two_elements`), and Table `\ref{table-2}` witnesses at $n = 5$
    (`twoColorEven_card_five`, `lambdaAEquiv_example_4r1r`, `lambdaAEquiv_example_3r2b`,
    `twoColorEven_table2_orbit2_step`).
13. [`OddStaircaseOverline.lean`](Papers/arxiv_2103_02135/OddStaircaseOverline.lean) — Section 5: odd staircase
    overpartitions ($\mathcal{S}_{t\text{-odd}}$, `OddStaircaseOverline`,
    `oddStaircaseOverlineEquivInt`, `card_oddStaircaseOverline_zero`,
    `card_oddStaircaseOverline_sq`), mod-3 obstruction (`mod_three_ne_two_of_oddStaircaseOverline`),
    and the $(5, 3, \overline{1})$ witness (`oddStaircaseOverline_example_neg_three`).
14. [`PodPairs.lean`](Papers/arxiv_2103_02135/PodPairs.lean) — Section 5: bipartitions with odd parts distinct
    ($\mathcal{POD}_{-2}$, `PodPair`), Lemma `\ref{Omega}` (`lambdaPodEquiv`), and congruence
    $pod_{-2}(3n + 2) \equiv 0 \pmod{3}$ (`pod_pair_orbits_mod_three`,
    `pod_pair_congruence_mod_three`, `pod_pair_equidistribution_mod_three`).
15. [`PodPairsExamples.lean`](Papers/arxiv_2103_02135/PodPairsExamples.lean) — Section 5: convolution formula
    (`card_podPair`), $pod_{-2}(5) = 18 = 6 \cdot 3$ (`pod_pair_card_five`,
    `pod_pair_nonvacuous_five`), and Table `\ref{table-3}` orbit-$O_1$ verification
    (`pod_pair_table3_orbit_o1`).
16. [`OverpartitionPairs.lean`](Papers/arxiv_2103_02135/OverpartitionPairs.lean) — Section 5: overpartition pairs
    ($\overline{\mathcal{P}}_{-2}$, `OverpartitionPair`), staircase bridge
    (`isStaircase_iff_exists_ofPartition_eq_staircase`), bijection $\Lambda_o$ into $V_{1,4}$
    (`lambdaOverpartitionEquiv`), congruence $\overline{p}_{-2}(3n + 2) \equiv 0 \pmod{3}$
    (`overpartition_pair_orbits_mod_three`, `overpartition_pair_congruence_mod_three`,
    `overpartition_pair_equidistribution_mod_three`), and $n = 2$ witness
    $\overline{p}_{-2}(2) = 12 = 4 \cdot 3$ (`overpartition_pair_card_two`,
    `overpartition_pair_nonvacuous_two`).

## Source Correspondence

All Lean declarations below are in `namespace Papers.arxiv_2103_02135`.

| Source (`main.tex`) | Lean declarations |
|:--- |:--- |
| Sec. 1, Def. `\ref{vtk}` ($V_{t,k}$) | `MultipleParts`, `VElement` |
| Sec. 1, Def. `\ref{VR-rank}` ($r_V$) | `vrRankOfVElement`, `vrRank` |
| Sec. 1–2, Thm. `\ref{HLW-ZZ}` & `\eqref{HLW-O}` | `oHat`, `hlw_zz_orbits`, `hlw_zz_congruence`, `hlw_zz_equidistribution` |
| Sec. 2, Ex. `\ref{example-1}` & `\eqref{V14-o}` | `V14Tail`, `example1_v14`, `v14_nonvacuous_witness` |
| Sec. 3, Fig. `\ref{fig:1}` (conjugate) | `figure1_conjugate_example` |
| Sec. 3, 2-core & $\Phi$ (lines 423–459) | `youngDiagram_isCore_two_iff_exists_staircase`, `StaircasePartition`, `twoCoreQuotientEquiv`, `twoCoreQuotient_example` |
| Sec. 3, Lem. `\ref{Theta}` ($\Delta$, $\Psi$, $\Lambda_{pd}$) | `DesignatedPartition`, `pdSplitEquiv`, `multGeTwoEquiv`, `lambdaPdEquiv`, `pd_example_88` |
| Sec. 3, gen. fns. of $\lambda^{(4)}, \lambda^{(5)}$ | `card_staircasePartition_choose_two`, `distinctMultThreeEquivDistincts`, `card_distinctMultThree` |
| Sec. 1 & 3, `\eqref{pd-3}` & Table `\ref{table-1}` | `pd_orbits_mod_three`, `pd_congruence_mod_three`, `pd_equidistribution_mod_three`, `pd_card_five`, `pd_nonvacuous_five` |
| Sec. 4, Lem. `\ref{Lambda}`, `\eqref{a-3}`, Table `\ref{table-2}` | `TwoColorEvenPartition`, `lambdaAEquiv`, `twoColorEven_congruence_mod_three`, `twoColorEven_two_elements`, `twoColorEven_table2_orbit2_step` |
| Sec. 5, $\mathcal{S}_{t\text{-odd}}$, $\varphi_m$, Lem. `\ref{Omega}` | `OddStaircaseOverline`, `modifiedWrightEquiv`, `modifiedWrightEquiv_example`, `PodPair`, `lambdaPodEquiv` |
| Sec. 1 & 5, `\eqref{pod-3}` & Table `\ref{table-3}` | `pod_pair_orbits_mod_three`, `pod_pair_congruence_mod_three`, `pod_pair_equidistribution_mod_three`, `pod_pair_card_five`, `pod_pair_table3_orbit_o1` |
| Sec. 1 & 5, `\eqref{o-3}` ($\overline{\mathcal{P}}_{-2}$, $\Phi_W$) | `standardWrightEquiv`, `OverpartitionPair`, `lambdaOverpartitionEquiv`, `overpartition_pair_congruence_mod_three`, `overpartition_pair_nonvacuous_two` |
| Sec. 5, Remark 5.2 (cyclic shift $O$) | `cyclicShift`, `cyclicShift_eq_self_iff`, `remark_cyclicShift_orbits` |
| Sec. 5, Remark 5.3 (``, $V_{R_g,k}$) | `VGenElement`, `oHatGen`, `remark_general_hlw_zz`, `vgen_nonvacuous_witness` |
