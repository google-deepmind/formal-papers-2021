# Semidistrim Lattices (`arXiv:2111.08122v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Colin Defant and Nathan Williams**, *Semidistrim Lattices*
(`arXiv:2111.08122v1`, 2021), in `namespace Papers.arxiv_2111_08122`.

## Source & Attribution

- **Title**: *Semidistrim Lattices*
- **Author(s)**: Colin Defant, Nathan Williams
- **Copyright**: Copyright © 2021 Colin Defant, Nathan Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08122 (`arXiv:2111.08122v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Defant and Williams introduce **semidistrim lattices**, a common generalization of finite
semidistributive lattices and finite trim lattices that simultaneously preserves canonical join and
meet representations via independent sets of a Galois graph, closure under products and intervals,
contractibility or spherical homotopy type of open intervals, and canonical bijective rowmotion
dynamics intertwined with pop-stack sorting operators.

This package formalizes all definitions, lemmas, propositions, theorems, corollaries, remarks, and
all 14 concrete Hasse-diagram lattice examples and counterexamples across Sections 1–11 and Figures
1–12 of `main.tex` (`arXiv:2111.08122v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Sections 2–3 (Preliminaries & Uniquely Paired Lattices):** Join-irreducible and
  meet-irreducible elements, Markowsky's prime-pair partition characterization (Proposition 2.1),
  pairing sets $\mathcal{M}_L(j)$ and $\mathcal{J}_L(m)$, paired and uniquely paired lattices
  (Lemma 3.1, Definition 3.2, Lemma 3.3, Proposition 3.4), directed and undirected Galois graphs
  $G_L$ and $\widetilde{G}_L$ (Definition 3.5), Galois-graph properties of join-prime elements
  (Propositions 3.6–3.7), semidistributive and extremal unique pairings (Propositions 3.8–3.9), and
  trim unique pairings (Corollary 3.10).
- **Section 4 (Compatibly Dismantlable Lattices):** Inductive compatible dismantlability along prime
  pairs $(j_0, m_0)$ (Definition 4.1), induced-subgraph structure of Galois graphs on dismantling
  intervals (Proposition 4.4), compatible dismantlability of finite semidistributive lattices
  (Proposition 4.5), and compatible dismantlability of finite trim lattices via left-modular chains
  (Proposition 4.6).
- **Section 5 (Overlapping Lattices):** Lower/upper irreducible sets $J_L(x)$ and $M_L(x)$,
  overlapping cover condition $|J_L(y) \cap M_L(x)| = 1$ (Definition 5.1), canonical cover labels
  $j_{xy}$, down-label and up-label sets $\mathcal{D}_L(x)$ and $\mathcal{U}_L(x)$, cover join/meet
  identities $x \vee j_{xy} = y$ and $y \wedge \kappa_L(j_{xy}) = x$ (Lemma 5.2), overlappingness
  of compatibly dismantlable lattices (Proposition 5.3), cross-interval cover labels and interval
  label-set transport along a dismantling pair (Corollaries 5.4–5.5), join/meet reconstructions
  $x = \bigvee \mathcal{D}_L(x) = \bigwedge \kappa_L(\mathcal{U}_L(x))$ and injectivity of
  $\mathcal{D}_L$ and $\mathcal{U}_L$ (Theorem 5.6), and meet/join cover-label membership
  (Lemma 5.7).
- **Section 6 (Semidistrim Lattices):** Definition of semidistrim lattices via compatible
  dismantlability and Galois-graph independence of $\mathcal{D}_L(x)$ and $\mathcal{U}_L(x)$
  (Definition 6.1), containment of semidistributive and trim lattices (Theorem 6.2), interval
  label decomposition along a dismantling pair (Lemma 6.3), bijectivity of $\mathcal{D}_L$ and
  $\mathcal{U}_L$ onto $\mathrm{Ind}(\widetilde{G}_L)$ (Theorem 6.4), and tight orthogonal pairs of
  $(\mathcal{D}_L(x), \mathcal{U}_L(x))$ in $G_L$ (Definition 6.5, Theorem 6.6).
- **Sections 7–8 (Products, Intervals & Topology):** Closure under Cartesian products
  (Propositions 7.1–7.2, Theorem 7.3), closure of semidistrim lattices under principal ideals,
  principal filters, and arbitrary closed intervals $[u, v]$ (Lemmas 7.4–7.7, Theorem 7.8,
  Corollaries 7.9–7.10), crosscut-simpliciality (Theorem 8.1), and homotopy equivalence of proper
  interval order complexes $\Delta(u, v)$ to spheres or contractible spaces via Björner's crosscut
  theorem (Corollary 8.2).
- **Sections 9–11 (Pop-Stack Sorting, Rowmotion, Facial Intervals & Core Label Orders):** Pop-stack
  sorting operators $\mathsf{Pop}_L^\downarrow$ and $\mathsf{Pop}_L^\uparrow$, rowmotion
  $\mathsf{row}_L = \mathcal{U}_L^{-1} \circ \mathcal{D}_L$ and its restriction to lower intervals
  (Theorem 9.1, Lemma 9.2), extremality of $\mathsf{row}_L(x)$ and $\mathsf{row}_L^{-1}(x)$
  (Theorem 9.3), characterization of semidistributivity among meet-semidistributive lattices via
  bijectivity of rowmotion (Proposition 9.4), pop-stack identities, popping pairs, stabilization,
  and four-way independent dominating set enumeration (Propositions 9.5 & 9.8, Definition 9.6,
  Lemmas 9.7 & 9.12, Remark 9.9, Corollary 9.10, Theorem 9.13), semidistrimness and cover-label
  membership of facial intervals $\mathsf{Face}_L(x)$ (Definition 10.1, Proposition 10.2),
  pop-enumeration polynomials, completely uniquely paired lattices (Definition 11.3), and pop-shard
  / row-shard core label orders coinciding with Reading's shard intersection order on distributive
  lattices.
- **Figures 1–12:** Validated finite bounded lattice carriers and full proofs of all 14 concrete
  lattice separation and counterexample claims depicted in Figures 1–12.

Open questions and conjectures posed by the authors in Section 11 without proof (Questions 11.1,
11.5, and 11.6, and Conjectures 11.2 and 11.4) are recorded here for context as open problems in the
source preprint.

## Module Map

### Reusable Lattice & Order-Complex Foundations (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib/Order/Lattice/CrosscutComplex.lean` | Atoms, coatoms, crosscut complex, crosscut-simplicial lattices, nerve homotopy equivalence, and Björner's crosscut homotopy theorem for finite bounded lattices |
| `PaperLib/Order/Lattice/SemidistributiveTrim.lean` | Join/meet irreducibles and primes, unique covers $j_*$ and $m^*$, prime pairs, semidistributive lattices, left-modular elements, extremal lattices, and trim lattices |

### Paper Formalization (`Papers/arxiv_2111_08122/` and `Papers/arxiv_2111_08122.lean`)

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2111_08122/UniquelyPaired.lean` | Sections 2–3: `JoinIrred`, `MeetIrred`, Proposition 2.1, `pairedMeetSet`, `pairedJoinSet`, Lemma 3.1, Definition 3.2, Lemma 3.3, Proposition 3.4, Definition 3.5 (`galoisGraph`, `galoisSimpleGraph`), Propositions 3.6–3.9, Corollary 3.10 |
| `Papers/arxiv_2111_08122/Dismantlable.lean` | Sections 4.1–4.2: interval irreducible/cover equivalences, Definition 4.1 (`IsCompatiblyDismantlable`, `IsDismantlingPair`), order-duality invariance, Proposition 4.4 (`galoisGraph_dismantling_upper`, `galoisGraph_dismantling_lower`), Proposition 4.5 (`isCompatiblyDismantlable_of_isSemidistributive`) |
| `Papers/arxiv_2111_08122/TrimDismantlable.lean` | Section 4.2: left-modular chain length bound, existence of trim dismantling pairs, Proposition 4.6 (`isCompatiblyDismantlable_of_isTrimLattice`) |
| `Papers/arxiv_2111_08122/Overlapping.lean` | Section 5: `lowerJoinIrreds`, `upperPairedJoinIrreds`, Definition 5.1 (`IsOverlappingLattice`, `coverLabel`, `downLabels`, `upLabels`), Lemma 5.2, Proposition 5.3, Corollaries 5.4–5.5, Theorem 5.6, Lemma 5.7 |
| `Papers/arxiv_2111_08122/Semidistrim.lean` | Section 6: Definition 6.1 (`IsSemidistrimLattice`), Theorem 6.2, Lemma 6.3, Theorem 6.4 (`downLabelsIndepEquiv`, `upLabelsIndepEquiv`), `IsOrthogonalPair`, `IsTightOrthogonalPair`, Theorem 6.6 |
| `Papers/arxiv_2111_08122/Products.lean` | Section 7.1: product lattice pairings and Galois graphs, Proposition 7.1, Proposition 7.2, Theorem 7.3 (`IsSemidistrimLattice.prod`) |
| `Papers/arxiv_2111_08122/IntervalsTopology.lean` | Sections 7.2–8: Lemmas 7.4–7.7, Theorem 7.8 (`IsSemidistrimLattice.iic`, `ici`, `icc`), Corollaries 7.9–7.10, Theorem 8.1 (`isCrosscutSimplicial`), Corollary 8.2 |
| `Papers/arxiv_2111_08122/Rowmotion.lean` | Section 9: `popDown`, `popUp`, `rowmotion`, Theorem 9.1, Lemma 9.2, Theorem 9.3, `meetSemidistribRowmotion`, Propositions 9.4–9.5, Definition 9.6 (`IsPoppingPair`), Lemma 9.7, Proposition 9.8, Remark 9.9, Corollary 9.10, Lemma 9.12, Theorem 9.13 |
| `Papers/arxiv_2111_08122/Shards.lean` | Sections 10–11: Definition 10.1 (`FaceInterval`), Proposition 10.2, `popPolynomial`, Definition 11.3 (`IsCompleteLatticePairing`, `IsCompletelyUniquelyPaired`), `popShard`, `rowShard`, `PopCoreOrder`, `RowCoreOrder`, distributive shard coincidence |
| `Papers/arxiv_2111_08122/Examples.lean` | Validated bitmask finite-lattice builder and concrete Hasse-diagram carriers `Fig1Left`, `Fig1Middle`, `Fig1Right`, `Fig2`–`Fig8` |
| `Papers/arxiv_2111_08122/Examples2.lean` | Concrete carriers `Fig9`–`Fig11`, `Fig11.redSublattice`, `Fig11Red`, memoized unit-propagation unique-matching validator, and linear-size `DismantleCert` validator |
| `Papers/arxiv_2111_08122/SeparatingLattices.lean` | Semidistributivity, rank-bound, trim-chain, overlapping, and semidistrim-label validators; separation proofs for Figures 1–6 |
| `Papers/arxiv_2111_08122/Counterexamples.lean` | Carrier `Fig12`, pop-stack and complete-pairing validators, and separation and counterexample proofs for Figures 7–12 |
| `Papers/arxiv_2111_08122.lean` | Top-level umbrella module re-exporting all modules above |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2111_08122`) |
| :--- | :--- |
| Proposition 2.1 (`prop:join_decomp`) | `isPrimePair_iff_partition`, `supPrime_iff_exists_primePair`, `infPrime_iff_exists_primePair` |
| Lemma 3.1 (`lem:contained_in_J`) | `supIrred_of_mem_pairedJoinSet`, `infIrred_of_mem_pairedMeetSet` |
| Definition 3.2 (`def:uniquely_paired`) | `IsLatticePairing`, `IsPairedLattice`, `IsUniquelyPairedLattice`, `uniquePairing` |
| Lemma 3.3 (`lem:paired_check`) | `isLatticePairing_iff` |
| Proposition 3.4 (`prop:pairing`) | `IsLatticePairing.apply_eq_of_isPrimePair` |
| Definition 3.5 | `galoisGraph`, `galoisSimpleGraph`, `outNeighbors`, `inNeighbors` |
| Proposition 3.6 (`prop:no_prob`) | `supPrime_iff_galoisGraph_trans` |
| Proposition 3.7 (`prop:no_double_edges`) | `not_galoisGraph_symm_of_supPrime` |
| Proposition 3.8 (`prop:semidistributive_uniquely_paired`) | `isUniquelyPairedLattice_of_isSemidistributive` |
| Proposition 3.9 (`prop:extremal_paired`) | `isUniquelyPairedLattice_of_isExtremalLattice` |
| Corollary 3.10 | `isUniquelyPairedLattice_of_isTrimLattice` |
| Definition 4.1 (`def:semidistrim`) | `IsCompatiblyDismantlable`, `IsDismantlingPair`, `isCompatiblyDismantlable_iff` |
| Proposition 4.4 (`prop:galois`) | `galoisGraph_dismantling_upper`, `galoisGraph_dismantling_lower` |
| Proposition 4.5 (`thm:semidistributive_semidistrim`) | `isCompatiblyDismantlable_of_isSemidistributive` |
| Proposition 4.6 (`thm:trim_semidistrim`) | `leftModularChain_length_bound`, `exists_trim_chain`, `isTrimLattice_dismantling_step`, `isCompatiblyDismantlable_of_isTrimLattice` |
| Definition 5.1 (`def:overlapping`) | `IsOverlappingLattice`, `isOverlappingLattice_iff_card_inter`, `coverLabel`, `downLabels`, `upLabels` |
| Lemma 5.2 (`prop:covers`) | `sup_coverLabel_eq`, `inf_uniquePairing_coverLabel_eq` |
| Proposition 5.3 | `IsCompatiblyDismantlable.isOverlappingLattice` |
| Corollary 5.4 (`cor:down_labels`) | `coverLabel_eq_of_dismantling_cross` |
| Corollary 5.5 (`cor:label_sets_in_intervals`) | `downLabels_dismantling_lower`, `upLabels_dismantling_lower`, `downLabels_dismantling_upper`, `upLabels_dismantling_upper` |
| Theorem 5.6 (`thm:labels`) | `sup_downLabels_eq`, `inf_uniquePairing_upLabels_eq`, `downLabels_injective`, `upLabels_injective` |
| Lemma 5.7 (`lem:meets_are_labeled`) | `mem_upLabels_inf_uniquePairing`, `mem_downLabels_sup` |
| Definition 6.1 (`def:semidistrim2`) | `IsSemidistrimLattice` |
| Theorem 6.2 | `isSemidistrimLattice_of_isSemidistributive`, `isSemidistrimLattice_of_isTrimLattice` |
| Lemma 6.3 (`lem:decomposition_intervals_semidistrim`) | `IsSemidistrimLattice.dismantling_intervals` |
| Theorem 6.4 (`thm:independent`) | `IsSemidistrimLattice.downLabels_bijective`, `IsSemidistrimLattice.upLabels_bijective`, `downLabelsIndepEquiv`, `upLabelsIndepEquiv` |
| Definition 6.5 & Theorem 6.6 (`thm:tops`) | `IsOrthogonalPair`, `IsTightOrthogonalPair`, `IsSemidistrimLattice.isTightOrthogonalPair_downLabels_upLabels`, `IsSemidistrimLattice.downLabels_upLabels_injective` |
| Proposition 7.1 (`prop:product_uniquely`) | `IsUniquelyPairedLattice.prod`, `uniquePairing_prod_inl`, `uniquePairing_prod_inr`, `galoisGraph_prod_adj_iff` |
| Proposition 7.2 (`prop:product_compatibly`) | `IsCompatiblyDismantlable.prod` |
| Theorem 7.3 (`thm:product_semidistrim`) | `IsSemidistrimLattice.prod` |
| Lemma 7.4 (`lem:same_num`) | `iicInfIrred_inf`, `iicLatticePairing`, `iicLatticePairing_isLatticePairing` |
| Lemma 7.5 (`lem:paired`) | `IsSemidistrimLattice.isUniquelyPairedLattice_iic`, `IsSemidistrimLattice.uniquePairing_iic_apply` |
| Lemma 7.6 (`lem:intervalsrowmotable`) | `IsSemidistrimLattice.isCompatiblyDismantlable_iic` |
| Lemma 7.7 (`lem:galois_restriction`) | `IsSemidistrimLattice.galoisGraph_iic_adj_iff` |
| Theorem 7.8 (`thm:intervals`) | `IsSemidistrimLattice.iic`, `IsSemidistrimLattice.ici`, `IsSemidistrimLattice.icc` |
| Corollary 7.9 (`cor:intervals_compatible`) | `alphaIccEquiv`, `betaIccEquiv`, `uniquePairing_icc_alphaIccEquiv`, `IsSemidistrimLattice.isDismantlingPair_of_isPrimePair` |
| Corollary 7.10 (`cor:galois_label_intervals`) | `galoisGraph_icc_adj_iff`, `coverLabel_icc_eq` |
| Theorem 8.1 | `IsSemidistrimLattice.isCrosscutSimplicial` |
| Corollary 8.2 | `IsSemidistrimLattice.orderComplex_contractible_or_homotopyEquiv_sphere`, `IsSemidistrimLattice.orderComplex_Ioo_contractible_or_homotopyEquiv_sphere` |
| Theorem 9.1 (`thm:pop_and_row`) | `rowmotion`, `upLabels_rowmotion`, `rowmotion_eq_meetOfPairedIrredSet_downLabels`, `rowmotion_symm_eq_joinOfIrredSet_upLabels`, `popDown_eq_inf_meetOfPairedIrredSet`, `popUp_eq_sup_joinOfIrredSet`, `popDown_eq_inf_rowmotion`, `popUp_eq_sup_rowmotion_symm` |
| Lemma 9.2 (`prop:row_lower_interval`) | `rowmotion_iic_apply` |
| Theorem 9.3 (`thm:row_max`) | `rowmotion_maximal`, `rowmotion_symm_minimal` |
| Proposition 9.4 (`prop:bijective_meet_semi`) | `meetSemidistribRowmotion`, `bijective_meetSemidistribRowmotion_iff`, `isSemidistributive_iff_meetSemidistribRowmotion`, `isSemidistributive_iff_isMeetSemidistributive_and_isSemidistrim` |
| Proposition 9.5 (`prop:pop_label_containment`) | `downLabels_subset_upLabels_popDown`, `upLabels_subset_downLabels_popUp` |
| Definition 9.6 | `IsPoppingPair` |
| Lemma 9.7 (`lem:easy_popping_pairs`) | `isPoppingPair_iff_upLabels_eq_downLabels`, `isPoppingPair_iff_rowmotion` |
| Proposition 9.8 (`prop:popping_pairs_images`) | `mem_range_popDown_iff_exists_isPoppingPair`, `mem_range_popUp_iff_exists_isPoppingPair` |
| Remark 9.9 | `popDown_popUp_popDown`, `popUp_popDown_popUp` |
| Corollary 9.10 (`cor:equalities`) | `card_rowmotion_le_eq_card_range_popDown` |
| Lemma 9.12 (`lem:below_row`) | `le_rowmotion_of_mem_upLabels_popDown_sdiff_downLabels` |
| Theorem 9.13 (`thm:ind_dom`) | `IsIndepDominatingSet`, `rowmotion_le_iff_isIndepDominatingSet`, `rowmotionLeEquivIndepDominating`, `card_rowmotion_le_eq_card_indepDominating` |
| Definition 10.1 (`def:face`) | `FaceInterval`, `IsSemidistrimLattice.faceInterval` |
| Proposition 10.2 (`prop:faces`) | `mem_downLabels_and_upLabels_of_faceInterval_label`, `mem_downLabels_and_upLabels_of_supPrime_mem_face`, `supPrime_faceInterval_mem_downLabels_and_upLabels` |
| Section 11.2 (Enumeration polynomial) | `popPolynomial`, `popPolynomial_eq_sum_range_popUp`, `popPolynomial_eq_sum_indepDominating`, `popPolynomial_eval_one` |
| Definition 11.3 | `IsCompleteLatticePairing`, `IsCompletelyUniquelyPaired`, `completeUniquePairing`, `isCompleteLatticePairing_rowmotion`, `completeUniquePairing_eq_rowmotion` |
| Section 11.4 (Core label orders) | `popShard`, `rowShard`, `PopCoreOrder`, `RowCoreOrder`, `popShard_eq_downLabels_of_distribLattice`, `rowShard_eq_downLabels_of_distribLattice`, `range_popShard_eq_indepSet_of_distribLattice` |
| Figure 1 (`fig:semidistrim`) | `Fig1Left`, `Fig1Middle`, `Fig1Right`, `fig1Left_semidistributive_not_trim`, `fig1Middle_trim_not_semidistributive`, `fig1Right_semidistrim_not_trim_not_semidistributive` |
| Figure 2 (`fig:nc3`) | `Fig2`, `fig2_paired_not_uniquelyPaired` |
| Figure 3 (`fig:extremal_paired`) | `Fig3`, `fig3_extremal_uniquelyPaired_not_trim` |
| Figure 4 / Example 4.2 (`fig:reduced`) | `Fig4`, `fig4_compatiblyDismantlable_not_semidistrim` |
| Figure 5 (`fig:not_intervals`) | `Fig5`, `fig5_compatiblyDismantlable_iic_not_compatiblyDismantlable` |
| Figure 6 (`fig:not_defining`) | `Fig6`, `fig6_overlapping_bijective_not_compatiblyDismantlable` |
| Figure 7 (`fig:tops`) | `Fig7`, `fig7_nonprincipal_tightOrthogonalPair` |
| Figure 8 (`fig:no_atom`) | `Fig8`, `fig8_semidistrim_no_prime_atom_or_coatom` |
| Figure 9 (`fig:meet_semi`) | `Fig9`, `fig9_meetSemidistrib_not_semidistrim_rowmotion_not_bijective` |
| Figure 10 (`fig:oct7`) | `Fig10`, `fig10_card_range_popDown_ne_popUp` |
| Figure 11 (`fig:not_sublattice`) | `Fig11`, `Fig11.redSublattice`, `Fig11Red`, `fig11_trim_redSublattice_not_semidistrim_not_trim` |
| Figure 12 (`fig:unique_complete`) | `Fig12`, `fig12_completelyUniquelyPaired_no_primes_not_semidistrim` |

## Formalization Notes

No substantive deviations from the source paper. Open questions and conjectures in Section 11
(Questions 11.1, 11.5, and 11.6, and Conjectures 11.2 and 11.4) are unproved in the source preprint
and are therefore left unproved, while their supporting definitions, generating polynomials, and
counterexample lattices are formalized.

**Authors:** Colin Defant, Nathan Williams  
**Source:** *Semidistrim Lattices*, `arXiv:2111.08122v1` (2021), https://arxiv.org/abs/2111.08122
