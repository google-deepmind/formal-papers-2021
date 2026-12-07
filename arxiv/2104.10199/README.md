# Formalization of *A Sufficient Condition for a Quandle to be Latin* (`arXiv:2104.10199`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `main.tex` (`arXiv:2104.10199`).

None.

## Source & Attribution

- **Title**: *A Sufficient Condition for a Quandle to be Latin*
- **Author(s)**: António Lages, Pedro Lopes, Petr Vojtěchovský
- **Copyright**: Copyright © 2021 António Lages, Pedro Lopes, Petr Vojtěchovský (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10199 (`arXiv:2104.10199v3`, staged 2021-04-20); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2104_10199.lean` and `Papers/arxiv_2104_10199/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint, translating its definitions, lemmas, propositions, theorems, corollaries, and examples into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the compiled results of Lages, Lopes, and Vojtěchovský (`arXiv:2104.10199`, `main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms or conditional hypotheses:

1. **Background & Right-Distributive Convention (Section 2)**: Mathlib's `Quandle` class uses left self-distributivity $x \triangleright (y \triangleright z) = (x \triangleright y) \triangleright (x \triangleright z)$, whereas the paper uses right self-distributivity $(i * j) * k = (i * k) * (j * k)$. We provide the exact two-way correspondence `ofRightOp` / `rightOp` ($i * j = j \triangleright i$), so the paper's right translations $R_i(j) = j * i$ match `Rack.act' i` and left translations $L_i(j) = i * j$ match `leftTrans i`, and prove Lemmas 2.3–2.6 (`aut_conj_rightTrans`, `all_act'_same_cycleStructure_of_isConnected`, `isConnected_of_isLatin`, `existsUnique_fixedPt_of_isLatin`) together with the $6$-element connected non-latin quandle $Q_{6,2}$ (Example 2.2, Table 2.1).
2. **Cycle Refinement & Latinity Criterion (Section 3)**: We prove the cycle-shift formula (``), period-LCM divisibility under magma automorphisms (``), Proposition 3.3 (``) showing that whenever $R_{i_0}$ has distinct cycle lengths and every $R_i$ has a unique fixed point, $L_{i_0}$ is a permutation whose cycles refine those of $R_{i_0}$, Theorem 3.4 (``) in `fullCycleType`, `Rack.profile`, and `[Finite X]`-only minimal-period forms, and Corollary 3.5 (``).
3. **Examples, Sharpness Remarks & Section 4 Observations**: We construct $Q_{9,4}$ (order $9$, profile $(1, 2, 6)$, isomorphic to an Alexander quandle over $\mathbb{Z}/9\mathbb{Z}$), prove it is Latin via Theorem 3.4 / Corollary 3.5, verify the cyclic-type criterion (`isLatin_of_cyclic_type`, witnessed on `Dihedral 3`), prove Remark 3.8(i) (strict cycle refinement on $Q_{9,4}$) and Remark 3.8(ii) (`RemarkTwoQuandle`, showing uniqueness of fixed points for all $R_i$ cannot be dropped), and formalize Section 4's repeat-profile Latin witness (`Dihedral 5`) and regular-cycle verifications on $Q_{6,2}$ and $Q_{9,4}$.

The open research questions in Section 4 (``) are exploratory questions rather than theorem statements (Hayashi's conjecture is recorded as the `Prop` definition `Quandle.HayashiConjecture` in `PaperLib.Algebra.Quandle.CycleStructure`), and the Appendix (`` and ``) tabulates empirical GAP/RIG small-quandle classifications of orders up to $47$ rather than proved results.

## Module Structure & Source Correspondence

| Module | Source Location (`main.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2104_10199.Defs` | §2 (``, Lemmas ``–``, tables) | `ofRightOp`, `rightOp`, `leftTrans`, `rightMulGroup`, `aut_conj_rightTrans`, `all_act'_same_cycleStructure_of_isConnected`, `isConnected_of_isLatin`, `existsUnique_fixedPt_of_isLatin`, `Q62`, `Q94`, `RemarkTwoQuandle` |
| `Papers.arxiv_2104_10199.CycleRefinement` | §3 (``, ``, ``, ``, ``) | `zpow_sub_of_consecutive_cycle`, `zpow_sub_of_cycle_enum`, `magma_aut_minimalPeriod_dvd_lcm`, `magma_aut_permOrbit_card_dvd_lcm`, `bijective_leftTrans_of_nodup_of_forall_unique_fixedPt`, `orbitsFinset_leftTrans_subset_act'`, `leftTrans_perm_and_cycle_subset`, `isLatin_of_forall_nodup_fullCycleType`, `isLatin_of_profile_nodup`, `isLatin_of_finite_of_distinct_periods`, `isLatin_of_isConnected_of_nodup_connectedProfile` |
| `Papers.arxiv_2104_10199.Examples` | §2 (``), §3 (``, cyclic type, Remark (i)–(ii)), §4 (``) | `Q62.not_isLatin`, `Q94.isConnected`, `Q94.connectedProfile_eq`, `Q94.isLatin`, `Q94.remark_i_strict_refinement`, `isLatin_of_cyclic_type`, `dihedral_three_cyclic_type_witness`, `remarkTwoQuandle_not_bijective_leftTrans_zero`, `dihedral_five_latin_with_repeat_profile`, `hayashi_holds_on_Q62_and_Q94` |
| `Papers.arxiv_2104_10199` | Paper umbrella re-exporting all modules | Re-exports `Defs`, `CycleRefinement`, and `Examples` |
