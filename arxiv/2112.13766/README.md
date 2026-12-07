# Probabilistic Zeta Function of a Finite Lattice (`arXiv:2112.13766`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Besfort Shala, *"The Probabilistic Zeta Function of a Finite Lattice"*, Rocky Mountain J. Math. 54 (5), 1511–1526 (October 2024), `arXiv:2112.13766`.

## Source & Attribution

- **Title**: *The Probabilistic Zeta Function of a Finite Lattice*
- **Author(s)**: Besfort Shala
- **Copyright**: Copyright © 2021 Besfort Shala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13766 (`arXiv:2112.13766v6`); DOI: https://doi.org/10.1216/rmj.2024.54.1511; Rocky Mountain J. Math. 54 (5), 1511-1526, (October 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root module**: [`Papers/arxiv_2112_13766.lean`](Papers/arxiv_2112_13766/)
- **Namespace**: All declarations live in `Papers.arxiv_2112_13766`.
- **Open questions**: The paper's unresolved open questions (`CosetEmbeddingQuestion`, `CosetEmbeddingPi4TwoCosetQuestion`, `WeaklyNotStronglyAtomisticQuestion`, and `DivisiblePartitionWeaklyCosetLikeQuestion`) are formalized as explicit `Prop` definitions rather than axioms; the divisibility question `DivisiblePartitionDivisibilityQuestion d` is disproved for every `d ≥ 2` (`not_divisiblePartitionDivisibilityQuestion`).
- **Source discrepancies**: Three minor Case-1 discrepancies in the source preprint are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Prelims.lean`](Papers/arxiv_2112_13766/Prelims.lean) — **Section 2**: Algebraic vs. order-theoretic lattices (`AlgebraicLattice`, `AlgebraicLattice.toLattice`, `Lattice.toAlgebraicLattice`, `latticeOfPartialOrder`), the Prime Number Theorem and short-interval prime corollary (`primeCounting_tendsto_div_log`, `exists_prime_between_mul_one_add`), and Nagura's theorem (`nagura_exists_prime`).
- [`ProbabilisticZeta.lean`](Papers/arxiv_2112_13766/ProbabilisticZeta.lean) — **Sections 1 & 3**: Join-irreducible decomposition (`joinIrreds`, `joinIrredsBelow`, `sup_joinIrredsBelow`), probabilistic zeta function `probZeta` via Möbius inversion (`probGenUpTo_top_eq_probZeta`), atomistic equivalence (`isAtomistic_iff_forall_supIrred_iff_isAtom`), Hall's formula for finite groups (`groupProbGen_eq_groupProbZeta`), and Brown's coset-lattice identity (`isAtomistic_cosetLattice`, `probZeta_cosetLattice_succ`, `probGenUpTo_cosetLattice_succ`).
- [`ExamplesDivisibility.lean`](Papers/arxiv_2112_13766/ExamplesDivisibility.lean) — **Section 4.1**: The divisibility lattice `DivisorLattice n`, Boolean isomorphism (`divisorLatticeOrderIsoFinsetFin`), `mu_divisorLattice_top`, closed formulas Eq. (6) (`probZeta_divisorLattice`) and Eq. (7) (`probZeta_finset`), Stirling numbers of the second kind (`probGenUpTo_finset_eq_stirling`), and generalized Stirling tuple counts (`cardFactors_pow_mul_probZeta_divisorLattice`).
- [`ExamplesSubspacePartition.lean`](Papers/arxiv_2112_13766/ExamplesSubspacePartition.lean) — **Sections 4.2 & 4.3**: Subspace lattice `Submodule F (Fin n → F)` (Hall's Möbius formula `mu_submodule_top`, `probZeta_submodule`, and the `q → 1` limit `tendsto_subspaceProbZetaRatio_one`) and partition lattice `Finpartition (Finset.univ : Finset (Fin n))` (`mu_top_finpartition_paper`, `probZeta_finpartition`).
- [`CosetLike.lean`](Papers/arxiv_2112_13766/CosetLike.lean) — **Sections 5 & 5.1**: `StronglyCosetLike`, `WeaklyCosetLike`, Dirichlet-series uniqueness (`weaklyCosetLike_iff_forall_localSum_eq_zero`), coatom maximality criterion (`not_weaklyCosetLike_of_max_joinIrredsBelow`), Damm–Johnsen Diagram 1 and Diagram 2 minimal examples with `k`-atom extensions (`DammJohnsen1`, `DammJohnsen2`), explicit `P(Π_5, s)` (`probZeta_finpartition_five`), and complete classification of coset-like partition lattices (`stronglyCosetLike_finpartition_iff`, `weaklyCosetLike_finpartition_iff`).
- [`DivisiblePartition.lean`](Papers/arxiv_2112_13766/DivisiblePartition.lean) — **Section 5.2 (Lattice & Counting)**: The `d`-divisible partition lattice `DivisiblePartition d n`, atom and join-irreducible characterization (`isAtom_divisiblePartition_iff`, `supIrred_divisiblePartition_iff_isAtom`, `isAtomistic_divisiblePartition`), and closed join-irreducible counts (`card_joinIrredsBelow_divisiblePartition`, `card_joinIrreds_divisiblePartition`).
- [`DivisiblePartitionObstruction.lean`](Papers/arxiv_2112_13766/DivisiblePartitionObstruction.lean) — **Section 5.2 (Obstruction Theorems)**: Divisibility reduction (`stronglyCosetLike_divisiblePartition_iff_divisibilityCond`), central binomial non-divisibility (`not_choose_two_mul_dvd_four_mul`), `d = 2` classification (`stronglyCosetLike_divisiblePartition_two_iff`), general PNT obstruction (`exists_not_stronglyCosetLike_divisiblePartition`, `not_divisiblePartitionDivisibilityQuestion`), and the singleton-block coatom divisibility remark (`card_joinIrredsBelow_singletonBlock_dvd`).
- [`Products.lean`](Papers/arxiv_2112_13766/Products.lean) — **Section 6**: Multiplicativity of the poset Möbius function (`mu_prod_eq_mul`), lower reduced product `LowerReducedProd`, product formula `probZeta_lowerReducedProd` when `L` is atomistic, coprime group subgroup factorization (`groupSubgroupsFactor_of_coprime`), coset-lattice isomorphism (`cosetLattice_prod_orderIso`), and Brown's product laws (`groupProbZeta_prod_of_coprime`, `groupProbGen_prod_of_areCoprimeGroups`).
- [`CosetEmbedding.lean`](Papers/arxiv_2112_13766/CosetEmbedding.lean) — **Section 7 (Partition vs. Coset Embeddings)**: Explicit order isomorphisms for `Π_2` and `Π_3`, `|Π_4| = 15` (`card_finpartition_four`) vs. `|𝒞(G)| ∈ {13, 19}` for groups of order `6` (`card_cosetLattice_of_card_eq_six`), non-isomorphism `not_orderIso_finpartition_four_cosetLattice`, and `CosetEmbeddingQuestion`.
- [`GoodSublattices.lean`](Papers/arxiv_2112_13766/GoodSublattices.lean) — **Section 7 (Good Sublattices & `ZMod 6` Counterexample)**: Group action `cosetSMul` on `𝒞(G)`, the `H₆`-invariant `ZMod 6` counterexample (`sublatticeZMod6`, `not_weaklyCosetLike_sublatticeZMod6`), `IsGoodSublatticeWith`, `IsGoodSublattice`, `isGoodSublattice_top`, and the main theorem `IsGoodSublattice.stronglyCosetLike`.
- [`ZMod8Sublattice.lean`](Papers/arxiv_2112_13766/ZMod8Sublattice.lean) — **Section 7 (`ZMod 8` Counterexample & Witness)**: The `12`-element `3`-coset `ZMod 8` counterexample (`sublatticeZMod8`, `sublatticeZMod8_supIrred_subset`, `not_stronglyCosetLike_sublatticeZMod8`, `not_weaklyCosetLike_sublatticeZMod8`) and the proper `2`-coset good sublattice witness `goodSublatticeZMod8_twoCoset`.
- [`SingleCosetSublattice.lean`](Papers/arxiv_2112_13766/SingleCosetSublattice.lean) — **Section 7 (Single-Coset Isomorphism & Open Questions)**: Single-coset isomorphism `goodSublattice_singleCoset_orderIso`, proper single-coset witness `goodSublatticeZMod6_oneCoset`, impossibility for `Π_4` (`not_orderIso_finpartition_four_goodSublattice_singleCoset`), and open questions `CosetEmbeddingPi4TwoCosetQuestion`, `WeaklyNotStronglyAtomisticQuestion`, `DivisiblePartitionWeaklyCosetLikeQuestion`, and `divisiblePartitionWeaklyCosetLikeQuestion_def`.

## Formalization Notes

Source: Besfort Shala, *"The Probabilistic Zeta Function of a Finite Lattice"*, Rocky Mountain J. Math. 54 (5), 1511–1526 (October 2024), `arXiv:2112.13766` (CC BY 4.0).

This formalization resolves three minor source discrepancies (all Case-1 repairs where the paper's main statements hold under the sharpened conditions proved below):

1. **Diagram 1 join-irreducible ratio (`paper.tex:222`, `arXiv:2112.13766`)**
   - **Source text**: States that the 10-element Damm–Johnsen lattice (Diagram 1) has `[J : J_3] = 8/3`.
   - **Correction**: With vertices numbered as in Diagram 1 (`paper.tex:214–220`), `|J| = 8` (`{1, 2, 3, 4, 5, 6, 7, 8}`), while vertex `3` lies above `{2, 3}` (`|J_3| = 2`, so `[J : J_3] = 4`) and vertex `4` lies above `{2, 3, 4}` (`|J_4| = 3`, so `[J : J_4] = 8/3`).
   - **Formalization**: `Papers.arxiv_2112_13766.indexJoinIrreds_dammJohnsen1_zero_v3` proves `indexJoinIrreds (DammJohnsen1 0) (.base .v3) = 4`, `Papers.arxiv_2112_13766.indexJoinIrreds_dammJohnsen1_zero_v4` proves `indexJoinIrreds (DammJohnsen1 0) (.base .v4) = 8 / 3`, and `Papers.arxiv_2112_13766.not_stronglyCosetLike_dammJohnsen1_zero` establishes the failure of strong coset-likeness on `DammJohnsen1 0`.

2. **Divisibility condition for `k`-atom Damm–Johnsen families (`paper.tex:222, 234`, `arXiv:2112.13766`)**
   - **Source text**: Claims that adjoining `k` new atoms to Diagram 1 or Diagram 2 produces a weakly coset-like lattice that is not strongly coset-like whenever `k ≢ 1 (mod 3)`, yielding examples on every vertex count `> 10`.
   - **Correction**: In Diagram 1, vertex `8` has `|J_8| = 4` and Möbius value `-1` (and in Diagram 2, vertices `5, 6, 7` each have `|J_v| = 4` with Möbius sum `-3`), contributing a nonzero multiple of `((8 + k)/4)^{-s}` to `P(L, s)`. Consequently, adjoining `k` atoms preserves weak coset-likeness if and only if `4 ∣ k`. Weak-but-not-strongly coset-like extensions are therefore characterized by `4 ∣ k ∧ k % 3 ≠ 1`, which still covers every residue class modulo `3` (e.g., `k = 12m`, `k = 12m + 8` on Diagram 1, and `k = 12m` on Diagram 2).
   - **Formalization**:
     - Counterexamples at `k = 2` (`k % 3 ≠ 1` yet not weakly coset-like): `Papers.arxiv_2112_13766.not_weaklyCosetLike_dammJohnsen1_two` and `Papers.arxiv_2112_13766.not_weaklyCosetLike_dammJohnsen2_two`.
     - Exact characterizations: `Papers.arxiv_2112_13766.weaklyCosetLike_dammJohnsen1_iff`, `Papers.arxiv_2112_13766.weakly_and_not_strongly_dammJohnsen1_iff`, `Papers.arxiv_2112_13766.weaklyCosetLike_dammJohnsen2_iff`, and `Papers.arxiv_2112_13766.weakly_and_not_strongly_dammJohnsen2_iff`.
     - Residue-class realization modulo `3`: `Papers.arxiv_2112_13766.dammJohnsen_weakly_not_strongly_mod_three`.

3. **Sharp threshold `N = 6` for `d = 2` in Theorem  (`paper.tex:312`, `arXiv:2112.13766`)**
   - **Source text**: In the proof of Theorem , writes `"For d = 2, we may take N = 4 (this is the content of the previous proposition)."`
   - **Correction**: The cited preceding Proposition (`paper.tex:295–297`) states that `Π_{2n}^2` is strongly coset-like if and only if `n < 4` or `n = 5`; in particular, `Π_{10}^2` (`n = 5`) is strongly coset-like, so the sharp threshold `N` such that `Π_{2n}^2` fails strong coset-likeness for all `n ≥ N` is `N = 6`, not `N = 4`.
   - **Formalization**: `Papers.arxiv_2112_13766.stronglyCosetLike_divisiblePartition_two_iff` proves the complete `n < 4 ∨ n = 5` classification, `Papers.arxiv_2112_13766.stronglyCosetLike_divisiblePartition_two_five` witnesses the `n = 5` counterexample to `N = 4`, and `Papers.arxiv_2112_13766.exists_not_stronglyCosetLike_divisiblePartition` establishes Theorem  with `N = 6` in the `d = 2` branch.
