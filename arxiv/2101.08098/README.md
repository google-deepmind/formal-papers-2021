# Noncommutative Henselizations (`arXiv:2101.08098v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Masood Aryapoor, *Noncommutative Henselizations* (`arXiv:2101.08098v1`, `Noncommutative_Henselization_Masood_Arxiv.tex`), proving all definitions, lemmas, propositions, and theorems in Sections 2 and 3 under standard Lean axioms.

## Source & Attribution

- **Title**: *Noncommutative Henselizations*
- **Author(s)**: Masood Aryapoor
- **Copyright**: Copyright © 2021 Masood Aryapoor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08098 (`arXiv:2101.08098v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2101_08098.lean`](Papers/arxiv_2101_08098/) (`Papers.arxiv_2101_08098`, all declarations isolated inside `namespace Papers.arxiv_2101_08098`).
- Shared library carriers and constructions used:
  - `PaperLib.RingTheory.Localization.UniversalLocalization.FreeExtension` (`PaperLib.Ring.FreeExtension`: universal free noncommutative ring extension $A\langle X \rangle$);
  - `PaperLib.RingTheory.Localization.UniversalLocalization.Inverting` (`PaperLib.Ring.Inverting`: Cohn universal $S$-inverting ring $A_S$);
  - `PaperLib.RingTheory.Localization.UniversalLocalization.LocalFactorization` (`PaperLib.Ring.LocalFactorization`: Aryapoor–Cohn iterated localizing factorization $A_\phi = \varinjlim_n A_n$ formalizing Subsection 2.6, Proposition 2.6);
  - `TauCeti.RingTheory.Jacobson.Basic` and `TauCeti.RingTheory.Jacobson.MulOpposite` (noncommutative Jacobson radical characterizations and opposite-ring invariance).

| Module | Source section (`Noncommutative_Henselization_Masood_Arxiv.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Pairs.lean`](Papers/arxiv_2101_08098/Pairs.lean) | Subsections 2.1, 2.5, 2.7, 2.8, 3.1 (Lemmas 2.1, 2.4, 2.5) | `IsPairHom`, `IsPairHom.quotientMap_injective`, `isPairHom_of_comp_eq` (Lemma 2.1), `nonunitsTwoSidedIdeal`, `IsLocalPair`, `isLocalHom_of_comp_hom` (Lemma 2.4), `isLocalPair_comap_of_isLocalHom` (Lemma 2.5), `PairFiltration`, `PairFiltration.IsCommutative`, `commutatorIdeal`, `commutatorFiltration`, `map_commutatorIdeal_le`, `IsPerfectPair`, `PerfectQuotRing`, `perfectQuotIdeal`, `existsUnique_perfectQuotLift` (reflector $\digamma$) |
| [`OppositePolynomials.lean`](Papers/arxiv_2101_08098/OppositePolynomials.lean) | Subsections 2.2, 2.12 | `mulOppositeRingEquiv`, `quotientMulOppositeRingEquiv`, `MemCoeffs`, `map_quotient_mk_eq_zero_iff`, `memCoeffs_commutator_of_memCoeffs` |
| [`CoprimePolynomials.lean`](Papers/arxiv_2101_08098/CoprimePolynomials.lean) | Subsections 2.2, 2.3, 2.4 (Lemmas 2.2, 2.3) | `IsLeftCoprime`, `IsRightCoprime`, `isLeftCoprime_iff_exists`, `isRightCoprime_iff_exists`, `exists_eq_mul_add_of_monic_of_mem_rightIdeal` (Lemma 2.2), `isLeftCoprime_iff_map_quotient`, `isRightCoprime_iff_map_quotient` (Lemma 2.3) |
| [`HenselianPairs.lean`](Papers/arxiv_2101_08098/HenselianPairs.lean) | Subsections 2.9, 2.10, 2.11, 3.2 (Proposition 3.1) | `PairFiltration.IsSeparated`, `PairFiltration.IsComplete`, `IsLeftUFP`, `IsRightUFP`, `IsUFP`, `IsJacobsonPair`, `IsLeftHenselianPair`, `IsRightHenselianPair`, `IsHenselianPair`, `isLeftHenselianPair_iff_isRightHenselianPair_of_commQuot`, `IsPerfectPair.isLeftUFP_of_isJacobsonPair`, `IsPerfectPair.isUFP_of_isJacobsonPair` (Proposition 3.1) |
| [`CompleteFiltrations.lean`](Papers/arxiv_2101_08098/CompleteFiltrations.lean) | Subsection 2.12 (Theorem 2.7) | `PairFiltration.isLeftHenselianPair` (Theorem 2.7), `PairFiltration.isRightHenselianPair` |
| [`SimpleExtension.lean`](Papers/arxiv_2101_08098/SimpleExtension.lean) | Subsection 3.3 (Proposition 3.2) | `SimpleLFExtensionRing`, `simpleLFExtensionIdeal`, `simpleLFExtensionHom`, `isPerfectPair_simpleLFExtension`, `isJacobsonPair_simpleLFExtension`, `simpleLFExtensionLift`, `existsUnique_simpleLFExtensionLift` (Proposition 3.2), `isLocalPair_simpleLFExtension` |
| [`LFExtensions.lean`](Papers/arxiv_2101_08098/LFExtensions.lean) | Subsection 3.4 (Lemma 3.3) | `LFExtensionChain`, `LFExtension`, `instPreorderLFExtension`, `LFExtension.hom_unique` (Lemma 3.3(i)), `LFExtension.existsUnique_ringEquiv_of_le_of_le`, `LFExtension.directed` (Lemma 3.3(ii)), `instIsDirectedOrderLFExtension`, `LFExtension.existsUnique_liftToLeftHenselian` |
| [`LeftHenselization.lean`](Papers/arxiv_2101_08098/LeftHenselization.lean) | Subsection 3.5 (Theorem 3.4) | `LFColimitRing`, `lfColimitIdeal`, `LeftHenselizationRing`, `leftHenselizationIdeal`, `leftHenselizationHom`, `isLeftHenselianPair_leftHenselization`, `existsUnique_leftHenselizationLift` (Theorem 3.4), `existsUnique_ringEquiv_leftHenselization`, `RightHenselizationRing`, `rightHenselizationIdeal`, `rightHenselizationHom`, `existsUnique_rightHenselizationLift`, `existsUnique_ringEquiv_left_right_of_commQuot` |
| [`CommutativeAndLocal.lean`](Papers/arxiv_2101_08098/CommutativeAndLocal.lean) | Subsections 3.6, 3.7 (Propositions 3.5, 3.6) | `commutatorTwoSidedIdeal_leftHenselization_le`, `isCommutativeHenselization_quotient`, `existsUnique_ringEquiv_commutativeHenselization` (Proposition 3.5), `isLocalPair_leftHenselization`, `isLocalPair_rightHenselization` (Proposition 3.6) |

## Formalization Notes

- **Lemma 3.3 (Preorder vs. partial order on `LFext(A, I)`)**: In Subsection 3.4, the manuscript states that $\le$ defines a partial order on $LFext(A, I)$. Without passing to isomorphism classes of pairs over $(A, I)$, two distinct chains of simple LF-extensions can dominate each other without being definitionally equal, so literal antisymmetry holds only up to unique isomorphism. The formalization models `LFExtension A I` as a `Preorder` (`instPreorderLFExtension`) equipped with uniqueness of comparison morphisms (`LFExtension.hom_unique`, `LFExtension.existsUnique_hom_of_le`), canonical unique isomorphism under mutual domination (`LFExtension.existsUnique_ringEquiv_of_le_of_le`), and directedness (`LFExtension.directed`, `instIsDirectedOrderLFExtension`). This retains the full strength needed for the directed colimit construction in Theorem 3.4.
- **Lemma 2.2 (Explicit nontriviality hypothesis)**: In Subsection 2.3, the Euclidean division lemma is stated for monic polynomials of degree $n$, following the standard convention that rings are nontrivial ($1 \ne 0$). In the zero ring, $0$ is monic of degree $0$ and admits no polynomial of strictly smaller degree, so `exists_eq_mul_add_of_monic_of_mem_rightIdeal` and `exists_eq_mul_add_of_monic_of_mem_twoSidedIdeal` make `[Nontrivial A]` explicit.
- **Theorem 3.4 (Perfectness of the directed colimit)**: In Subsection 3.5, the proof of Theorem 3.4 forms the direct limit of $LFext(A, I)$ in the category of pairs. Because an infinite intersection of commutator ideals need not commute with a filtered colimit in general, `LeftHenselizationRing` applies the left-adjoint reflector $\digamma$ (`PerfectQuotRing`, `perfectQuotIdeal`) to the filtered colimit `(LFColimitRing, lfColimitIdeal)` to establish `IsPerfectPair` unconditionally while preserving the residue ring, Jacobson property, left Henselian property, and universal property in $\mathcal{P}_0$.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2101_08098
lake exe axioms --module Papers.arxiv_2101_08098
```
