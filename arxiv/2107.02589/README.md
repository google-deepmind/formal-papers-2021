# Connections Between Two Classes of Generalized Fibonacci Numbers Squared and Permanents of (0,1) Toeplitz Matrices (`arXiv:2107.02589`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1) Toeplitz matrices*
- **Author(s)**: Michael A. Allen, Kenneth Edwards
- **Copyright**: Copyright © 2021 Michael A. Allen, Kenneth Edwards (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02589v1 (`arXiv:2107.02589v1`); DOI: https://doi.org/10.1080/03081087.2022.2107979; Linear and Multilinear Algebra, vol. 72 (2024), no.13, pp.2091-2103
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes Sections 1–5 of Allen and Edwards (`arXiv:2107.02589v1`, compiled source `GenFibSqr_04.tex`), comprising every definition, construction, lemma, proposition, theorem, corollary, convolution identity, and specialization (`m = 0` Fibonacci reductions and `m = 1` Narayana's cows / Padovan identities).

- **Formalization Notes**: The sharp `1 ≤ n` (equivalently `l > 1`) boundary guard for Lemma 3.2 is documented and verified in [`Papers/arxiv_2107_02589/HalfSquareCombs.lean`](Papers/arxiv_2107_02589/HalfSquareCombs.lean), and the minor discrepancy in the displayed Section 4 OEIS A080013 remark (`GenFibSqr_04.tex:688`, missing a factor of `2` and the `n = 0` boundary for `(1, 4)`-combs) is formally disproved and sharply repaired in [`Papers/arxiv_2107_02589/AdjacentIdentities.lean`](Papers/arxiv_2107_02589/AdjacentIdentities.lean); all downstream theorems and identities carry the exact factor of `2` and are proved in full. See [Formalization Notes](#formalization-notes).
- **Namespace**: All declarations across [`Papers/arxiv_2107_02589.lean`](Papers/arxiv_2107_02589/) and `Papers/arxiv_2107_02589/*.lean` live strictly inside `namespace Papers.arxiv_2107_02589`.

## Canonical Shared Carriers

The formalization builds directly on canonical `Mathlib` and `PaperLib` carriers:
- `Matrix.permanent` (`Mathlib.LinearAlgebra.Matrix.Permanent`)
- `Matrix.IsToeplitz`, `Matrix.toeplitz`, `Matrix.isToeplitz_toeplitz`, `Matrix.nonzeroDiagSet` (`PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals`)
- `Finpartition`, `Finpartition.ofExistsUnique` (`Mathlib.Order.Partition.Finpartition`)
- `Finpartition.boardTilingCount` (`PaperLib.Combinatorics.BoardTiling.Counting`)
- `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`)

## Module Map & Source Correspondence

| Module | Source Coverage (`GenFibSqr_04.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2107_02589/ToeplitzPermanent.lean`](Papers/arxiv_2107_02589/ToeplitzPermanent.lean) | Sec. 1: strongly restricted permutations `P_n^W`, `(0,1)` Toeplitz permanent, negation symmetry, Theorem 1.1, `(1/2, g)`-fence bijection | `IsRestrictedBy`, `restrictedPermCount`, `toeplitzIndicator`, `permanent_toeplitzIndicator_eq_restrictedPermCount`, `restrictedPermCount_neg_eq`, `restrictedPermCount_recurrence_neg_one_of_strictMono`, `IsWFenceTiling`, `wFenceTilingsEquivRestrictedPerms` |
| [`Papers/arxiv_2107_02589/RestrictedPermRecurrences.lean`](Papers/arxiv_2107_02589/RestrictedPermRecurrences.lean) | Sec. 1, 3–5 specializations for `W ∈ {{-2,-1,0}, {-2,-1,1}, {-2,0,1}, {-2,-1,2}}` (OEIS A080013) | `restrictedPermCount_neg_two_neg_one_zero`, `restrictedPermCount_neg_two_neg_one_one_recurrence`, `restrictedPermCount_neg_two_zero_one_recurrence`, `restrictedPermCount_neg_two_neg_one_two_recurrence` |
| [`Papers/arxiv_2107_02589/CombTiling.lean`](Papers/arxiv_2107_02589/CombTiling.lean) | Sec. 2: generalized Fibonacci sequences `s_n^{(p,q)}`, `(w, g; m)`-combs, Theorem 2.1, Corollary 2.2 | `genFibSeq`, `genFibPair`, `combCells`, `ColoredCombTiling`, `combTilingSplitEquiv`, `card_coloredCombTilings_mul_add`, `card_coloredCombTilings_mul` |
| [`Papers/arxiv_2107_02589/CombMetatiles.lean`](Papers/arxiv_2107_02589/CombMetatiles.lean) | Sec. 2: half-cell `(m_1, m_2)`-comb tilings, mixed metatiles `μ_l^{(m_1, m_2)}`, Lemma 2.3 | `IsTwoCombTiling`, `IsSplittableAt`, `IsCombMetatile`, `IsMixedCombMetatile`, `mixedCombMetatileCount`, `slotSwapPartition`, `even_mixedCombMetatileCount` |
| [`Papers/arxiv_2107_02589/CombDecomposition.lean`](Papers/arxiv_2107_02589/CombDecomposition.lean) | Sec. 2–4: bicomb classification and last-metatile decomposition of `(s_n^{(m_1, m_2)})^2` | `bicombPartition`, `isCombMetatile_nonmixed_iff`, `card_combMetatiles_eq`, `twoCombTilingLastMetatileEquiv`, `genFibPair_sq_eq_sum_combMetatiles` |
| [`Papers/arxiv_2107_02589/HalfSquareWalks.lean`](Papers/arxiv_2107_02589/HalfSquareWalks.lean) | Sec. 3: Lemma 3.1, interior tiles, digraph walks (Fig. 2) | `combSymbolicWord`, `mixedCombMetatile_pair_starts_and_ends_with_halfSquare`, `IsValidSection3Walk`, `headZeroCombEquivWalk` |
| [`Papers/arxiv_2107_02589/HalfSquareCombs.lean`](Papers/arxiv_2107_02589/HalfSquareCombs.lean) | Sec. 3: fence digraph (Fig. 3), Lemma 3.2, Theorem 3.3 | `headZeroMixedMetatilesEquivWFenceTilings`, `boolProdWFenceTilingsEquivMixedCombMetatiles`, `mixedCombMetatileCount_one_add_two` |
| [`Papers/arxiv_2107_02589/HalfSquareIdentities.lean`](Papers/arxiv_2107_02589/HalfSquareIdentities.lean) | Sec. 3: Identities 3.4–3.7, `m = 0` Fibonacci reductions | `genFibPair_one_add_two_sq_eq`, `genFibPair_one_add_two_add_sq_eq`, `genFibPair_one_add_two_mul_add_sq_eq_int`, `genFibPair_one_add_two_sq_eq_self_add`, `genFibPair_one_two_eq_fib`, `fib_succ_sq_eq` |
| [`Papers/arxiv_2107_02589/AdjacentCombs.lean`](Papers/arxiv_2107_02589/AdjacentCombs.lean) | Sec. 4: Lemma 4.1, lower-vanishing part of Corollary 4.2 | `symbolicCombWord`, `mixedCombMetatile_succ_add_two_start_end`, `mixedCombMetatileCount_succ_add_two_eq_zero_of_lt` |
| [`Papers/arxiv_2107_02589/AdjacentWalks.lean`](Papers/arxiv_2107_02589/AdjacentWalks.lean) | Sec. 4: interior-comb digraph automaton (Fig. 4) and comb-to-walk bijection | `IsValidSection4WalkFrom`, `IsValidSection4Walk`, `mixedCombMetatileToWalkEquiv` |
| [`Papers/arxiv_2107_02589/AdjacentFences.lean`](Papers/arxiv_2107_02589/AdjacentFences.lean) | Sec. 4: `CcCc`/`cC^2c` classification (Corollary 4.2), fence digraph (Fig. 5), Lemma 4.3, Theorem 4.4 | `mixedCombMetatile_succ_add_two_min_length_classification`, `mixedCombMetatileCount_succ_add_two_min`, `ccHeadedMixedMetatilesEquivWFenceTilings4`, `mixedCombMetatileCount_succ_add_two` |
| [`Papers/arxiv_2107_02589/AdjacentIdentities.lean`](Papers/arxiv_2107_02589/AdjacentIdentities.lean) | Sec. 4: Identities 4.5–4.6, OEIS A080013 note disproof and sharp repair | `genFibPair_succ_add_two_sq_eq`, `genFibPair_succ_add_two_sq_eq_self_add`, `oeis_a080013_note_disproof_one_four`, `oeis_a080013_note_disproof_three_four`, `mixedCombMetatileCount_one_four_succ`, `mixedCombMetatileCount_three_four_add_seven` |
| [`Papers/arxiv_2107_02589/NarayanaPadovan.lean`](Papers/arxiv_2107_02589/NarayanaPadovan.lean) | Sec. 5: `c_n`, `p_n`, restricted permutation links, Identities 5.1–5.6 | `narayanaCows`, `padovanSeq`, `restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq`, `restrictedPermCount_neg_two_zero_one_eq_narayanaCows`, `narayanaCows_sq_eq`, `padovanSeq_sq_eq`, `narayanaCows_add_three_sq_sub_one_eq`, `narayanaCows_three_mul_add_sq_eq`, `narayanaCows_sq_eq_self_add`, `padovanSeq_sq_eq_self_add` |
| [`Papers/arxiv_2107_02589.lean`](Papers/arxiv_2107_02589/) | Umbrella export module | Re-exports all 13 modules above |

## Verification

On the finalized Lean 4 (`v4.36.0`) modules:
```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2107_02589
lake exe axioms --module Papers.arxiv_2107_02589
```
All declarations pass with zero `sorry`s, zero linter warnings, full `module`-system compliance, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Michael A. Allen and Kenneth Edwards, *"Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1) Toeplitz matrices"*, `arXiv:2107.02589v1` (DOI `10.1080/03081087.2022.2107979`, *Linear and Multilinear Algebra* 72(13), 2024, pp. 2091–2103), compiled source `GenFibSqr_04.tex`.

### 1. Sharp `1 ≤ n` Boundary Guard in Lemma 3.2

- **Source passage (Section 3, Lemma 3.2, `arXiv:2107.02589v1`)**: Lemma 3.2 states a bijection between pairs of configurations of interior tiles of total length $n$ when tiling with half-squares and $(\frac{1}{2}, \frac{1}{2}; m+2)$-combs and the ways to tile an $n$-board using $F$, $\bar{f}$, and $\bar{S}$, without explicitly stating the lower bound $n \ge 1$.
- **Boundary behavior**: At $n = 0$ (corresponding to a complete metatile of length $l = n + 1 = 1$), there are $0$ mixed $(1, m+2)$-comb metatiles of length $1$ (the sole length-$1$ metatile is the non-mixed $h^2$), whereas there is $1$ empty $\{-2, -1, m\}$-fence tiling of a $0$-board ($P_0^{\{-2,-1,m\}} = 1$).
- **Formalization (in [`Papers/arxiv_2107_02589/HalfSquareCombs.lean`](Papers/arxiv_2107_02589/HalfSquareCombs.lean))**: Both `Papers.arxiv_2107_02589.headZeroMixedMetatilesEquivWFenceTilings` and `Papers.arxiv_2107_02589.boolProdWFenceTilingsEquivMixedCombMetatiles` carry the sharp boundary guard `hn : 1 ≤ n` (equivalently `l > 1`), matching the explicit $l > 1$ hypothesis of Theorem 3.3 (`Papers.arxiv_2107_02589.mixedCombMetatileCount_one_add_two`). Sharpness at $l = 1$ ($n = 0$) is formally verified in `Papers.arxiv_2107_02589.mixedCombMetatileCount_one_add_two_of_one` and `Papers.arxiv_2107_02589.halfSquareCombs_sharpness`.

### 2. Missing Factor of `2` and `n = 0` Boundary in the Section 4 OEIS A080013 Note (`GenFibSqr_04.tex:688`)

- **Source passage (`GenFibSqr_04.tex:688`, `arXiv:2107.02589v1`)**: Immediately after Theorem 4.4, the displayed note states:
  $$\mu_{n+1}^{(1,4)} = \mu_{n+7}^{(3,4)} = P_n^{\{-2,-1,2\}}$$
  (and correctly notes that $P_n^{\{-2,-1,2\}}$ is OEIS A080013, satisfying the recurrence $P_n = P_{n-2} + P_{n-3} + P_{n-4} - P_{n-6} + \delta_{n,0} - \delta_{n,2}$ with $P_{n<0}=0$).
- **Discrepancy**:
  1. **Missing factor of `2`**: By Theorem 3.3 ($m=2$, $l = n+1 > 1$) and Theorem 4.4 ($m=2$, $l = n+7 \ge 7$), together with negation symmetry $P_n^{\{-2,1,2\}} = P_n^{\{-2,-1,2\}}$ (`restrictedPermCount_neg_eq`), the mixed-metatile counts are $2 P_n^{\{-2,-1,2\}}$ rather than $P_n^{\{-2,-1,2\}}$. At $n = 3$, for instance, $\mu_4^{(1,4)} = 2$ and $\mu_{10}^{(3,4)} = 2$, whereas $P_3^{\{-2,-1,2\}} = 1$.
  2. **`n = 0` boundary for `(1, 4)`-combs**: At $n = 0$, $l = n+1 = 1$ fails the hypothesis $l > 1$ of Theorem 3.3; there are no mixed $(1,4)$-metatiles of length $1$, so $\mu_1^{(1,4)} = 0 \ne 1 = P_0^{\{-2,-1,2\}}$ (and $\ne 2 = 2 P_0^{\{-2,-1,2\}}$), whereas $\mu_7^{(3,4)} = 2 = 2 P_0^{\{-2,-1,2\}}$.
- **Formalized Disproofs (in [`Papers/arxiv_2107_02589/AdjacentIdentities.lean`](Papers/arxiv_2107_02589/AdjacentIdentities.lean), under standard Lean axioms)**:
  - `Papers.arxiv_2107_02589.oeis_a080013_note_disproof_one_four`: refutes $\forall n,\ \mu_{n+1}^{(1,4)} = P_n^{\{-2,-1,2\}}$.
  - `Papers.arxiv_2107_02589.oeis_a080013_note_disproof_three_four`: refutes $\forall n,\ \mu_{n+7}^{(3,4)} = P_n^{\{-2,-1,2\}}$.
  - `Papers.arxiv_2107_02589.oeis_a080013_note_disproof_one_four_zero`: proves $\mu_1^{(1,4)} = 0$ while $P_0^{\{-2,-1,2\}} = 1$.
  - `Papers.arxiv_2107_02589.oeis_a080013_note_disproof_at_three`: proves $\mu_4^{(1,4)} = 2$, $\mu_{10}^{(3,4)} = 2$, and $P_3^{\{-2,-1,2\}} = 1$.
- **Sharp Repairs (in [`Papers/arxiv_2107_02589/AdjacentIdentities.lean`](Papers/arxiv_2107_02589/AdjacentIdentities.lean))**:
  - `Papers.arxiv_2107_02589.mixedCombMetatileCount_one_four_one`: $\mu_1^{(1,4)} = 0$.
  - `Papers.arxiv_2107_02589.mixedCombMetatileCount_one_four_succ`: $\mu_{n+1}^{(1,4)} = 2 P_n^{\{-2,-1,2\}}$ for all $n \ge 1$.
  - `Papers.arxiv_2107_02589.mixedCombMetatileCount_three_four_add_seven`: $\mu_{n+7}^{(3,4)} = 2 P_n^{\{-2,-1,2\}}$ for all $n \ge 0$.
  - The OEIS A080013 linear recurrence for $P_n^{\{-2,-1,2\}}$ itself is formally verified in `Papers.arxiv_2107_02589.restrictedPermCount_neg_two_neg_one_two_recurrence` ([`Papers/arxiv_2107_02589/RestrictedPermRecurrences.lean`](Papers/arxiv_2107_02589/RestrictedPermRecurrences.lean)).
- **Downstream impact**: None. Theorem 3.3, Theorem 4.4, and Identities 4.5–4.6 already carry the exact factor of `2` and are proved in full without modification.

### 3. Typographical Note in the Proof of Theorem 4.4 (`GenFibSqr_04.tex:680–682`)

- **Source passage (`GenFibSqr_04.tex:680–682`, `arXiv:2107.02589v1`)**: Inside the proof of Theorem 4.4, two symbols from Section 3 appear momentarily by copy-paste (`P_{l-2m-3}^{\{-2,-1,m\}}` and `\bar{S}` instead of `P_{l-2m-3}^{\{-2,m-1,m\}}` and `f`), before line 684 restores `P_{l-2m-3}^{\{-2,m-1,m\}}`.
- **Formalization status**: Theorem 4.4 itself (`GenFibSqr_04.tex:674`) is exact as stated for all $m \ge 0$ and $l \ge 2m+3$ and is proved in `Papers.arxiv_2107_02589.mixedCombMetatileCount_succ_add_two` ([`Papers/arxiv_2107_02589/AdjacentFences.lean`](Papers/arxiv_2107_02589/AdjacentFences.lean)). Identities 4.5–4.6 require $m \ge 1$ (proved in [`Papers/arxiv_2107_02589/AdjacentIdentities.lean`](Papers/arxiv_2107_02589/AdjacentIdentities.lean), with $m = 0$ sharpness verified in `adjacentIdentities_sharpness`).
