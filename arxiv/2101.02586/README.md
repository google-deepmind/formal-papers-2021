# Formalization of `arxiv-2101.02586`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, **standard Lean axioms** Lean 4 formalization of:

> Vsevolod F. Lev, János Nagy, and Péter Pál Pach, *Sum-full sets are not zero-sum-free*,
> [`arXiv:2101.02586v2`](https://arxiv.org/abs/2101.02586) (2021).

## Source & Attribution

- **Title**: *Sum-full sets are not zero-sum-free*
- **Author(s)**: Vsevolod F. Lev, Janos Nagy, Peter Pal Pach
- **Copyright**: Copyright © 2021 Vsevolod F. Lev, Janos Nagy, Peter Pal Pach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02586 (`arXiv:2101.02586v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Exported via `'Papers.arxiv_2101_02586'` ([`Papers/arxiv_2101_02586.lean`](Papers/arxiv_2101_02586/)); all declarations live strictly inside `namespace Papers.arxiv_2101_02586`:

- [`Defs.lean`](Papers/arxiv_2101_02586/Defs.lean): `IsMulFull` / `IsSumFull`, `IsOneProdFree` / `IsZeroSumFree`,
  `MultisetIsMulFull` / `MultisetIsSumFull`, `multisetIsMulFull_dedup_iff` /
  `multisetIsSumFull_dedup_iff`, `isMulFull_coe_toFinset_iff` / `isSumFull_coe_toFinset_iff`,
  canonical bridges from `Multiset.IsZeroSumFree` and `Multiset.IsProdOneFree`,
  `IsRowSumOneDiagGeNegOne` ($\mathcal{M}_n$), and complete `@[simp]` / `@[grind =]` / `_def` /
  `_iff` APIs.
- [`MatrixLemma.lean`](Papers/arxiv_2101_02586/MatrixLemma.lean): Matrix Lemma (`` with sharp `0 < n`),
  `Fin 0` counterexample (`not_exists_zeroOne_mulVec_transpose_fin_zero`), row-subset equivalence
  (`exists_zeroOne_mulVec_transpose_iff`), sharp positive-order theorems
  (`IsRowSumOneDiagGeNegOne.exists_nonempty_finset_sum_zeroOne`,
  `IsRowSumOneDiagGeNegOne.exists_zeroOne_mulVec_transpose`), and explicit `4 × 4` Case 4 witness
  (`isRowSumOneDiagGeNegOne_case4_witness`).
- [`MainTheorem.lean`](Papers/arxiv_2101_02586/MainTheorem.lean): Theorem 1 (`` — set, `Finset`, and
  multiplicative forms: `exists_nonempty_zeroSum_subset_of_isSumFull`,
  `not_isZeroSumFree_of_isSumFull`, `finset_not_isZeroSumFree_of_isSumFull`,
  `not_isOneProdFree_of_isMulFull`, `exists_nonempty_oneProd_subset_of_isMulFull`), direct
  elementary-abelian `2`-group proof valid even for infinite sets
  (`not_isZeroSumFree_of_isSumFull_elemAbelianTwo`,
  `not_isZeroSumFree_of_isSumFull_zmod_two`), finite sequence and multiset generalizations
  (`not_isZeroSumFree_of_isSumFull_range`, `not_isOneProdFree_of_isMulFull_range`,
  `multiset_not_isZeroSumFree_of_isSumFull`, `multiset_not_isOneProdFree_of_isMulFull`), and
  non-vacuity witnesses (`isSumFull_zmod_five_witness`, `isSumFull_finsupp_zmod_two_witness`,
  `seq_isSumFull_not_isZeroSumFree_repeat_witness`,
  `multiset_isSumFull_not_isZeroSumFree_repeat_witness`).
- [`CharThree.lean`](Papers/arxiv_2101_02586/CharThree.lean): Independent Section 3 (``) development
  (never importing `MatrixLemma` or `MainTheorem`): chain lemma (``,
  `exists_add_eq_add_ne_pair_of_isSumFull`), Sidon complement corollary (``,
  `addSubgroupClosure_diff_eq_top_of_isAddSidon`), Olson's vector-space lemma (``,
  `card_le_prime_sub_one_mul_finrank_of_isZeroSumFree`,
  `card_le_prime_sub_one_mul_finrank_zmod_of_isZeroSumFree`), elementary abelian `3`-group
  theorem (``, `not_isZeroSumFree_of_isSumFull_zmod_three`,
  `not_isZeroSumFree_of_isSumFull_elemAbelianThree`), characteristic-`2` and minimal-generating
  counterexamples with sharp `(2 : R) ≠ 0` repair (`not_isAddSidon_zmod_two_witness`,
  `linearIndepOn_isAddSidon`, `exists_minimalGenerating_not_isAddSidon`), plus non-vacuity and
  sharpness witnesses (`isSumFull_zmod_three_prod_witness`,
  `isZeroSumFree_zmod_three_prod_sharp_witness`, `isZeroSumFree_not_isSumFull_witness`).

## Upstream Reuse

- Reuses `TauCeti.Algebra.Module.ZMod.Span.Basic`, `Mathlib.FieldTheory.ChevalleyWarning`, and
  `PaperLib` leaves `PaperLib.Combinatorics.Additive.ZeroSumFree`,
  `PaperLib.Combinatorics.Additive.SmallDavenport`,
  `PaperLib.Combinatorics.Additive.Sidon`, and `PaperLib.GroupTheory.FiniteAbelian.Davenport`.

## Formalization Notes

1. **Empty matrix order `n = 0` in Lemma 1 (``, `main.tex:119-127`, `arXiv:2101.02586v2`)**:
   The paper defines $\mathcal{M}_n$ as $n \times n$ integer matrices with diagonal entries $\ge -1$,
   off-diagonal entries $\ge 0$, and row sums $1$, and states Lemma 1 without explicitly writing
   $n \ge 1$ (which is implicitly present in Theorem 1 because $A$ is nonempty, and assumed at
   ``, `main.tex:169`). At $n = 0$, the unique $0 \times 0$ matrix satisfies all
   conditions of $\mathcal{M}_0$ vacuously, whereas $\mathbb{Z}^0$ contains only the zero vector
   ([`Papers.arxiv_2101_02586.not_exists_zeroOne_mulVec_transpose_fin_zero`](Papers/arxiv_2101_02586/MatrixLemma.lean)).
   The sharp formalizations
   [`Papers.arxiv_2101_02586.IsRowSumOneDiagGeNegOne.exists_zeroOne_mulVec_transpose`](Papers/arxiv_2101_02586/MatrixLemma.lean)
   and
   [`Papers.arxiv_2101_02586.IsRowSumOneDiagGeNegOne.exists_nonempty_finset_sum_zeroOne`](Papers/arxiv_2101_02586/MatrixLemma.lean)
   require `(hn : 0 < n)`, which Theorem 1 supplies from `A.Nonempty`.
2. **Linear independence implies Sidon requires characteristic $\neq 2$ (`main.tex:295-296`, `arXiv:2101.02586v2`)**:
   Section 3 remarks that *"any independent set in a vector space, and in particular any basis of a
   vector space, is Sidon."* Over characteristic $2$ (e.g. $\mathbb{F}_2^2$), the standard basis
   $\{e_0, e_1\}$ is linearly independent yet satisfies $e_0 + e_0 = 0 = e_1 + e_1$
   ([`Papers.arxiv_2101_02586.not_isAddSidon_zmod_two_witness`](Papers/arxiv_2101_02586/CharThree.lean)). The sharp
   statement [`Papers.arxiv_2101_02586.linearIndepOn_isAddSidon`](Papers/arxiv_2101_02586/CharThree.lean) adds
   `(h2 : (2 : R) ≠ 0)` over any ring `R`, which holds over $\mathbb{F}_3$ (`ZMod 3`).
3. **Minimal generating subsets of abelian groups need not be Sidon (`main.tex:302-303`, `arXiv:2101.02586v2`)**:
   Corollary `` parenthetically adds *"(in particular, if $B$ is minimal
   generating)"* immediately after assuming $B \subseteq A$ is Sidon. In general abelian groups,
   minimal generating subsets need not be Sidon: in $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$,
   $B = \{(1, 0), (1, 1)\}$ is minimal generating yet $(1, 0) + (1, 0) = (2, 0) = (1, 1) + (1, 1)$
   ([`Papers.arxiv_2101_02586.exists_minimalGenerating_not_isAddSidon`](Papers/arxiv_2101_02586/CharThree.lean)).
   [`Papers.arxiv_2101_02586.addSubgroupClosure_diff_eq_top_of_isAddSidon`](Papers/arxiv_2101_02586/CharThree.lean)
   formalizes `` under its primary hypothesis `B.IsAddSidon`, and Section 3's
   application uses a basis over $\mathbb{F}_3$ via `linearIndepOn_isAddSidon`.
4. **Intermediate contradiction-branch lemmas (`` and ``)**:
   Both `` (`exists_add_eq_add_ne_pair_of_isSumFull`) and ``
   (`addSubgroupClosure_diff_eq_top_of_isAddSidon`) are intermediate contradiction lemmas for
   Theorem 2 (``), jointly assuming a finite generating sum-full zero-sum-free
   subset `A` (`` holds on `A = ∅` in a trivial group; in any nontrivial group,
   Theorem 1 rules out the existence of such `A`). Every proper subset of their hypotheses omitting
   either sum-fullness or zero-sum-freeness is verified jointly satisfiable on nontrivial examples
   in `CharThree.lean` (`isSumFull_zmod_three_prod_witness` and `isZeroSumFree_not_isSumFull_witness`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2101_02586'
```
