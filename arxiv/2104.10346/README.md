# Two Identities (`arXiv:2104.10346v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Junyao Pan, *Two Identities* (`arXiv:2104.10346v1`).

## Source & Attribution

- **Title**: *Two Identities*
- **Author(s)**: Junyao Pan
- **Copyright**: Copyright © 2021 Junyao Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10346 (`arXiv:2104.10346v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

In Section 1 of the preprint (`main.tex`, compiled lines 1–282 up to `\end{document}`), the author recalls Vandermonde's identity, Li Shanlan's identity, an elementary falling-factorial difference identity, and a conjecture of Green and Liebeck on conjugacy-class factorizations of symmetric groups (Conjecture 1.1, ``), and proposes a two-parameter falling-factorial identity (Conjecture 1.2, ``) as motivation. Neither conjecture is proved in the preprint or assumed by any theorem; both are formalized as explicit `Prop` definitions, using `TauCeti.youngSubgroup` and `Nat.Partition.twoRow` for the Young subgroup $Y_k \le S_n$ and `Equiv.Perm.fullCycleType` for full cycle types. Both main theorems of the preprint—Theorem 1.3 (``, together with the $i = k$ specialization of Conjecture 1.2) and Theorem 1.4 (``, both on `binaryTailValue` and for arbitrary binary digit representations)—as well as the three introductory identities and unconditional non-degenerate non-vacuity witnesses, are proved in full following the inductive arguments in Section 2.

## Module Overview

- `Papers/arxiv_2104_10346.lean`: Root export module importing both formalization components.
- `Papers/arxiv_2104_10346/PermutationIdentity.lean`:
  - Background identities from Section 1 (`vandermonde_identity`, `li_shanlan_identity`, `perm_diff_basic`).
  - Group factorization (`IsGroupFactorization` via `Set.encard`, `IsPerfectGroupCode`), cycle-type predicate (`hasGreenLiebeckCycleType`), and formal statements of Conjecture 1.1 (`greenLiebeckConjecture` via `TauCeti.youngSubgroup` and `Nat.Partition.twoRow`) and Conjecture 1.2 (`permutationDifferenceConjecture`), together with `_def`/`_iff` unfolding lemmas.
  - Theorem 1.3 (`permutation_identity`, ``), its inductive proof on `k ≥ 1`, and the $i = k$ specialization of Conjecture 1.2 (`permutationDifferenceConjecture_case_eq`).
  - Unconditional non-degenerate non-vacuity witnesses (`permutation_identity_nonvacuous`, `hasGreenLiebeckCycleType_swap_fin3`, `isPerfectGroupCode_swap_fin3`).
- `Papers/arxiv_2104_10346/BinaryRepresentationIdentity.lean`:
  - Base-2 (2-adic) representation exponent and tail-sum definitions (`binaryUpperExp`, `binaryTailValue`) with definitional unfolding and arithmetic/uniqueness characterizations (`binaryUpperExp_def`, `binaryUpperExp_pos`, `binaryUpperExp_spec`, `binaryUpperExp_unique`, `binaryTailValue_def`, `binaryTailValue_eq_div_mul`, `binaryTailValue_unique`).
  - Theorem 1.4 (`binary_tail_sum_identity`, ``, and the arbitrary-digits form `binary_tail_sum_identity_of_digits`) proved by induction on `j ≥ 1` via the four-case analysis in Section 2.
  - Unconditional non-degenerate non-vacuity witnesses (`binary_tail_sum_identity_nonvacuous`, `binary_tail_sum_identity_of_digits_nonvacuous`).
