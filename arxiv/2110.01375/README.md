# On Asymorphisms of Finitary Coarse Spaces (`arXiv:2110.01375`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of I. V. Protasov's *On asymorphisms of finitary coarse spaces* (`arXiv:2110.01375`, 2021), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All mathematical statements in I. V. Protasov, *On asymorphisms of finitary coarse spaces* (`arXiv:2110.01375`, `main.tex`) hold as stated under the paper's standing definition of a coarse space (including the fourth axiom $\bigcup \mathcal{E} = X \times X$, formalized via `[CoarseSpace.IsConnected X]`).

Minor typographical slips in the proof exposition of `main.tex` do not affect any theorem statement and are handled directly in the formalization:

1. **Proof of Theorem 2 (`main.tex`, line 249)**: The critical cardinal $\kappa \le |X|^+$ is described verbally as "the minimal cardinal $\kappa$ ... such that, for each $\lambda < \kappa$, $(X, \mathcal{E})$ has a crowded subset of cardinality $\lambda$"; from the subsequent argument ($|\mathrm{supp}\ g| < \kappa$ whenever $\mathrm{supp}\ g$ is crowded), $\kappa$ is the minimal cardinal not realized as the cardinality of a crowded subset (`crowdedThreshold`).
2. **Proof of Theorem 2 (`main.tex`, line 303)**: In the case $|X \setminus (A_1 \cup g A_1)| = |X|$, the subset $Y$ is written with an intersection symbol ($|X \setminus (A_1 \cap g A_1)|$), whereas the involution $h$ defined immediately below swaps elements of $Y$ with $A_1 \cup g A_1$, requiring $Y = X \setminus (A_1 \cup g A_1)$.

## Source & Attribution

- **Title**: *On asymorphisms of finitary coarse spaces*
- **Author(s)**: I. V. Protasov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.01375 (`arXiv:2110.01375v1`); arXiv math.GN (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, external representation prerequisites (including Protasov's 2008 representation of finitary coarse spaces by compatible permutation subgroups and the three-sets lemma for fixed-point-free maps), and both main theorems (Theorem 1 and Theorem 2) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The open problem stated at the end of Section 1 regarding locally finite coarse spaces is an open question rather than a theorem claim.

## Module Structure

- [`Papers/arxiv_2110_01375.lean`](Papers/arxiv_2110_01375/): root module importing all paper submodules.
- [`Papers/arxiv_2110_01375/DiscreteBornologous.lean`](Papers/arxiv_2110_01375/DiscreteBornologous.lean): Section 1 definitions (`ball`, `setBall`, `IsProtasovCoarseBounded`, `IsBornologousMap`, `IsMacroUniform`, `IsAsymorphism`, `IsDiscreteCoarseSpace`), equivalence of discrete coarse spaces with bornological coarse spaces, Theorem 1 (`theorem_one`), and witnesses on `ℕ`.
- [`Papers/arxiv_2110_01375/FinitaryAsymorphism.lean`](Papers/arxiv_2110_01375/FinitaryAsymorphism.lean): Section 1–2 definitions (`IsLocallyFiniteCoarseSpace`, `IsFinitaryCoarseSpace`, `IsCrowded`, `crowdedThreshold`), auxiliary statement `(*)` (`auxiliary_star`), Theorem 2 (`theorem_two`), and witnesses on `ℕ`.
- `## Formalization Notes`: formalization notes on the source preprint.

### Supporting Library Modules

- [`PaperLib/GroupTheory/Perm/BoundedSupport.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Perm/BoundedSupport.lean): bounded-support normal subgroups `Equiv.Perm.boundedSupport α κ`, equality with `Equiv.Perm.finitary α` at $\kappa = \aleph_0$, transitivity, and the three-sets partition lemma (`Equiv.Perm.exists_three_partition_disjoint_image`).
- [`PaperLib/Topology/Coarse/GroupAction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Coarse/GroupAction.lean): group-action and permutation-subgroup coarse structures (`CoarseSpace.ofMulAction`, `CoarseSpace.ofPermSubgroup`), normalizer invariance under asymorphisms, and Protasov's representation theorem (`CoarseSpace.eq_ofPermSubgroup_compatiblePerm`) for uniformly locally finite coarse spaces.

## Main Results

| Source Result (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2110_01375`) |
|:--- |:--- |
| Discrete coarse spaces (`§1`) | `IsDiscreteCoarseSpace`, `isDiscreteCoarseSpace_iff_eq_ofBornology` |
| Theorem 1 (`§1`, `§2`) | `theorem_one` |
| Locally finite & finitary coarse spaces (`§1`) | `IsLocallyFiniteCoarseSpace`, `IsFinitaryCoarseSpace` |
| Auxiliary statement `(*)` (`§2`) | `auxiliary_star` |
| Theorem 2 (`§1`, `§2`) | `theorem_two` |
