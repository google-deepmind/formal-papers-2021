# On the Number of Universal Algebraic Geometries (`arXiv:2107.11063`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the number of universal algebraic geometries*
- **Author(s)**: Erhard Aichinger, Bernardo Rossi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.11063 (`arXiv:2107.11063v2`); arXiv math.RA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes all definitions, intermediate lemmas, propositions, corollaries, and main theorems of Erhard Aichinger and Bernardo Rossi, *On the number of universal algebraic geometries* (`arXiv:2107.11063`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuum-many universal algebraic geometries on finite sets of cardinality $\ge 3$** (`Papers.arxiv_2107_11063.card_algEquivQuot_eq_continuum`, Theorem 1.1): for every finite carrier `A` with `3 ≤ Fintype.card A`, the quotient of the clone lattice `Clone A` modulo algebraic equivalence `Clone.AlgEquiv` has cardinality `Cardinal.continuum` ($2^{\aleph_0}$).
2. **Countably many universal algebraic geometries of constantive Mal'cev clones on finite sets of cardinality $\ge 4$** (`Papers.arxiv_2107_11063.card_constMalcevAlgEquivQuot_eq_aleph0`, Theorem 1.2): for every finite carrier `A` with `4 ≤ Fintype.card A`, the quotient of the set of constantive Mal'cev clones on `A` modulo algebraic equivalence has cardinality `Cardinal.aleph0` ($\aleph_0$).
3. **Countably many algebraically inequivalent expansions of $(\mathbb{Z}_{np^2}, +)$** (`Papers.arxiv_2107_11063.card_zModExpansionQuot_eq_aleph0`, Theorem 1.3): for every prime `p` and `n ≥ 1`, the expanded-group polynomial clones $\mathrm{Pol}(\mathbb{Z}_{np^2}; +, -, 0, f_d)$ ($d \ge 2$) are pairwise algebraically inequivalent, and there are exactly $\aleph_0$ algebraically inequivalent clones on $\mathbb{Z}_{np^2}$ containing $\mathrm{Pol}(\mathbb{Z}_{np^2}, +)$.

## Section-to-Module Mapping

| Source Section / Result | Lean Module & Key Declarations |
|:--- |:--- |
| Universal algebraic geometry & clone foundations (`PaperLib`) | `PaperLib/Algebra/Clone/Basic.lean`, `PaperLib/Algebra/Clone/AlgebraicGeometry.lean`, `PaperLib/Algebra/Clone/FinitelyRelated.lean` (`Clone`, `Clone.IsConstantive`, `Clone.IsMalcev`, `Clone.IsAlgSet`, `Clone.algClosure`, `Clone.AlgEquiv`, `Clone.IsConstantive.isFinitelyRelated_of_isMalcev`, `Clone.card_constantive_malcev_le_aleph0`) |
| Section 2 (``), Lemma `` | `Papers/arxiv_2107_11063/ZModExpansions.lean` (`mem_algClosure_iff_restrict`) |
| Section 3 (``), Lemma ``, Theorem `` | `Papers/arxiv_2107_11063/ZModExpansions.lean` (`IsAbsorbingOp`, `zmodProdOp`, `zmodExpandedClone`, `absorbing_eq_zero_of_mem_zmodExpandedClone`, `zmodExpandedClone_not_algEquiv`, `card_zModExpansionQuot_eq_aleph0`) |
| Section 4 (``), Lemmas ``, ``, ``, Proposition `` | `Papers/arxiv_2107_11063/MalcevClones.lean` (`idziakExtendOp`, `idziakMul`, `idziakClone`, `mem_idziakClone_restrict`, `idziakClone_apply_eq_none_iff`, `idziakClone_isConstantive`, `idziakClone_isMalcev`, `not_algEquiv_idziakClone`, `exists_seq_constMalcev_fin_add_four`) |
| Section 5 (``), Lemmas ``, ``, ``, Proposition ``, Corollary `` | `Papers/arxiv_2107_11063/JanovMucnik.lean` (`janovTuple`, `janovSet`, `JanovF`, `JanovFPrime`, `janovFPrimeClone`, `janovOp`, `janovClone`, `janovClone_eq_zero_of_const`, `janovClone_mem_bot_of_essArity_eq_one`, `janovClone_shape_of_two_le`, `opGraph_isAlgSet_janovClone_iff`, `card_algEquivQuot_fin_three`) |
| Section 1 & Section 5, Theorems `` and `` | `Papers/arxiv_2107_11063/MainTheorems.lean` (`extendClone`, `isAlgSet_extendClone_iff`, `extendClone_algEquiv_iff`, `card_algEquivQuot_eq_continuum`, `card_constMalcevAlgEquivQuot_eq_aleph0`) |
