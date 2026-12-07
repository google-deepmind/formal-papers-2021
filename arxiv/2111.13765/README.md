# Some Examples of Nonassociative Coalgebras and Supercoalgebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniyar Kozybaev, Ualbai Umirbaev, and Viktor Zhelyabin,
*"Some examples of nonassociative coalgebras and supercoalgebras"*
([`arXiv:2111.13765`](https://arxiv.org/abs/2111.13765),
DOI: [`10.1016/j.laa.2022.02.031`](https://doi.org/10.1016/j.laa.2022.02.031)).

All statements and proofs in this directory and its supporting reusable theories are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some examples of nonassociative coalgebras and supercoalgebras*
- **Author(s)**: Daniyar Kozybaev, Ualbai Umirbaev, Viktor Zhelyabin
- **Copyright**: Copyright © 2022 Daniyar Kozybaev, Ualbai Umirbaev, Viktor Zhelyabin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13765 (`arXiv:2111.13765v1`); DOI: https://doi.org/10.1016/j.laa.2022.02.031; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 2–6 of `main.tex` (`arXiv:2111.13765`),
including all lemmas, propositions, theorems, corollaries, and explicit nonassociative coalgebra and
supercoalgebra examples (Examples 1–9), together with the reusable nonassociative ring and
superalgebra foundations developed in `PaperLib`.

## Module Map

### Paper Modules (`Papers.arxiv_2111_13765`)

- [Papers/arxiv_2111_13765.lean](Papers/arxiv_2111_13765/): Root umbrella importing all section modules.
- [Defs.lean](Papers/arxiv_2111_13765/Defs.lean): Section 2 — tensor-power evaluation maps and injectivity, dual algebras
  `DualAlgebra Δ`, coassociativity/cocommutativity/Lie coalgebra duality, subcoalgebras, `C*`-bimodule
  hits, local finiteness, Lemma 2 (`lemma2_right_mem`, `lemma2_left_mem`), coderivations, Lemma 1
  (`lemma1_dualDeriv_mul`), Corollary 1 (`cor1_dualAlgebra_diffAlgebra`), and graded duals.
- [NovikovAndLie.lean](Papers/arxiv_2111_13765/NovikovAndLie.lean): Section 3 — Proposition 1 (`prop1_isNovikovCoalgebra_iff`),
  coalgebra Gel'fand–Dorfman construction (`novikovComul`, `lieComul`), Proposition 2
  (`prop2_novikovCoalgebra`, `prop2_lieCoalgebra`), Example 1, Lemma 3 (`lemma3_ex1_diffCoalgebra`),
  Proposition 3 (`prop3_ex1_not_locallyFinite_and_identity`), Example 2 and Theorem 1
  (`thm1_ex2_novikov`), and Example 3 and Theorem 2 (`thm2_ex3_lie`).
- [SimpleCoalgebras.lean](Papers/arxiv_2111_13765/SimpleCoalgebras.lean): Section 4 — differential simplicity of `(F[X], *, ∂)`,
  Example 4 and Proposition 4 (`prop4_ex4_isSimpleDiffCoalgebra`), Novikov–Witt algebra `L₁`,
  Example 5 and Theorem 3 (`thm3_ex5_isSimpleCoalgebra`), Witt algebra `W₁`, and Example 6 and
  Theorem 4 (`thm4_ex6_isSimpleCoalgebra`), together with their graded-dual identifications.
- [KantorSupercoalgebra.lean](Papers/arxiv_2111_13765/KantorSupercoalgebra.lean): Section 5 — `ZMod 2`-graded supercoalgebras
  and Jordan supercoalgebras (`dualGrading`, `IsSupercoalgebra`, `IsJordanSupercoalgebra`), coalgebra
  Kantor construction (`kantorComul`), Proposition 5 (`prop5_kantor_jordanSupercoalgebra`), and
  Example 7 and Theorem 5 (`thm5_ex7_jordanSupercoalgebra`).
- [JordanSimpleExample.lean](Papers/arxiv_2111_13765/JordanSimpleExample.lean): Section 5 — Example 8, graded-dual
  identification with `J(F[X], ∂)`, and Theorem 6 (`thm6_ex8_isSimpleCoalgebra`).
- [RightAlternativeCoalgebra.lean](Papers/arxiv_2111_13765/RightAlternativeCoalgebra.lean): Section 6 — Proposition 6
  (`prop6_isRightAlternativeCoalgebra_iff`) and Example 9 and Theorem 7
  (`thm7_ex9_rightAlternativeCoalgebra`).

### Reusable Supporting Modules

- `PaperLib/Algebra/NonAssociative/RightAlternative.lean`: Kleinfeld–ZSSS theorem in right-alternative
  rings (`IsRightAlternative.iff_isStronglyRightAlternative_of_two_ne_zero` over rings where `2` is
  left-regular or invertible) and explicit characteristic-2 counterexample `CharTwoNonBolRightAlt`.
- `PaperLib/Algebra/Superalgebra/JordanKantor.lean`: Grassmann envelopes (`GrassmannAlgebra`,
  `grassmannEnvelope`), Jordan superalgebras (`IsJordanSuperalgebra`), and Kantor's vector-type
  Jordan superalgebra construction (`KantorDouble.isJordanSuperalgebra`).

## Formalization Notes

None.
