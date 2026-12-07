# Semi-biproducts of monoids (`arXiv:2109.06278`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Factor-system cocycle identity (`Remark 1`, item 1, equation ``,
   `main.tex:371–375`)**

   - **Printed formula in `arXiv:2109.06278`**: Taking $x = x' = x'' = 0$ in the associativity
     axiom `` (`main.tex:346–349`), the source prints
     $$(b \cdot (b' \times b'')^{bb'} + (b \times b'b''))^{bb'b''} =
     ((b \times b')^{bb'} + (bb' \times b''))^{bb'b''}.$$
   - **Note**: In `` at $x = x' = x'' = 0$, the exponent on
     $(b' \times b'')$ is $b'b''$, not $bb'$, yielding
     $$(b \cdot (b' \times b'')^{b'b''} + (b \times b'b''))^{bb'b''} =
     ((b \times b')^{bb'} + (bb' \times b''))^{bb'b''}.$$
     (When simplified via `(b' \times b'')^{b'b''} = b' \times b''` from ``,
     both sides still match the ordinary corrected cocycle law.)
   - **Lean counterexample**: `Papers.arxiv_2109_06278.erratumPseudoAction` and
     `Papers.arxiv_2109_06278.erratum_printed_factsystem_false` in
     [Examples.lean](Papers/arxiv_2109_06278/Examples.lean) exhibit a genuine pseudo-action of the 3-element commutative
     monoid $B = \{0, 1, 2\}$ (`min(i + j, 2)`) on the 2-element commutative monoid
     $X = \{0, 1\}$ (`max`) whose associated synthetic semi-biproduct has 5 elements (and is
     non-commutative), where the printed identity with exponent $bb'$ evaluates to $0 \neq 1$ at
     $(b, b', b'') = (0, 1, 1)$.
   - **Amended formalization**: `Papers.arxiv_2109_06278.PseudoAction.factor_cocycle_corr` and
     `Papers.arxiv_2109_06278.PseudoAction.factor_cocycle` in
     [PseudoAction.lean](Papers/arxiv_2109_06278/PseudoAction.lean) prove the exact identity derived from
     `` with exponent $b'b''$.

2. **Backward-construction addition formula (Section 3,
   `main.tex:590–593`)**

   - **Printed formula in `arXiv:2109.06278`**: Under the general hypotheses on
     $R \subseteq X \times B$, $u \colon B \to X$, and $q \colon R \to X$ (`main.tex:571–585`),
     the source states that the monoid operation on $R$ is given by
     $$(x, b) + (x', b') = ((x + b \cdot x' + b \times b')^{bb'}, bb').$$
   - **Note**: For general $u$ and $q$, $(x, b) \in R$ encodes the first coordinate via
     $q(x, b)$ rather than $x$ directly; without $q(x, b) = x$, the first coordinate of
     $(x, b) + (x', b')$ need not equal $(x + b \cdot x' + b \times b')^{bb'}$.
   - **Lean counterexample**: `Papers.arxiv_2109_06278.twistedBackwardSpec` and
     `Papers.arxiv_2109_06278.twistedBackwardSpec_not_add_formula` in
     [Examples.lean](Papers/arxiv_2109_06278/Examples.lean) instantiate all backward-construction axioms on
     $R = \mathbb{Z} \times \mathbb{Z}$ with
     $(x_1, b_1) +_R (x_2, b_2) = (x_1 + x_2 + 2b_1b_2, b_1 + b_2)$,
     $u(b) = b^2$, and $q(x, b) = x - b^2$, where $(1, 1) + (1, 1) = (4, 2) \neq (2, 2)$.
   - **Amended formalization**: `Papers.arxiv_2109_06278.SemiBiproduct.add_eq_corr` in
     [SemiBiproduct.lean](Papers/arxiv_2109_06278/SemiBiproduct.lean) proves the general $q$-encoded addition formula
     $r_1 + r_2 = k(u^v) + s(v)$, and `Papers.arxiv_2109_06278.backwardSemiBiproduct_add_of_q_fst`
     in [Examples.lean](Papers/arxiv_2109_06278/Examples.lean) proves the explicit coordinate formula when $q(x, b) = x$
     (which implies $u(b) = 0$).

*(Minor proof-text typos that do not affect any theorem statement or definition — `(1, 0)` vs
`(0, 1)` for the neutral element in the proof of ``,
`s(pa + pa')` in the proof of ``, and `f₁(s)` vs `f₁(x)` in the proof
of `` — are noted in the respective module headers.)*

## Source & Attribution

- **Title**: *Semi-biproducts of monoids*
- **Author(s)**: Nelson Martins-Ferreira
- **Copyright**: Copyright © 2021 Nelson Martins-Ferreira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06278 (`arXiv:2109.06278v1`); arXiv math.CT (2021-09-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, theorems, propositions, remarks, categorical
constructions, and concrete examples in Nelson Martins-Ferreira's *Semi-biproducts of monoids*
(`arXiv:2109.06278`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The formalization is built directly on Mathlib's `AddMonoid`, `Monoid`, `AddMonoidHom`, `ZeroHom`,
`AddMonCat`, `CategoryTheory.Limits.KernelFork`, `CokernelCofork`, `Limits.pullback`, and
`CategoryTheory.Equivalence`. Multiplicative-to-additive conversions across semi-biproducts and
pseudo-actions are handled explicitly via Mathlib's `Multiplicative` and `Additive` type tags.

## Section-to-Module Mapping

- **Umbrella export**: [Papers/arxiv_2109_06278.lean](Papers/arxiv_2109_06278/)
- **Sections 1, 2.1, 2.3, 3 (Semi-biproducts, Schreier extensions, & morphisms)**:
  [SemiBiproduct.lean](Papers/arxiv_2109_06278/SemiBiproduct.lean)
  - `SemiBiproduct`, `SemiBiproduct.act`, `SemiBiproduct.corr`, `SemiBiproduct.factor`
  - Structure decomposition & bijection theorems (`thm: semi-biproducts`):
    `SemiBiproduct.add_eq`, `add_eq_corr`, `beta`, `beta_injective`, `mem_range_beta_iff`,
    `alpha`, `equivImSet`, `q_corr_p`
  - Schreier extension characterization (``–``, ``):
    `SemiBiproduct.IsSchreierExtension`, `SemiBiproduct.isSchreierExtension_def`,
    `SemiBiproduct.isSchreierExtension_iff_corr_eq`, `SemiBiproduct.factor_eq_zero_of_s_add`,
    `schreierSemiBiproduct`
  - Morphisms and category (`diag:morphism of semi-biproduct`): `SemiBiproductHom`,
    `SemiBiproductObj`
- **Sections 2.2–2.3 (Pseudo-actions & synthetic semi-biproduct)**:
  [PseudoAction.lean](Papers/arxiv_2109_06278/PseudoAction.lean)
  - `PseudoAction` (`def: pseudo-action`)
  - Correction and cocycle identities (`eq: correction1`–`eq: correction3`, Remark 1 items 1–6,
    and right-cancellative group specialization): `corr_corr`, `corr_add_right`,
    `corr_corr_add_act`, `corr_act_add`, `factor_cocycle_corr`, `factor_cocycle`,
    `corr_add_factor`, `corr_eq_self_of_isRightCancel`, `act_act_corr`, `act_act_eq_conj`
  - Morphisms, category, and synthetic semi-biproduct (`diag:synthetic semi-biproduct`,
    `eq: semibiproduct sunthetic operation`, `eq: homomprhism conditon`): `PseudoActionHom`,
    `PseudoActionObj`, `SyntheticCarrier`, `SyntheticCarrier.semiBiproduct`
- **Section 2.3 (Equivalence of categories)**:
  [Equivalence.lean](Papers/arxiv_2109_06278/Equivalence.lean)
  - `SemiBiproduct.toPseudoAction`, `semiBiproductToPseudoAction` (`thm: pseudo-actions`)
  - `PseudoActionHom.toSemiBiproductHom`, `pseudoActionToSemiBiproduct`
    (`thm: pseudo-actions to semi-biproducts`)
  - `SemiBiproduct.betaAddHom`, `SemiBiproduct.alphaAddHom`, `semiBiproductEquivPseudoAction`
    (`thm: equivalence`)
- **Section 4 (Extensions, kernels, cokernels, pullback stability)**:
  [Extensions.lean](Papers/arxiv_2109_06278/Extensions.lean)
  - Joint epimorphicity, monomorphicity, and extremal-epimorphicity of `(k, s)` and `(q, p)`:
    `hom_ext_of_comp_k_s`, `hom_ext_of_q_p_comp`, `bijective_of_injective_of_factor_k_s`,
    `isIso_of_mono_of_factor_k_s`
  - Categorical kernels (`thm:kernel of p`), cokernels (`thm:cokernel of k`), and pullback
    stability (`thm:stable under pullback`) in `AddMonCat`: `isLimitKernelFork`,
    `isColimitCokernelCofork`, `pullbackAddEquiv`, `pullbackSubmonoidSemiBiproduct`,
    `pullbackSemiBiproduct`, `pullbackSemiBiproductHom`
- **Sections 1, 3, 4 & formalization note witnesses (Examples & characterizations)**:
  [Examples.lean](Papers/arxiv_2109_06278/Examples.lean)
  - Section 1 non-example (`+ : ℕ × ℕ →+ ℕ`): `natAddHom`, `natAddHom_surjective`,
    `natAddHom_ker_trivial`, `not_semiBiproduct_natAdd`
  - Section 3 backward construction (`BackwardSpec`, `backwardSemiBiproduct`,
    `backwardSemiBiproduct_add_of_q_fst`), `chainSubmonoid`, `chainBackwardSpec`,
    `chainSemiBiproductIsoBackward`, `ex3_signZero_oplus_fail`, `chainSemiBiproduct`,
    `signZeroSemiBiproduct`, `groupBaseSemiBiproduct`, `natOrderBackwardSpec`,
    `natOrderSemiBiproduct`, `natOrderIsoProd`
  - Section 4 family `A₁ .. A₈` (`MonoidA`, `ex4_not_semiBiproduct`, `ex4SemiBiproduct`,
    `ex4_s_isHom_iff`, `ex4_q_not_isHom`, `ex4_comm_iff`, `ex4IsLimitKernelFork`,
    `ex4_not_jointly_mono`, `ex4IsColimitCokernelCofork`, `ex4_not_jointly_epi_one`,
    `ex4_not_isColimitCokernelCofork_one`)
  - Counterexamples to printed statements: `erratumPseudoAction`,
    `erratum_printed_factsystem_false` (``), and `twistedBackwardSpec`,
    `twistedBackwardSpec_not_add_formula` (Section 3 backward-construction addition formula)
