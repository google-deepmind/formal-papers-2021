# Proof of Cayley-Hamilton theorem using polynomials over the algebra of module endomorphisms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2105.09285v2` by Alexey Muranov.

## Source & Attribution

- **Title**: *Proof of Cayley-Hamilton theorem using polynomials over the algebra of module endomorphisms*
- **Author(s)**: Alexey Muranov
- **Copyright**: Copyright © 2021 Alexey Muranov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09285 (`arXiv:2105.09285v2`); DOI: https://doi.org/10.1016/j.laa.2022.03.012; *Linear Algebra and its Applications*, Elsevier, 2022, 645, pp. 165–169
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate identities, theorems, propositions, and examples in `arXiv:2105.09285v2` are formalized in `namespace Papers.arxiv_2105_09285` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Coordinate-free exterior-power determinant and adjugate (Section 2)**: `exteriorPower_det` and `eq_det_of_exteriorPower` establish the top exterior-power characterization of `LinearMap.det`; `adjugate` constructs the coordinate-free adjugate endomorphism $\tilde{a} \in \mathrm{End}_R(M)$ via the right-wedge isomorphism `wedgeRightEquiv`, proves its defining identity `exteriorPower_adjugate` and uniqueness `eq_adjugate_of_exteriorAlgebra`, and deduces $\tilde{a} a = (\det a)\,\mathrm{id}_M$ (`adjugate_mul_self`) directly from exterior powers without matrices or $a \tilde{a} = \tilde{a} a$.
- **Base-change isomorphisms and right-evaluation left actions (Abstract, Sections 1–4)**: `endTensorAlgEquiv` and `endPolyAlgEquiv` construct the canonical $R$-algebra isomorphisms $\mathrm{End}_R(M) \otimes_R S \cong \mathrm{End}_S(S \otimes_R M)$ and $(\mathrm{End}_R(M))[X] \cong \mathrm{End}_{R[X]}(R[X] \otimes_R M)$ (using Mathlib's canonical left scalar extension $S \otimes_R M$ for $M[X]$); `rightEvalModule`, `rightEvalAct`, and `rightEvalPolyAct` formalize the left action $\triangleleft_a$ of $\mathrm{End}_R(M)[X]$ on $\mathrm{End}_R(M)$; `mvAevalCommute` and `mvRightEvalAct` extend evaluation and the left action to $R[X_1, \dots, X_n]$ for pairwise commuting families.
- **Cayley–Hamilton theorem (Sections 1–3)**: `charPoly` formalizes $\chi_a = \det(a - X) \in R[X]$, proves `aeval_self_charPoly` ($\chi_a(a) = 0$ in $\mathrm{End}_R(M)$) and `aeval_self_charPoly_adjoin` (in $R[a] \subseteq \mathrm{End}_R(M)$) via the five-step $\triangleleft_a$-action calculation, establishes the sign bridge `charPoly_eq_neg_one_pow_mul_charpoly` ($\chi_a = (-1)^n \det(X - a)$) together with degree and leading-coefficient formulas over nontrivial rings, and deduces `cayley_hamilton` (`Polynomial.aeval a a.charpoly = 0`) without invoking Mathlib's `LinearMap.aeval_self_charpoly` or `Matrix.aeval_self_charpoly`.
- **Multivariate generalization and bivariate example (Section 4)**: `mvAevalCommute_mvPencilDet_eq_zero` (and `mvAevalCommute_mvPencilDet_fin_eq_zero`) proves $P(a_1, \dots, a_n) = 0$ for $P = \det(\sum_i f_i X_i)$ whenever $\sum_i f_i a_i = 0$ and the $a_i$ commute pairwise; `mvAevalCommute_det_bivariatePencilEnd_eq_zero` specializes to $P(a, b) = 0$ for $p = b X - a Y$ when $a$ and $b$ commute.

## Module Structure

- `Papers/arxiv_2105_09285/ExteriorAdjugate.lean` — Exterior-power determinant characterization, `wedgeRightEquiv`, coordinate-free `adjugate`, `adjugate_mul_self`, and `toMatrix_adjugate`.
- `Papers/arxiv_2105_09285/BaseChangeAction.lean` — Base-change algebra equivalences (`endBaseChangeAlgEquiv`, `endTensorAlgEquiv`, `endPolyAlgEquiv`) and univariate/multivariate right-evaluation left actions (`rightEvalAct`, `rightEvalPolyAct`, `mvAevalCommute`, `mvRightEvalAct`).
- `Papers/arxiv_2105_09285/Main.lean` — Characteristic endomorphism `charEnd` and polynomial `charPoly`, Cayley–Hamilton theorem (`aeval_self_charPoly`, `cayley_hamilton`), multivariate generalization (`mvAevalCommute_mvPencilDet_eq_zero`), bivariate example (`mvAevalCommute_det_bivariatePencilEnd_eq_zero`), and rank-2 `ℤ`-module non-vacuity check (`exists_noncommuting_pencil_witness_int`).
- `Papers/arxiv_2105_09285.lean` — Top-level module re-exporting the formalization.
