# Formalization of *On elliptic curves induced by rational Diophantine quadruples* (`arXiv:2105.07293v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On elliptic curves induced by rational Diophantine quadruples*
- **Author(s)**: Andrej Dujella, Gökhan Soydan
- **Copyright**: Copyright © 2021 Andrej Dujella, Gökhan Soydan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07293 (`arXiv:2105.07293v1`); DOI: https://doi.org/10.3792/pjaa.98.001; *Proc. Japan Acad. Ser. A Math. Sci.* 98 (2022), 1–6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This folder formalizes the mathematical definitions, constructions, parametric families, torsion classifications, and exact rank results of Andrej Dujella and Gökhan Soydan's paper `arXiv:2105.07293v1`.

For a rational Diophantine quadruple $\{a, b, c, d\} \subset \mathbb{Q} \setminus \{0\}$, the induced elliptic curve is formalized using Mathlib's `WeierstrassCurve ℚ` as:

$$E : y^2 = x(x + (b - a)(d - c))(x + (c - a)(d - b))$$

(`inducedCurve a b c d`). Across Sections 1–5 of the paper, the formalization establishes:

1. **Mazur torsion classification** (`main_theorem_torsion_classification`): for every rational Diophantine quadruple, $E(\mathbb{Q})_{\mathrm{tors}} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/k\mathbb{Z}$ with $k \in \{2, 4, 6, 8\}$.
2. **Infinite families for all four torsion groups** (`main_theorem_infinite_quadruples_torsion`): for each $k \in \{2, 4, 6, 8\}$, there are infinitely many distinct rational Diophantine quadruples (`Set.Infinite` of `Finset ℚ`) whose induced elliptic curve has torsion subgroup $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/k\mathbb{Z}$.
3. **Universal realization for $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$** (`exists_sec5_variableChange_of_torsion_z2_prod_z8`, `exists_sec5_addEquiv_of_torsion_z2_prod_z8`): every elliptic curve over $\mathbb{Q}$ with torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$ is $\mathbb{Q}$-isomorphic (via an explicit `WeierstrassCurve.VariableChange ℚ`) to `inducedCurve` on a member of the Section 5 two-parameter family.
4. **Exact Mordell–Weil ranks for all 11 high-rank examples**: all numerical high-rank quadruples across Sections 2–5 are verified to be rational Diophantine quadruples with their exact torsion subgroups and exact Mordell–Weil ranks `Module.finrank ℤ E(ℚ) = r` via complete elementary $2$-descent (`gibbsQuad1_finrank`..`gibbsQuad3_finrank` $= 9$, `rank10Quad1_finrank`..`rank10Quad2_finrank` $= 10$, `rank6Quad1Eval_finrank` / `rank6Quad1Paper_finrank` / `rank6Quad2_finrank` $= 6$, `rank3Z6Quad1_finrank`..`rank3Z6Quad2_finrank` $= 3$, and `connellDujella_finrank` $= 3$).

## Module Map

- [Papers/arxiv_2105_07293/MainTheorems.lean](Papers/arxiv_2105_07293/MainTheorems.lean): headline paper theorems `main_theorem_torsion_classification` and `main_theorem_infinite_quadruples_torsion` (`arXiv:2105.07293v1`, Abstract and Section 1).
- [Papers/arxiv_2105_07293/Quadruple.lean](Papers/arxiv_2105_07293/Quadruple.lean): Section 1 foundations (`IsRationalDiophantineTuple`, `IsRationalDiophantineQuadruple`, `IsRegularQuadruple`, `inducedCurve`, full $2$-torsion subgroup `twoTorsionHom`, canonical points `pointA`/`B`/`C`/`P`/`Q`/`halfPointQ`, torsion classification criteria via Mazur's theorem and good prime reductions, and classical examples of Diophantus, Fermat–Euler, and Gibbs).
- [Papers/arxiv_2105_07293/Descent.lean](Papers/arxiv_2105_07293/Descent.lean): two-sided birational equivalence between the genus-$1$ quartic $Y^2 = (aX + 1)(bX + 1)(cX + 1)(dX + 1)$ and `inducedCurve`, proof of the regularity criterion $2P = \pm Q$ (`[D-irr, Proposition 1]`), elementary $2$-descent doubling criteria (`[Knapp, Theorem 4.2]`), and $2$-descent parity homomorphisms (`descentParityHom`, `le_finrank_of_parity_hom_of_torsion`).
- [Papers/arxiv_2105_07293/TwoDescent.lean](Papers/arxiv_2105_07293/TwoDescent.lean), [TwoDescentCongruences.lean](Papers/arxiv_2105_07293/TwoDescentCongruences.lean), [TwoDescentUpper.lean](Papers/arxiv_2105_07293/TwoDescentUpper.lean): kernel-verified $2$-descent framework (`diag_finrank_le_of_upper_cert` and `diag_finrank_ge_of_ptData`) for diagonal $2$-torsion elliptic curves $y^2 = x(x + A)(x + B)$ over $\mathbb{Q}$.
- [Papers/arxiv_2105_07293/TorsionZ2Z2.lean](Papers/arxiv_2105_07293/TorsionZ2Z2.lean): Section 2 Gibbs subquadruples (`gibbsQuad1..3`), the two-parameter family `(sec2B, sec2C, sec2D)` and its `VariableChange ℚ` equivalence to $y^2 = x^3 + A_1 x^2 + B_1 x$ (including the $8$-linear-factor splitting when $a = (v^2 - 1)/(2v)$), the infinite family at $a = 1, t = 11k + 4$ (`infinite_quadrupleFinset_torsion_z2_prod_z2`), and `rank10Quad1..2`.
- [Papers/arxiv_2105_07293/TorsionZ2Z4.lean](Papers/arxiv_2105_07293/TorsionZ2Z4.lean): Section 3 $d = -1/a$ order-$4$ criterion and $8$-torsion exclusion, the regular two-parameter family (`sec3A`, `sec3B`, `sec3C1`, `sec3D`), the infinite family at $u = 2, t = 3n + 6$ (`infinite_quadrupleFinset_torsion_z2_prod_z4`), the second family (`sec3C2`), `rank6Quad1Eval`, `rank6Quad1Paper`, `rank6Quad2`, and `sec3_3_1_12_ne_paper_quadruple`.
- [Papers/arxiv_2105_07293/TorsionZ2Z6.lean](Papers/arxiv_2105_07293/TorsionZ2Z6.lean): Section 4 Lasić three-parameter triple parametrization (`lasicA..D`), regularity formula for `d`, one-parameter specialization (`sec4A..D`), cubic non-vanishing over $\mathbb{Q}$, order-$3$ and order-$6$ point proofs (`3 • Q = 0`, `addOrderOf pointP = 6`), the infinite family (`infinite_quadrupleFinset_torsion_z2_prod_z6`), and `rank3Z6Quad1..2`.
- [Papers/arxiv_2105_07293/TorsionZ2Z8.lean](Papers/arxiv_2105_07293/TorsionZ2Z8.lean): Section 5 doubling criterion for `sec5PointR` via $\Box((u^2 + 1)(t^2 + 1))$, the two-parameter family `(sec5A..D)` with 14-factor equivalence `sec5NonzeroPoly`, order-$8$ point `sec5PointS`, the infinite family (`infinite_quadrupleFinset_torsion_z2_prod_z8`), `j`-invariant comparison, and universal $\mathbb{Q}$-isomorphism realization (`exists_sec5_variableChange_of_torsion_z2_prod_z8`).
- [Papers/arxiv_2105_07293/ConnellDujella.lean](Papers/arxiv_2105_07293/ConnellDujella.lean): Section 5 Connell–Dujella quadruple `connellDujellaQuad`, integral Weierstrass model `r38ModelZ`, torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$, and full $2$-descent proof of the exact rank `connellDujella_finrank : Module.finrank ℤ E(ℚ) = 3`.
- [Papers/arxiv_2105_07293/RanksZ2Z2Gibbs.lean](Papers/arxiv_2105_07293/RanksZ2Z2Gibbs.lean), [RanksZ2Z2Gibbs3.lean](Papers/arxiv_2105_07293/RanksZ2Z2Gibbs3.lean), [RanksZ2Z2Rank10.lean](Papers/arxiv_2105_07293/RanksZ2Z2Rank10.lean), [RanksZ2Z4.lean](Papers/arxiv_2105_07293/RanksZ2Z4.lean), [RanksZ2Z6.lean](Papers/arxiv_2105_07293/RanksZ2Z6.lean): exact Mordell–Weil rank equalities (`Module.finrank ℤ E(ℚ) = r`) for all $10$ Section 2–4 high-rank curves.

## Formalization Notes

- **Section 3 specialization $(t, u) = (3, 1/12)$ (`rank6Quad1`, `main.tex`, lines 280–293, `arXiv:2105.07293v1`):**
  - Following the second two-parameter formula `(sec3A t u, sec3B t u, sec3C2 t u, sec3D t u)` obtained via `[D-quin, Proposition 3]`, the paper states that the parameter pair $(t, u) = (3, 1/12)$ produces the quadruple $\{a, b, c, d\} = \{32/7, 15/14, 4808055945/27887662112, -7/32\}$.
  - Direct rational evaluation of `(sec3A, sec3B, sec3C2, sec3D)` at $(t, u) = (3, 1/12)$ yields `rank6Quad1Eval = (3/7, 48/175, -625153729200/363378690481, -7/3)`, which disagrees in every entry and as an unordered `Finset ℚ` with the displayed quadruple `rank6Quad1Paper = {32/7, 15/14, 4808055945/27887662112, -7/32}` (`sec3_3_1_12_ne_paper_quadruple`), and `rank6Quad1Paper` does not lie in the `sec3C2` two-parameter family for any rational $(t, u)$ even up to permutation (`rank6Quad1Paper_not_mem_sec3C2`).
  - Both `rank6Quad1Eval` (`isRationalDiophantineQuadruple_rank6Quad1Eval`, `rank6Quad1Eval_torsion`, `rank6Quad1Eval_finrank : ... = 6`) and `rank6Quad1Paper` (`isRationalDiophantineQuadruple_rank6Quad1Paper`, `rank6Quad1Paper_torsion`, `rank6Quad1Paper_finrank : ... = 6`) are formalized in [Papers/arxiv_2105_07293/TorsionZ2Z4.lean](Papers/arxiv_2105_07293/TorsionZ2Z4.lean) and [Papers/arxiv_2105_07293/RanksZ2Z4.lean](Papers/arxiv_2105_07293/RanksZ2Z4.lean). The second rank-$6$ parameter specialization $(t, u) = (25/2, 31/8)$ in Section 3 matches the formula (`rank6Quad2_eq_sec3`, `rank6Quad2_finrank : ... = 6`).
