# Finding Best Approximation Pairs for Two Intersections of Closed Convex Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Heinz H. Bauschke, Shambhavi Singh, and Xianfu Wang,
*Finding best approximation pairs for two intersections of closed convex sets*
(`arXiv:2102.13194`, 2021).

## Formalization Notes

Source: Heinz H. Bauschke, Shambhavi Singh, Xianfu Wang,
*Finding best approximation pairs for two intersections of closed convex sets*,
`arXiv:2102.13194` (`arxiv_final.tex`).

### 1. Subscript transposition in Equation `(17e)` (Section 3.3, line 1058)

- **Compiled location**: Section 3.3, Equation `(17e)` (`arxiv_final.tex`, line 1058).
- **Compiled statement**:
  $$w_{k+1,i} := z_{k,i+1} + \left(\frac{t_k - 1}{t_{k+1}}\right)(z_{k,i+1} - z_{k,i}) \quad (\forall i \in I).$$
- **Note**: In the Nesterov/FISTA extrapolation step of Fast Dual Proximal Gradient (FDPG; cf. Beck, *First-Order Methods in Optimization*, Section 12.3, and Beck and Teboulle 2014), the extrapolation combines the newly updated dual block $z_{k+1,i}$ computed in Equation `(17c)` with the previous iterate $z_{k,i}$ for the same index $i \in I = \{1, \dots, m\}$. Writing $z_{k,i+1}$ transposes the iteration index $k + 1$ and the set index $i$, and is out of range for $i = m$.
- **Intended statement & formalization**: The intended update is
  $$w_{k+1,i} := z_{k+1,i} + \left(\frac{t_k - 1}{t_{k+1}}\right)(z_{k+1,i} - z_{k,i}),$$
  which is formalized in `Papers.arxiv_2102_13194.fdpgStep` (`Papers/arxiv_2102_13194/Algorithms.lean`).

## Source & Attribution

- **Title**: *Finding best approximation pairs for two intersections of closed convex sets*
- **Author(s)**: Heinz H. Bauschke, Shambhavi Singh, Xianfu Wang
- **Copyright**: Copyright © 2021 Heinz H. Bauschke, Shambhavi Singh, Xianfu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.13194 (`arXiv:2102.13194v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, problem reformulations, algorithm
specifications, closed-form proximal/subdifferential/argmax operator propositions, performance
evaluation metrics, polyhedral benchmark problems, and paired halfspace projection formulas in
`arXiv:2102.13194` (Sections 1–5):

- **Standing framework & product-space reformulations (Sections 1–2)**: Extended-real indicator
  functions $\iota_C$, orthogonal projectors $P_C = \mathrm{prox}_{\iota_C}$, closed-form
  halfspace projection (Eq. `(2)`), best approximation pairs for two nonempty closed convex
  sets and existence in finite dimensions when one set is bounded, product constraint sets
  $C_i = A_i \times B_i$ in $X = \mathrm{WithLp}\,2\,(Y \times Y)$, componentwise product
  projection, convexity and Fréchet differentiability ($p > 1$) of $h(x, y) = \alpha \|x - y\|^p$,
  global minimizer characterization, indicator reformulation (Eq. `(5)`), and distance-penalized
  formulation (Eq. `(6)`).
- **Algorithms (Section 3)**: Formal specifications, step-size/count admissibility conditions,
  canonical parameter schedules, and proximal/subgradient identities for Aharoni--Censor--Jiang
  (**ACJ**, Eqs. `(7)`–`(11)`), Douglas--Rachford (**DR**, Eqs. `(12a)`–`(13)`), Dual
  Proximal Gradient and Fast DPG (**DPG** / **FDPG**, Eqs. `(14)`–`(18)`), Proximal Distance
  Algorithm and Nesterov-accelerated PDA (**PDA** / **accPDA**, Eqs. `(19)`–`(21b)`), and
  Stochastic Subgradient Descent (**SSD**, Eqs. `(22)`–`(24)`).
- **Closed-form operators (Section 4)**: Generalized single-valued and set-valued signum operators,
  subdifferential of the norm and distance functions (Eqs. `(25)`–`(26)`, `(23)`), and full
  proofs of Proposition 4.1 (`quadDiffObj` proximal map, gradient, and Lipschitz constant
  $1 + 2\alpha$, together with the sharp constant $2\alpha$), Proposition 4.2 (`normDiffObj`
  Lipschitz constant $\sqrt{2}\alpha$, subdifferential, and closed-form proximal map), and
  Proposition 4.3 ($\varepsilon$-strong convexity of $f_0$ and closed-form unique maximizer of
  $\langle w, z \rangle - f_0(z)$).
- **Numerical benchmark formulations & metrics (Section 5)**: Known-solution metric (Eq. `(50)`),
  polyhedral benchmark problems in $\mathbb{R}^2$ (Example 5.1, Eqs. `(51)`–`(52)`) and
  $\mathbb{R}^n$ (Example 5.2, Eq. `(53)`) with proofs of existence and uniqueness of their
  exact best approximation pairs, unknown-solution merit function $D_\delta$ (Eq. `(54)`), and
  closed-form paired projection onto the intersection of two halfspaces with orthogonal normal
  vectors (Section 5.3).

All Lean theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Asymptotic convergence theorems cited from external literature (e.g., Aharoni,
Censor, and Jiang 2018; Bauschke and Combettes 2017; Beck 2017; Lange and Keys 2014; Keys, Zhou,
and Lange 2019) and empirical trajectory plots (`Figures 1–6`) are outside the scope of the paper's
proved theorems.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2102_13194.lean` | Umbrella | Re-exports `Problem`, `Algorithms`, `Operators`, `Examples` |
| `Papers/arxiv_2102_13194/Problem.lean` | Sections 1–2 | `indicatorEReal`, `convexProj`, `halfspaceProj`, `convexProj_halfspaceSet`, `prodSet`, `convexProj_prodSet`, `IsBestApproxPair`, `exists_isBestApproxPair`, `pairObj`, `convexOn_pairObj`, `differentiable_pairObj`, `indicatorObj`, `penalizedObj` |
| `Papers/arxiv_2102_13194/Algorithms.lean` | Section 3 | `IsACJStepSize`, `IsACJCountSeq`, `isACJStepSize_one_div_add_one`, `acjInnerOp`, `acjSeq`, `drMean`, `drProxStep`, `drStep`, `drSeq`, `dpgPrimal`, `dpgSeq`, `fistaCoeff`, `fdpgStep`, `fdpgSeq`, `pdaSchedule`, `pdaStep`, `pdaSeq`, `accPdaSeq`, `ssdSubgrad`, `ssdSubgrad_mem_subdifferential`, `ssdSeq` |
| `Papers/arxiv_2102_13194/Operators.lean` | Section 4 | `genSign`, `genSignSet`, `genSignSet_eq_subdifferential_norm`, `quadDiffObj`, `quadDiffProx`, `quadDiffGrad`, `proximalMap_quadDiffObj`, `hasGradientAt_quadDiffObj`, `lipschitzWith_quadDiffGrad`, `normDiffObj`, `normDiffProx`, `lipschitzWith_normDiffObj`, `subdifferential_normDiffObj_eq`, `proximalMap_normDiffObj`, `perturbedQuadObj`, `perturbedQuadMax`, `strongConvexOn_perturbedQuadObj`, `existsUnique_isMaxOn_perturbedQuadObj` |
| `Papers/arxiv_2102_13194/Examples.lean` | Section 5 | `knownSolMetric`, `toySetA`, `toySetB`, `toySol`, `isBestApproxPair_toySet_iff`, `boxSetA`, `boxSetB`, `boxSol`, `isBestApproxPair_boxSet_iff`, `unknownSolMetric`, `isBestApproxPair_iff_isMinOn_unknownSolMetric`, `pairedHalfspaceProj`, `convexProj_halfspaceSet_inter_of_inner_eq_zero` |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2102_13194
```
