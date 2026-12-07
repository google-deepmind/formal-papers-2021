# Lower Bound on Size of Branch-and-Bound Trees for Solving Lot-Sizing Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Santanu S. Dey and Prachi Shah, *Lower bound on size of branch-and-bound trees for solving lot-sizing problem* (`arXiv:2112.03965`).

## Formalization Notes

No mathematical discrepancies or statement discrepancies were encountered when formalizing the compiled source `main.tex` (`arXiv:2112.03965`).

### Indexing & Formalization Notes

1. **Zero-based period indexing (`Fin n`)**: The source paper indexes time periods $j \in \{1, \dots, n\}$ with unit costs $p_j = n - j + 1$. The formalization indexes periods by $i \in \mathrm{Fin}\, n$ ($0 \le i < n$), where $p_i = n - i$, fixed costs $f_i = 1$, and demands $d_i = 1$.
2. **Even-horizon construction (`Even n`, $n \ge 2$)**: Section 2 of `main.tex` writes out the midpoint production vector $\hat{x}$ explicitly for odd $n$ and notes that the even-$n$ case follows similarly from $\mathcal{S} = \{y \in \{0, 1\}^n \mid y_1 = 1,\ y_j = 1 \text{ for even } j\}$. In `Papers/arxiv_2112_03965/EvenHorizon.lean` (`evenProdVec`, `midpointEvenProd`) and `Papers/arxiv_2112_03965/LowerBound.lean` (`leafCount_ge_of_even`), this construction is spelled out explicitly on period $0$, consecutive pairs $(2r+1, 2r+2)$ for $0 \le r < n/2 - 1$, and period $n - 1$, and combined with the odd-$n$ and $n = 0$ cases in `theorem_one`.

## Source & Attribution

- **Title**: *Lower bound on size of branch-and-bound trees for solving lot-sizing problem*
- **Author(s)**: Santanu S. Dey, Prachi Shah
- **Copyright**: Copyright © 2021 Santanu S. Dey, Prachi Shah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.03965 (`arXiv:2112.03965v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Declarations

All paper-specific declarations live inside `namespace Papers.arxiv_2112_03965`, built on the canonical optimization carriers `Optimization.SplitBranchTree`, `Optimization.LotSizing.lpRelaxSet`, `Optimization.LotSizing.milpFeasibleSet`, and `Optimization.LotSizing.milpObj`:

| Source label (`main.tex`) | Lean declaration | Description |
|:--- |:--- |:--- |
| Equation  | `unitCost`, `fixedCost`, `demand` | Hard $n$-period lot-sizing instance $p_j = n - j + 1$, $f_j = 1$, $d_j = 1$ (0-based `Fin n` indexing). |
| Claim  | `claim_mip_opt_val`, `sInf_milpObj_eq_optVal`, `optVal_le_milpObj_of_mem_milpFeasibleSet` | Exact MILP optimal value $\mathrm{OPT} = \frac{n(n+1)}{2} + n$, attained by the lot-for-lot plan `allOnesPlan n`. |
| Theorem  | `theorem_one`, `leafCount_ge_of_odd`, `leafCount_ge_of_even`, `nodeCount_ge_of_solvesMILP` | Every general split-disjunction branch-and-bound tree solving the $n$-period instance has at least $2^{(n/2) - 1}$ leaf nodes (and at least $2^{(n-1)/2}$ leaves for odd $n$, $2^{(n/2)-1}$ leaves for even $n \ge 2$). |
| Joint non-vacuity witness | `finThreeBranchTree_solvesMILP` | Explicit 8-leaf split branch-and-bound tree solving the $n = 3$ Dey–Shah instance ($\mathrm{OPT} = 9$). |
