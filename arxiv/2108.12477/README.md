# An explicit vector algorithm for high-girth MaxCut (`arXiv:2108.12477`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jessica K. Thompson, Ojas Parekh, and Kunal Marwaha,
*"An explicit vector algorithm for high-girth MaxCut"* (`arXiv:2108.12477`), verified strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An explicit vector algorithm for high-girth MaxCut*
- **Author(s)**: Jessica K. Thompson, Ojas Parekh, Kunal Marwaha
- **Copyright**: Copyright © 2021 Jessica K. Thompson, Ojas Parekh, Kunal Marwaha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12477 (`arXiv:2108.12477v1`); DOI: https://doi.org/10.1137/1.9781611977066.17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite `d`-regular graph `G = (V, E)` with `m = |E|` and girth at least `2k`, the paper
constructs an explicit feasible vector solution `{v_i}_{i ∈ V}` to the standard MaxCut semidefinite
programming (SDP) relaxation whose entries depend only on graph distance `d(i, j) < k`. Applying
Goemans–Williamson random-hyperplane rounding (reused from
`CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson`) yields an edge cut of expected size
`(m / π) arccos(σ_{d,k})`, where `σ_{d,k} = λ_min(A_k)` is the minimum eigenvalue of an explicit
`k × k` symmetric weighted-path matrix `A_k`. Evaluating the Rayleigh quotient at the closed-form
minimum eigenvector `w` of the hollow tridiagonal Toeplitz matrix `B_k` yields a closed-form
guarantee that strictly outperforms the Gaussian-wave guarantee of Lyons (2017) for all `d ≥ 3`
and `k ≥ 3`.

## Main Results

| Source reference (`main.tex`) | Lean 4 declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1.1 (`main.tex:266-280`) | `Papers.arxiv_2108_12477.norm_carlsonVec`, `inner_carlsonVec_of_adj`, `graphExpectedCut_carlsonVec` | Motivating triangle-free construction of Carlson et al. (2020): unit vectors, edge inner product `-1 / √d`, and expected cut size `(m / π) arccos(-1 / √d)`. |
| Section 2 (`main.tex:291-325`) | `Papers.arxiv_2108_12477.card_edistSphere`, `card_edgeBranch`, `norm_sq_explicitVec`, `inner_explicitVec_of_adj`, `norm_explicitVecFromBeta`, `inner_explicitVecFromBeta_of_adj` | Exact distance-sphere (`d (d - 1)^(ℓ - 1)`) and edge-branch (`(d - 1)^ℓ`) cardinalities under girth `≥ 2k`, norm preservation `‖v_i‖² = ‖β‖²`, and edge inner product `⟪v_i, v_j⟫ = βᵀ A_k β`. |
| **Theorem 1** (`thm:main`, `main.tex:328-371`) | `Papers.arxiv_2108_12477.theorem_main`, `exists_explicitVec_expectedCut_eq_sigma`, `expectedCut_closedFormVec`, `quadForm_matrixA_closedFormVec` | Existence of an edge cut of size `≥ (m / π) arccos(σ_{d,k})` with `σ_{d,k} ≤ closedFormInner d k < -(2 √(d - 1) / d) cos(π / (k + 1))`, proved via the Rayleigh quotient of `A_k` at `w`. |
| Section 3 (`main.tex:386, 402`) | `Papers.arxiv_2108_12477.inner_explicitVec_eq_sum_spheres`, `expectedCut_explicitVec_le_optimal` | Radial linear-factor-of-i.i.d. decomposition `x_i = ∑_{ℓ=0}^{k-1} ∑_{d(i,j)=ℓ} α_ℓ z_j` and optimality of `σ_{d,k}` among all unit radial vector assignments of radius `< k`. |
| **Theorem 2** (`thm:comparison`, `main.tex:412-450`) & Table 1 (`main.tex:462-480`) | `Papers.arxiv_2108_12477.theorem_comparison_cutFraction`, `theorem_comparison_closedForm`, `theorem_comparison`, `lyonsRelativeExpectation_lt_closedForm`, `relativeExpectation_closedFormInner_three`, `relativeExpectation_closedFormInner_four_three` | Strict superiority of both the optimal and closed-form explicit vector solutions over Lyons (2017) for all `d ≥ 3` and `k ≥ 3`, with exact radical evaluations for `k = 3` and `(k = 4, d = 3)`. |
| Section 4 (`main.tex:454-455`) | `Papers.arxiv_2108_12477.tendsto_normalizedValue_three`, `normalizedValue_limit_gt` | Convergence of the `k = 3` normalized cut fraction `(closedFormCutFraction d 3 - 1 / 2) √d` to `√2 / π > 0.45` as `d → ∞`. |
| Intended-domain witnesses | `Papers.arxiv_2108_12477.heawoodGraph`, `isRegularOfDegree_heawoodGraph`, `six_le_egirth_heawoodGraph`, `nonvacuity_theorem_main`, `nonvacuity_theorem_comparison` | Unconditional non-degenerate instantiations of Theorems 1 and 2 on the `14`-vertex, `21`-edge, `3`-regular girth-`6` Heawood graph (`d = 3, k = 3`). |

## Module Structure

- `Papers/arxiv_2108_12477/Defs.lean`: MaxCut graph interface via `Cslib.Algorithms.Lean.MaxCut`,
  matrices `A_k` and `B_k`, minimum eigenvalue `σ_{d,k}`, closed-form vector `w`, explicit
  distance-dependent vector assignments, and Section 4 comparison quantities.
- `Papers/arxiv_2108_12477/HighGirth.lean`: High-girth regular graph sphere/edge-branch counting,
  exact norm and edge inner product identities, Section 1.1 motivating example, and Section 3
  radial decomposition.
- `Papers/arxiv_2108_12477/MainTheorem.lean`: Rayleigh quotient analysis of `A_k`, exact spectrum
  of `B_k` at `w`, Theorem 1 (`thm:main`), Section 3 optimality, and `paramA d - paramB d → 0`.
- `Papers/arxiv_2108_12477/Comparison.lean`: Relative expectation algebra, Theorem 2
  (`thm:comparison`), Table 1 exact radical formulas, large-`d` normalized limit at `k = 3`, and
  Heawood-graph non-vacuity witnesses.
- `Papers/arxiv_2108_12477.lean`: Package umbrella re-exporting all submodules.

## Formalization Notes

- **Domain conventions**: Theorem 1 (`theorem_main`) states the natural domain hypotheses `2 ≤ d`
  and `2 ≤ k` explicitly so that the ratio `√(d / (d - 1))`, the off-diagonal `(0, 1)` entry of
  `A_k`, and the coordinate product `w_0 w_1` are well-defined and the strict inequality
  `closedFormInner d k < pathBoundInner d k` holds (for `k = 1`, `sin (2π / (k + 1)) = sin π = 0`,
  so the strict inequality degenerates to `0 < 0`).
- **Extended distance and extended girth**: The explicit vector definition uses Mathlib's extended
  graph distance `G.edist` rather than totalized `G.dist` (which equals `0` on disconnected pairs)
  so that unreachable vertex pairs in disconnected regular graphs receive entry `0`. Similarly,
  girth at least `2k` is formalized via Mathlib's extended girth `(2 * k : ℕ∞) ≤ G.egirth`, which
  agrees with `2 * k ≤ G.girth` on every graph containing a cycle (and handles acyclic graphs
  without totalizing girth to `0`).
- **Cut fraction vs. expected cut size in Theorem 2**: The strict cut-fraction dominance
  `lyonsCutFraction d k < closedFormCutFraction d k ≤ explicitCutFraction d k` holds unconditionally
  for all `3 ≤ d` and `3 ≤ k` (`theorem_comparison_cutFraction`). The strict expected cut-size
  statements (`theorem_comparison`, `theorem_comparison_closedForm`) include `[Nonempty V]` so that
  `0 < G.edgeFinset.card`.
- **Empirical / numerical references**: Literature comparisons to numerical QAOA and modified
  threshold data from Figure 2 and Table 1 of Marwaha (2021) (`main.tex:452-460`) are empirical
  comparisons to external numerical data; the analytical large-`d` normalized limit `√2 / π > 0.45`
  at `k = 3` (`main.tex:454-455`) is proved formally in `tendsto_normalizedValue_three` and
  `normalizedValue_limit_gt`.
