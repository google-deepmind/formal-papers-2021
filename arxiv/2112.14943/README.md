# Non-jumping Turán densities of hypergraphs (`arXiv:2112.14943v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zilong Yan and Yuejian Peng, *"Non-jumping Turán densities of hypergraphs"* (`arXiv:2112.14943v1`; *Discrete Mathematics* 346 (2023), 113195), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems.

## Source & Attribution

- **Title**: *Non-jumping Turán densities of hypergraphs*
- **Author(s)**: Zilong Yan, Yuejian Peng
- **Copyright**: Copyright © 2023 Zilong Yan, Yuejian Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14943 (`arXiv:2112.14943`, `arXiv:2112.14943v1`); DOI: https://doi.org/10.1016/j.disc.2022.113195; Discrete Mathematics 346 (2023), 113195
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate claims and lemmas, main theorems, and corollaries of `arXiv:2112.14943v1` (`main.tex`) are formalized on the shared `TauCeti.UniformHypergraph` carrier under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero open-conjecture hypotheses:

- **Rational non-jump for `r = 3` and uniformity lifting (`Section 1` & `Section 3`)**:
  - `Papers.arxiv_2112_14943.isNonJump_twelve_div_twentyFive` / `not_isJump_twelve_div_twentyFive`: `12 / 25` is a non-jump for `3`-uniform hypergraphs, proved via the three-part host `G(5m)`, Frankl–Rödl locally sparse alteration `G^*(5m)` in `V₁`, star-replacement Lagrangian reduction (`lagrangian_induceFinset_le_yanPengSec3StarReplace`), and affine KKT maximization of the four-variable simplex polynomial (`yanPengSec3Poly_le_two_div_twentyFive`).
  - `Papers.arxiv_2112_14943.isNonJump_mul_factorial_div_pow` & `isNonJump_fiftyFour_div_twentyFive` / `not_isJump_fiftyFour_div_twentyFive`: uniformity lifting from `α * r! / r^r` to `α * p! / p^p` (`3 ≤ r ≤ p`), establishing that `54 * r! / (25 * r^r)` is a non-jump for every `r ≥ 3` strictly below `5 * r! / (2 * r^r)` (`fiftyFour_div_twentyFive_lt_five_div_two`) and strictly above Erdős's jump threshold `r! / r^r` (`factorial_div_pow_lt_fiftyFour_div_twentyFive`).
- **Irrational non-jumps for `r = 3` and every `r ≥ 3` (`Section 1` & `Section 4`)**:
  - `Papers.arxiv_2112_14943.yanPengAlpha`, `irrational_yanPengAlpha`, `tendsto_six_mul_lagrangian_yanPengB`: for `k ≥ 1`, `α_k = (2k - 6k^3 + 4k^4 - k√(4k - 1) + 4k^2√(4k - 1)) / (2k^2 + 1)^2` is irrational and equals `6 * lim_{n → ∞} λ(B(2k, n))`.
  - `Papers.arxiv_2112_14943.isNonJump_yanPengAlpha` / `not_isJump_yanPengAlpha`: for every integer `k ≥ 2`, `α_k` is a non-jump for `3`-uniform hypergraphs, proved via the `(2k + 1)`-part integer-rounded host `G(t)`, locally sparse alteration `G^*(t)` in `V_{2k+1}`, star-replacement majorization (`lagrangian_induceFinset_le_yanPengSec4StarReplace`), and three-variable simplex cubic optimization (`yanPengSec4BoundPoly_le_yanPengAlpha_div_six`).
  - `Papers.arxiv_2112_14943.isNonJump_yanPengLiftedAlpha`, `irrational_yanPengLiftedAlpha`, `infinite_irrational_nonJumps`: lifted irrational non-jumps `9 * r! / (2 * r^r) * α_k` and infinitude of irrational non-jumps for every `r ≥ 3`.

## Module Map

### Paper Modules (`Papers/arxiv_2112_14943/`)

- `Papers/arxiv_2112_14943/SimplexKKT.lean`: affine-constrained Karush–Kuhn–Tucker conditions via Farkas' lemma, simplex optimality partial-derivative equalities, and maximization of the Section 3.1 four-variable cubic polynomial on the simplex.
- `Papers/arxiv_2112_14943/RationalHost.lean`: three-part vertex partition `(V₁, V₂, V₃)` of `Fin (5 * m)`, base `3`-graph `G(5m)`, and locally sparse alteration `G^*(5m)` with edge-count and Lagrangian lower bounds.
- `Papers/arxiv_2112_14943/RationalSubgraph.lean`: star-replacement reduction inside `V₁`, pairwise shift-link symmetry, and the `2 / 25` Lagrangian upper bound for bounded-order subhypergraphs of `G^*(5m)`.
- `Papers/arxiv_2112_14943/RationalNonJump.lean`: Turán density spectra, hypergraph Lagrangian and blow-up preliminaries, the general Frankl–Rödl two-step non-jump engine, `12 / 25` non-jump for `r = 3`, and lifting to `54 * r! / (25 * r^r)` for `r ≥ 3`.
- `Papers/arxiv_2112_14943/IrrationalAsymptotics.lean`: irrationality and limit properties of `α_k`, critical weight `a_k^* ∈ (0, 1)` of `f_k(a)`, three-variable reduced polynomial bound `≤ α_k / 6`, and integer-part rounding asymptotics.
- `Papers/arxiv_2112_14943/LimitingHypergraph.lean`: prefix-intersecting `3`-graph `B(2k, n)` on `Fin n` and asymptotic Lagrangian evaluation `6 * lim_{n → ∞} λ(B(2k, n)) = α_k`.
- `Papers/arxiv_2112_14943/IrrationalHost.lean`: `(2k + 1)`-part host `G(t)`, sparse alteration `G^*(t)` in `V_{2k+1}`, exact transversal edge counts, and asymptotic Lagrangian lower bound `≥ α_k / 6 + c₁ / t`.
- `Papers/arxiv_2112_14943/IrrationalSubgraph.lean`: star-replacement reduction inside `V_{2k+1}` and the `α_k / 6` Lagrangian upper bound for bounded-order subhypergraphs of `G^*(t)`.
- `Papers/arxiv_2112_14943/IrrationalNonJump.lean`: irrational non-jump theorem for `α_k` (`k ≥ 2`), higher-uniformity lifted irrational non-jumps `9 * r! / (2 * r^r) * α_k`, infinitude of irrational non-jumps for every `r ≥ 3`, and concrete evaluations (`k = 2`).

### Shared Hypergraph Prerequisites (`PaperLib/Combinatorics/Hypergraph/`)

- `PaperLib/Combinatorics/Hypergraph/Lagrangian.lean`: uniform hypergraph Lagrangian polynomial and simplex maximum, partial derivatives, shift-links, and Frankl–Rödl pairwise weight averaging.
- `PaperLib/Combinatorics/Hypergraph/PartBlowup.lean`: vertex-weighted blow-ups, ceiling/floor asymptotic density realization of `r! * λ(G)`, uniform blow-up Lagrangian invariance, finite-subset induced subhypergraphs `induceFinset`, and Abel-summation star-replacement majorization.
- `PaperLib/Combinatorics/Hypergraph/SparseAlteration.lean`: locally sparse uniform hypergraphs (probabilistic deletion), Turán density spectra `Π_t^r`, `Π_fin^r`, `Π_∞^r`, and Erdős's `r`-partite extremal supersaturation theorem.
- `PaperLib/Combinatorics/Hypergraph/Jump.lean`: jump and non-jump Turán densities, Frankl–Rödl Turán-spectrum gap and finite-forbidden-family Lagrangian equivalences, and Erdős's jump theorem on `[0, r! / r^r)`.
- `PaperLib/Combinatorics/Hypergraph/JumpLifting.lean`: hypergraph cone extension and Peng's uniformity-lifting theorem for non-jumping Turán densities.
