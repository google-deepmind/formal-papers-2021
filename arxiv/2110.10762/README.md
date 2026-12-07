# Asynchronous parareal time discretization for partial differential equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the theoretical results in Frédéric Magoulès and Guillaume Gbikpi-Benissan, *Asynchronous parareal time discretization for partial differential equations* (`arXiv:2110.10762v1`).

## Source & Attribution

- **Title**: *Asynchronous parareal time discretization for partial differential equations*
- **Author(s)**: Frédéric Magoulès, Guillaume Gbikpi-Benissan
- **Copyright**: © 2021 the author(s), licensed under CC BY 4.0
- **Source**: https://arxiv.org/abs/2110.10762 (`arXiv:2110.10762v1`); arXiv cs.DC / cs.NA / math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, propositions, and corollaries from Sections 2, 3, and 4 of `arXiv:2110.10762v1` are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 reports empirical supercomputer benchmarks (SGI Altix ICE / MPI heat-equation timings) and is outside the deductive scope of the formalization.

## Module Structure

- [`Papers/arxiv_2110_10762.lean`](Papers/arxiv_2110_10762/): Root module importing the three formalization files.
- [`Papers/arxiv_2110_10762/AsyncIteration.lean`](Papers/arxiv_2110_10762/AsyncIteration.lean): Section 2:
  - Multi-argument asynchronous iterative sequence (`asyncIter`, Eqs. (2), (5)), classical schedule conditions (`InfiniteUpdates`, `UnboundedDelays`, `CausalDelays`, Eqs. (3)–(4)), and synchronous specialization (`syncIter`, `asyncIter_eq_syncIter`).
  - Weighted maximum norm (`weightedMaxNorm`, Eq. (6)) and equivalence with the standard product sup norm for unit weights (`weightedMaxNorm_ones_eq_norm`).
  - Nested-box capture lemma (`eventually_mem_nestedSet`), El Tarazi's (1982) weighted-maximum-norm contraction theorem (`el_tarazi_convergence`, Theorem 1), and Bertsekas's (1983) nested-set convergence theorem (`bertsekas_convergence`, Theorem 2).
- [`Papers/arxiv_2110_10762/PararealModel.lean`](Papers/arxiv_2110_10762/PararealModel.lean): Section 3.1 and Proposition 1:
  - Exact sequential fine trajectory (`pararealRef`), interface continuity characterization (`SatisfiesInterfaceCond`, Eq. (10)), and synchronous Parareal scheme (`pararealInit`, `syncParareal`, Eq. (11)).
  - Block lower-bidiagonal linear system operator $A$ (`pararealSystemOp`), coarse preconditioner $M$ (`pararealPrecondOp`), explicit inverse $M^{-1}$ (`pararealPrecondInv`), and preconditioned Richardson equivalence (`syncParareal_eq_richardson`, Eq. (1)).
  - Two-argument asynchronous Parareal fixed-point mapping (`asyncPararealMap`, Eq. (13)), asynchronous Parareal iteration (`asyncParareal`, Eq. (12)), fixed-point equivalence (`asyncPararealMap_fixedPoint_iff`), and Proposition 1 (`asyncParareal_nested_sets`) with finite-time termination (`asyncParareal_finite_termination`, `syncParareal_finite_termination`).
- [`Papers/arxiv_2110_10762/ConvergenceAndPerformance.lean`](Papers/arxiv_2110_10762/ConvergenceAndPerformance.lean): Sections 3.2 and 4:
  - Synchronous Parareal maximum-norm error bound (`syncParareal_error_bound`, Theorem 3), asymptotic factor limit (`tendsto_syncContractionFactor_atTop`), and convergence criterion (`syncParareal_convergence`, Corollary 1).
  - Asynchronous Parareal maximum-norm error bound (`asyncParareal_error_bound`, Theorem 4), convergence criterion (`asyncParareal_convergence`, Corollary 2), and nonlinear/subdomain-dependent extension (`nonlinear_asyncParareal_convergence`).
  - Distributed computational cost formulas (`seqCost`, `syncIdealCost`, `syncCost`, Eq. (21)), average communication overhead reduction (`syncCost_avg_overhead`, Proposition 2), and distributed async-Parareal cost (`iterCount`, `maxIterCount`, `asyncCost`, Proposition 3).
  - Contraction factor comparison (`alpha_le_asyncAlpha`, `alpha_lt_asyncAlpha`, Proposition 4), finite-$p$ speedup bound (`speedup_le_bound`, Corollary 3), asymptotic strong-scaling limits (`tendsto_syncSpeedup_atTop`, `tendsto_asyncSpeedup_atTop`, `tendsto_relativeSpeedup_atTop`), and intended-domain non-vacuity verification (`intended_domain_joint_witness`).

## Formalization Notes

- **Proposition 2 (`syncCost_avg_overhead`)**: The closed-form reduction of the double sum $\sum_{l=1}^{k} \sum_{j=l+1}^{p-1} \overline{\mathcal{C}}_{C,G}$ to $k\bigl(p - 1 - \frac{k+1}{2}\bigr)\overline{\mathcal{C}}_{C,G}$ holds in the parallel regime $k + 1 \le p$ (i.e., $k < p$). At the boundary $k = p$, the $l = p$ inner sum is empty ($0$) whereas the closed-form formula includes a negative contribution $-1/2$; the Lean statement therefore includes the explicit guard `k + 1 ≤ p`.
- **Proposition 4 (`alpha_le_asyncAlpha`, `alpha_lt_asyncAlpha`)**: The non-strict comparison $\alpha \le \widetilde{\alpha}$ is formalized unconditionally under $\widetilde{\alpha} < 1$ (`alpha_le_asyncAlpha`). The strict inequality $\alpha < \widetilde{\alpha}$ (`alpha_lt_asyncAlpha`) includes the explicit guard `G ≠ 0` (implicitly used in the paper's proof when dividing by $\|\mathcal{G}\|$), since at $\mathcal{G} = 0$ with $0 < \|\mathcal{F}\| < 1$ one has $\alpha = \widetilde{\alpha} = \|\mathcal{F}\|$.
- **Corollary 3 (`speedup_le_bound`)**: The finite-$p$ relative speedup bound makes explicit the domain and positivity conventions used in the paper's proof: `2 ≤ p`, `1 ≤ k`, `k + 1 ≤ p` (from Proposition 2), `k ≤ maxIterCount P kTilde` (corresponding to $\kappa(\widetilde{k}) \ge k$), and cost-parameter conditions (`0 ≤ cG`, `0 < cF + cG`, `0 ≤ cBarCG`) ensuring a strictly positive denominator.
