# Subspace Detours Meet Gromov-Wasserstein

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Subspace Detours Meet Gromov-Wasserstein* (`arXiv:2110.10932v1`), verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`): all sound compiled definitions, theorems, and propositions are proved in full, the unrooted Hadamard–Wasserstein objective in Section 3.4 is amended via `Real.sqrt` / `TauCeti.gromovWassersteinEDist 2`, and two compiled claims that do not hold under their stated hypotheses — Proposition 1 and Theorem 3 — admit formal counterexamples on genuine carriers satisfying every standing and local hypothesis alongside explicit non-vacuity witnesses (see `## Formalization Notes`).

## Formalization Notes

This document records the statement discrepancy repaired during formalization and the two compiled claims in Clément Bonet, Nicolas Courty, François Septier, and Lucas Drumetz, *Subspace Detours Meet Gromov-Wasserstein* (`arXiv:2110.10932v1`), that do not hold under their stated hypotheses, together with the Lean 4 counterexamples verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unrooted Hadamard–Wasserstein Definition vs. Triangle Inequality (Repaired)

- **Source location**: Section 3.4 (`neurips_2021.tex:395`, Hadamard–Wasserstein definition) and Proposition 5, item (2) (`neurips_2021.tex:414`; proof `appendix.tex:283`), `arXiv:2110.10932v1`.
- **Note**: The Section 3.4 definition (`neurips_2021.tex:395`) defines $\mathcal{HW}(\mu,\nu)$ without an outer square root as
  $$\mathcal{HW}(\mu,\nu) = \inf_{\gamma \in \Pi(\mu,\nu)} \iint \|x \odot x' - y \odot y'\|_2^2\,\mathrm{d}\gamma(x,y)\,\mathrm{d}\gamma(x',y'),$$
  whereas Proposition 5 item (2) asserts that $\mathcal{HW}$ is a pseudometric (in particular, satisfies the triangle inequality), citing Theorem 16 of Chowdhury–Mémoli (2019), which establishes the triangle inequality for the $L^p$-rooted $p$-Gromov–Wasserstein distance. Later equations (`appendix.tex:324,557`) consistently write $\mathcal{HW}^2$ for the unrooted double integral.
- **Counterexample (unrooted definition)**: `Papers.arxiv_2110_10932.hadamardWassersteinSq_not_triangle` and `Papers.arxiv_2110_10932.hadamardWassersteinSq_exists_not_triangle` (`Papers/arxiv_2110_10932/HadamardWasserstein.lean`). On $\mathbb{R}^1$ with Dirac measures $\mu = \delta_0$, $\rho = \delta_1$, and $\nu = \delta_2$, the unrooted objective evaluates to $1 + 9 = 10 < 16$.
- **Formalization**: Taking the outer square root (defining `Papers.arxiv_2110_10932.hadamardWassersteinEDist` via `TauCeti.gromovWassersteinEDist 2`) restores the triangle inequality and yields all three parts of Proposition 5 (`prop5_attainment`, `prop5_pseudometric`, `prop5_axis_reflection_invariant`, and `hadamard_invariant_maps_iff`). Independently, the discrete tensor-product formula in Appendix D (Proposition 7, `appendix.tex:557,574`) holds for the squared energy `hadamardWassersteinSq`.

---

### 2. Optimality of the Monge–Knothe Coupling in $\Pi_{E,F}(\mu,\nu)$

- **Source location**: Proposition 1 (`neurips_2021.tex:291-296`, proof `appendix.tex:7-23`), `arXiv:2110.10932v1`.
- **Claim as stated**: For $\mu \in \mathcal{P}(\mathbb{R}^p)$, $\nu \in \mathcal{P}(\mathbb{R}^q)$, and subspaces $E \subset \mathbb{R}^p$, $F \subset \mathbb{R}^q$, if $\pi_{\mathrm{MK}} = \gamma_{E,F}^* \otimes \gamma_{E^\bot\times F^\bot \mid E \times F}^*$ is formed from an $(E, F)$-optimal GW plan $\gamma_{E,F}^*$ and conditional plans $\gamma_{E^\bot\times F^\bot \mid E \times F}^*((x_E, y_F), \cdot)$ that are optimal for the GW problem between the conditional distributions $\mu_{E^\bot \mid E}(x_E, \cdot)$ and $\nu_{F^\bot \mid F}(y_F, \cdot)$, then $\pi_{\mathrm{MK}} \in \arg\min_{\gamma \in \Pi_{E,F}(\mu,\nu)} \iint L(x, x', y, y')\,\mathrm{d}\gamma(x,y)\,\mathrm{d}\gamma(x',y')$.
- **Reason for failure**: In `appendix.tex:15-21`, the conditional GW optimality hypothesis compares two couplings on a single fiber $(x_E, y_F) = (x_E', y_F')$, i.e., when $(x_E, y_F)$ and $(x_E', y_F')$ coincide. However, the double integral over $\gamma_{E,F}^* \otimes \gamma_{E,F}^*$ includes off-diagonal cross-fiber pairs $(x_E, y_F) \neq (x_E', y_F')$. Because $L(x, x', y, y')$ couples $x$ with $x'$ and $y$ with $y'$ nonlinearly (unlike the linear Wasserstein-2 cost $\|x-y\|_2^2 = \|x_E-y_F\|_2^2 + \|x_{E^\bot}-y_{F^\bot}\|_2^2$ on shared-dimension subspaces), fiberwise GW-optimal conditionals need not minimize the cross-fiber terms in the double integral, even when $\gamma_{E,F}^*$ and every conditional GW-optimal plan are unique.
- **Formal counterexample & non-vacuity witness** (`Papers/arxiv_2110_10932/SubspaceCounterexample.lean`):
  - **Squared Euclidean distance-GW** (`Papers.arxiv_2110_10932.prop1_refuted_distanceGW`): on $\mathbb{R}^2$ with $E = F = \mathrm{span}\{(1,0)\}$, taking discrete measures with two distinct fibers along $E$ (weights $2/3, 1/3$ at $x_E = 0, 1$) and two-point unequal-weight conditionals $(1/3, 2/3)$ at $(0, 100)$ over $x_E = 0$ and $(1, 3)$ vs. $(-1, -3)$ over $x_E = 1$, both $\gamma_{E,F}^*$ and the fiberwise distance-GW optimal conditionals are unique (forcing total squared distortion $24320000/81$), while splitting mass on the second fiber within $\Pi_{E,F}(\mu,\nu)$ achieves squared distortion $21761600/81 < 24320000/81$.
  - **Euclidean inner-product GW** (`Papers.arxiv_2110_10932.prop1_refuted_innerGW`): on $\mathbb{R}^2$ with $E = F = \mathrm{span}\{(1,0)\}$, uniform 4-point distributions at $\{(0,10), (0,20), (1,1), (1,2)\}$ and $\{(0,10), (0,20), (1,-1), (1,-2)\}$ have unique $\gamma_{E,F}^*$ and unique fiberwise inner-GW optimal conditionals yielding squared distortion $1250$, whereas flipping the $(1,1)$ fiber matching to $(1,-2), (2,-1)$ stays in $\Pi_{E,F}(\mu,\nu)$ with strictly smaller squared distortion $9009/8 < 1250$.
  - **Joint non-vacuity witness**: `Papers.arxiv_2110_10932.subspaceDetour_standing_nonvacuous` proves that all standing and local hypotheses of Proposition 1 (probability measures on $\mathbb{R}^2$, finite second moments, nontrivial subspaces $E, F$, unique $(E, F)$-optimal plan $\gamma_{E,F}^*$, Markov kernel $\gamma_{E^\bot\times F^\bot \mid E \times F}^*$ that is $\gamma_{E,F}^*$-a.e. fiberwise GW-optimal, and membership of `mongeKnothePlan` in `subspaceProjCouplings`) hold jointly.
- **Downstream results not formalized**: none (Proposition 2, Propositions 3–4, and Section 3.4 are logically independent of Proposition 1 and are proved in full).

---

### 3. Convergence of Degenerated Hadamard–Wasserstein Plans to the Alternate Knothe–Rosenblatt Map

- **Source location**: Theorem 3 (`neurips_2021.tex:436-438`, proof `appendix.tex:319-547`), `arXiv:2110.10932v1`.
- **Claim as stated**: Let $\mu, \nu$ be compactly supported, Lebesgue-absolutely-continuous probability measures on $\mathbb{R}^d$ with finite fourth moments, let $\gamma_t$ be optimal couplings for the degenerated Hadamard–Wasserstein problem $\mathcal{HW}_t$ with positive weights tending to $0$, and let $\gamma_K = (\mathrm{Id} \times T_K)_\# \mu$ where $T_K$ is the alternate Knothe–Rosenblatt map defined via conditional 1D inner-GW optimal rearrangements (Theorem 2). Then $\gamma_t$ converges weakly to $\gamma_K$ as $t \to 0^+$ (and inducing maps $T_t$ converge to $T_K$ in $L^2(\mu)$).
- **Reason for failure**: In Part 2 of `appendix.tex` (`appendix.tex:389-395`), the proof integrates $(x_2 x_2' - y_2 y_2')^2$ against $\gamma^{2\mid 1}((x_1,y_1),\cdot) \otimes \gamma^{2\mid 1}((x_1',y_1'),\cdot)$ and invokes 1D inner-GW optimality of $\gamma_K^{2\mid 1}$ (an optimality property defined for identical marginals on a single fiber $(x_1, y_1) = (x_1', y_1')$) as a pointwise lower bound for **all** distinct pairs $(x_1, y_1), (x_1', y_1')$. Just as in Proposition 1, cross-fiber products $(x_1, y_1) \neq (x_1', y_1')$ can strictly decrease the coordinate-$2$ objective when different fibers have incompatible relative orientations. Moreover, unlike the additive quadratic cost in Theorem 1, a non-alternate-KR coupling can preserve the exact coordinate-$1$ matching with zero coordinate-$1$ distortion while achieving strictly smaller coordinate-$2$ Hadamard distortion across fibers.
- **Formal counterexample & non-vacuity witness** (`Papers/arxiv_2110_10932/HadamardCounterexample.lean`):
  - On $\mathbb{R}^2$, set $\mu = \mathrm{Unif}([1,2] \times [1,2])$ (`ceMu`) and $\nu = \mathrm{Unif}(([1,7/4] \times [1,2]) \cup ((7/4,2] \times [-2,-1]))$ (`ceNu`). Both are compactly supported, Lebesgue-absolutely-continuous probability measures with finite fourth moments.
  - Every map $T_K$ satisfying `IsAlternateKRMap 2 ceMu ceNu T_K` agrees $\mu$-a.e. with `Papers.arxiv_2110_10932.ceAltKRMap` ($x \mapsto (x_1, x_2)$ if $x_1 \le 7/4$, else $(x_1, -x_2)$; `isAlternateKRMap_ceAltKRMap`, `ae_eq_ceAltKRMap_of_isAlternateKRMap`), whose coordinate-$2$ distortion is $49/6$.
  - Meanwhile, the competitor map `ceCompMap` ($x \mapsto (x_1, x_2)$ if $x_1 \le 7/4$, else $(x_1, x_2 - 3)$) satisfies $\mu.\mathrm{map}(\mathrm{ceCompMap}) = \nu$, incurs zero coordinate-$1$ distortion, and achieves strictly smaller coordinate-$2$ distortion $255/32 < 49/6$.
  - Consequently, for every weight function $\lambda_t > 0$ with $\lambda_t \to 0^+$, every $\mathcal{HW}_t$-optimal plan $\gamma_t$ has coordinate-$2$ distortion at most $255/32$, so neither $\gamma_t \to \gamma_K$ weakly nor $T_t \to T_K$ in $L^2(\mu)$ can hold (`Papers.arxiv_2110_10932.ceMu_ceNu_refute_thGWKR` and `Papers.arxiv_2110_10932.thGWKR_refuted`).
  - **Joint non-vacuity witness**: `Papers.arxiv_2110_10932.thGWKR_standing_nonvacuous` exhibits $\mu, \nu, \lambda(t) = t, T_K = \mathrm{ceAltKRMap}$, and $\mathcal{HW}_t$-optimal plans $\gamma_t$ jointly satisfying every hypothesis of Theorem 3.
- **Downstream results not formalized**: none (Appendix D discrete tensor-product and gradient formulas are logically independent of Theorem 3 and are proved in full).

## Source & Attribution

- **Title**: *Subspace Detours Meet Gromov-Wasserstein*
- **Author(s)**: Clément Bonet, Nicolas Courty, François Septier, Lucas Drumetz
- **Copyright**: Copyright © 2021 Clément Bonet, Nicolas Courty, François Septier, Lucas Drumetz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10932 (`arXiv:2110.10932v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Statement Repair Summary

- **Unrooted Hadamard–Wasserstein definition (Section 3.4, `neurips_2021.tex:395` vs `414`, `arXiv:2110.10932v1`)**:
  Section 3.4 defines $\mathcal{HW}(\mu,\nu)$ without an outer square root while Proposition 5 item (2) asserts the triangle inequality. `Papers.arxiv_2110_10932.hadamardWassersteinSq_not_triangle` exhibits Dirac measures on $\mathbb{R}^1$ where the unrooted squared functional violates the triangle inequality ($1 + 9 < 16$). Replacing it by the $L^2$ square-root extended pseudometric `Papers.arxiv_2110_10932.hadamardWassersteinEDist` (`TauCeti.gromovWassersteinEDist 2`) repairs the statement and restores all three parts of Proposition 5 (`prop5_attainment`, `prop5_pseudometric`, `prop5_axis_reflection_invariant`, and `hadamard_invariant_maps_iff`). See `## Formalization Notes`.

## Module Map

Root import module: `Papers/arxiv_2110_10932.lean` (`Papers.arxiv_2110_10932`).

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Background.lean` | §2.3 (Theorem 2, Vayer Thm 4.2.4), App. B.2 (Theorem 4, Billingsley Thm 2.8) | `billingsley_prod_tendsto`, `innerGW1D_optimal_quantile_or_anti`, `increasingRearrangement`, `decreasingRearrangement` |
| `KnotheMap.lean` | §2.1 (Knothe–Rosenblatt rearrangement) | `initProj`, `lastProj`, `prefixProj`, `knotheMap`, `knotheCoupling`, `knotheMap_triangular`, `knotheMap_monotone_last`, `isCoupling_knotheCoupling`, `knotheMap_symm_comp_ae_eq_id` |
| `KnotheBrenierAux.lean` | §2.1 (Theorem 1 helpers) | `splitPrefixEquiv`, `glueWithKernel`, `quantileCouplingKernel`, `wassersteinEDist_sq_eq_integral_quantileCoupling`, `tendsto_integral_wassersteinSq_cond`, `exists_competitor_coupling` |
| `KnotheBrenier.lean` | §2.1 (Theorem 1, Carlier–Galichon–Santambrogio) | `degeneratedQuadCost`, `knotheToBrenier_tendsto_probabilityMeasure`, `knotheToBrenier_tendsto`, `knotheToBrenier_L2_tendsto` |
| `GaussianGW.lean` | §3.3 (Gaussian GW Monge map, Salmona–Delon–Desolneux Thm 4.1), App. A.2 (Gaussian-restricted GW) | `distSqKernel`, `innerKernel`, `IsGaussianCoupling`, `gaussianRestrictedGWSq`, `gaussian_gw_distortion_eq_covariance_formula`, `frobenius_norm_sq_crossCov_le`, `salmonaMongeMap`, `gaussianRestrictedGW_optimal_mongeMap`, `gaussianInnerGW_optimal_mongeMap`, `exists_salmonaMongeMap` |
| `SubspaceDetour.lean` | §2.2, §3.1–3.2 (Proposition 2, App. A.1) | `subspaceProdEquiv`, `subspaceOptimalPlans`, `subspaceProjCouplings`, `gwSubspaceOptimalPlans`, `orthCondKernel`, `mongeIndependentPlan`, `mongeKnothePlan`, `diffSubspaceGWInf`, `prop2_distanceGW_subspace_invariant`, `prop2_distanceGW_subspace_translation_invariant`, `prop2_distanceGW_subspace_linearIsometry_invariant`, `prop2_innerGW_subspace_invariant` |
| `SubspaceCounterexample.lean` | §3.2 (Proposition 1, App. A.1) | `prop1_refuted_distanceGW`, `prop1_refuted_innerGW`, `subspaceDetour_standing_nonvacuous` |
| `GaussiansAux.lean` | §3.3, App. A.2 (orthonormal block basis & Schur conditionals) | `orthBasisMatrix`, `basisSubspace`, `subspaceSchur`, `gaussian_subspace_marginals_and_cond`, `blockLowerTriangular_mul_cov_mul_transpose`, `miFactorMatrix_mul_cov_mul_transpose`, `mkSubspaceFiberKernel` |
| `Gaussians.lean` | §3.3, App. A.2 (Propositions 3 & 4) | `mkCrossBlock`, `mkBlockMatrix`, `gaussianMKMatrix`, `gaussianMKMap`, `prop3_gaussian_mk_transport_map`, `exists_prop3_gaussian_mk_transport_map`, `miCrossCov`, `miJointCov`, `prop4_gaussian_mi_covariance`, `exists_prop4_gaussian_mi_covariance` |
| `HadamardWasserstein.lean` | §3.4 (Hadamard–Wasserstein loss, objective, degenerated cost, Proposition 5), App. C.1 (Proposition 6) | `hadamardMul`, `hadamardLoss`, `hadamardWassersteinEDist`, `hadamardWassersteinSq_not_triangle`, `degeneratedHadamardCost`, `prop5_attainment`, `prop5_pseudometric`, `prop5_axis_reflection_invariant`, `hadamard_invariant_maps_iff`, `appendix_hadamard_geodesic` |
| `HadamardCounterexample.lean` | §3.4 (Theorem 3), App. C.2 | `IsAlternateKRMap`, `ceMu`, `ceNu`, `ceAltKRMap`, `isAlternateKRMap_ceAltKRMap`, `ae_eq_ceAltKRMap_of_isAlternateKRMap`, `thGWKR_standing_nonvacuous`, `ceMu_ceNu_refute_thGWKR`, `thGWKR_refuted` |
| `DiscreteHW.lean` | App. D (Discrete Hadamard–Wasserstein, Proposition 7) | `discreteProbMeasure`, `IsDiscreteCoupling`, `discreteCouplingMeasure`, `discreteHWTensor`, `discreteHWTensorProd`, `discreteHWEnergy`, `hadamardWassersteinSq_discrete_eq_iInf`, `discreteHW_tensor_product_eq`, `discreteHW_degenerated_remark`, `hasFDerivAt_discreteHWEnergy`, `hasGradientAt_discreteHWEnergy` |

## Figures and Computational Remarks

Figures `figures/moons/Fig_moons.png` (§3.1, Figure 1), `figures/subspace_mesh.png` and `figures/GW_mesh.png` (§4, mesh matching figures), and `figures/degenerated_coupling.png` (App. D, degenerated coupling figure) are empirical/illustrative plots summarizing numerical experiments (two-moons PCA projection, FAUST 3D mesh matching benchmarks, and empirical degenerated couplings on 30 Gaussian samples) and contain no formal mathematical definitions or theorems. The matrix-multiplication operation count remark in Appendix D (`appendix.tex:614-616`) records the asymptotic $O(d(n^2 m + m^2 n))$ arithmetic cost of evaluating the tensor-product expression formalized in `discreteHW_tensor_product_eq`.
