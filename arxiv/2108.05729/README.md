# Model Spaces Invariant Under Composition Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** P. Muthukumar and Jaydeb Sarkar
- **Title:** *Model spaces invariant under composition operators*
- **Journal:** *Canadian Mathematical Bulletin* (2022), DOI `10.4153/s0008439522000236`
- **arXiv Version:** `arXiv:2108.05729v1`
- **Umbrella Module:** `Papers.arxiv_2108_05729` (`Papers/arxiv_2108_05729.lean`)
- **Namespace:** `Papers.arxiv_2108_05729`

## Source & Attribution

- **Title**: *Model spaces invariant under composition operators*
- **Author(s)**: P. Muthukumar, Jaydeb Sarkar
- **Copyright**: Copyright © 2022 P. Muthukumar, Jaydeb Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05729 (`arXiv:2108.05729v1`); DOI: https://doi.org/10.4153/s0008439522000236; Canadian Mathematical Bulletin
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all five sections of `arXiv:2108.05729v1`. Every definition, lemma, remark, example, and theorem in the paper (aside from the open problem posed in Question 3.3) is proved unconditionally without external megatheorems or open-conjecture hypotheses.

The formalization works directly on the boundary Hardy Hilbert space `TauCeti.HardySpace` ($H^2(\mathbb{D}) \cong H^2(\mathbb{T})$ on `UnitAddCircle`), holomorphic disk extensions `TauCeti.HardySpace.diskFunction` on the open unit disk `Metric.ball (0 : ℂ) 1`, composition operators `TauCeti.HardySpace.compositionOp` constructed via the Littlewood subordination principle, analytic Toeplitz multipliers `TauCeti.toeplitz` over `TauCeti.hardyMultiplierAlgebra`, inner multipliers `TauCeti.IsInnerMultiplier`, and countable (finite or infinite) Blaschke multipliers `TauCeti.IsBlaschkeMultiplier`.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Results |
| :--- | :--- | :--- |
| Section 1 & Section 2 | `Papers/arxiv_2108_05729/BeurlingInvariant.lean` | Invariant subspace lattice $\mathrm{Lat}\, T$ (`operatorLat`) and reducing subspaces (`IsReducingSubspace`); Beurling subspaces $\theta H^2(\mathbb{D})$ (`beurlingSubspace`) and model spaces $\mathcal{Q}_\theta = (\theta H^2(\mathbb{D}))^\perp$ (`innerModelSpace`); Beurling characterizations of $\mathrm{Lat}\, M_z$ (`mem_operatorLat_hardyShift_iff`) and $\mathrm{Lat}\, M_z^*$ (`mem_operatorLat_hardyBackwardShift_iff`); disk classes $\mathcal{S}(\mathbb{D}) \subsetneq H^\infty(\mathbb{D}) \subsetneq H^2(\mathbb{D})$ and removable-singularity holomorphic quotients (`HasHolomorphicQuotientIn`); Theorem 2.1 (`beurlingSubspace_mem_operatorLat_compositionOp_tfae`); disk self-map criterion for nonconstant linear fractional transformations (`mapsTo_linearFractionalMap_ball_iff`). |
| Section 3 | `Papers/arxiv_2108_05729/FiniteDimensional.lean` | Generalized Szegő kernel basis and dimension $\sum_{i=1}^m n_i$ for general finite-Blaschke model spaces (`multiPoleModelSpaceBasis`, `finrank_innerModelSpace_multiPoleBlaschkeMultiplier`); affine self-map coefficient bound (Equation (1.1), `norm_add_norm_le_one_of_affine_mapsTo_ball`); Theorem 3.1 (`innerModelSpace_singlePoleBlaschkeMultiplier_mem_operatorLat_iff`); Remark 3.2 (`innerModelSpace_singlePole_zero_one_eq_span`, `innerModelSpace_singlePole_zero_one_mem_operatorLat`); Example 3.4 (`innerModelSpace_originAndPointBlaschkeMultiplier_mem_operatorLat_iff`). |
| Section 4 | `Papers/arxiv_2108_05729/LinearFractional.lean` | Douglas range-inclusion criterion and Lemma 4.1 (`innerModelSpace_mem_operatorLat_iff_exists_quotient_clm`); Cowen's adjoint formula $C_\varphi^* = M_g C_\sigma M_h^*$ (Theorem 4.2, `adjoint_compositionOp_linearFractionalMap`); constant-symbol model-space invariance (`innerModelSpace_mem_operatorLat_compositionOp_const_iff`, `innerModelSpace_mem_operatorLat_compositionOp_const_iff_of_ne_bot`); affine duality Theorem 4.3 (`innerModelSpace_mem_operatorLat_affine_tfae`); Shapiro's adjoint formula Lemma 4.4 (`diskFunction_adjoint_compositionOp_linearFractionalMap_of_zero`, `diskFunction_adjoint_compositionOp_linearFractionalMap_div`); origin-vanishing linear-fractional duality Theorem 4.5 (`innerModelSpace_mem_operatorLat_linearFractionalMap_tfae`). |
| Section 5 (Beurling & Blaschke criteria) | `Papers/arxiv_2108_05729/BlaschkeMultiplicity.lean` | Identity-map characterization for universal Beurling invariance (Theorem 5.1, `forall_beurlingSubspace_mem_operatorLat_iff_eqOn_id`); interior fixed-point invariance rigidity (`beurlingSubspace_mem_operatorLat_iff_eqOn_comp_of_fixedPt`, `eq_circle_smul_one_of_beurlingSubspace_mem_operatorLat_half`); unimodular-constant characterization Theorem 5.2 (`forall_selfMap_beurlingSubspace_mem_operatorLat_iff`); zero-multiplicity criterion Theorem 5.4 for general finite and infinite Blaschke products (`blaschke_beurlingSubspace_mem_operatorLat_compositionOp_iff`). |
| Section 5 (model-space & reducing applications) | `Papers/arxiv_2108_05729/Applications.lean` | Irreducibility of the unilateral forward shift $M_z$ (`isReducingSubspace_hardyShift_iff`); extremal model-space invariance Theorem 5.3 (`forall_innerModelSpace_mem_operatorLat_iff_eqOn_id`, `forall_selfMap_innerModelSpace_mem_operatorLat_iff`); single-pole reducing-subspace classification Theorem 5.5 (`isReducingSubspace_innerModelSpace_singlePole_iff`, `isReducingSubspace_innerModelSpace_singlePole_iff_exists`); concrete non-degenerate finite- and infinite-dimensional benchmarks (`benchmark_originAndPoint_nonAffineMobius`, `benchmark_singlePole_cubic_affine_vs_reducing`, `benchmark_singularInner_parabolicLFT`). |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2108_05729
```

## Formalization Notes

**Paper:** P. Muthukumar and Jaydeb Sarkar, *Model spaces invariant under composition operators*, Canadian Mathematical Bulletin (2022), DOI `10.4153/s0008439522000236` (`arXiv:2108.05729v1`).

Two minor boundary conventions that are implicit in the informal exposition are made explicit in the Lean statements:

1. **Theorem 3.1 (single-pole Blaschke model spaces):** In the paper, Theorem 3.1 states the affine-map characterization for $\theta(z) = \left(\frac{z - \alpha}{1 - \bar{\alpha} z}\right)^n$ with $\alpha \in \mathbb{D}$ and $n \in \mathbb{N}$ (taking $n \ge 1$), and its piecewise formula covers $\alpha = 0, n > 1$ and $\alpha \neq 0$, while Remark 3.2 immediately addresses the remaining case $(\alpha, n) = (0, 1)$, where $\mathcal{Q}_z = \mathbb{C} \cdot 1$ is invariant under every composition operator $C_\varphi$. In Lean (`innerModelSpace_singlePoleBlaschkeMultiplier_mem_operatorLat_iff` in `Papers/arxiv_2108_05729/FiniteDimensional.lean`), because `ℕ` includes `0`, the statement makes the domain explicit via `(hn : 1 ≤ n)` and `(hcase : α = 0 → 1 < n)`, while the $(\alpha, n) = (0, 1)$ case is formalized separately as Remark 3.2 (`innerModelSpace_singlePole_zero_one_eq_span`, `innerModelSpace_singlePole_zero_one_mem_operatorLat`).
2. **Section 4 constant-symbol remark (invariance under $C_c$):** Immediately following Theorem 4.2, the paper remarks that for a constant holomorphic self-map $\varphi \equiv c$, $\mathcal{Q}_\theta \in \mathrm{Lat}\, C_\varphi$ if and only if $\theta(0) = 0$. When $\theta$ is a unimodular constant, $\mathcal{Q}_\theta = \{0\}$ is trivially invariant under every $C_\varphi$ even though $\theta(0) \neq 0$. In Lean (`Papers/arxiv_2108_05729/LinearFractional.lean`), `innerModelSpace_mem_operatorLat_compositionOp_const_iff` states the full equivalence `innerDiskFunction θ 0 = 0 ∨ innerModelSpace θ = ⊥`, and `innerModelSpace_mem_operatorLat_compositionOp_const_iff_of_ne_bot` provides the $\theta(0) = 0$ characterization for every nontrivial model space $\mathcal{Q}_\theta \neq \bot$.

Question 3.3 is an open research problem rather than a claimed theorem and is therefore not formalized as a theorem; the accompanying finite-Blaschke generalized Szegő kernel basis and dimension formula from Section 3 are formalized in `Papers/arxiv_2108_05729/FiniteDimensional.lean` (`multiPoleModelSpaceBasis`, `finrank_innerModelSpace_multiPoleBlaschkeMultiplier`).
