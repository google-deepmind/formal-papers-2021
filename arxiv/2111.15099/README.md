# Trust the Critics: Generatorless and Multipurpose WGANs with Initial Convergence Guarantees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems from
Tristan Milne, Étienne Bilocq, and Adrian Nachman, *Trust the Critics: Generatorless and
Multipurpose WGANs with Initial Convergence Guarantees* (`arXiv:2111.15099v1`).

## Formalization Notes

Source: Tristan Milne, Étienne Bilocq, Adrian Nachman, *Trust the Critics: Generatorless and
Multipurpose WGANs with Initial Convergence Guarantees* (`arXiv:2111.15099v1`,
`TTC.tex`).

None.

## Source & Attribution

- **Title**: *Trust the Critics: Generatorless and Multipurpose WGANs with Initial Convergence Guarantees*
- **Author(s)**: Tristan Milne, Étienne Bilocq, Adrian Nachman
- **Copyright**: Copyright © 2021 Tristan Milne, Étienne Bilocq, Adrian Nachman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.15099 (`arXiv:2111.15099v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate lemmas, propositions, theorems, and proofs in
`TTC.tex` (`arXiv:2111.15099v1`) are formalized and proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `TTC.tex`:
- Theorem 2 involves the logarithmic horizon
  `N(θ) = ⌈log_{1 - θ}(1 - ℓ₀(T₀) / W₁(μ₀, ν))⌉ - 1`, which requires `0 < ℓ₀(T₀) < W₁(μ₀, ν)`
  so that the logarithm argument lies in `(0, 1)` and `N(θ) ≥ 0`. The main theorem
  `ttc_geometric_convergence` formalizes this non-degenerate regime, while
  `ttc_geometric_convergence_of_minTransportLength_eq` establishes geometric convergence for all
  `n ∈ ℕ` in the uniform-transport-length boundary case `0 < ℓ₀(T₀) = W₁(μ₀, ν)`.
- Neural-network training experiments, GAN architectures, and empirical FID/PSNR benchmarks in
  Sections 2 and 4 are computational/empirical evaluations outside the mathematical theorem scope.

## Module Overview

- [`Papers/arxiv_2111_15099.lean`](Papers/arxiv_2111_15099/): top-level export module importing all
  four paper modules.
- [`Basic.lean`](Papers/arxiv_2111_15099/Basic.lean):
  - Forward and inverse TTC step maps (`ttcStepMap`, `ttcInvMap`) and Borel measurability
    (`measurable_ttcStepMap`, `measurable_ttcInvMap`).
  - Minimal transport length `minTransportLength` (`TTC.tex`, Definition 1) and upper bound by
    `W₁(μ, ν)` (`minTransportLength_le_wassersteinEDist`).
  - Iterated TTC generator maps `ttcIterMap`, TTC measure-potential trajectories `IsTTCSequence`,
    and coherent recursive existence (`ttcMeasureSeq`, `ttcPotentialSeq`, `exists_isTTCSequence`).
  - Complementary slackness (`ae_sub_eq_dist_of_isKantorovichOptimalTransportMap`), gradient
    alignment along optimal transport directions (`ae_gradient_eq_transportDirection`,
    `ae_neg_gradient_eq_transportDirection`; `TTC.tex`, Lemma 1), and almost-everywhere uniqueness
    of Kantorovich potential gradients when `0 < minTransportLength Ω μ T₀`
    (`ae_gradient_eq_of_minTransportLength_pos`; `TTC.tex`, Lemma 3).
- [`SingleStep.lean`](Papers/arxiv_2111_15099/SingleStep.lean):
  - Full four-part one-step TTC theorem (`TTC.tex`, Theorem 1) for step sizes
    `0 ≤ η₀ < minTransportLength Ω μ T₀`:
    - Part (i): `isOneWassersteinKantorovichPotential_map_ttcStepMap` (`u₀` remains a Kantorovich
      potential for `(μ̃, ν)`).
    - Part (ii): `wassersteinEDist_map_ttcStepMap_toReal_eq` and
      `wassersteinEDist_map_ttcStepMap_eq_sub` (`W₁(μ̃, ν) = W₁(μ, ν) - η₀`).
    - Part (iii): `isKantorovichOptimalTransportMap_map_ttcStepMap` and
      `minTransportLength_sub_le_map_ttcStepMap` (`T₁ = T₀ ∘ g₀` is optimal with
      `ℓ₀(T₁) ≥ ℓ₀(T₀) - η₀`).
    - Part (iv): `map_ttcStepMap_absolutelyContinuous`, `rnDeriv_map_ttcStepMap_ae`,
      `exists_measurable_density_map_ttcStepMap`, and
      `exists_measurable_real_density_map_ttcStepMap` (absolute continuity and Jacobian
      change-of-variables density formula).
- [`Convergence.lean`](Papers/arxiv_2111_15099/Convergence.lean):
  - Logarithmic convergence horizon `ttcHorizon`, iterated optimal maps `ttcIterOptimalMap`,
    inductive trajectory invariants `isTTCSequence_inductive_properties`, multi-step initial
    geometric convergence `ttc_geometric_convergence`, and terminal horizon bound
    `ttc_wassersteinEDist_horizon_le` (`TTC.tex`, Theorem 2), plus uniform-length global
    convergence `ttc_geometric_convergence_of_minTransportLength_eq`.
- [`AdversarialReg.lean`](Papers/arxiv_2111_15099/AdversarialReg.lean):
  - Variational adversarial regularization objective `advRegObjective`, deterministic minimizer
    characterization along saturated segments `isMinOn_unique_advRegObjective_of_sub_eq_dist`,
    and almost-everywhere equivalence with one TTC step
    `ae_isMinOn_unique_advRegObjective_of_isCompact` (`TTC.tex`, Proposition 1).
