# Nonlinear Inequalities with Double Riesz Potentials (`arXiv:2106.03581v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz, *"Nonlinear Inequalities with Double Riesz Potentials"* (`arXiv:2106.03581v1`, *Potential Analysis*, 2021).

## Formalization Notes

- **Large-radius guard in Proposition 5.1 (`Nonexistence.lean`)**: The displayed statement of Proposition 5.1 in the paper omits a lower bound on $R$, although Remark 1.2 notes $R \gg 1$ and the proof requires large $R$. In `eq_zero_ae_or_exists_annulus_integral_ge_sublinear`, we include the hypothesis $R \ge 1$, which is mathematically necessary since bounded continuous solutions fail the unguarded small-$R$ bound.
- **Standing nonnegativity convention in Lemmas 5.2–5.3 (`RieszAsymptotics.lean`)**: Because `rieszPotentialOfReal` applies `ENNReal.ofReal` to its input, Lemmas 5.2 and 5.3 explicitly record the paper's standing nonnegativity convention `0 ≤ᵐ[volume] v` so that `rieszPotentialOfReal` faithfully represents $I_\gamma * v$.
- **Dimension generalization**: While Section 1 of the paper states $N \ge 2$, all formalized definitions and theorems hold for all $N \ge 1$ with $0 < \alpha < N$ and $0 < \beta < N$.
- **Global pointwise decay in Propositions 5.4–5.7 (`OptimalExistence.lean`)**: The explicit radial constructions establish global pointwise bounds matching the asymptotic $\limsup_{|x| \to \infty}$ decay rates stated in Propositions 5.4–5.7.

## Source & Attribution

- **Title**: *Nonlinear Inequalities with Double Riesz Potentials*
- **Author(s)**: Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, Vitaly Moroz
- **Copyright**: Copyright © 2021 Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03581 (`arXiv:2106.03581v1`); DOI: https://doi.org/10.1007/s11118-021-09962-9; *Potential Analysis* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, corollary, and theorem in `main.tex` (Sections 1–5) is formalized in `Papers/arxiv_2106_03581/` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Working on `EuclideanSpace ℝ (Fin N)` equipped with Lebesgue measure `volume`, `0 < α < N`, `0 < β < N`, and `p, q > 0`, the formalization establishes the complete existence and nonexistence characterization for nonnegative locally integrable solutions of

$$u \ge I_\alpha * \bigl((I_\beta * u^p) u^q\bigr) \quad \text{a.e. in } \mathbb{R}^N,$$

where $I_\gamma(x) = A_{N,\gamma} \lVert x \rVert^{-(N - \gamma)}$ is the normalized Riesz potential of order $\gamma \in (0, N)$ built directly on `TauCeti.rieszPotential` and `TauCeti.rieszPotentialConst`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2106_03581/Preliminaries.lean) | Sections 1–2 (Eqs. (1)–(3), Lemmas 2.1–2.2, Eq. (8), Proposition 2.3) | `rieszPotentialENN`, `rieszPotentialOfReal`, `normalizedRieszBochner`, `MemRieszWeightedL1`, `doubleRieszPotential`, `IsDoubleRieszSolution`, `ae_rieszPotentialOfReal_lt_top_iff_memRieszWeightedL1`, `exists_setLIntegral_annulus_rieszPotentialOfReal_rpow_ge`, `eq_zero_ae_of_le_div_or_le_div_sub_one` |
| [`PositivityPrinciple.lean`](Papers/arxiv_2106_03581/PositivityPrinciple.lean) | Section 3 (Lemma 3.1, Proposition 3.3, Corollary 3.4) | `nonlocal_positivity_principle_ball_ofReal`, `exists_nonlocal_positivity_principle`, `exists_integral_sq_ge_mul_rpow_ball`, `IsDoubleRieszSolution.exists_mul_annulus_rpow_sq_le` |
| [`Nonexistence.lean`](Papers/arxiv_2106_03581/Nonexistence.lean) | Section 4 & Section 5 (Propositions 4.1–4.5, Proposition 5.1) | `eq_zero_ae_of_add_lt_one`, `eq_zero_ae_of_one_le_add_le_div`, `eq_zero_ae_of_gt_dim_and_one_lt_le_div`, `eq_zero_ae_of_gt_dim_and_eq_one`, `eq_zero_ae_of_lt_one_and_le_sub_mul`, `lt_sublinear_decay_exponent`, `eq_zero_ae_or_exists_annulus_integral_ge_sublinear` |
| [`RieszAsymptotics.lean`](Papers/arxiv_2106_03581/RieszAsymptotics.lean) | Section 5 (Lemmas 5.2–5.3) | `exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_le`, `exists_rieszPotentialOfReal_le_one_add_norm_rpow`, `exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_div_log_le`, `exists_rieszPotentialOfReal_le_one_add_norm_mul_log` |
| [`OptimalExistence.lean`](Papers/arxiv_2106_03581/OptimalExistence.lean) | Section 5 & Section 1 (Propositions 5.4–5.7, Theorem 1.1) | `exists_radial_solution_of_gt_div`, `exists_radial_solution_of_sublinear_subcritical`, `exists_radial_solution_of_eq_dim_eq_one`, `exists_radial_solution_of_eq_div_lt_one`, `exists_nontrivial_doubleRieszSolution_iff` |
