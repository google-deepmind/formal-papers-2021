# Online Primal-Dual Algorithms with Predictions for Packing Problems (`arXiv:2110.00391`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Nguyen Kim Thang and Christoph Durr, *Online Primal-Dual Algorithms with
Predictions for Packing Problems* (`arXiv:2110.00391`) in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

**Scope summary:** All sound definitions, configuration LP duality, submodular smoothness and
scaling bounds (Lemma 4 and the `r(η) ≥ 1 / (1 + η) ≥ 1 - η` bound), and the entire Section 3
Ad-Auctions framework (Algorithm 2, Lemma 5, Lemma 6, dual feasibility, and Theorem 2) are proved
unconditionally under standard Lean axioms. For the Section 2 general packing framework, five
compiled claims (Lemma 1, Lemma 2, Lemma 3, Theorem 1, and Proposition 1) do not hold as stated in
`arXiv:2110.00391`; each is accompanied by a direct `0`-sorry disproof theorem under standard Lean
axioms (and the sound sub-parts of Lemmas 2 and 3 are proved separately).

## Source & Attribution

- **Title**: *Online Primal-Dual Algorithms with Predictions for Packing Problems*
- **Author(s)**: Nguyen Kim Thang, Christoph Durr
- **Copyright**: Copyright © 2021 Nguyen Kim Thang, Christoph Durr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00391 (`arXiv:2110.00391v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2110_00391.lean`: root export module importing all four submodules.
- `Papers/arxiv_2110_00391/Defs.lean`: packing problem model, multilinear extension (built directly
  on `Cslib.BitString.multilinearExtension`), coordinatewise partial derivatives and differentiability
  API, Definition 1 (`IsLocallySmooth`), configuration LP and weak duality (`config_weak_duality`),
  product-distribution feasibility (`isConfigPrimalFeasible_prodDist`), row sparsity `d`, row
  divergence `ρ`, scaling ratio `r(η)`, and the causal online packing algorithm model
  (`OnlinePackingAlg`).
- `Papers/arxiv_2110_00391/Submodular.lean`: bridge between
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and `TauCeti.IsSubmodular`, linear-objective
  identities (`isLocallySmooth_modularSum`, `scalingRatio_modularSum`), Lemma 4
  (`isLocallySmooth_of_monotone_submodular`), gradient anti-monotonicity
  (`partialDeriv_multilinearExt_antitone_of_submodular`), and the submodular scaling bounds
  (`inv_one_add_le_scalingRatio_of_submodular`, `one_sub_le_scalingRatio_of_submodular`).
- `Papers/arxiv_2110_00391/PackingRefutations.lean`: exact continuous-time ODE formalization of
  Algorithm 1 (`algo1YTraj`, `algo1AlphaTraj`, `hasDerivAt_algo1YTraj`, `hasDerivAt_algo1AlphaTraj`,
  `existsUnique_algo1StopTime`, `algo1Run`), proof of the sound second dual constraint
  (`algo1_dual_second_constraint`), formal disproofs of Lemma 1, Lemma 2, Lemma 3, Theorem 1, and
  Proposition 1, and a standing-hypothesis non-vacuity witness
  (`packing_standing_hypotheses_nonvacuous`).
- `Papers/arxiv_2110_00391/AdAuctions.lean`: complete Section 3 formalization — primal/dual LP and
  weak duality (`adAuction_weak_duality`), parameter `C = (1 + R_max)^{η / R_max}`, Algorithm 2
  (`adAuctionStep`, `adAuctionState`, `adAuctionRun`, `adAuctionScaledX`), Lemma 5
  (`adAuction_alpha_lower_bound`), Lemma 6 (`adAuction_primal_feasible_approx`,
  `adAuction_scaled_primal_feasible`), dual feasibility (`adAuction_dual_feasible`), Theorem 2
  consistency, robustness, and asymptotic limits (`adAuction_unscaled_consistent`,
  `adAuction_unscaled_robust`, `adAuction_scaled_robust`, `adAuction_scaled_consistent`,
  `adAuction_robustness_tendsto`, `adAuction_scaled_consistency_tendsto`), a scaling sharpness
  witness (`adAuction_scaled_not_strictly_consistent_witness`), and a non-vacuity witness
  (`adAuction_nonvacuous`).

## Upstream Library Reuse

- `CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension`:
  `Cslib.BitString.multilinearExtension`, `Cslib.BitString.eval_multilinearExtension`, and
  `Cslib.BitString.eval_multilinearExtension_eq_sum`.
- `CslibFrontier.Algorithms.Lean.Submodular.Basic`:
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `Cslib.Algorithms.Lean.Submodular.modularSum`,
  `Cslib.Algorithms.Lean.Submodular.isSubmodular_modularSum`,
  `Cslib.Algorithms.Lean.Submodular.marginalGain`, and
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular.sub_le_sum_marginalGain_full_of_monotone`.
- `TauCeti.Order.Lattice.Submodular`: `TauCeti.IsSubmodular`.

## Formalization Notes

All five Section 2 claims below that do not hold as stated are disproved directly by `0`-sorry
theorems under standard Lean axioms satisfying all standing and local hypotheses of
`arXiv:2110.00391` (jointly inhabited by
`Papers.arxiv_2110_00391.packing_standing_hypotheses_nonvacuous`). No downstream results are omitted
without a direct disproof — every compiled Section 2 claim that fails as stated has an explicit
disproof theorem, and every sound Section 2 sub-result and all of Section 3 are formalized in full.

1. **Universal online impossibility for Theorem 1 (`thm:packing`, `main.tex:252-262`) and
   Proposition 1 (`prop:max-submodular`, `main.tex:825-829`, `arXiv:2110.00391`):** The divergence
   parameter `ρ = max_i max_{e, e' : b_{i,e'} > 0} b_{i,e} / b_{i,e'}` (`main.tex:253-256`)
   depends solely on the packing constraint matrix `b` and does not constrain ratios of objective
   profits `w_e / w_{e'}`. On a family of single-resource, unit-size (`b_{0,e} = 1`, hence `ρ = 1`
   and `d = N`) strictly positive linear (hence monotone submodular and `(1, 1)`-locally-smooth)
   instances with geometrically growing profits `w_j = (2N)^{j+1}` for `j < k` and `1` for `j ≥ k`
   and feasible prediction `x^pred = 0`, prefix causality forces every online algorithm to have
   worst-case competitive ratio at most `3 / (2N)` for every causal `OnlinePackingAlg`, every
   `0 < η ≤ 1`, and every `c > 0` (`Papers.arxiv_2110_00391.refute_theorem_packing`,
   `Papers.arxiv_2110_00391.refute_proposition_max_submodular`), which drops below any
   `Ω(1 / ln(1 + N / η))` bound for sufficiently large `N`.
2. **Algorithm 1 continuous-time update and Section 2 lemmas (`lem:bound-alpha`,
   `main.tex:522-536`; `lem:packing-primal-feasible`, `main.tex:619-621`; Lemma 3,
   `main.tex:688-690`, `arXiv:2110.00391`):** In Algorithm 1's pseudocode box (`main.tex:476-484`),
   the differential update lines for `α_i` are commented out in the TeX source, while the proof
   body (`main.tex:558, 731`) explicitly uses the ODE
   `dα_i/dτ = (b̄_{i,e} α_i + ∇_e F(y) / (d ρ)) · (b̄_{i,e} / ∇_e F(y))`. Our formalization
   implements this exact continuous-time ODE (verified by `hasDerivAt_algo1YTraj`,
   `hasDerivAt_algo1AlphaTraj`, and `existsUnique_algo1StopTime`). Under this update:
   - In Lemma 1 (`lem:bound-alpha`, `main.tex:522-536`), `∇_e F(y)` appears outside the exponential
     while `α_i` persists across arrivals with arbitrary profit jumps; on `m = 1, n = 2, b = (1, 1),
     w = (1, 100), η = 1, λ = μ = 1, x^pred = 0`, at the start of element 2 we have `α_0 = 1 < 100`
     (`Papers.arxiv_2110_00391.refute_lemma_bound_alpha`).
   - In Lemma 2 (`lem:packing-primal-feasible`, `main.tex:619-621`), on `m = 1, n = 3, b = (1, 1, 1),
     w = (1, 100, 10000), η = 1, x^pred = 0`, Algorithm 1 produces `∑_e x_e > 1/2 + 1/4 + 1/4 = 1`
     (`Papers.arxiv_2110_00391.refute_lemma_packing_primal_feasible`). Independently, even with
     unit weights `w = (1, 1)`, `b = (1, 1/2)`, `η = 1/5`, and infeasible prediction
     `x^pred = (1, 1)`, the `b̄_{i,e}` branch does not scale the infeasible suffix by `1 / η` and
     violates `∑_e b_{0,e} x_e ≤ 1`
     (`Papers.arxiv_2110_00391.refute_lemma_packing_primal_feasible_infeasible_pred`). The
     product-distribution half (`main.tex:677-684`) is sound and proved in
     `Papers.arxiv_2110_00391.isConfigPrimalFeasible_prodDist`.
   - In Lemma 3 (unlabeled dual feasibility, `main.tex:688-690`), for `η = 1/2` on `m = 1, n = 1,
     b = (1), w = (1), x^pred = 0`, scaling `b̄_{0,0} = 2` stops the loop at `α_0 = 1/2 < 1 = β_0`
     (`Papers.arxiv_2110_00391.refute_lemma_packing_dual_feasible`). Independently, even at
     `η = 1`, a non-submodular `(1/5, 0)`-locally-smooth objective with `f(∅) = 0, f({0}) = f({1})
     = 1, f({0,1}) = 10` on `b = I_2` allows `∇_0 F(y)` to increase after element 0 completes,
     leaving `α_0 = 5 < 45 = β_0`
     (`Papers.arxiv_2110_00391.refute_lemma_packing_dual_feasible_eta_one`). The second dual
     constraint (`main.tex:695-700`) is sound and proved in
     `Papers.arxiv_2110_00391.algo1_dual_second_constraint`.
3. **Section 3 Ad-Auctions scaling and consistency (`lem:ad-auctions-primal-feasibility`,
   `main.tex:999-1001`; Theorem 2, `main.tex:1024-1027`, `arXiv:2110.00391`):** Algorithm 2's
   unscaled allocation `x` satisfies `(1 + R_max)`-approximate primal feasibility
   (`adAuction_primal_feasible_approx`), exact `(1 - η)`-consistency
   (`adAuction_unscaled_consistent`), and `(1 - 1/C)`-robustness (`adAuction_unscaled_robust`).
   Scaling `x` by `1 / (1 + R_max)` yields a strictly feasible allocation (`adAuctionScaledX`,
   `adAuction_scaled_primal_feasible`) that is `(1 - 1/C) / (1 + R_max)`-robust
   (`adAuction_scaled_robust`, with limit `1 - e^{-η}` as `R_max → 0⁺` in
   `adAuction_robustness_tendsto`) and `(1 - η) / (1 + R_max)`-consistent
   (`adAuction_scaled_consistent`, with limit `1 - η` as `R_max → 0⁺` in
   `adAuction_scaled_consistency_tendsto`). For fixed `R_max > 0`, scaling by `1 / (1 + R_max)`
   scales consistency by the same factor, so the strictly feasible scaled allocation need not
   achieve `(1 - η) · P(I)` for small `η` (witnessed by
   `Papers.arxiv_2110_00391.adAuction_scaled_not_strictly_consistent_witness` on `B = 1, b = 1/2,
   R_max = 1/2, η = 1/10`).

## Compiled Source Coverage

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`def:max-local-smooth`, L224-233) | `IsLocallySmooth` | Formalized |
| Theorem 1 (`thm:packing`, L252-262) | `refute_theorem_packing` | Formally refuted |
| Algorithm 1 (`algo:packing`, L458-494) | `algo1BBar`, `algo1YTraj`, `algo1AlphaTraj`, `algo1StopTime`, `algo1Step`, `algo1Run` | Formalized |
| Lemma 1 (`lem:bound-alpha`, L522-536) | `refute_lemma_bound_alpha` | Formally refuted |
| Lemma 2 (`lem:packing-primal-feasible`, L619-621) | `refute_lemma_packing_primal_feasible`, `refute_lemma_packing_primal_feasible_infeasible_pred`; `isConfigPrimalFeasible_prodDist` (sound half) | Formally refuted (sound half proved) |
| Lemma 3 (unlabeled dual feasibility, L688-690) | `refute_lemma_packing_dual_feasible`, `refute_lemma_packing_dual_feasible_eta_one`; `algo1_dual_second_constraint` (sound half) | Formally refuted (sound half proved) |
| Lemma 4 (`lem:sub-max-locally-smooth`, L790-793) | `isLocallySmooth_of_monotone_submodular` | Proved |
| Proposition 1 (`prop:max-submodular`, L825-829) | `refute_proposition_max_submodular`; `inv_one_add_le_scalingRatio_of_submodular`, `one_sub_le_scalingRatio_of_submodular` (scaling bound proved) | Formally refuted (scaling bound proved) |
| Algorithm 2 (`algo:ad-auctions`, L915-943) | `adAuctionStep`, `adAuctionState`, `adAuctionRun`, `adAuctionScaledX` | Formalized |
| Lemma 5 (`lem:alpha`, L946-951) | `adAuction_alpha_lower_bound` | Proved |
| Lemma 6 (`lem:ad-auctions-primal-feasibility`, L999-1001) | `adAuction_primal_feasible_approx`, `adAuction_scaled_primal_feasible` | Proved |
| Theorem 2 (unlabeled ad-auctions theorem, L1024-1027) | `adAuction_unscaled_consistent`, `adAuction_unscaled_robust`, `adAuction_scaled_robust`, `adAuction_scaled_consistent`, `adAuction_robustness_tendsto`, `adAuction_scaled_consistency_tendsto` | Proved |
