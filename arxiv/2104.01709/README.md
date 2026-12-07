# Constraint Programming to Discover One-Flip Local Optima of Quadratic Unconstrained Binary Optimization Problems (`arXiv:2104.01709v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, characterizations, matrix transformations, and worked example in Amit Verma and Mark Lewis, *Constraint Programming to Discover One-Flip Local Optima of Quadratic Unconstrained Binary Optimization Problems* (`arXiv:2104.01709v1`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Constraint Programming to Discover One-Flip Local Optima of Quadratic Unconstrained Binary Optimization Problems*
- **Author(s)**: Amit Verma, Mark Lewis
- **Copyright**: Copyright © 2021 Amit Verma, Mark Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01709 (`arXiv:2104.01709v1`); arXiv cs.AI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2104_01709.lean`](Papers/arxiv_2104_01709/): top-level umbrella module re-exporting all formalization leaves.
- [`Papers/arxiv_2104_01709/OneFlipLocalOptima.lean`](Papers/arxiv_2104_01709/OneFlipLocalOptima.lean):
  - Single-bit coordinate flip `flipCoord` (with injectivity `flipCoord_injective`), `r`-flip neighborhood `rFlipNeighborhood` (`Sᵣ(x)`), and one-flip neighborhood `oneFlipNeighborhood` (`S₁(x)`), bridged via `mem_oneFlipNeighborhood_iff_exists_flipCoord`, `oneFlipNeighborhood_eq_image_flipCoord`, and exact cardinality `ncard_oneFlipNeighborhood` (`|S₁(x)| = |ι|`).
  - One-flip and `r`-flip local maximization `IsOneFlipLocalMax` (Equation 1) and `IsRFlipLocalMax`, coordinate-wise equivalence `isOneFlipLocalMax_iff_forall_flipCoord`, and diagonal/off-diagonal QUBO decomposition `quboObj_eq_sum_diag_add_offDiag`.
  - Marginal flip expression `flipMargin` (`expr`), exact single-bit objective changes `quboObj_sub_flipCoord` and `quboObj_flipCoord_sub`, symmetric specialization `flipMargin_of_isSymm`, Equation (2) equivalence `isOneFlipLocalMax_iff_isolated`, Equation (3) equivalence `isOneFlipLocalMax_iff_margin_ineq`, and half-threshold reduction `isOneFlipLocalMax_iff_half_threshold`.
  - Sign characterization `isOneFlipLocalMax_iff_sign` (Lemma 1) and indifference case `quboObj_flipCoord_eq_of_flipMargin_eq_zero`.
  - Linear big-$M$ reformulation `SatisfiesBigMConstraints` (Equations 4–5), bridge to shared `Optimization.SatisfiesLowerBigM` (`satisfiesBigMConstraints_iff_forall_satisfiesLowerBigM`), pointwise equivalence `isOneFlipLocalMax_iff_satisfiesBigMConstraints`, and `x`-independent uniform big-$M$ theorems (`abs_flipMargin_le_of_isBinaryVec`, `isOneFlipLocalMax_iff_satisfiesBigMConstraints_of_uniform_bound`, `exists_pos_bigM_iff_isOneFlipLocalMax`).
  - Global optimality implications `isOneFlipLocalMax_of_isGlobalMax`, `isRFlipLocalMax_of_isGlobalMax` (for all `r : ℕ`), and equivalence `isGlobalMax_iff_forall_rFlipLocalMax`.
  - Complete verification of the three-variable upper-triangular example `exampleQ`: `isOneFlipLocalMax_exampleQ_iff_explicit_ineqs`, `quboObj_exampleQ_sol001_and_neighbors`, `quboObj_exampleQ_sol110_and_neighbors`, `isOneFlipLocalMax_exampleQ_sol001`, `isOneFlipLocalMax_exampleQ_sol110`, `isOneFlipLocalMax_exampleQ_iff`, `not_unique_isOneFlipLocalMax_exampleQ`, `satisfiesBigMConstraints_exampleQ_witnesses`, `isGlobalMax_exampleQ_sol001`, `not_isGlobalMax_exampleQ_sol110`, and `isRFlipLocalMax_exampleQ_sol110_two_not_three`.
- [`Papers/arxiv_2104_01709/LearningApproach.lean`](Papers/arxiv_2104_01709/LearningApproach.lean):
  - Variable bit-frequency calculation `freqZero` and `freqOne` (Algorithm 1), bounds (`freqZero_nonneg`, `freqOne_nonneg`, `freqZero_le_one`, `freqOne_le_one`), consensus characterizations (`freqZero_eq_one_iff`, `freqZero_eq_zero_iff`, `freqOne_eq_one_iff`, `freqOne_eq_zero_iff`), partition identity `freqZero_add_freqOne`, and threshold mutual exclusivity `not_both_freq_ge_of_half_lt` for `α > 1 / 2`.
  - Soft-constraint diagonal matrix perturbations `favorDelta`, `favorMatrix` (`Q₁`), and `escapeMatrix` (`Q₂`) (Algorithm 2), anti-symmetry `favorMatrix_add_escapeMatrix`, exact objective shifts (`quboObj_favorMatrix_sub`, `quboObj_escapeMatrix_sub`, `quboObj_favorMatrix_add_escapeMatrix`, and `α = 1` consensus shifts `quboObj_favorMatrix_sub_of_alpha_one`, `quboObj_escapeMatrix_sub_of_alpha_one`), single-variable flip-margin and flip-incentive shifts (`favorMatrix_flipMargin_of_freqOne_ge`, `escapeMatrix_flipMargin_of_freqOne_ge`, `favorMatrix_flipMargin_of_freqZero_ge`, `escapeMatrix_flipMargin_of_freqZero_ge`, and `quboObj_favorMatrix_flipCoord_sub_of_freqOne_ge` / `freqZero_ge` and `escapeMatrix` counterparts), and strict constraint enforcement for large `δ` (`eq_one_of_isOneFlipLocalMax_favorMatrix_of_large_delta`, `eq_zero_of_isOneFlipLocalMax_favorMatrix_of_large_delta`, `eq_zero_of_isOneFlipLocalMax_escapeMatrix_of_large_delta`, `eq_one_of_isOneFlipLocalMax_escapeMatrix_of_large_delta`).
  - Elite-set diversity and quality metrics `meanHammingDist` (`μ_d`) and `meanQuboObj` (`μ_Obj`) from Section 3 (`meanHammingDist_nonneg`, `meanHammingDist_eq_zero_of_card_le_one`, `meanHammingDist_le`, exact binary frequency-variance identity `meanHammingDist_eq_two_mul_card_mul_sum_freq`, tight bound `meanHammingDist_le_half_card_mul_of_isBinaryVec`, `meanQuboObj_le_of_forall_le`, `le_meanQuboObj_of_forall_le`), plus concrete `Fin 3` joint non-vacuity and sharpness witnesses (`learning_exampleQ_localOptima_metrics_witness`, `learning_algorithm1_algorithm2_witness`).

## Scope Notes

- Formalizes all mathematical definitions, characterizations, Lemma 1, the linear big-$M$ reformulation, global-to-$r$-flip optimality, Algorithms 1–2, elite-set diversity and quality metrics ($\mu_d$ and $\mu_{\mathrm{Obj}}$), and the three-variable worked example in Sections 1–3 of `arXiv:2104.01709v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3's remaining content consists purely of empirical Python/solver runtime measurements and ORLIB benchmark tables (Tables 1–2).
- See [Formalization Notes](#formalization-notes) for a formalization note regarding the uniqueness claim in the three-variable example of Section 1.

## Formalization Notes

1. **Non-uniqueness of the one-flip local optimum in the three-variable worked example (`onefliplocaloptimav9.tex:251`, Section 1)**
   - **Source statement**: For the three-variable upper-triangular matrix
     $$Q = \begin{bmatrix} -4 & 12 & -12 \\ 0 & -8 & -8 \\ 0 & 0 & 9 \end{bmatrix},$$
     Section 1 (`onefliplocaloptimav9.tex:251`) states: *"Solving yields a single one-flip local optima $\hat{x}$ given by $[0,0,1]$."*
   - **Discrepancy**: The binary vector $\hat{x} = [1, 1, 0]$ is also a one-flip local optimum of $Q$. Direct substitution into the three one-flip optimality constraints (`onefliplocaloptimav9.tex:247-249`) yields:
     - $-8(1) - 12(1) + 12(0) + 24(1)(1) - 24(1)(0) = 4 \geq -4$,
     - $-12(1) - 16(1) + 8(0) + 24(1)(1) - 16(1)(0) = -4 \geq -8$,
     - $12(1) + 8(1) + 18(0) - 24(1)(0) - 16(1)(0) = 20 \geq 9$.
     Equivalently, $\hat{x} = [1, 1, 0]$ achieves objective value $0$, which strictly exceeds the objective values of all three of its one-flip neighbors $[0, 1, 0]$ ($-8$), $[1, 0, 0]$ ($-4$), and $[1, 1, 1]$ ($-11$). Exhaustive evaluation over $\{0, 1\}^3$ shows that $Q$ has exactly two one-flip local optima: $[0, 0, 1]$ (with objective value $9$) and $[1, 1, 0]$ (with objective value $0$).
   - **Formalization**:
     - Counterexample verified in [`Papers/arxiv_2104_01709/OneFlipLocalOptima.lean`](Papers/arxiv_2104_01709/OneFlipLocalOptima.lean): `Papers.arxiv_2104_01709.quboObj_exampleQ_sol110_and_neighbors`, `Papers.arxiv_2104_01709.isOneFlipLocalMax_exampleQ_sol110`, and `Papers.arxiv_2104_01709.isOneFlipLocalMax_exampleQ_iff_explicit_ineqs`.
     - Explicit disproof of uniqueness (`¬ ∃! x, IsOneFlipLocalMax exampleQ x`) and sharp two-solution classification verified in `Papers.arxiv_2104_01709.not_unique_isOneFlipLocalMax_exampleQ` and `Papers.arxiv_2104_01709.isOneFlipLocalMax_exampleQ_iff`.
