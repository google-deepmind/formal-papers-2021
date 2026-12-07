# Efficient estimation of Pauli observables by derandomization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hsin-Yuan Huang, Richard Kueng, and John Preskill,
*Efficient estimation of Pauli observables by derandomization* (`arXiv:2103.07510v1`),
formalizing all mathematical definitions, lemmas, theorems, algorithms, and analytical
examples in Sections 2–4 and Appendices A–C unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient estimation of Pauli observables by derandomization*
- **Author(s)**: Hsin-Yuan Huang, Richard Kueng, John Preskill
- **Copyright**: Copyright © 2021 Hsin-Yuan Huang, Richard Kueng, John Preskill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07510v1 (`arXiv:2103.07510v1`); DOI: https://doi.org/10.1103/PhysRevLett.127.030503
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, lemma, theorem, algorithm, and
analytical case study in `arXiv:2103.07510v1` (Sections 2–4, Appendix A, Appendix B, and the
modified/weighted cost function definitions and completion identities in Appendix C), proved
unconditionally under standard Lean axioms. The empirical quantum-chemistry numerical
simulations (Section 5, Figure 2, Table 1, and the Lanczos ground-state energy benchmarks for
$\mathrm{H}_2$, $\mathrm{LiH}$, $\mathrm{BeH}_2$, $\mathrm{H}_2\mathrm{O}$, and
$\mathrm{NH}_3$ in Appendix C) are computational experiments rather than mathematical theorems
and are not formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2103_07510`, exported via
`Papers/arxiv_2103_07510.lean`, building on canonical upstream carriers from `Mathlib`,
`PaperLib.InformationTheory.Coding.StabilizerCode.Defs` (`InformationTheory.Coding.PauliOp`),
and `CslibFrontier` (`Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.POVM`,
`Cslib.Quantum.POVM.measureDensity`, `Cslib.Probability.PMF.pi`, and
`Cslib.Probability.HasBoundedDifferences`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2103_07510/Defs.lean` | Single-/multi-qubit Pauli bases and observables, `PauliOp` matrix representation, `pauliExpectation`, compatibility `o ⊳ p`, weight `w(o)`, suffix weight `w_{¬k}(o)`, hitting count `h(o; P)`, and confidence bound `Conf_ε(O; P)`. |
| `Papers/arxiv_2103_07510/Measurement.lean` | $n$-qubit tensor-product Pauli measurement POVMs, single- and $M$-shot outcome distributions on density matrices, empirical averages `ω̂_ℓ`, and unbiasedness (Section 2 & Appendix B.1). |
| `Papers/arxiv_2103_07510/Concentration.lean` | Single-observable Hoeffding tail bound, Appendix B.1 union-bound lemma (Lemma 2), and Section 2 Lemma 1. |
| `Papers/arxiv_2103_07510/Randomized.lean` | Uniform hitting probability `3^{-w(o)}`, expected hitting count, exact expected confidence bound (Eq. (5)), and Section 3 Theorem 1. |
| `Papers/arxiv_2103_07510/Derandomization.lean` | Exact conditional expectation derivation (Eq. (6), Appendix B.2), Algorithm 1, Theorem 2, and Appendix C cost functions. |
| `Papers/arxiv_2103_07510/Examples.lean` | Appendix A.1 (many local observables), Appendix A.2 (two global strings `[Y,…,Y]` / `[Z,…,Z]`), Appendix A.3 (imbalanced global non-example), and Bell-state joint non-vacuity witnesses. |

## Correspondence with Source Results

| Source item (`arXiv:2103.07510v1`) | Lean declaration (`Papers.arxiv_2103_07510.*`) |
| :--- | :--- |
| Section 2, Eq. (1) & Eq. (3) | `pauliExpectation`, `confBound`, `confBound_eq_sum_prod_one_sub_nu` |
| Section 2, Eq. (2) & Appendix B.1, Eqs. (B1)–(B3) | `pauliMeasurementPOVM`, `empiricalMean`, `expect_marginalSign_of_hits`, `expect_empiricalMean_of_hittingCount_pos` |
| Appendix B.1, Lemma 2 | `prob_exists_abs_empiricalMean_sub_ge_le`, `prob_max_abs_empiricalMean_sub_ge_le` |
| Section 2, Lemma 1 (Eqs. (3)–(4)) | `confidence_bound_guarantee`, `hittingCount_pos_of_confBound_le` |
| Section 3, Eq. (5) | `prob_uniform_hits`, `expect_hittingCount_uniform`, `expectedConfBound_eq` |
| Section 3, Theorem 1 | `randomized_pauli_estimation_guarantee` |
| Section 4, Eq. (6) & Appendix B.2 (Eqs. (B7)–(B11)) | `condExpFormula`, `condExpConfBound_eq_formula` |
| Section 4, Algorithm 1 | `derandomize` |
| Section 4, Theorem 2 | `derandomization_promise`, `derandomization_promise_of_greedy` |
| Appendix A.1 (Many local observables) | `derandomized_confBound_le_half_delta`, `derandomized_many_local_observables` |
| Appendix A.2 (Few global observables) | `derandomize_two_global_strings`, `confBound_derandomize_two_global_strings` |
| Appendix A.3 (Imbalanced global non-example) | `derandomize_imbalanced_ignores_first`, `derandomize_imbalanced_strictly_suboptimal` |
| Appendix C (Modified & weighted cost functions, Eqs. (C8)–(C9), (C12)) | `modifiedPotential`, `modifiedCost`, `weightedCost`, `modifiedCost_eq_confBound_complete` |
