# Monomial-size vs. Bit-complexity in Sums-of-Squares and Polynomial Calculus

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Tuomas Hakoniemi,
*Monomial-size vs. Bit-complexity in Sums-of-Squares and Polynomial Calculus* (`arXiv:2105.07525`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, intermediate lemmas, headline theorems, corollaries, and non-vacuity witnesses live
in `namespace Papers.arxiv_2105_07525` and are exported through
[`Papers/arxiv_2105_07525.lean`](Papers/arxiv_2105_07525/).

## Source & Attribution

- **Title**: *Monomial-size vs. Bit-complexity in Sums-of-Squares and Polynomial Calculus*
- **Author(s)**: Tuomas Hakoniemi
- **Copyright**: Copyright © 2021 Tuomas Hakoniemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07525 (`arXiv:2105.07525v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper establishes an exponential separation between **monomial-size** and **bit-complexity**
for both Sums-of-Squares (SOS) and Polynomial Calculus Resolution over `ℚ` (`PCR/ℚ`):

1. **Explicit constraint family `Q_n`** (`constraintsQ`): a system of polynomial equations over
   `n` blocks of `2n` twin Boolean variables (`QVar n := Fin n × Fin (2 * n)`), encoding a
   chain of repeated squarings of shifted Knapsack polynomials (`ksPoly`), starting from
   `ks_1 = 1/2`, linking `ks_{i+1} = ks_i^2`, and ending with `ks_n^2 = 0`.
2. **Upper bounds (Section 5)**: `Q_n` admits degree-`2` refutations of polynomial monomial-size
   in both `PCR/ℚ` (`≤ 400 * n ^ 4` monomials, Lemma 2) and SOS (`≤ 200 * n ^ 3` monomials,
   Lemma 3).
3. **Lower bounds via `S`-pseudoexpectations and Grigoriev's Knapsack theorem (Sections 2–4, 6–7)**:
   - A size-degree trade-off for SOS counting distinct significant monomials (Theorem 1 and
     Corollary 1).
   - `S`-pseudoexpectations for arbitrary finite monomial sets `S` (Definition 1), an Archimedean
     bound over `ℝ[S^2]` (Lemma 1), and hyperplane-separation soundness and completeness
     (Theorem 2).
   - An unconditional Lean 4 proof of Grigoriev's (2001a) linear SOS degree lower bound for
     `KNAPSACK(2n, n + ε)` (`0 < ε < 1`) via the Boolean Johnson-scheme harmonic decomposition,
     yielding `S`-pseudoexpectations whenever `S` has sub-exponential cardinality (Section 4).
   - An exponential trade-off between monomial-size and coefficient size in any SOS refutation of
     `Q_n` (Theorem 3), giving a `2^{Ω(n)}` bit-complexity lower bound for SOS (Corollary 2).
   - A height-sensitive SOS simulation of `R`-bounded `PCR/ℚ` refutations (Lemma 4), yielding an
     exponential size-or-height lower bound (Theorem 4) and a `2^{Ω(n)}` bit-complexity lower
     bound for `PCR/ℚ` (Corollary 3).

## Upstream Integrations

The formalization builds directly on `Mathlib` and `CslibFrontier` algebraic proof-complexity
carriers:

- `Cslib.Logic.PL.Algebraic.boolAxiom` / `boolAxioms` and `Cslib.Logic.PL.CNF.Literal` /
  `Cslib.Logic.PL.PCR.complementAxiom` / `PCR.axioms` for twin-variable Boolean and `PCR` axioms.
- `SOSRefutableInDegree.toCslibSOS`: bridges twin-variable SOS refutations to upstream
  `Cslib.Logic.PL.SOS.RefutableInDegree`.
- `PCRDerivation.toPCList_isProof` and `PCRDerivation.IsRefutation.one_mem_toPCList`: bridges
  DAG-structured `PCR/ℚ` derivations and refutations to upstream `Cslib.Logic.PL.PC.IsProof`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2105_07525.lean` | Public package entrypoint re-exporting all submodules. |
| `Papers/arxiv_2105_07525/Defs.lean` | Twin-variable Boolean ideal, monomial spans, `maxCoeffNorm`, bit-complexity, `SOSProof`/`SOSRefutation`, DAG `PCRDerivation`, `knapsackPoly`, `constraintsQ`, and upstream `Cslib`/`CslibFrontier` bridges. |
| `Papers/arxiv_2105_07525/HyperplaneSeparation.lean` | Finite-dimensional cone-vs-convex hyperplane separation (`exists_linearMap_separating_cone_convex`) and real PSD Gram sum-of-squares factorization (`posSemidef_exists_gram_sum`). |
| `Papers/arxiv_2105_07525/PseudoExpectation.lean` | `SPseudoExpectation` (Definition 1), Archimedean bound (Lemma 1), and soundness & completeness (Theorem 2). |
| `Papers/arxiv_2105_07525/SizeDegreeAux.lean` | Literal-restricted SOS proofs (`LSOSProof`), degree-preserving Boolean ideal closure, and literal combination lemma. |
| `Papers/arxiv_2105_07525/SizeDegree.lean` | Size-degree trade-off (Theorem 1) and distinct-monomial degree criterion (Corollary 1). |
| `Papers/arxiv_2105_07525/KnapsackHarmonic.lean` | Grigoriev's symmetric moment sequence `grigE`, bilinear form `grigBilin`, and Boolean Johnson-scheme harmonic decomposition (`upOp`, `downOp`, `exists_harmonic_decomp`). |
| `Papers/arxiv_2105_07525/KnapsackLowerBound.lean` | Unconditional Grigoriev (2001a) SOS degree lower bound for Knapsack (`not_sosRefutableInDegree_knapsack`) and Section 4 `S`-pseudoexpectation existence (`exists_sPseudoExpectation_knapsack`). |
| `Papers/arxiv_2105_07525/UpperBounds.lean` | Degree-`2` polynomial-size `PCR/ℚ` refutation (Lemma 2) and SOS refutation (Lemma 3) of `Q_n`. |
| `Papers/arxiv_2105_07525/SOSLowerBound.lean` | Pinpointed lift bound, SOS monomial-vs-coefficient lower bound (Theorem 3), and SOS `2^{Ω(n)}` bit-complexity lower bound (Corollary 2). |
| `Papers/arxiv_2105_07525/PCRLowerBound.lean` | `PCR/ℚ` monomial closure, SOS simulation of `R`-bounded `PCR/ℚ` (Lemma 4), height/monomial lower bound (Theorem 4), `PCR/ℚ` `2^{Ω(n)}` bit-complexity lower bound (Corollary 3), and non-vacuity witnesses. |

## Paper-to-Lean Result Mapping

All declarations below reside in `namespace Papers.arxiv_2105_07525`.

| Paper item (`ArXiv_Version.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (``, L133–135) | `exists_sosRefutation_degree_le_of_distinctSignificantMonomials` | `SizeDegree.lean` |
| Corollary 1 (``, L141–146) | `exp_le_significantMonomials_card` | `SizeDegree.lean` |
| Definition 1 (L262–268) | `SPseudoExpectation` | `PseudoExpectation.lean` |
| Lemma 1 (``, L275–280) | `exists_nonneg_sosDerives_sub` | `PseudoExpectation.lean` |
| Theorem 2 (``, L290–292) | `not_sosRefutableOver_iff_nonempty_sPseudoExpectation` | `PseudoExpectation.lean` |
| Section 4 Knapsack degree & `S`-pseudoexpectation (L318–364) | `not_sosRefutableInDegree_knapsack`, `knapsack_sos_degree_ge`, `knapsack_significantMonomials_ge`, `exists_sPseudoExpectation_knapsack` | `KnapsackLowerBound.lean` |
| Lemma 2 (L369–371) | `exists_pcrRefutation_constraintsQ_degree_two_poly_size` | `UpperBounds.lean` |
| Lemma 3 (L381–383) | `exists_sosRefutation_constraintsQ_rat_degree_two_poly_size`, `exists_sosRefutation_constraintsQ_degree_two_poly_size` | `UpperBounds.lean` |
| Theorem 3 (``, L420–422) | `sosRefutation_constraintsQ_lastLift_norm_ge`, `exists_const_sos_monomial_or_coeff_lower_bound` | `SOSLowerBound.lean` |
| Corollary 2 (``, L511–513) | `exists_const_sos_bitComplexity_lower_bound` | `SOSLowerBound.lean` |
| Lemma 4 (``, L535–541) | `pcr_sos_simulation` | `PCRLowerBound.lean` |
| Theorem 4 (L595–600) | `exists_const_pcr_height_lower_bound` | `PCRLowerBound.lean` |
| Corollary 3 (L620–622) | `exists_const_pcr_bitComplexity_lower_bound` | `PCRLowerBound.lean` |
| Unconditional non-vacuity witnesses | `witness_nonvacuous_sos_refutation`, `witness_nonvacuous_pcr_refutation`, `witness_nonvacuous_sPseudoExpectation` | `PCRLowerBound.lean` |
