# Cryptanalysis of the Privacy-Preserving Ride-Hailing Service TRACE

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Deepak Kumaraswamy and Srinivas Vivek, *Cryptanalysis of the Privacy-Preserving Ride-Hailing Service TRACE* (`arXiv:2111.05238`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with Lemma 1 formally refuted under TRACE's `k_3`-bit mask bounds (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Cryptanalysis of the Privacy-Preserving Ride-Hailing Service TRACE*
- **Author(s)**: Deepak Kumaraswamy, Srinivas Vivek
- **Copyright**: Copyright © 2021 Deepak Kumaraswamy, Srinivas Vivek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05238 (`arXiv:2111.05238v2`); DOI: https://doi.org/10.1007/978-3-030-92518-5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the algebraic cryptanalysis of the TRACE privacy-preserving ride-hailing protocol (Wang et al., 2018) presented in Sections 2 and 3 of `arXiv:2111.05238`:

1. **TRACE protocol semantics and correctness (Section 2)**: 2D quadtree geometry, the Eq. (1) oriented edge-test functional `S_j`, the Eq. (2) security parameter constraints, Step 3 permutation-invariant quadrant checking, and Step 7 circle-range distance checking.
2. **Attack 1 — Quadtree recovery (Section 3.1, refuting Claim 1)**: Elimination of the 24 shared masks `a_{jh}` (Eqs. (3)–(8)), derivation of the linear modular equations (Eqs. (9)–(15)), exact algebraic rank proofs for the `28 × 16` 2-node system (`rank ≤ 13`), the `84 × 24` 3-node system (`rank = 23` on three sibling subquadrants), and the `168 × 32` 4-node block system (`rank = 32` on every four-child quadtree split and on non-rectangular quadrilaterals), full quadtree and secret recovery via Algorithm 1, and refutation of Claim 1 with statistical distance `1`.
3. **Modified TRACE countermeasure and Lemma 1 (Section 3.1)**: Proof that replacing the 24 shared masks `a_{jh}` with `24 m` fresh `k_3`-bit masks `a_{ijh}` preserves Step 3 correctness, together with a formal refutation of Lemma 1 under TRACE's `k_3`-bit mask range (deterministic injectivity, statistical distance `1`, and probability-1 passive recovery) and a positive one-time-pad counterpart showing perfect secrecy when masks are uniform over all of `ZMod p` (at the cost of Step 3 correctness).
4. **Attack 2 — RV and RC location recovery (Section 3.2, refuting Claims 2 and 3)**: Permutation inversion (Eq. (18)), linear elimination of `r_{ij}, α` (Eq. (19)), exact scaling/permutation invariance of Algorithm 2's candidate sets `S_i`, the bound `|S_i| ≤ 24`, recovery of RV locations as well as RC pick-up and take-off locations, refutations of Claims 2 and 3 with statistical distance `1` between distinct locations inside the same quadrant, and proof that independent masks `r_{ij1} ≠ r_{ij2}` violate Step 3 correctness.

Empirical runtime benchmarks from Section 4 (Tables 2 and 3, SageMath timings) are experimental measurements rather than mathematical theorems and are not formalized.

## Formalization Notes

1. **Lemma 1 (`main.tex:541–543`, `arXiv:2111.05238`)**: The paper claims that modifying Step 1 of TRACE to sample `24 m` fresh `k_3`-bit masks `a_{ijh}` (preserving Step 3 correctness, `Papers.arxiv_2111_05238.step3_quadrant_test_fresh_iff`) provides information-theoretic security against any passive adversary. However, sharing the multiplicative secret `s ∈ (ZMod p)ˣ` across entries while bounding `a_{ijh} < A ≪ α`—specifically under TRACE's `k_3`-bit mask bounds `(M α + A)(M^2 α + A) < p` and `(M^2 + M + 1) A ≤ α`—allows cross-multiplying `(EN_{ij1}, EN_{ij5})` and `(EN_{ij2}, EN_{ij6})` to recover every coordinate deterministically. Consequently, the modified ciphertext map `(N, s, a) ↦ EN` is deterministically injective on positive-coordinate quadtrees (`Papers.arxiv_2111_05238.modifiedTrace_freshSmallMasks_injective`), yielding disjoint ciphertext supports (`Papers.arxiv_2111_05238.modifiedTrace_freshSmallMasks_disjoint_support`), maximal statistical distance `1` (`Papers.arxiv_2111_05238.modifiedTrace_freshSmallMasks_dist_eq_one`), failure of both `PerfectlySecret` and `CiphertextIndist` (`Papers.arxiv_2111_05238.lemma1_refutation_not_perfectlySecret`), and exact probability-1 passive recovery (`Papers.arxiv_2111_05238.lemma1_refutation_exact_recovery`). Standing-hypothesis non-vacuity is established at TRACE's recommended `(512, 160, 75, 75)` parameters (`Papers.arxiv_2111_05238.lemma1_refutation_recommendedParams_nonvacuous`) and at concrete verified primes `(p = 524287, α = 83)` (`Papers.arxiv_2111_05238.lemma1_refutation_concrete_witness`). No downstream results depend on Lemma 1. To clarify the underlying one-time-pad intuition from `main.tex:539`, we also prove the positive counterpart: if the fresh masks `a_{ijh}` are instead sampled uniformly from the full field `ZMod p`, the resulting scheme is genuinely `PerfectlySecret` (`Papers.arxiv_2111_05238.modifiedTrace_fullModulus_perfectlySecret`), but full-modulus masks violate Step 3's no-wraparound condition (`Papers.arxiv_2111_05238.modifiedTrace_fullModulus_breaks_step3`).
2. **Step 7 distance formula and bound index (`main.tex:329, 337`, `arXiv:2111.05238`)**: Line 329 writes `K = r_3[(x_{CP} - x_{SV})^2 - (y_{CP} - y_{SV})^2 - R^2]` with a minus sign instead of `+ (y_{CP} - y_{SV})^2` (the preceding lines 327–328 expand to the Euclidean sum of squares), and line 337 writes `r_5` in place of `r_3`. We prove Step 7 correctness with the Euclidean sum (`Papers.arxiv_2111_05238.step7K_eq`, `Papers.arxiv_2111_05238.step7_circle_test_iff`) and record a witness distinguishing `I - 2 J'` from the line-329 expression (`Papers.arxiv_2111_05238.step7K_sign_typo_counterexample`).
3. **Algorithm 2 non-degeneracy condition (`main.tex:566, 590, 593`, `arXiv:2111.05238`)**: Lines 566 and 593 remark that `(x_V, y_V) ∈ S_i` always holds for every `i`. In Algorithm 2 (`main.tex:590`), the loop skips permutation `ρ = π⁻¹` whenever the `2 × 2` system from `j = 1, 2` fails to have a unique solution (`attack2Det12 = 0`). Under the explicit non-degeneracy hypothesis `attack2Det12 ≠ 0`, membership holds unconditionally (`Papers.arxiv_2111_05238.mem_attack2CandidateSet_of_det_ne_zero`). Without this hypothesis, `Papers.arxiv_2111_05238.algo2_degenerate_counterexample` constructs a valid TRACE execution (`p = 96797`, `α = 31`, `SecurityParamsValid 17 5 2 2`, all `Step3Bounds` and `PointInQuadrant` satisfied) where `attack2Det12 = 0` and `S_i = ∅` for every `π ∈ S_4`.
4. **Second experimental parameter tuple (`main.tex:634`, `arXiv:2111.05238`)**: Section 4.1 states that `(2048, 1000, 400, 400)` satisfies Eq. (2), whereas `k_4 + 2 k_2 = 400 + 2000 = 2400 ≥ 2048` violates the first inequality (`Papers.arxiv_2111_05238.secondExperimentParams_not_valid`). The recommended TRACE tuple `(512, 160, 75, 75)` satisfies all three inequalities (`Papers.arxiv_2111_05238.recommendedParams_valid`).

## Structure & Main Results

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Eq. (1), `S_j` & quadrant check (`L111–115`) | `Defs` | `quadrantSideScore`, `quadrantSideScore_eq_cross`, `pointInQuadrant_axisRect_iff` |
| Eq. (2), security parameters (`L287–292, L634`) | `Defs` | `SecurityParamsValid`, `recommendedParams_valid`, `secondExperimentParams_not_valid` |
| Step 3 correctness (`L253–292`) | `ProtocolCorrectness` | `step3Diff_eq`, `step3_quadrant_test_iff`, `step3Bounds_of_bitLengths` |
| Step 7 correctness (`L320–339`) | `ProtocolCorrectness` | `step7K_eq`, `step7_circle_test_iff`, `step7K_sign_typo_counterexample` |
| Section 3.1 Remark (`L535–537`) | `ProtocolCorrectness` | `step3_quadrant_test_fresh_iff` |
| Section 3.2 Remark (`L613`) | `ProtocolCorrectness` | `step3DiffFreshR_eq`, `step3DiffFreshR_false_negative`, `step3DiffFreshR_false_positive` |
| Eqs. (3)–(15) (`L364–420`) | `QuadtreeAttack` | `en_sub_one`–`en_sub_six`, `lin_eq_one`–`lin_eq_seven` |
| Eq. (16) & `rank ≤ 13` (`L426–457`) | `QuadtreeAttack` | `pairSystem_holds`, `pairMatrix_rank_le_thirteen`, `pairSystem_not_unique` |
| 3-node `rank = 23` observation (`L428`) | `QuadtreeAttack` | `threeNodeSystem_holds`, `threeNodeMatrix_rank_eq_23_of_children` |
| Eq. (17) & `rank = 32` (`L458–500`) | `QuadtreeAttack` | `fourNodeSystem_holds`, `fourNodeSystem_unique_of_rank_32`, `fourNodeMatrix_rank_eq_32_of_quadtreeChildren`, `fourNodeMatrix_rank_eq_32_nonRectangular_witness` |
| Algorithm 1 & Claim 1 refutation (`L132–135, L502–529`) | `QuadtreeAttack` | `recoverFourNodes_eq_some`, `recoverQuadtree_exact`, `recoverQuadtree_exact_nat`, `recoverSecretScalar_eq`, `recoverMasks_eq`, `claim1_refutation_dist_eq_one`, `claim1_refutation_not_perfectlySecret` |
| Lemma 1 refutation & OTP counterpart (`L535–547`) | `ModifiedTraceSecurity` | `modifiedTrace_freshSmallMasks_injective`, `modifiedTrace_freshSmallMasks_dist_eq_one`, `lemma1_refutation_not_perfectlySecret`, `lemma1_refutation_exact_recovery`, `lemma1_refutation_recommendedParams_nonvacuous`, `lemma1_refutation_concrete_witness`, `modifiedTrace_fullModulus_perfectlySecret`, `modifiedTrace_fullModulus_breaks_step3` |
| Eqs. (18)–(19) & Algorithm 2 (`L555–607`) | `LocationAttack` | `unpermuteA_inv`, `attack2Eq_holds`, `solveAttack2Pair_eq_some_iff`, `attack2CandidateSet_card_le_24`, `mem_attack2CandidateSet_of_det_ne_zero`, `attack2Intersect_eq_singleton`, `attack2CandidateSet_invariant`, `algo2_degenerate_counterexample`, `algo2_concrete_unique_recovery` |
| Claim 3 refutation (`L143–146`) | `LocationAttack` | `claim3_refutation_disjoint_support`, `claim3_refutation_dist_eq_one`, `claim3_refutation_not_perfectlySecret` |
| RC recovery & Claim 2 refutation (`L138–141, L609–612`) | `LocationAttack` | `recoverRcPickupFromSquare_eq`, `recoverRcPickupCentroid_eq`, `rs_recovers_rc_pickup`, `rs_recovers_rc_takeoff`, `claim2_refutation_disjoint_support`, `claim2_refutation_dist_eq_one`, `claim2_refutation_not_perfectlySecret` |

## Upstream Libraries Used

- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.CiphertextIndist`, `EncScheme.perfectlySecret_iff_ciphertextIndist`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.dist_eq_one_of_disjoint_support`.
- **`CslibFrontier`**: `Cslib.Probability.PMF.uniformOfFintype_map_of_shift`, `Cslib.Probability.PMF.uniformOfFintype_map_equiv`.
- **`TauCeti`**: `Matrix.det_fin_four` (`TauCeti.LinearAlgebra.Matrix.Determinant.FinFour`).
- **`Mathlib`**: `ZMod`, `Matrix.rank`, `LinearMap.finrank_range_add_finrank_ker`, `Matrix.exists_mulVec_eq_zero_iff`, `Equiv.Perm`, `Nat.exists_prime_lt_and_le_two_mul`.
