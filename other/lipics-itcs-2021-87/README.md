# Complexity Measures on the Symmetric Group and Beyond

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2021.87`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Complexity Measures on the Symmetric Group and Beyond* (`lipics-itcs-2021-87`, LIPIcs ITCS 2021), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Complexity Measures on the Symmetric Group and Beyond*
- **Author(s)**: Neta Dafni, Yuval Filmus, Noam Lifshitz, Nathan Lindzey, Marc Vinyals
- **Copyright**: Copyright © Neta Dafni, Yuval Filmus, Noam Lifshitz, Nathan Lindzey, and Marc Vinyals (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2021-87`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87; LIPIcs ITCS 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the published conference article (LIPIcs ITCS 2021). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Main Results

The formalization establishes all five headline theorems of the paper on `Equiv.Perm (Fin n)` and the perfect matching association scheme `TauCeti.PerfectMatching (Fin (2 * n))`, together with concrete non-vacuity witnesses.

| Paper Result | Lean Declaration (`Papers.lipics_itcs_2021_87`) | Module | Summary |
| :--- | :--- | :--- | :--- |
| **Theorem 1** | `theorem_1_complexity_measures_polynomially_related` | `Sensitivity.lean` | All nine complexity measures on `S_n` (`deg`, `adeg_{1/3}`, `D`, `C`, `UC`, `s`, `bs`, `fbs`, `Q_0`, `Q_{1/3}`) are bounded above by `D(f)` and bound `D(f)` above by explicit polynomials (up to `D ≤ 384 s^9`). |
| Sensitivity theorem on `S_n` | `permDegree_le_two_mul_permSensitivity_sq` | `Sensitivity.lean` | Huang-type bound `deg(f) ≤ 2 · s(f)^2` on `S_n` via pseudo-characters and signed adjacency eigenvalues on the hypercube embedding. |
| Pseudo-character span | `permLowDegree_le_sup_pseudoCharSpan` | `PseudoChar.lean` | Orthogonal decomposition of degree-`m` functions on `S_n` into degree-`(m-1)` functions and pseudo-characters (for `2m ≤ n`). |
| Classical query bounds | `permDecisionTreeComplexity_le_six_mul_bs_cube`, `permBlockSensitivity_le_two_mul_permDegree_sq`, `permBlockSensitivity_le_six_mul_permApproxDegree_sq`, `permCertificateComplexity_le_twelve_mul_permDegree_pow_four` | `ClassicalMeasures.lean` | Elementary chain `s ≤ bs ≤ fbs ≤ C ≤ UC ≤ D`, cube embedding, Nisan–Szegedy (`bs ≤ 2 deg^2`, `bs ≤ 6 adeg_{1/3}^2`), and Beals et al. (`D ≤ 6 bs^3`). |
| Quantum polynomial method | `permDegree_le_two_mul_permQuantumQueryComplexity_zero`, `permApproxDegree_le_two_mul_permQuantumQueryComplexity`, `permQuantumQueryComplexity_zero_le_decisionTree` | `QuantumMeasures.lean` | Degree bounds `deg ≤ 2 Q_0`, `adeg_ε ≤ 2 Q_ε`, and exact decision-tree simulation `Q_0 ≤ D`, `Q_ε ≤ D` on `S_n`. |
| **Theorem 2** | `theorem_2_unique_from_cayleyBall`, `theorem_2_recover_from_cayleyBall` | `RecoveryAndCircuit.lean` | Every Boolean function `f : S_n → Bool` with sensitivity `≤ s` is uniquely determined by and constructively recovered via recursive majority voting from its restriction to `cayleyBall π₀ (6 * s)`. |
| **Theorem 3** | `theorem_3_circuit_of_low_sensitivity` | `RecoveryAndCircuit.lean` | Every Boolean function `f : S_n → Bool` (`n ≥ 2`) with `s = permSensitivity f ≥ 1` is computed by a De Morgan Boolean circuit over `n²` permutation-matrix indicator inputs of size `≤ n ^ (24 * s)`. |
| Sensitivity-`≤ 1` lemma on `M_{2n}` | `matchingSensitivity_le_one_of_degree_one` | `PerfectMatchingBase.lean` | Every Boolean degree-1 function on the perfect matching scheme `M_{2n}` has 2-switch sensitivity at most `1`. |
| **Theorem 4** | `theorem_4_perfect_matching_degree_one_iff` | `PerfectMatchingDegreeOne.lean` | A Boolean function `f : M_{2n} → Bool` has degree at most `1` iff it is constant, a dictator (`IsMatchingDictator`), or a triangle indicator or its negation (`IsMatchingTriangle`). |
| **Theorem 5** | `theorem_5_t_intersecting_low_degree`, `theorem_5_t_star_of_card_eq_factorial` | `ErdosKoRado.lean` | For sufficiently large `n`, any `t`-intersecting degree-`d` family `F ⊆ S_n` not contained in a `t`-star satisfies `|F| ≤ C · (n - t - 1)!`; equality `|F| = (n - t)!` holds iff `F` is a `t`-star. |
| Non-vacuity witnesses | `dictator_complexity_witness`, `perfectMatching_dictator_witness`, `perfectMatching_triangle_witness` | `Sensitivity.lean`, `PerfectMatchingDegreeOne.lean` | Concrete intended-domain inhabitants for Theorem 1 (dictator on `S_n`, `n ≥ 2`) and Theorem 4 (dictator and triangle indicator on `M_6`). |

## Module Structure

- `Papers/lipics_itcs_2021_87.lean` — Root umbrella re-exporting all nine submodules.
- `Papers/lipics_itcs_2021_87/Defs.lean` — Core definitions of all nine complexity measures on `Equiv.Perm (Fin n)` and polynomial/junta degree equivalences (`permLowDegree_eq_permJuntaSpan`, `permLowDegree_eq_permPolyLowDegree`).
- `Papers/lipics_itcs_2021_87/ClassicalMeasures.lean` — Elementary measure chain, hypercube embedding on `S_n`, Nisan–Szegedy bounds, Nisan's certificate bound, and Beals et al. decision-tree bound.
- `Papers/lipics_itcs_2021_87/QuantumMeasures.lean` — Quantum query algorithms on `S_n`, exact/approximate quantum polynomial method, and classical simulation bounds.
- `Papers/lipics_itcs_2021_87/PseudoChar.lean` — Disjoint-swap pseudo-characters and the low-degree/pseudo-character span theorem for `2m ≤ n`.
- `Papers/lipics_itcs_2021_87/Sensitivity.lean` — Huang's sensitivity theorem on `S_n`, Theorem 1 (`theorem_1_complexity_measures_polynomially_related`), and `dictator_complexity_witness`.
- `Papers/lipics_itcs_2021_87/RecoveryAndCircuit.lean` — Cayley-ball majority recovery (Theorem 2) and explicit De Morgan Boolean circuit synthesis via `Cslib.Circuits` (Theorem 3).
- `Papers/lipics_itcs_2021_87/PerfectMatchingBase.lean` — Perfect matching degree-1 definitions, 2-switch algebra, sensitivity-`≤ 1` lemma, normalized edge-weight structure, and symmetry transforms.
- `Papers/lipics_itcs_2021_87/PerfectMatchingDegreeOne.lean` — Complete classification of Boolean degree-1 functions on `M_{2n}` (Theorem 4) and dictator/triangle witnesses.
- `Papers/lipics_itcs_2021_87/ErdosKoRado.lean` — Hilton–Milner-type bound and uniqueness for `t`-intersecting low-degree families in `S_n` (Theorem 5).

## Upstream Reuse

The formalization builds directly on canonical upstream carriers and theorems:
- `Mathlib`: `Equiv.Perm`, `MvPolynomial`, `Submodule.span`, `Matrix` / spectral theory, `Finset`, and real/complex linear algebra.
- `TauCeti`: `TauCeti.PerfectMatching`, `TauCeti.PerfectMatching.mk`, `TauCeti.PerfectMatching.ofInvolutive`, and `TauCeti.PerfectMatching.apply_apply`.
- `Cslib` / `CslibFrontier`: `Cslib.BitString`, `Cslib.BitString.bitVal`, `Cslib.Circuits.Circuit`, `Cslib.Circuits.Boolean`, `Cslib.Circuits.Synthesis`, `CslibFrontier.Computability.QueryComplexity.NisanSzegedy`, and `CslibFrontier.Computability.QueryComplexity.Huang`.

## Formalization Notes

- **Explicit constants in Theorems 1–3**: The ITCS 2021 extended abstract states polynomial equivalence in Theorem 1 (without explicitly specifying `D = O(s^9)`) and asymptotic bounds in Theorems 2–3 (Cayley-ball radius `O(s)` and circuit size `n^{O(s)}`). In Lean these are proved with explicit constants (`D ≤ 384 * s^9`, ball radius `6 * s`, and circuit size `≤ n ^ (24 * s)` for `n ≥ 2`, `s ≥ 1`).
- **Theorem 4 finite base case (`n = 3`)**: For `n = 3` (`|M_6| = 15`), the normalized 2-switch edge weights satisfy six integer equations reducing to a finite Boolean check (`valid13_imp_isClass15`), verified directly in the Lean kernel by `decide` without `native_decide`.
