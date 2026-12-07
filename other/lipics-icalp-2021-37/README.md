# Conditional Dichotomy of Boolean Ordered Promise CSPs

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2021.37`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Conditional Dichotomy of Boolean Ordered Promise CSPs* (LIPIcs ICALP 2021, DOI `10.4230/LIPIcs.ICALP.2021.37`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Conditional Dichotomy of Boolean Ordered Promise CSPs*
- **Author(s)**: Joshua Brakensiek, Venkatesan Guruswami, and Sai Sandeep
- **Copyright**: Copyright © Joshua Brakensiek, Venkatesan Guruswami, and Sai Sandeep (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2021-37`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37; LIPIcs ICALP 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.lipics_icalp_2021_37.RichTwoToOneConjecture` (Conjecture 21, Braverman–Khot–Minzer Rich 2-to-1 Conjecture with Perfect Completeness), taken as an explicit `Prop` hypothesis in `Papers.lipics_icalp_2021_37.theorem22_hardness`, `Papers.lipics_icalp_2021_37.theorem1_dichotomy`, `Papers.lipics_icalp_2021_37.theorem1_dichotomy_or`, and `Papers.lipics_icalp_2021_37.orderedOneInThreeSAT_npHard_of_conjecture`.

## Main Results & Paper-to-Lean Mapping

All declarations are exported in `namespace Papers.lipics_icalp_2021_37` via `Papers/lipics_icalp_2021_37.lean`.

| Source Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 1** (Conditional Dichotomy) | `theorem1_dichotomy`, `theorem1_dichotomy_or` | `Hardness.lean` |
| **Definitions 2–7** (Boolean PCSP, Ordered, Polymorphism, Minor, 2-to-1) | `BooleanPCSPTemplate`, `BooleanPCSPTemplate.IsOrdered`, `BooleanPCSPTemplate.IsPolymorphism`, `BooleanPCSPTemplate.problem`, `minorOf`, `IsTwoToOne`, `canonicalTwoToOne` | `PCSP.lean` |
| **Definition 8** (Shapley value) | `shapleyValue`, `boundary`, `levelDensity`, `pivotalProb` | `Shapley.lean` |
| **Proposition 9 & Eq. (1)** (Boundary sandwich, level density, integral formula, symmetry) | `boundary_sandwich`, `shapleyValue_eq_avg_levelDensity`, `shapleyValue_eq_integral_pivotal`, `sum_shapleyValue_eq_one`, `shapleyValue_le_inv_of_isSymmetric` | `Shapley.lean` |
| **Lemma 10** (Sharp threshold / Poincaré-type bound) | `lemma10` (with sharp hypothesis `ν ≤ 1 / 2`), `lemma10_counterexample`, `poincare_bernoulli`, `talagrand_bernoulli` | `BiasedAnalysis.lean` |
| **Definition 11** (`ε`-threshold interval) | `thresholdInterval`, `invBiasedProb` | `BiasedAnalysis.lean` |
| **Theorem 12** (Kalai's sharp threshold theorem) | `theorem12_kalai` | `ThresholdMinors.lean` |
| **Lemma 13** (Threshold minor extraction) | `lemma13_threshold_minor`, `lowShapley_iff_threshold_polymorphisms` | `ThresholdMinors.lean` |
| **Theorem 14** (Polynomial-time BLP + Affine algorithm) | `theorem14_algorithm`, `blpAffineSolve`, `blpAffineSolve_complete`, `blpAffineSolve_sound_of_symmetric`, `LPFeasibility_mem_P`, `IntLinearFeasibility_mem_P` | `Algorithm.lean`, `BLPAffinePolyTime.lean`, `LPPolyTime.lean`, `IntLinearPolyTime.lean` |
| **Lemmas 15–18** (Shapley value under random 2-to-1 minors) | `lemma15_merge_two`, `lemma16_even_levels`, `lemma17_random_pairing`, `lemma18_random_two_to_one` | `RandomMinor.lean` |
| **Definitions 19–20** (Rich 2-to-1 games & gap problem) | `IsRichTwoToOne`, `GapRichTwoToOne` | `Hardness.lean` |
| **Conjecture 21** (Rich 2-to-1 Conjecture with Perfect Completeness) | `RichTwoToOneConjecture` | `Hardness.lean` |
| **Theorem 22** (Conditional NP-hardness from bounded-below Shapley value) | `theorem22_hardness`, `richTwoToOneToPCSP`, `richTwoToOneToPCSP_computableInPolyTime` | `Hardness.lean` |
| **Theorem 23** (Adversarial 2-to-1 minor) | `theorem23_adversarial_minor`, `advF`, `advG`, `monotone_advF`, `monotone_advG`, `minorOf_advF_eq_advG` | `AdversarialMinor.lean`, `AdversarialPairs.lean` |
| **End-to-End Non-Vacuity Witnesses** | `orderedOneInThreeNAE_mem_PromiseP`, `orderedOneInThreeSAT_npHard_of_conjecture` | `Umbrella.lean` |

## Module Structure

- `Papers/lipics_icalp_2021_37/PCSP.lean` — Boolean PCSP templates, ordered templates, polymorphisms, minors, and 2-to-1 maps (Definitions 2–7), wired directly to `Cslib.Logic.PL.CSP` and `Cslib.Complexity.PromiseP`.
- `Papers/lipics_icalp_2021_37/Shapley.lean` — Shapley value, coordinate boundary, level density, integral representation, total mass, and permutation invariance (Definition 8, Proposition 9, Equation (1)).
- `Papers/lipics_icalp_2021_37/BiasedAnalysis.lean` — `p`-biased Boolean Fourier analysis, hypercontractivity, biased Poincaré and Talagrand inequalities, `thresholdInterval` (Definition 11), and Lemma 10 (`lemma10` and `lemma10_counterexample`).
- `Papers/lipics_icalp_2021_37/ThresholdMinors.lean` — Kalai's sharp threshold theorem (Theorem 12), threshold minor extraction (Lemma 13), and the equivalence between vanishing maximum Shapley value and arbitrarily large threshold polymorphisms.
- `Papers/lipics_icalp_2021_37/EllipsoidMath.lean` & `LPPolyTime.lean` — Self-contained finite-precision Khachiyan ellipsoid algorithm over `ℚ` proving `LPFeasibility_mem_P` under standard Lean axioms.
- `Papers/lipics_icalp_2021_37/IntLinearHermite.lean` & `IntLinearPolyTime.lean` — Self-contained modulo-`D` `SL₂(ℤ)` Hermite normal form lattice solver proving `IntLinearFeasibility_mem_P` under standard Lean axioms.
- `Papers/lipics_icalp_2021_37/BLPAffinePolyTime.lean` & `Algorithm.lean` — Executable polynomial-time BLP + Affine algorithm (`blpAffineSolve`), completeness, soundness from symmetric polymorphisms of arbitrarily large arity, and Theorem 14 (`theorem14_algorithm`).
- `Papers/lipics_icalp_2021_37/RandomMinor.lean` — Local LYM analysis and random 2-to-1 minor Shapley preservation (Lemmas 15–18).
- `Papers/lipics_icalp_2021_37/Hardness.lean` — Rich 2-to-1 games (Definitions 19–20), Conjecture 21 (`RichTwoToOneConjecture`), polynomial-time long-code reduction, Theorem 22 (`theorem22_hardness`), and Theorem 1 (`theorem1_dichotomy`, `theorem1_dichotomy_or`).
- `Papers/lipics_icalp_2021_37/AdversarialPairs.lean` & `AdversarialMinor.lean` — Pair-count concentration, Beta-integral estimates, and the adversarial 2-to-1 minor construction (Theorem 23, `theorem23_adversarial_minor`).
- `Papers/lipics_icalp_2021_37/Umbrella.lean` & `Papers/lipics_icalp_2021_37.lean` — Umbrella module (`Umbrella.lean`) and root export (`Papers/lipics_icalp_2021_37.lean`) exporting all results together with concrete compiling witnesses (`orderedOneInThreeNAE_mem_PromiseP` and `orderedOneInThreeSAT_npHard_of_conjecture`) instantiating both halves of Theorem 1 on Ordered `(1-in-3-SAT, NAE-3-SAT)` and Ordered `1-in-3-SAT`.

## Formalization Notes

1. **Boundary hypothesis in Lemma 10 (`ν ≤ 1 / 2`)**: In Section 3, Lemma 10 bounds the `p`-biased total influence of a monotone function `f` in terms of `ν = μ_p(f)` and `ε` without explicitly restricting `ν ≤ 1 / 2`. When `ν > 1 / 2` (for instance, on a monotone function with `ν = 3 / 4` and small `p`), the literal inequality without `ν ≤ 1 / 2` does not hold; `Papers.lipics_icalp_2021_37.lemma10_counterexample` provides a compiling witness under standard Lean axioms. Restricting to `0 < ν ≤ 1 / 2` makes the inequality hold sharply (`Papers.lipics_icalp_2021_37.lemma10`), and this range is the exact regime used in the proof of Theorem 12 (`theorem12_kalai`, which applies Lemma 10 to `f` or its dual with `μ_p ≤ 1 / 2`).
2. **Coordinate symmetry in Theorem 23 (Section 5)**: In the 3-step partial monotone completion of Section 5, the prose remarks that by symmetry `Φ_f(i) = Φ_f(3)` for all `i ≥ 3` (1-indexed). Because coordinate `3` (1-indexed; 0-indexed coordinate `2` in `advF0` and `3` in `advF`) shares its pair with the special coordinate `2` (0-indexed `1` in `advF0`), it is not symmetric with coordinates `i ≥ 4`. The conclusion `Φ_f(3) = o(1)` nevertheless holds unconditionally: we establish `Φ_f(3) ≤ 30 / n` via an exact binomial/Beta-integral and Chebyshev estimate (`shapleyValue_advF0_two_le`), while permutation symmetry among the remaining `2n - 4` coordinates yields `Φ_f(i) ≤ 1 / (2n - 4)` (`shapleyValue_advF0_ge3_le`), completing Theorem 23 (`theorem23_adversarial_minor`) with explicit constants.
3. **Unconditional polynomial-time algorithms**: To keep Theorem 14 (`theorem14_algorithm`) completely free of additional axioms, we formalize from first principles both a finite-precision rational Khachiyan ellipsoid algorithm (`LPFeasibility_mem_P` in `LPPolyTime.lean`) and a modulo-`D` `SL₂(ℤ)` Hermite integer linear feasibility solver (`IntLinearFeasibility_mem_P` in `IntLinearPolyTime.lean`), and assemble them into an executable `ComputableInPolyTime` BLP + Affine decision procedure (`blpAffineSolve`) over `Cslib.Complexity.PromiseP`.
