# An Efficient Coding Theorem via Probabilistic Representations and Its Applications

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2021.94`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zhenjian Lu and Igor C. Oliveira, *"An Efficient Coding Theorem via Probabilistic Representations and Its Applications"* (LIPIcs ICALP 2021), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Source & Attribution

- **Title**: *An Efficient Coding Theorem via Probabilistic Representations and Its Applications*
- **Author(s)**: Zhenjian Lu and Igor C. Oliveira
- **Copyright**: Copyright © Zhenjian Lu and Igor C. Oliveira (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2021-94`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94; LIPIcs ICALP 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization proves every original definition, lemma, claim, theorem, and corollary in the paper, together with unconditional proofs of the technical preliminaries used in the proofs (multiplicative Chernoff bounds, explicit polynomial-time binary error-correcting codes with constant relative distance, strongly explicit Gabber–Galil expanders, and the expander walk Chernoff bound), plus unconditional non-degenerate joint-hypothesis non-vacuity witnesses for all conditional headline theorems.

Section 2.2 also states one external background result, Theorem 14 (hardness of estimating `rKt`, cited from Oliveira [30]), for expository context in the introduction; no proof in the paper uses Theorem 14, and it is not axiomatized or formalized here.

## Modules

Root export: [`Papers/lipics_icalp_2021_94.lean`](Papers/lipics_icalp_2021_94/) (`namespace Papers.lipics_icalp_2021_94`).

| Module | Contents |
| :--- | :--- |
| [`TechnicalTools.lean`](Papers/lipics_icalp_2021_94/TechnicalTools.lean) | Binary entropy (Def. 8), spectral expanders (Def. 9), multiplicative Chernoff bounds (Thm. 10), strongly explicit Gabber–Galil expanders (Thm. 12), and the expander walk Chernoff bound (Thm. 13). |
| [`ExplicitECC.lean`](Papers/lipics_icalp_2021_94/ExplicitECC.lean) | Explicit polynomial-time binary linear error-correcting codes with constant rate and constant relative distance (Thm. 11). |
| [`StringIsolationCircuit.lean`](Papers/lipics_icalp_2021_94/StringIsolationCircuit.lean) | Explicit polynomial-time construction of linear-XOR string-isolation circuits driven by expander walks over encoded messages. |
| [`StringIsolation.lean`](Papers/lipics_icalp_2021_94/StringIsolation.lean) | Probabilistic analysis and proof of the String Isolation Lemma (Lemma 15). |
| [`FramedPTM.lean`](Papers/lipics_icalp_2021_94/FramedPTM.lean) | Framing compiler converting `Turing.MultiTapePTM` machines into self-delimiting descriptions for the universal simulator. |
| [`Defs.lean`](Papers/lipics_icalp_2021_94/Defs.lean) | Universal deterministic/randomized simulators, `rKt`/`Kt` complexity (Def. 7), basic complexity bounds, and the universal sampler (Claims 19 and 20). |
| [`StreamLoop.lean`](Papers/lipics_icalp_2021_94/StreamLoop.lean) | Deterministic stream-loop compiler and exact i.i.d. distribution theorem for sequential stopping-time sampling on a single coin tape. |
| [`CodingConcentration.lean`](Papers/lipics_icalp_2021_94/CodingConcentration.lean) | Heavy-string frequency and light-string rarity concentration bounds (Claims 17 and 18). |
| [`CodingDecoder.lean`](Papers/lipics_icalp_2021_94/CodingDecoder.lean) | Explicit coding decoder machine, polynomial-time randomized encoder, and stopping-time execution equivalence. |
| [`CodingTheorem.lean`](Papers/lipics_icalp_2021_94/CodingTheorem.lean) | Efficient Coding Theorem for `rKt` (Theorems 1 and 16). |
| [`Applications.lean`](Papers/lipics_icalp_2021_94/Applications.lean) | Fast samplability vs. short `rKt` representations including `PRIMES` (Problem 5, Theorems 6 and 21), `rKt` search-to-decision reductions (Def. 22, Theorems 2(i) and 23), efficient generation with advice (Theorem 25), and short lists (Corollaries 3 and 26). |
| [`KtSearchToDecision.lean`](Papers/lipics_icalp_2021_94/KtSearchToDecision.lean) | Deterministic `Kt` search-to-decision reductions (Theorems 2(ii) and 24) and `Kt` short lists. |
| [`GapRKt.lean`](Papers/lipics_icalp_2021_94/GapRKt.lean) | Exponential-time promise classes `PromiseE` and `PromiseBPE`, prefix monotonicity `rKt_take_le`, counting lower bound `exists_high_rKt_string`, and `GapRKt ∈ PromiseBPE`. |
| [`TimeHierarchy.lean`](Papers/lipics_icalp_2021_94/TimeHierarchy.lean) | Statistical distance, Strong Time Hierarchy Theorem for Sampling Distributions (Theorem 4), and joint-hypothesis non-vacuity witnesses. |

## Paper-to-Lean Mapping

| Paper item (`paper.md`) | Lean declaration(s) in `Papers.lipics_icalp_2021_94` | Module |
| :--- | :--- | :--- |
| Theorem 1 (L73) | `theorem_1_codingTheorem` | `CodingTheorem.lean` |
| Theorem 2(i) (L97) | `theorem_2_i_rKt_search_to_decision` | `Applications.lean` |
| Theorem 2(ii) (L97) | `theorem_2_ii_kt_search_to_decision` | `KtSearchToDecision.lean` |
| Corollary 3 (L117) | `corollary_3_short_lists`, `corollary_kt_short_lists` | `Applications.lean`, `KtSearchToDecision.lean` |
| Theorem 4 (L129) | `theorem_4_strong_sampling_hierarchy` | `TimeHierarchy.lean` |
| Problem 5 (L138) | `Problem5PrimesShortRKt`, `IsNBitPrimeWord` | `Applications.lean` |
| Theorem 6 (L148) | `theorem_6_primes_samplability_iff_short_rKt` | `Applications.lean` |
| Definition 7 (L196) | `rKtCost`, `IsRKtReprWith`, `IsRKtRepr`, `IsKtRepr`, `erKtWith`, `rKt`, `kt` | `Defs.lean` |
| Definition 8 (L211) | `entropy` | `TechnicalTools.lean` |
| Definition 9 (L220) | `IsExpander`, `isExpander_iff` | `TechnicalTools.lean` |
| Theorem 10 (L226) | `theorem_10_upper`, `theorem_10_lower` | `TechnicalTools.lean` |
| Theorem 11 (L229) | `theorem_11_explicitECC` | `ExplicitECC.lean` |
| Theorem 12 (L233) | `theorem_12_stronglyExplicitExpander` | `TechnicalTools.lean` |
| Theorem 13 (L237) | `theorem_13_expanderChernoff` | `TechnicalTools.lean` |
| Lemma 15 (L255) | `lemma_15_stringIsolation` | `StringIsolation.lean` |
| Theorem 16 (L285) | `theorem_16_codingTheorem` | `CodingTheorem.lean` |
| Claim 17 (L302) | `claim_17_heavy_frequent` | `CodingConcentration.lean` |
| Claim 18 (L318) | `claim_18_light_rare` | `CodingConcentration.lean` |
| Claim 19 (L386) | `claim_19_universalSampler_time` | `Defs.lean` |
| Claim 20 (L389) | `claim_20_universalSampler_prob_with`, `claim_20_universalSampler_prob` | `Defs.lean` |
| Theorem 21 (L401) | `theorem_21_samplability_iff_short_rKt` | `Applications.lean` |
| Definition 22 (L415) | `ApproximatesRKt`, `LinearlyApproximatesRKt`, `ApproximatesKt`, `LinearlyApproximatesKt` | `Applications.lean` |
| Theorem 23 (L423) | `theorem_23_rKt_search_to_decision` | `Applications.lean` |
| Theorem 24 (L433) | `theorem_24_kt_search_to_decision` | `KtSearchToDecision.lean` |
| Theorem 25 (L453) | `theorem_25_efficient_rKt_generation` | `Applications.lean` |
| Corollary 26 (L459) | `corollary_26_short_lists`, `corollary_kt_short_lists` | `Applications.lean`, `KtSearchToDecision.lean` |

## Key Upstream Reuses

- **`PaperLib`**: `PaperLib.Combinatorics.SpectralGraph.GabberGalil` (Gabber–Galil explicit spectral expansion bound).
- **`Cslib` & `CslibFrontier`**:
  - `Turing.MultiTapeTM`, `Turing.MultiTapeTM.Universal`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Turing.MultiTapeTM.ComputableInO`, `Turing.MultiTapeTM.ComputableInTimeAndSpace`
  - `Turing.MultiTapePTM`, `Cslib.ProbComp`, `Cslib.Complexity.ComputesInTimeOn`, `Cslib.Complexity.IsPPTOn`, `Cslib.Complexity.IsOraclePPTOn`
  - `Cslib.Complexity.PromiseProblem`, `Cslib.Complexity.promiseClass`, `Cslib.Complexity.E`, `Cslib.Complexity.DTIME`, `Cslib.Complexity.PromiseBPTIME`, `Cslib.Complexity.TimeConstructible`
  - `Cslib.BitString.uniformList`, `Cslib.Probability.PMF.pi`, `Cslib.Circuits.Boolean.Code`
- **`Mathlib`**: `PMF`, `Real.exp`, `Real.log`, `Nat.Prime`, `Matrix.IsHermitian`, `ZMod`, and finite-field / polynomial / combinatorics infrastructure.

## Formalization Notes

- **Theorem 4 asymptotic bound**: In the statement of Theorem 4 (`theorem_4_strong_sampling_hierarchy`), the growth condition $n^{1/\zeta} \le T(n) \le 2^n$ is formulated asymptotically ($\exists N_0,\, \forall n \ge N_0,\, n^{1/\zeta} \le T(n) \le 2^n$), since for small $\zeta \in (0, 1)$ and small $n$ (such as $n = 2$), $n^{1/\zeta} > 2^n$. Non-vacuity is witnessed unconditionally by $T(n) = 2^n$ in `nonvacuity_timeConstructible_bound`.
- **Non-vacuity witnesses**: `TimeHierarchy.lean` also provides unconditional non-degenerate witnesses for `LinearlyApproximatesRKt` (`nonvacuity_linearlyApproximatesRKt`), `LinearlyApproximatesKt` (`nonvacuity_linearlyApproximatesKt`), and `IsNBitPrimeWord` (`nonvacuity_isNBitPrimeWord`).
