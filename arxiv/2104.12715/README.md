# Topological Invariants of Sorting Networks (`arXiv:2104.12715`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records four mathematical discrepancies identified in the LaTeX source (`Sorting_involve_July.tex`, `arXiv:2104.12715v1`, *Involve* 15 (2022) 39–54) during formalization, together with compiling Lean 4 counterexamples on genuine carriers and the corresponding sharpened or repaired general-`n` statements.

### 1. Section 4.3, Theorem 2 (lines 429–431 & line 865 of `Sorting_involve_July.tex`)

- **Source statements**:
  - Theorem 2 (lines 429–431) asserts that given two sorting networks `S, T ∈ sort(n)` at minimal Yang–Baxter braid-move distance `⟨S, T⟩`, the number of unlinked signatures on the sorting loop `S T` yielding a non-trivial third-order Milnor invariant `|vec μ_3| ≠ 0` equals `2^{⟨S, T⟩}` (and the proof sketch at line 837 / computation at line 865 applies the conjugate variant `2^{⟨S, T^*⟩}`, claiming `2^{⟨S_3, S_3^*⟩} = 16` non-trivial unlinked loop braids on `S_3 S_3` for `n = 4`).
- **Discrepancy**: Both `2^{⟨S, T⟩}` and the conjugate replacement `2^{⟨S, T^*⟩}` fail in general:
  1. At `⟨S, T^*⟩ = 0` (`S = T = 121` on `n = 3`), all `8` unlinked signatures on `121 121` yield the trivial braid `1` with `μ_3 = 0`, giving **`0`** non-trivial signatures rather than `2^0 = 1`.
  2. At `⟨S, T^*⟩ = 1` on `n ≥ 4`, the single flipped triple `(i, j, k)` forces one of `2` alternating patterns `(+-+)` / `(-+-)` out of `8` on `{i, j, k}` while the remaining `C(n, 2) - 3` pair signs vary freely, giving **`2^{C(n, 2) - 2}`** non-trivial unlinked signatures (`16` on `n = 4`), not `2^1 = 2`.
  3. On `n = 4` and `S = T = net4_S3 = 132132`, one has `⟨S_3, S_3⟩ = 0` and `⟨S_3, S_3^*⟩ = 4`, whereas out of the `64` unlinked signatures on `S_3 S_3`, **exactly `40`** yield `milnorThreeWeight ≠ 0` (and `g ≠ 1`) — refuting `2^0 = 1`, refuting line 865's `2^4 = 16`, and not equal to any power of `2` (`¬ ∃ k, 40 = 2^k`) because alternating conditions on distinct flipped triples overlap by inclusion–exclusion.
- **Lean counterexamples**:
  - `Papers.arxiv_2104_12715.bruhat2Mu_counterexample_n3` (`Papers/arxiv_2104_12715/MilnorTriviality.lean`).
  - `Papers.arxiv_2104_12715.bruhat2Mu_counterexample_n4` (`Papers/arxiv_2104_12715/SortFour.lean`).
- **Sharpened general-`n` & `sort(4)` formulations**:
  - Lower bound on flipped triples: `(diffTriples hS hU).card ≤ braidMoveDistance hS hU` for all `n : ℕ` (`Papers.arxiv_2104_12715.card_diffTriples_le_braidMoveDistance`, `SharpTheorem2.lean`).
  - Exact count at `⟨S, T^*⟩ = 0`: **`0`** non-trivial unlinked signatures for all `n : ℕ` (`Papers.arxiv_2104_12715.card_unlinked_nontrivial_of_braidMoveDistance_conjugate_eq_zero`, `SharpTheorem2.lean`).
  - Exact count at `⟨S, T^*⟩ = 1`: `3 ≤ n` and **`2^{C(n, 2) - 2}`** non-trivial unlinked signatures (both `milnorThreeWeight ≠ 0` and `g ≠ 1`) for all `n : ℕ` (`Papers.arxiv_2104_12715.card_unlinked_nontrivial_of_braidMoveDistance_conjugate_eq_one`, `SharpTheorem2.lean`), specializing on `n = 3` to `0` vs `2` (`card_unlinked_nonzero_milnorThree_three`).
  - Exact count at maximal triple reversal `T = S.map Fin.rev` (`T^*` reverses all `C(n, 3)` triple orders): **`2^{C(n, 2)} - n!`** non-trivial unlinked signatures for all `n : ℕ`, recovering Theorem 4 (`Papers.arxiv_2104_12715.card_unlinked_nontrivial_map_rev`, `LoopMilnor.lean`).
  - Complete `sort(4)^2` distribution: across all `S, T ∈ sort(4)`, `d = ⟨S, T^*⟩ ∈ {0, 1, 2, 3, 4}` determines exact non-trivial unlinked counts **`![0, 16, 28, 36, 40]`** (`Papers.arxiv_2104_12715.card_unlinked_nontrivial_sort4`, `SortFour.lean`).

### 2. Section 4.4, Theorem 3 (lines 443–445) and Lemma 2 (lines 449–451 of `Sorting_involve_July.tex`)

- **Source statements**: Lemma 2 states that for any sorting loop `S T` on `n` strands whose pure sorting braid `g` has all **third-order** Milnor invariants `μ_3(i, j, k) = 0` (`1 ≤ i < j < k ≤ n`), `S T` is isotopic to `T^* T` with opposite signs on `T^*` and `T`; Headline Theorem 3 concludes from Lemma 2 and Lemma 1 that any pure sorting braid `g` with `μ_3 ≡ 0` is trivial (`g = 1`). (Neither Lemma 2 nor Theorem 3 invokes higher Milnor invariants `μ_k` for `k ≥ 4`; both concern solely `μ_3`.)
- **Discrepancy**:
  1. Both statements omit the hypothesis that `g` is pairwise unlinked (`IsUnlinked g`: `∀ p < q, linkingNumber g p q = 0`), even though `μ_3` is only a well-defined isotopy obstruction to triviality once pairwise linking numbers vanish:
     - On `n = 2` strands with `S = T = [0]` and `σ = (+, +)`, all `μ_3(i, j, k)` vanish vacuously (`C(2, 3) = 0`), yet `lk(0, 1) = 1` and `g = σ_0^2 ≠ 1`.
     - On `n = 3` strands with `S = T = 121` and `σ = (+, +, +, +, +, +)`, `μ_3(0, 1, 2) = 0`, yet `lk(0, 1) = 1` and `g = σ_0 σ_1 σ_0^2 σ_1 σ_0 ≠ 1`.
  2. In addition, the paper's proof sketch of Lemma 2 assumes a `diffTriples`-monotone Yang–Baxter walk in `B(n, 2)` from `S` to `T^*`, whereas Felsner–Weil (2001) proved that at `n ≥ 6` there exist pairs of sorting networks with strictly larger minimal braid-move distance than `|diffTriples|`.
- **Lean counterexamples**:
  - `Papers.arxiv_2104_12715.sortingLoopBraid_two_linked_counterexample` (`Papers/arxiv_2104_12715/GeneralTriviality.lean`).
  - `Papers.arxiv_2104_12715.sortingLoopBraid_net121_net121_allPos` (`Papers/arxiv_2104_12715/MilnorTriviality.lean`).
- **Repaired general-`n` statements (for all `n : ℕ`)**: Adding `IsUnlinked g`, both Lemma 2 and Headline Theorem 3 hold unconditionally for **every** `n : ℕ` (bypassing non-monotone `B(n, 2)` walks at `n ≥ 6` via top-strand sweep decomposition, Markov–Artin pure braid combing, and Artin free-group faithfulness):
  - Repaired general-`n` Lemma 2: `Papers.arxiv_2104_12715.signedBraidWord_eq_conjugateSignedWord_of_isUnlinked_of_milnorThree_eq_zero` and `Papers.arxiv_2104_12715.sortingLoopBraid_eq_conjugateLoop_of_isUnlinked_of_milnorThree_eq_zero` (`GeneralTriviality.lean`).
  - Repaired general-`n` Headline Theorem 3: `Papers.arxiv_2104_12715.unlinked_sortingLoopBraid_eq_one_of_milnorThree_eq_zero`, `Papers.arxiv_2104_12715.unlinked_sortingLoopBraid_eq_one_iff_milnorThree_eq_zero`, and `Papers.arxiv_2104_12715.unlinked_sortingLoopBraid_eq_one_iff_milnorThreeWeight_eq_zero` (`GeneralTriviality.lean`).

### 3. Section 5.3, Definition 7 (lines 697–701 of `Sorting_involve_July.tex`)

- **Source statement**: Definition 7 calls a sorting network `S` *slim* if for *any* signature `σ`, the dynamic sorting braid `D(S, σ)` is trivial, and the following paragraph states that `S_0 = 12⋯(n-1)⋯12 1` is slim.
- **Discrepancy**: By Lemma 4 / Theorem 5, only `2^{⌊n/2⌋ ⌈n/2⌉}` of the `2^N` signatures yield an unlinked `D(S_0, σ)`. For `n = 3` and `S_0 = 121`, the non-symmetric signature `σ = (+, +, -)` produces `lk(1, 2) = 1 ≠ 0` and therefore `D(121, (+, +, -)) ≠ 1`.
- **Lean counterexample**: `Papers.arxiv_2104_12715.not_isSlim_standardSortingNetwork_three` in `Papers/arxiv_2104_12715/DynamicAndSlim.lean`.
- **Repaired statement**: Defining *unlinked-slimness* (`IsUnlinkedSlim S`: `D(S, σ) = 1` for every signature `σ` such that `IsUnlinked (D(S, σ))`), the standard bubble-sort network `S_0` is unlinked-slim for every `n : ℕ` (`Papers.arxiv_2104_12715.isUnlinkedSlim_standardSortingNetwork`).

### 4. Section 5.4.1, Figure 6 (lines 852–862 of `Sorting_involve_July.tex`)

- **Source statement**: The caption of Figure 6 states that on `S_3 = 132132`, the dynamic sorting braid `D(S_3, (+-++-+))` is unlinked and has `μ_3(1, 2, 3) ≠ 0` and `μ_3(1, 3, 4) ≠ 0` (`0`-indexed triples `(0, 1, 2)` and `(0, 2, 3)`) with weight `|vec μ_3| = 2`.
- **Discrepancy**:
  1. Under step-order indexing on `S_3 = 132132` (`net4_S3 = [0, 2, 1, 0, 2, 1]`), step `0` crosses `(0, 1)` while step `1` crosses `(2, 3) = (rev 1, rev 0)`, so `sig4_witness = (+, -, +, +, -, +)` gives `|lk(0, 1)| = 1` and `¬ IsUnlinked (dsbPureBraid net4_S3 _ sig4_witness)`.
  2. Moreover, for **every** unlinked DSB `D(S_3, σ)`, reversal symmetry forces `|μ_3(0, 1, 2)| = |μ_3(1, 2, 3)|` and `|μ_3(0, 1, 3)| = |μ_3(0, 2, 3)|` (while all nontrivial unlinked DSBs on `S_3` have total weight `2`), so **no** unlinked DSB on `S_3` can simultaneously satisfy `|μ_3(0, 1, 2)| = 1` and `|μ_3(0, 2, 3)| = 1`.
- **Lean counterexample & impossibility theorem**: `Papers.arxiv_2104_12715.fig12_dsb_net4_S3_erratum` (whose Lean identifier uses `fig12_...` and refers to compiled Figure 6) in `Papers/arxiv_2104_12715/SortFour.lean`.
- **Repaired witnesses**: Interpreting `(+-++-+)` in lexicographic pair order `((0,1), (0,2), (0,3), (1,2), (1,3), (2,3))` maps to step-order signature `sig4_S3_012_123 = (+, +, +, -, -, +)` on `S_3`, which is unlinked with `|μ_3(0, 1, 2)| = |μ_3(1, 2, 3)| = 1` (weight `2`); symmetrically, `sig4_S3_013_023 = (+, +, -, +, +, -)` is unlinked with `|μ_3(0, 1, 3)| = |μ_3(0, 2, 3)| = 1` (weight `2`) (`Papers.arxiv_2104_12715.isUnlinked_and_milnorThree_dsb_net4_S3_repaired`, `SortFour.lean`).

## Source & Attribution

- **Title**: *Topological invariants of sorting networks*
- **Author(s)**: Maxim Arnold, Christian Kondor
- **Copyright**: Copyright © 2021 Maxim Arnold, Christian Kondor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12715 (`arXiv:2104.12715v1`); DOI: https://doi.org/10.2140/involve.2022.15.39; *Involve* 15 (2022) 39–54
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Sections 2–5 of Maxim Arnold and Christian Kondor, *Topological invariants of sorting networks* (`arXiv:2104.12715v1`, source `Sorting_involve_July.tex`). All Lean theorems and counterexamples in `Papers/arxiv_2104_12715/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Formalized Content
- **Sorting networks, signed braid words & sorting loops (Sections 2–3)**: Reduced words `sort(n)` for the longest permutation `w_0` in `S_n`, particle trajectories, first/second crossing indices `f(p, q)` and `ℓ(p, q)`, signed braid words in `TauCeti.BraidGroup n`, pure sorting loop braids `sortingLoopBraid S hS T hT σ : pureSubgroup n`, conjugate networks `T^*`, minimal braid-move distance `⟨S, T⟩`, inversion sign vectors, algebraic sorting braids `A(S, σ)`, dynamic sorting braids `D(S, σ)`, and slimness (`IsSlim` and repaired `IsUnlinkedSlim`).
- **Linking numbers, first counting theorem & conjugate cancellation (Sections 4.1–4.2)**: Exact pairwise linking formula `2 * lk(p, q) = σ_{f(p, q)} + σ_{ℓ(p, q)}`, Theorem 1 (`Nat.choose N k * 2^N` signatures with linking weight `k`), expectation `𝔼(|lk|) = N / 2` (Section 4.1), and Lemma 1 (`S(σ) S(σ)^* = 1`, Section 4.2).
- **Inversion sets, signed Yang–Baxter relations & `n = 3` classification (Section 3)**: Injectivity of the inversion sign map (`n!` transitive signatures), signed Yang–Baxter identities for non-alternating triples, and complete analysis of `sort(3)` (`L_1 = 121 212` producing Borromean rings on `(+-+)` and `(-+-)`, and `L_2 = 121 121`).
- **Braid-move distance, general-`n` loop `μ_3` formula, & sharp Theorem 2 repairs (Section 4.3)**: Closed-form evaluation of `milnorThree` on any unlinked sorting loop braid via `diffTriples`, walk monotonicity `(diffTriples hS hU).card ≤ braidMoveDistance hS hU`, counterexamples on `n = 3` (`bruhat2Mu_counterexample_n3`) and `n = 4` (`bruhat2Mu_counterexample_n4` giving `40` on `S_3 S_3`), sharp general-`n` counts at `⟨S, T^*⟩ = 0` (`0`), `⟨S, T^*⟩ = 1` (`2^(C(n, 2) - 2)`), and `T = S.map Fin.rev` (`2^(C(n, 2)) - n!`), and the complete `![0, 16, 28, 36, 40]` distribution across `sort(4)^2` (see the Formalization Notes above).
- **General-`n` Path Lemma & Headline Triviality Theorem (Section 4.4)**: Linked counterexamples on `n = 2` (`sortingLoopBraid_two_linked_counterexample`) and `n = 3` (`sortingLoopBraid_net121_net121_allPos`), and full general-`n` proofs of repaired Lemma 2 and Headline Theorem 3 for **every** `n : ℕ` (`signedBraidWord_eq_conjugateSignedWord_of_isUnlinked_of_milnorThree_eq_zero`, `sortingLoopBraid_eq_conjugateLoop_of_isUnlinked_of_milnorThree_eq_zero`, `unlinked_sortingLoopBraid_eq_one_of_milnorThree_eq_zero`, and `unlinked_sortingLoopBraid_eq_one_iff_milnorThree_eq_zero`).
- **Algebraic sorting braids (Section 5.1)**: Three-strand tracking homomorphism `trackThreeHom`, Lemma 3 (`IsUnlinked (asbPureBraid S hS σ)`), exact closed-form evaluation of `μ_3(A(S, σ))(i, j, k)` for all triples `i < j < k`, Theorem 4 (`n!` signatures yield `A(S, σ) = 1`), and expected magnitude `𝔼 |vec μ_3(A(S))| = (1/4) * Nat.choose n 3`.
- **Dynamic sorting braids, slim networks & complete `sort(4)` statistics (Sections 5.2–5.4)**: Lemma 4 (`|lk(p, q)| = 1` when `σ_{f(p, q)} ≠ σ_{f(n+1-p, n+1-q)}`), Theorem 5 (`2^(⌊n/2⌋ ⌈n/2⌉)` unlinked DSB signatures), counterexample to Section 5.3 slimness of `S_0 = 121` and general proof that `S_0 = 12⋯(n-1)⋯12 1` is unlinked-slim (`isUnlinkedSlim_standardSortingNetwork`), complete `16`-element enumeration and Zamolodchikov-octagon distance formula on `sort(4)`, exact Section 5.4.1 DSB counts and expectations on `S_0, S_1, S_2, S_3`, Figure 6 erratum + repaired `S_3` witnesses (`fig12_dsb_net4_S3_erratum`, referring to compiled Figure 6, and `isUnlinked_and_milnorThree_dsb_net4_S3_repaired`), overall expected `milnorThreeWeight = 5 / 8` across `sort(4)` (`expected_milnorThreeWeight_unlinked_dsb_sort4`), and `n = 5` unlinked DSB count (`64`).

### Omitted Material
- **Stanley's hook-length cardinality formula (Section 5.4, Theorem 6)**: Cited external result (`Stanley1986`) for `|sort(n)|` is not formalized.
- **Exhaustive `sort(5)` histogram (Section 5.4.2, Figure 7)**: The numerical histogram across all `768` networks in `sort(5)` is not formalized.
- **Open asymptotic questions (Sections 5.3 & 5.4.2)**: The asymptotic density of slim networks and asymptotic expected `|μ_3|` as `n → ∞` are stated as open questions in the paper and are not formalized.

## Section-to-Module Map

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2–3, 5.1–5.3 (Definitions) | `Papers/arxiv_2104_12715/Defs.lean` | `Sign`, `IsSortingNetwork`, `config`, `trajectory`, `firstCrossing`, `signedBraidWord`, `sortingLoopBraid`, `conjugateNetwork`, `braidMoveDistance`, `inversionSignVec`, `asbWord`, `dsbWord`, `IsSlim` |
| Sec. 4.1–4.2 (Linking Numbers, Thm. 1, Lem. 1) | `Papers/arxiv_2104_12715/LinkingNumbers.lean` | `two_mul_linkingNumber_sortingLoopBraid`, `linkingWeight`, `card_signatures_linkingWeight_eq`, `expected_linkingWeight`, `signedBraidWord_mul_conjugate_eq_one`, `sortingLoopBraid_conjugate_eq_one` |
| Sec. 3 (Inversion Sets & `n = 3`) | `Papers/arxiv_2104_12715/SmallCases.lean` | `inversionSignVec_injective`, `card_range_inversionSignVec`, `sigma_signed_braid_of_not_alt`, `isSortingNetwork_three_iff`, `card_unlinked_signatures_three`, `milnorThree_asbWord_net121`, `loop121121_unlinked_eq_one` |
| Sec. 4.3–4.4 (`n = 3` Base Case & Counterexamples) | `Papers/arxiv_2104_12715/MilnorTriviality.lean` | `braidMoveDistance_self`, `braidMoveDistance_net121_net212`, `bruhat2Mu_counterexample_n3`, `card_unlinked_nonzero_milnorThree_three`, `sortingLoopBraid_net121_net121_allPos`, `unlinked_three_sortingLoopBraid_eq_one_of_milnorThree_eq_zero` |
| Sec. 5.1 (`3`-Strand Projection) | `Papers/arxiv_2104_12715/TripleTracking.lean` | `TrackThreeGroup`, `stepVal3`, `trackThreeGen`, `trackThreeHom`, `forgetStrandsHom_tripleOrderEmb_eq_trackThreeHom` |
| Sec. 5.1 (Word Evaluation) | `Papers/arxiv_2104_12715/TripleTrackingWord.lean` | `trackThreeHom_signedBraidWord` |
| Sec. 5.3 (Commutation Moves & `S_0`) | `Papers/arxiv_2104_12715/CommutationWords.lean` | `IsCommutationStep`, `IsCommutationEquiv`, `exists_commutation_perm`, `isSortingNetwork_standardSortingNetwork`, `isCommutationEquiv_standardSortingNetwork_reverse` |
| Sec. 5.1 (ASB Unlinkedness & `μ_3`, Lem. 3) | `Papers/arxiv_2104_12715/AlgebraicBraids.lean` | `asbPureBraid`, `isUnlinked_asbPureBraid`, `milnorThree_asbPureBraid`, `natAbs_milnorThree_asbPureBraid` |
| Sec. 5.1 (ASB Counting & Expectation, Thm. 4) | `Papers/arxiv_2104_12715/AlgebraicBraidsCount.lean` | `transitiveSignature`, `asbWord_transitiveSignature_eq_one`, `asbWord_eq_one_iff_mem_range_transitiveSignature`, `card_trivial_asbWord_signatures`, `milnorThreeWeight`, `expected_abs_milnorThree_asb` |
| Sec. 5.2–5.4 (DSB, Thm. 5, Slimness & `n = 4, 5`) | `Papers/arxiv_2104_12715/DynamicAndSlim.lean` | `dsbPureBraid`, `abs_linkingNumber_dsbPureBraid_eq_one_of_ne`, `card_unlinked_dsb_signatures`, `not_isSlim_standardSortingNetwork_three`, `IsUnlinkedSlim`, `isUnlinkedSlim_standardSortingNetwork`, `card_unlinked_dsb_net4`, `card_unlinked_dsb_net5`, `isUnlinked_and_milnorThree_dsb_net4_S1`, `isUnlinked_dsb_net4_S3` |
| Sec. 4.3 (General-`n` Loop `μ_3` & Maximal `T^*`) | `Papers/arxiv_2104_12715/LoopMilnor.lean` | `diffTriples`, `coe_sortingLoopBraid_eq_mul_inv`, `unlinkedLoopSigEquiv`, `milnorThree_sortingLoopBraid_of_isUnlinked`, `milnorThreeWeight_sortingLoopBraid_of_isUnlinked`, `milnorThreeWeight_dsbPureBraid_of_isUnlinked`, `card_unlinked_nontrivial_map_rev` |
| Sec. 4.3 (Sharp General-`n` Repairs of Thm. 2) | `Papers/arxiv_2104_12715/SharpTheorem2.lean` | `card_diffTriples_le_braidMoveDistance`, `card_unlinked_nontrivial_of_braidMoveDistance_conjugate_eq_zero`, `card_unlinked_nontrivial_of_braidMoveDistance_conjugate_eq_one` |
| Sec. 4.4 (Sweep Decomposition & Combing) | `Papers/arxiv_2104_12715/SweepCombing.lean` | `pureLastHom_eq_one_of_fixes_conj_last`, `topDescSweep`, `exists_sweep_commEquiv`, `killLastHom_artinRep_sweepForm`, `artinRep_sweepForm_of_zero` |
| Sec. 4.4 (General-`n` Lem. 2 & Headline Thm. 3) | `Papers/arxiv_2104_12715/GeneralTriviality.lean` | `sortingLoopBraid_two_linked_counterexample`, `signedBraidWord_eq_conjugateSignedWord_of_isUnlinked_of_milnorThree_eq_zero`, `sortingLoopBraid_eq_conjugateLoop_of_isUnlinked_of_milnorThree_eq_zero`, `unlinked_sortingLoopBraid_eq_one_of_milnorThree_eq_zero`, `unlinked_sortingLoopBraid_eq_one_iff_milnorThree_eq_zero`, `unlinked_sortingLoopBraid_eq_one_iff_milnorThreeWeight_eq_zero` |
| Sec. 4.3 & 5.4.1 (Complete `sort(4)` & Fig. 6) | `Papers/arxiv_2104_12715/SortFour.lean` | `sort4Finset`, `card_sort4Finset`, `mem_sort4Finset_iff`, `braidMoveDistance_eq_card_diffTriples_four`, `bruhat2Mu_counterexample_n4`, `card_unlinked_nontrivial_sort4`, `dsb_stats_net4_S0`, `dsb_stats_net4_S1`, `dsb_stats_net4_S2`, `dsb_stats_net4_S3`, `fig12_dsb_net4_S3_erratum`, `isUnlinked_and_milnorThree_dsb_net4_S3_repaired`, `expected_milnorThreeWeight_unlinked_dsb_sort4` |
| Root Export | `Papers/arxiv_2104_12715.lean` | Re-exports all fifteen modules above |
