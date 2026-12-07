# Nash Social Welfare for 2-value Instances (`arXiv:2106.14816`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of the main results, structural lemmas, exact polynomial-time algorithm, multi-tape Turing-machine complexity certificates, and general 2-value approximation algorithm from `arXiv:2106.14816`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Nash Social Welfare for 2-value Instances*
- **Author(s)**: Hannaneh Akrami, Bhaskar Ray Chaudhury, Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande
- **Copyright**: Copyright © 2021 Hannaneh Akrami, Bhaskar Ray Chaudhury, Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14816 (`arXiv:2106.14816v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

The formalization builds directly on canonical fair-division and polynomial-time Turing-machine definitions from `CslibFrontier` and `Mathlib`:

- **Fair division (`CslibFrontier.GameTheory.FairDivision.Indivisible`)**: `AdditiveValuation`, `BundleAllocation`, `BundleAllocation.IsComplete`, `BundleAllocation.transferGood`, `BundleAllocation.giveGood`, `AdditiveValuation.IsMaxNashWelfare`, `AdditiveValuation.exists_isMaxNashWelfare`.
- **Multi-tape Turing-machine polynomial time (`CslibFrontier.Computability.Machines.Turing.MultiTape`)**: `Turing.MultiTapeTM.ComputableInPolyTime`, `encUnary`, `encNat`, `encRat`, `encBool`, `encOption`, `encPair`, `encList`, `foldlWith_spec`, `iterateWith_spec`, `mergeSortWithInput`, `findWithInput`, `allWithInput`, `countPWithInput`, `rat_floor`, `rat_div'`, `rat_le'`, `intBin_toNat`.

## Module Overview

All declarations live in `namespace Papers.arxiv_2106_14816` and are re-exported by `Papers/arxiv_2106_14816.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | 2-value additive valuations, heavy/light splits, geometric-mean NSW, leximax order, bipartite alternating paths/cycles, symmetric-difference distance |
| `Leximax.lean` | Sorted profiles, `LexGt` strict total order, transfer dominance, water-filling profile uniqueness |
| `AltPath.lean` | Bipartite walk/path parity, heavy alternating-path augmentation, cycle extraction |
| `AltMates.lean` | Mate tracking in `A ⊕ B`, cycle toggling, alternating trail tracing |
| `AltDecomp.lean` | Path/cycle decomposition of `A ⊕ B` (`altDecomp_dichotomy`, `altDecomp_same_goods`) |
| `OptimalProperties.lean` | Lemmas 1–3, Corollaries 1–2, Observations 2–7, and Theorem 1 (`heavysim`) |
| `GreedyAndExamples.lean` | Example 1, Lemma 4 (greedy light allocation), and counterexamples for `p = 3/2` and `p = 5` |
| `BinaryAlg.lean` | Algorithm 1 (`BinaryMaxNSW`) and Theorem 8 (`binaryNSW`) |
| `Algorithm.lean` | Lemma 5 (`lemmaOne`), Corollary 3 (`subset`), and Algorithm 2 (`TwoValueMaxNSW`) |
| `Correctness.lean` | Lemma 6 (`importantLemma`), Theorem 9 (`oneCase`), Lemma 7 (`thisLemma`), Corollary 4 (`meetingOPT`), optimality of Algorithm 2 |
| `PolyTimeEncodings.lean` | Multi-tape TM encodings (`IntegralInstance`, `encAlloc`), decoding maps, `listSet`, `assignDegList` |
| `PolyTimeBinary.lean` | List-level Algorithm 1 (`binaryMaxNSWList`), `ComputableInPolyTime`, and BFS/augmentation correctness |
| `PolyTime.lean` | List-level Algorithm 2 (`twoValueMaxNSWList`), `ComputableInPolyTime`, and Theorem 10 (`IntegerResult`) |
| `Approximation.lean` | Rounding ratio `approxFactor`, Algorithm 3 (`approxTwoValueMaxNSW`, `approxTwoValueMaxNSWList`), Theorem 11 (`APXResult`), non-vacuity witnesses |

## Paper-to-Lean Result Mapping

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2106_14816.*`) |
| :--- | :--- |
| Introduction counterexample (`p = 5`, `main.tex:124`) | `remark_nsw_not_leximax` |
| Example 1 (`main.tex:343`) | `example_1_symmDiff` |
| Lemma 1 (`main.tex:389`) | `lemma_1_heavy_if_ge_min_add_two` |
| Corollary 1 (`\label{light-bundles}`, `main.tex:396`) | `corollary_1_light_bundles` |
| Lemma 2 (`main.tex:400`) | `lemma_2_no_heavy_alt_path_of_gt_add_p` |
| Lemma 3 (`\label{prop3}`, `main.tex:410`) | `lemma_3_not_optimal_of_light_heavy_swap` |
| Theorem 1 (`\label{heavysim}`, `main.tex:419`) | `theorem_1_heavysim`, `theorem_1_heavysim_card` |
| Observations 2–7 (`main.tex:431–554`) | `observation_2_noCycle`, `observation_3_noEvenLGoods`, `observation_4_jHasLessHeavyGoodThani`, `observation_5_jHasLessHeavyGoodThani_sub_one`, `observation_6_noEvenLAgents`, `observation_7_noOddL` |
| Corollary 2 (`main.tex:555`) | `corollary_2_leximax_optimal_heavy_part` |
| Lemma 4 (`\label{greedy}`, `main.tex:562`) | `lemma_4_greedy_light_allocation` |
| Section 3 remark (`p = 3/2`, `main.tex:575`) | `remark_heavysim_fails_three_halves` |
| Algorithm 1 (`\label{alg1}`, `main.tex:588`) | `binaryMaxNSW`, `binaryMaxNSWList` |
| Theorem 8 (`\label{binaryNSW}`, `main.tex:614`) | `theorem_8_binaryNSW`, `binaryMaxNSWList_spec` |
| Lemma 5 (`\label{lemmaOne}`, `main.tex:640`) | `lemma_5_remove_max_heavy_leximax` |
| Corollary 3 (`\label{subset}`, `main.tex:654`) | `corollary_3_leximax_heavy_monotone` |
| Algorithm 2 (`\label{alg2}`, `main.tex:675`) | `twoValueMaxNSW`, `twoValueMaxNSWList` |
| Lemma 6 (`\label{importantLemma}`, `main.tex:720`) | `lemma_6_phase3_invariants` |
| Theorem 9 (`\label{oneCase}`, `main.tex:753`) | `theorem_9_oneCase`, `theorem_9_oneCase_gen` |
| Lemma 7 (`\label{thisLemma}`, `main.tex:795`) | `lemma_7_phase1_heavy_card_ge` |
| Corollary 4 (`\label{meetingOPT}`, `main.tex:805`) | `corollary_4_meetingOPT` |
| Theorem 10 (`\label{IntegerResult}`, `main.tex:102, 818`) | `theorem_10_integerResult`, `twoValueMaxNSW_isMaxNashWelfare` |
| Algorithm 3 (`\label{alg3}`, `main.tex:831`) | `approxTwoValueMaxNSW`, `approxTwoValueMaxNSWList` |
| Theorem 11 (`\label{APXResult}`, `main.tex:850`) | `theorem_11_apxResult`, `approxTwoValueMaxNSW_spec` |

## Formalization Notes

All theorems, lemmas, observations, and corollaries in `arXiv:2106.14816` (`main.tex`) are true and formalized faithfully. One minor typographical inequality in the source prose is recorded and witnessed below:

1. **Approximation-factor lower bound (`main.tex:107`, `main.tex:828`, `arXiv:2106.14816`)**: The source text writes $\max\{\lfloor p\rfloor / p, p / \lceil p\rceil\} \ge \sqrt{2}$, mixing the $\le 1$ approximation convention ($\ge 1/\sqrt{2}$) with its reciprocal ($\le \sqrt{2} < e^{1/e}$). Because $\lfloor p\rfloor / p \le 1$ and $p / \lceil p\rceil \le 1$ for every $p > 1$, the quantity satisfies $\max\{\lfloor p\rfloor / p, p / \lceil p\rceil\} \le 1 < \sqrt{2}$ for every $p > 1$ (disproved under standard Lean axioms by `Papers.arxiv_2106_14816.approxFactor_le_one` and `Papers.arxiv_2106_14816.approxFactor_lt_sqrt_two`, with concrete witness `Papers.arxiv_2106_14816.sampleRationalInstance_wellFormed` at $p = 5/2$), while its sharp universal lower bound is $1 / \sqrt{2}$ (`Papers.arxiv_2106_14816.one_div_sqrt_two_le_approxFactor`), strictly exceeding $e^{-1/e}$.

## Verification

Build and check under Lean 4 (`v4.36.0`):

```bash
lake build
lake exe module-system Papers.arxiv_2106_14816
lake exe axioms --module Papers.arxiv_2106_14816
lake exe runLinter --no-build
```
