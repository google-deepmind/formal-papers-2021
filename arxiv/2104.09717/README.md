# A Recursive Approach to Solving Parity Games in Quasipolynomial Time (`arXiv:2104.09717`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Recursive Approach to Solving Parity Games in Quasipolynomial Time*
- **Author(s)**: Karoliina Lehtinen, Paweł Parys, Sven Schewe, Dominik Wojtczak
- **Copyright**: Copyright © 2021–2022 Karoliina Lehtinen, Paweł Parys, Sven Schewe, Dominik Wojtczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.09717 (`arXiv:2104.09717v3`); DOI: https://doi.org/10.46298/lmcs-18(1:8)2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, lemmas, algorithms, complexity theorems,
parameter-regime corollaries, and Section 5 optimisations from Lehtinen, Parys, Schewe, and
Wojtczak (*A Recursive Approach to Solving Parity Games in Quasipolynomial Time*,
`arXiv:2104.09717`, LMCS 18(1:8) 2022) in Lean 4 under `namespace Papers.arxiv_2104_09717`,
proved completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All finite loopless total parity games are modeled directly over `Mathlib`'s directed-graph
carrier `Digraph V` (`Mathlib.Combinatorics.Digraph.Basic`), with explicit infinite plays,
history-dependent and positional strategies, winning regions, dominions, closed sets, and
both fixed-point and linear-time worklist attractor constructions.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2104_09717.Defs` | `Player`, `ParityGame` (over `Digraph V`), `IsSubgame`, plays, strategies, `winningRegion`, `IsDominion`, `IsClosed`, `attractor`, `edgeCount` |
| `Papers.arxiv_2104_09717.Attractor` | Play construction, attractor/closedness API, positional attractor strategy equivalence (`mem_attractor_iff_exists_strategy`), and `O(m)` backward-BFS worklist attractor (`worklistAttractor_eq_attractor`, `worklistAttractorSteps_le`) |
| `Papers.arxiv_2104_09717.Preliminaries` | Union/attractor closure of dominions and Lemmas 1–3 (`lem:att`, `lem:domstrat`, `lem:no-h`) |
| `Papers.arxiv_2104_09717.Determinacy` | Unconditional McNaughton–Zielonka positional determinacy (`determinacy`) and priority compression into `{1, …, 2|V|}` (`compressPriorities`) |
| `Papers.arxiv_2104_09717.Liverpool` | Algorithm 1 (`solveLiverpool`), LSW19 remark, Lemma 4 (`lem:cor-liv`), winning-region correctness, combinatorial call count, worklist time, recursion depth, and differential-stack space |
| `Papers.arxiv_2104_09717.Warsaw` | Algorithm 2 (`solveWarsaw`), Lemma 5 (`lem:cor-waw`), winning-region correctness, combinatorial call count, worklist time, recursion depth, and differential-stack space |
| `Papers.arxiv_2104_09717.Complexity` | Analytic bounds, Theorem 1 + all four regimes, Theorem 2 + compressed-priority bound, and formalization-notes witnesses |
| `Papers.arxiv_2104_09717.Optimisations` | Section 5 Optimisations 1–4 and the greatest priority-`d`-free sub-dominion theorem |
| `Papers.arxiv_2104_09717.AttractorOptimisations` | Section 5 Optimisations 5 and 6 plus the mixed-owner 4-vertex joint witness (`jointWitnessGame`, `jointWitness_spec`) |

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) (under `Papers.arxiv_2104_09717`) |
| :--- | :--- |
| Section 2: Parity games, plays, strategies, dominions, attractors (`main.tex:137-180`) | `ParityGame`, `ParityGame.IsSubgame`, `ParityGame.IsWinningStrategy`, `ParityGame.winningRegion`, `ParityGame.IsDominion`, `ParityGame.IsClosed`, `ParityGame.attractor`, `ParityGame.mem_attractor_iff_exists_strategy` |
| Positional determinacy of parity games (`main.tex:156, 178`) | `ParityGame.determinacy`, `ParityGame.isDominion_winningRegion`, `ParityGame.eq_winningRegion_of_dominion_bounds` |
| Lemma 1 (`lem:att`, `main.tex:182-185`) | `ParityGame.disjoint_attractor_of_isDominion`, `ParityGame.isDominion_sdiff_attractor` |
| Lemma 2 (`lem:domstrat`, `main.tex:195-198`) | `ParityGame.isDominion_inter_of_isClosed` |
| Lemma 3 (`lem:no-h`, `main.tex:206-209`) | `ParityGame.exists_subdominion_avoiding_priority` |
| Algorithm 1 (`alg:simple`, `main.tex:263-276`) | `ParityGame.solveLiverpool`, `ParityGame.solveLiverpoolEven`, `ParityGame.solveLiverpoolOdd` |
| Remark on LSW19 redundancy (`main.tex:278-285`) | `ParityGame.solveLiverpool_lsw19_eq` |
| Lemma 4 (`lem:cor-liv`, `main.tex:294-310`) | `ParityGame.solveLiverpool_correct`, `ParityGame.solveLiverpoolEven_correct`, `ParityGame.solveLiverpoolOdd_correct` |
| Section 3.3 call, time, and space recurrences (`main.tex:375-412`) | `ParityGame.callsLiverpool_le_choose`, `ParityGame.timeLiverpool_le`, `ParityGame.depthLiverpool_le`, `ParityGame.savedVerticesLiverpool_le`, `ParityGame.spaceLiverpool_le`, `Complexity.liverpool_choose_bound` |
| Theorem 1 (`main.tex:416-422`) | `ParityGame.solveLiverpool_eq_winningRegion`, `Complexity.theorem_liverpool`, `Complexity.liverpool_without_add_one_of_large_d` |
| Theorem 1 regimes (`d = o(log n)`, FPT, `d = O(log n)`, `d = ω(log n)`, `main.tex:424-434`) | `Complexity.liverpool_small_d`, `Complexity.liverpool_fpt`, `Complexity.liverpool_poly_of_log_d`, `Complexity.liverpool_large_d` |
| Algorithm 2 (`alg:parys`, `main.tex:460-481`) | `ParityGame.solveWarsaw`, `ParityGame.solveWarsawEven`, `ParityGame.solveWarsawOdd` |
| Lemma 5 (`lem:cor-waw`, `main.tex:498-561`) | `ParityGame.solveWarsaw_correct`, `ParityGame.solveWarsawEven_correct`, `ParityGame.solveWarsawOdd_correct` |
| Section 4.3 call, time, and space recurrences (`main.tex:564-603`) | `ParityGame.callsWarsaw_le_choose`, `ParityGame.timeWarsaw_add_le`, `ParityGame.timeWarsaw_le`, `ParityGame.depthWarsaw_le`, `ParityGame.savedVerticesWarsaw_le`, `ParityGame.spaceWarsaw_le`, `Complexity.warsaw_choose_bound` |
| Theorem 2 & priority compression (`main.tex:605-615`) | `ParityGame.solveWarsaw_eq_winningRegion`, `ParityGame.compressPriorities`, `ParityGame.compressPriorities_winningRegion_eq`, `Complexity.theorem_warsaw`, `Complexity.theorem_warsaw_compressed_bound`, `Complexity.solve_after_compressPriorities` |
| Section 5, Optimisation 1 (`main.tex:627-631`) | `ParityGame.solveWarsawOpt1`, `ParityGame.solveWarsawOpt1_correct`, `ParityGame.solveWarsawOpt1_eq_winningRegion` |
| Section 5, Optimisation 2 (`main.tex:633-634`) | `ParityGame.solveLiverpoolOpt2`, `ParityGame.solveLiverpoolOpt2_correct`, `ParityGame.solveLiverpoolOpt2_eq_winningRegion` |
| Section 5, Optimisation 3 (`main.tex:636-638`) | `ParityGame.opt3_initial_precision_spec` |
| Section 5, Optimisation 4 (`main.tex:640-645`) | `ParityGame.solveWarsawDirty`, `ParityGame.solveWarsawDirty_spec`, `ParityGame.solveWarsawDirty_eq_solveWarsaw` |
| Section 5, Optimisation 5 (`main.tex:647-671`) | `ParityGame.exists_greatest_subdominion_avoiding_priority`, `ParityGame.solveWarsawAttrOpt`, `ParityGame.solveWarsawAttrOpt_correct`, `ParityGame.solveWarsawAttrOpt_eq_winningRegion` |
| Section 5, Optimisation 6 (`main.tex:672`) | `ParityGame.solveLiverpoolAttrOpt`, `ParityGame.solveLiverpoolAttrOpt_correct`, `ParityGame.solveLiverpoolAttrOpt_eq_winningRegion` |
| Joint non-vacuity witness | `ParityGame.jointWitnessGame`, `ParityGame.jointWitness_spec` |

## Formalization Notes

Two minor expository remarks in `main.tex` (`arXiv:2104.09717`)
require slight precision when stated literally in Lean 4; in both cases the main algorithmic
correctness and complexity conclusions of Theorems 1 and 2 hold unconditionally as formalized:

1. **Recursion depth vs. differential-stack memory (`main.tex:412`, `main.tex:418`, `main.tex:607`)**:
   The informal space sketch at `main.tex:412` writes that *"the recursion has depth `O(log n)`,
   and at each level of recursion we only need to store some sets of vertices of size `O(n)`"*.
   Literally, the recursive call on `H` at Line 6 of Algorithm 1 (and all recursive calls of
   Algorithm 2) decrements `d` without halving `p_E` or `p_O`, so the call-stack depth can grow
   linearly in `d` (and linearly in `n` even when priorities are compressed to `{1, …, n}`).
   On the compressed-priority family `Papers.arxiv_2104_09717.Complexity.compressedDepthGame`
   (`n` vertices, `n` edges, bijective priorities `1, …, n`, `d = n`),
   `Papers.arxiv_2104_09717.Complexity.depth_compressed_family_witness` proves that both
   `depthLiverpool` and `depthWarsaw` are at least `n - 1`, and
   `Papers.arxiv_2104_09717.Complexity.not_log_depth_compressed_family` proves that neither
   is bounded by `C * log₂ n` for any constant `C`.

   Nevertheless, differential undo-stack storage achieves `spaceLiverpool ≤ m + 2n + d + 2⌊log₂ n⌋`
   (`Papers.arxiv_2104_09717.ParityGame.spaceLiverpool_le`) and `spaceWarsaw ≤ m + 2n + d`
   (`Papers.arxiv_2104_09717.ParityGame.spaceWarsaw_le`): each suspended call on
   `H = G \ Attr_p(N_d, G)` saves only the removed attractor set `Attr_p(N_d, G)` rather than a
   full `O(n)` copy of `G`, and because removed sets along any active call chain are pairwise
   disjoint subsets of `G`, `Papers.arxiv_2104_09717.ParityGame.savedVerticesLiverpool_le` and
   `Papers.arxiv_2104_09717.ParityGame.savedVerticesWarsaw_le` bound the peak saved vertex
   entries by `|G| ≤ n`. These bounds establish the `O(m + n log n)` memory bound of Theorems 1
   and 2 (`main.tex:418, 607`) whenever `d = O(m + n log n)`, and improve it to `O(m + n)`
   whenever `d = O(n)` (for example, after priority compression as in `main.tex:614-615`, where
   `d ≤ 2n` via `Papers.arxiv_2104_09717.Complexity.solve_after_compressPriorities`), rather than
   unconditionally for arbitrary `d`.

2. **Asymptotic shorthand `n^{O(log(1 + d / log n))}` in Theorem 1 (`main.tex:420` vs. `main.tex:119`)**:
   The explicit running-time bound `O(m · n^{4.9 + 2 log₂(1 + d / (2 log₂ n))})` of Theorem 1
   holds unconditionally for all `n ≥ 2` and `d : ℕ` (`Papers.arxiv_2104_09717.Complexity.theorem_liverpool`).
   However, for fixed `d` and any constant `K ≥ 0`,
   `Papers.arxiv_2104_09717.Complexity.rpow_logb_one_add_div_le_exp` shows that
   `n^{K · log₂(1 + d / log₂ n)} ≤ exp(K · d)` is uniformly bounded as `n → ∞`, so the
   simplified shorthand `= n^{O(log(1 + d / log n))}` at `main.tex:420` cannot dominate `m · n^{4.9}`
   for fixed `d` without either keeping `1 +` inside the exponent (`n^{O(1 + log(1 + d / log n))}`,
   as stated in the introduction at `main.tex:119` and proved unconditionally in
   `Papers.arxiv_2104_09717.Complexity.theorem_liverpool`) or assuming `d = Ω(log n)`
   (proved in `Papers.arxiv_2104_09717.Complexity.liverpool_without_add_one_of_large_d`).
   In Theorem 2 (`main.tex:609`), the `log n` term in the exponent absorbs the additive constant
   unconditionally for all `n ≥ 2` and `d : ℕ`.

## Upstream Reuse

* `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`): underlying directed graph carrier of `ParityGame`.
* `CslibFrontier.Foundations.Data.Nat.Choose.Real` (`Nat.choose_le_exp_mul_div_pow`): Stirling-type binomial upper bound `C(k, ℓ) ≤ (e · k / ℓ)^ℓ` used in Sections 3.3 and 4.3 (`main.tex:395, 588`).
* `CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb` (`Real.logb_two_pow`): exact binary-logarithm power simplification.
* `Mathlib.Analysis.Complex.ExponentialBounds` (`Real.log_two_gt_d9`): numerical lower bound on `ln 2` proving `log₂ e < 1.45` (`main.tex:410, 603`).
