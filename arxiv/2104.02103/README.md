# Exact Algorithms for No-Rainbow Coloring and Phylogenetic Decisiveness (`arXiv:2104.02103v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exact Algorithms for No-Rainbow Coloring and Phylogenetic Decisiveness*
- **Author(s)**: Ghazaleh Parvini, David Fernández-Baca
- **Copyright**: Copyright © 2021 Ghazaleh Parvini, David Fernández-Baca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02103v1 (`arXiv:2104.02103v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes Ghazaleh Parvini and David Fernández-Baca, *"Exact Algorithms for
No-Rainbow Coloring and Phylogenetic Decisiveness"* (`arXiv:2104.02103v1`), in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Section 2 (Preliminaries)** and **Section 3 (Deterministic Local Search)**: All definitions,
  Algorithm 1 (`DetNRC` and `DetLocalSearch`), Lemma 1 (`lem:initial`), Lemma 2 (`lem:freeze1`),
  a sharp repaired form of Lemma 3 (`lem:localSearchAndFreeze`) under the `ConstOutside` invariant
  preserved by `DetNRC`, and **Theorem 1** (exact iff correctness and worst-case `O*((r - 1)^((r - 1)n/r))`
  running time, including `O*(1.59^n)` for `r = 3` and `O*(2.28^n)` for `r = 4`) are formalized
  and proved in full under standard Lean axioms.
- **Section 4 (Randomized Algorithm)**: Algorithm 2 (`RandNRC` and `RandLocalSearch`) is formalized
  as discrete `PMF Bool` distributions using `Cslib.Probability.PMF` and `CslibFrontier.Probability.IID`.
  One-sided soundness (zero false positives), the worst-case `O*((r / 2)^n)` running-time bounds
  (`O*(1.5^n)` for `r = 3` and `O*(2^n)` for `r = 4`), and the auxiliary binomial and probability
  amplification identities are proved under standard Lean axioms. However, the success-probability
  lower bounds claimed in **Lemma 4** (`lem:localSearch`) and **Theorem 2** do not hold as stated
  and are formally refuted under standard Lean axioms (detailed below).

## Formalization Notes

All discrepancies below refer strictly to the compiled text of `main.tex`
(`arXiv:2104.02103v1`) and are accompanied by compiling theorems proved under standard Lean axioms.

1. **Number of initial candidate pairs (`main.tex:234`)**:
   The prose remarks that there are `C(n, r) * r` initial candidate pairs. With labeled colors
   `[r]`, choosing an `r`-subset `F` and a bijection `F ≃ [r]` together with a uniform color outside
   `F` yields `C(n, r) * r! * r` pairs when `r < n` (`card_initialCandidatePairs_of_lt`) and `r!`
   pairs when `n = r` (`card_initialCandidatePairs_of_eq`); for `r = 3, n = 4`, this is `72 ≠ 12`
   (`card_initialCandidatePairs_fin4_three_ne`). Fixing one canonical bijection per `F` via color
   symmetry yields `canonInitialCandidatePairs` of size `≤ C(n, r) * r`
   (`card_canonInitialCandidatePairs_le`), which still suffices for Lemma 1 up to color permutation
   (`exists_mem_canonInitialCandidatePairs_of_hasNoRainbowColoring`). Either bound is polynomial
   in `n` for fixed `r`, so Theorem 1's `O*` running time is unaffected.

2. **Literal "within `g`" definition (`main.tex:258`) and Lemma 3 (`lem:localSearchAndFreeze`, `main.tex:262–265`)**:
   - The second disjunct of line 258 (`|e ∩ F'| ≠ r - 1` for every `e ∈ E`, plus the typo `d(c, c*)`
     for `d(c, c')`) omits the requirement from Lemma 2 that `c'` induce no rainbow edge contained
     in `F'`. Without it, the single-edge hypergraph `({0, 1, 2}, {{0, 1, 2}})` satisfies
     `IsWithinNoRainbowLiteral` even though it has no no-rainbow coloring and `DetLocalSearch`
     returns `false` (`exists_counterexample_isWithinNoRainbowLiteral`).
   - For a general candidate pair `(c, F)` where `c` is *not* constant outside `F`, two additional
     edge cases arise: (i) every rainbow edge can satisfy `|e ∩ F| ≤ r - 2` while some non-rainbow
     edge satisfies `|e ∩ F| = r - 1`, leaving Line 215 with no selectable rainbow edge
     (`exists_counterexample_detLocalSearch_nonConstOutside`); and (ii) Line 205 (`g = 0` and `c`
     induces a rainbow edge) precedes Line 211 (`|e ∩ F| ≠ r - 1`), causing `DetLocalSearch` to
     return `false` at `g = 0` even when `(c', F')` satisfies Lemma 2
     (`exists_counterexample_detLocalSearch_baseOrder`).
   - **Sharp repair**: Every initial candidate pair satisfies `ConstOutside c F` (all unfrozen
     vertices share one color), and every recursive call of `DetLocalSearch` preserves
     `ConstOutside`. Under `ConstOutside c F`, no rainbow edge can satisfy `|e ∩ F| ≤ r - 2`
     (`not_isRainbowEdge_of_constOutside_of_card_inter_le`), and `detLocalSearchWith` satisfies
     the exact characterization `detLocalSearchWith H sel c F g = true ↔ IsWithinNoRainbow H c F g`
     for all `g : ℕ` (`detLocalSearchWith_ret_iff_isWithinNoRainbow`), together with unconditional
     soundness (`detLocalSearchWith_sound`) and the `O*((r - 1)^g)` time bound
     (`detLocalSearchWith_time_le`). Because `DetNRC` invokes `DetLocalSearch` solely on initial
     candidate pairs, **Theorem 1 holds unconditionally as written**.

3. **Algorithm 2 (`main.tex:293–335`), Lemma 4 (`lem:localSearch`, `main.tex:348–350`), and Theorem 2 (`main.tex:376–379`)**:
   - Lemma 4 states `|F| = 4` (intended `|F| = r`, matching `m = n - r` at `main.tex:357`), and
     the proof at `main.tex:355` writes "rainbow coloring" where "no-rainbow coloring" is intended.
   - Line 316 runs `for i = 1 to n - r` and returns `0` after the loop (`main.tex:331`), omitting a
     final check after the `(n - r)`-th recoloring (and executing `0` iterations when `n = r`,
     refuted at `r = 4, n = 4` by
     `Papers.arxiv_2104_02103.refute_lemma_localSearch_literal_offByOne`).
   - More fundamentally, unlike `DetNRC`, `RandNRC` assigns unfrozen vertices independent uniform
     random colors (`main.tex:303`), so `ConstOutside` does not hold. Consequently, the four-way
     case split in the proof of Lemma 4 (`main.tex:353`) misses a fifth case in which no rainbow
     edge lies in `F`, some non-rainbow edge meets `F` in `r - 1` vertices (blocking Line 321),
     and every rainbow edge meets `F` in `≤ r - 2` vertices (leaving Line 325 with no selectable
     edge). Modifying Line 321 to the commented condition `|e ∩ F| ≤ r - 2` for every rainbow edge
     (`main.tex:212`) is unsound (`exists_unsound_modified_line321`). On the cyclic-block
     hypergraph `cycleBlockHypergraph r s` (`r ≥ 3, s ≥ 2, n = r * s`, defined in
     `CycleBlock.lean`), every accepting run can only recolor bad vertices adjacent along `C_s` to
     the seed vertices; any bad vertex trapped between two initially good vertices yields success
     probability `0` (`randLocalSearchFuel_eq_zero_of_hasBarrier`), and any wrong recoloring
     immediately creates a rainbow edge inside `F` (`inducesRainbowEdgeIn_of_wrong_recolor`). Under
     all standing and local hypotheses of `arXiv:2104.02103v1` (jointly inhabited by
     `Papers.arxiv_2104_02103.exists_nonvacuous_cycleBlock_standing_hyps`), this gives
     `Pr[RandLocalSearch = true] ≤ (1 + s(s - 1) / 2)^r / r^(r(s - 1))`
     (`Papers.arxiv_2104_02103.randLocalSearchPMF_cycleBlock_le`), refuting **Lemma 4**
     (`lem:localSearch`, `main.tex:348–350`, `arXiv:2104.02103v1`) via
     `Papers.arxiv_2104_02103.refute_lemma_localSearch_r4` (`r = 4`, `n = 28`, `|F| = 4 = r`,
     satisfying both the literal `|F| = 4` text and the intended `|F| = r`) and
     `Papers.arxiv_2104_02103.refute_lemma_localSearch_r3` (`r = 3`, `n = 18`, `|F| = 3 = r`).
   - It likewise refutes the `1 - 1 / e^α` success-probability bound of **Theorem 2**
     (`main.tex:376–379`, `arXiv:2104.02103v1`) via
     `Papers.arxiv_2104_02103.refute_theorem_randNRC_r4` (`r = 4`, `n = 60`, `α = 2`) and
     `Papers.arxiv_2104_02103.refute_theorem_randNRC_r3` (`r = 3`, `n = 42`, `α = 2`), holding
     for every valid edge-selection rule, every step budget `k` (covering both the literal `n - r`
     loop and repaired `n - r + 1`/arbitrary-fuel runs), and both one-bijection-per-`F` (`canonSeeds`)
     and all-`r!`-bijections-per-`F` (`allSeeds`) inner loops. Consequently, the `1 - 1 / e^α`
     success-probability guarantee of Theorem 2 (`main.tex:376–379`, which depends on Lemma 4) is
     not formalized; its independent one-sided soundness and `O*((r / 2)^n)` running-time claim
     are formalized in `Randomized.lean`.

## Module Structure & Source Map

| Source Item (`main.tex`) | Module | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Preliminaries (`L149–171`, `L227`, `L234`) | `Defs.lean` | `IsNeighbor`, `AgreeOn`, `IsRainbowEdge`, `IsNoRainbowColoring`, `HasNoRainbowColoring`, `IsCandidatePair`, `IsInitialCandidatePair`, `IsOStar` | Formalized |
| Algorithm 1 (`L183–225`) | `Deterministic.lean` | `detLocalSearchWith`, `detNRCWith`, `detNRC` | Formalized |
| Lemma 1 (`lem:initial`, `L237–239`) | `Deterministic.lean` | `exists_initialCandidatePair_hammingDist_le`, `exists_initialCandidatePair_hammingDist_le_real` | Proved |
| Lemma 2 (`lem:freeze1`, `L247–250`) | `Deterministic.lean` | `exists_noRainbowColoring_of_card_inter_ne` | Proved |
| Lemma 3 (`lem:localSearchAndFreeze`, `L262–265`) | `Deterministic.lean` | `detLocalSearchWith_sound`, `detLocalSearchWith_ret_iff_isWithinNoRainbow`, `detLocalSearchWith_time_le`, `exists_counterexample_*` | Repaired with witnesses |
| Theorem 1 (`L277–279`) | `Deterministic.lean` | `detNRCWith_ret_iff_hasNoRainbowColoring`, `detNRC_ret_iff_hasNoRainbowColoring`, `isOStar_detNRCWorstCaseTime`, `isOStar_detNRCWorstCaseTime_three`, `isOStar_detNRCWorstCaseTime_four` | Proved |
| Algorithm 2 (`L293–335`) | `Randomized.lean` | `randLocalSearchFuel`, `randLocalSearchLiteral`, `randLocalSearchPMF`, `randNRCTrialPMF`, `randNRCPMF` | Formalized (soundness + time proved) |
| Cyclic-block family & invariants | `CycleBlock.lean` | `cycleBlockHypergraph`, `unique_noRainbowColoring_cycleBlockHypergraph`, `rainbow_inter_edge_spec`, `inducesRainbowEdgeIn_of_wrong_recolor` | Proved |
| Lemma 4 (`lem:localSearch`, `L348–350`) | `Refutation.lean` | `randLocalSearchPMF_cycleBlock_le`, `refute_lemma_localSearch_r4`, `refute_lemma_localSearch_r3`, `refute_lemma_localSearch_literal_offByOne` | Refuted |
| Theorem 2 — runtime (`L377–379`) | `Randomized.lean` | `isOStar_randNRCWorstCaseTime`, `isOStar_randNRCWorstCaseTime_three`, `isOStar_randNRCWorstCaseTime_four` | Proved |
| Theorem 2 — success probability (`L376–377`) | `Refutation.lean` | `refute_theorem_randNRC_r4`, `refute_theorem_randNRC_r3` | Refuted |

## Upstream Dependencies Reused

- `TauCeti.Combinatorics.Hypergraph.Basic`: `TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.empty`, `TauCeti.UniformHypergraph.complete`, `TauCeti.UniformHypergraph.card_edges_le`
- `Mathlib.InformationTheory.Hamming`: `hammingDist`, `hammingDist_eq_zero`, `hammingDist_triangle`
- `Mathlib.Analysis.Asymptotics.Defs`: `Asymptotics.IsBigO`
- `Cslib.Algorithms.Lean.TimeM`: `Cslib.Algorithms.Lean.TimeM`
- `Cslib.Probability.PMF`: `Cslib.Probability.PMF.uniformOfFinset`, `Cslib.Probability.PMF.uniformOfFintype`
- `CslibFrontier.Probability.IID` & `CslibFrontier.Probability.PMF.Bool`: `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.piFin_map_eval`, `Cslib.Probability.PMF.map_true_le_sum`, `Cslib.Probability.PMF.apply_true_add_apply_false`
