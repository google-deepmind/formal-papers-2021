# The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0, 1/2]$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, unconditional under standard Lean axioms) of:

- **Title:** The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0, 1/2]$
- **Authors:** Bethany Austhof, Patrick Bennett, Nick Christo
- **Source:** `arXiv:2101.02995v1` (`01_05_21.tex`); published in *The Electronic Journal of Combinatorics* **29** (2022), no. 1, Paper No. P1.24 ([https://doi.org/10.37236/10293](https://doi.org/10.37236/10293))

## Formalization Notes

- **Nonempty finite digraph convention (Theorem 1):** The ratio set `derangementPermRatioSet` ranges over nonempty finite digraphs (`0 < n` on `Fin n`, with general finite-type equivalence proved in `mem_derangementPermRatioSet_of_finite` and self-loop invariance in `mem_derangementPermRatioSet_iff_loopless`). Excluding the empty digraph on `Fin 0` is standard and necessary because it has one vacuous derangement and one permutation, giving ratio $1 > 1/2$.
- **Explicit domain hypotheses in Fact 2.1 (`choose_sub_div_choose_eq_mul_exp`, `descFactorial_div_eq_mul_exp`):** To justify the logarithmic Taylor expansion of $\ln(1 - i/b)$ in the proof of Fact 2.1, the formalization states explicit hypotheses $0 < b$, $b \le a$, and $2x \le b$, yielding an explicit universal error bound $|E| \le 2x^3/b^2 + x/b$. Every application in the paper satisfies $x = o(b)$, so these hypotheses hold automatically for all sufficiently large $k$.
- **Integer edge count rounding and $f_\ell(1)$ (Section 2.2):** The arc count of $G_{k,\ell}(m)$ is formalized as the integer floor $m = \lfloor p k^2 \ell \rfloor$ (`edgeCount p k ℓ`), which agrees asymptotically with $p k^2 \ell$ in Eqs. (2.1)–(2.9). In Section 2.2.2, $f_\ell(1)$ is evaluated as the full infinite series `cycleRatioSeries ℓ 1` (avoiding the minor typographical upper limit $k$ in the source's displayed sum for $f_\ell(1)$).
- **Retained probability factor in the $\mathbb{E}[X^2]$ tail bound (Eq. (2.7)):** In the tail regime $b \ge k^{1/10}$ of Eq. (2.7), the formalization retains the edge-probability factor $p^{2k\ell - b}$ (dropped in the paper's displayed tail inequality), ensuring the tail sum is $o((k!)^{2\ell} p^{2k\ell})$ relative to the main term.
- **Tightened head cutoff in Eq. (2.9) (`perm_prod_avoidMatchingCount_le`):** To apply Fact 2.2 directly to $h(k - j - b_c,\, k - i - b_c - 2j)$ with $a = k - j - b_c$ and $b' = k - i - b_c - 2j$ (where $a - b' = i + j$), the head cutoff in Eq. (2.9) is tightened from $i, j, b \le k^{1/10}$ to $i, j, b \le k^{1/10}/4$. This guarantees $i + j \le (k - j - b_c)^{1/10}$ directly while keeping the tail contribution negligible and leaving all asymptotic statements unchanged.

## Source & Attribution

- **Title:** *The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$*
- **Author(s):** Bethany Austhof, Patrick Bennett, Nick Christo
- **Copyright:** Copyright © 2021–2022 Bethany Austhof, Patrick Bennett, Nick Christo (retained under CC BY 4.0).
- **Source:** [https://arxiv.org/abs/2101.02995](https://arxiv.org/abs/2101.02995) (`arXiv:2101.02995` / `arXiv:2101.02995v1`); DOI: [https://doi.org/10.37236/10293](https://doi.org/10.37236/10293); *The Electronic Journal of Combinatorics* (2022).
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind under Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2101_02995/` and `Papers/arxiv_2101_02995.lean`, together with this `README.md`, are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every theorem, numbered fact, intermediate equation, asymptotic estimate, probabilistic concentration statement, and proof step in compiled sections 1–2 of `01_05_21.tex` (`arXiv:2101.02995v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations isolated inside `namespace Papers.arxiv_2101_02995`. Section 3 ("Remarks and Open Problems") contains informal remarks and open problems without theorem statements.

All digraphs are represented on `Mathlib`'s canonical `Digraph V` (`Mathlib.Combinatorics.Digraph.Basic`) with `PaperLib.Combinatorics.Digraph.{Basic,Connectivity}` (`Digraph.loopless`, `Digraph.IsLoopless`, `Digraph.Iso`, `Digraph.ofArcSet`), bijections `Equiv.Perm V`, `derangements V`, nonempty finite vertex sets (`0 < n` on `Fin n` and `[Finite V] [Nonempty V]`), the directed $\ell$-cycle blow-up `cycleBlowup k ℓ` on `Fin k × Fin ℓ`, multinomial compositions `Finset.piAntidiag`, and the uniform $m$-arc random subgraph space `subgraphsWithEdges k ℓ m` (`m = ⌊p k^2 ℓ⌋`) equipped with `ProbabilityTheory.uniformOn` (`randomSubgraphMeasure k ℓ m`, strictly loopless whenever `ℓ ≥ 2`).

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2101_02995`.

| Source section (`01_05_21.tex`, `arXiv:2101.02995v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 Introduction, Theorem 1 (statement, lines 277–285) | `Papers/arxiv_2101_02995/Defs.lean`, `Papers/arxiv_2101_02995/Main.lean` | `IsPerm`, `IsDerangement`, `derangementPermRatio`, `derangementPermRatioSet`, `Icc_half_subset_closure_derangementPermRatioSet`, `Icc_half_subset_closure_derangementPermRatioSet_inter`, `dense_subtype_derangementPermRatioSet`, `dense_derangementPermRatioSet_Icc`, `exists_seq_derangementPermRatio_tendsto` |
| §2.1 Outline: $r = 0$ and $r = 1/2$ boundary cases (line 292) | `Papers/arxiv_2101_02995/Defs.lean` | `derangementCount_bot_fin_one`, `permCount_bot_fin_one`, `zero_mem_derangementPermRatioSet`, `cycleDigraph`, `isLoopless_cycleDigraph`, `derangementCount_cycleDigraph`, `permCount_cycleDigraph`, `derangementPermRatio_cycleDigraph`, `half_mem_derangementPermRatioSet`, `cycleDigraph_three_witness` |
| §2.1 Outline: cycle blow-up $D_{k,\ell}$ enumeration (lines 294–297) | `Papers/arxiv_2101_02995/CycleBlowup.lean` | `cycleBlowup`, `isLoopless_cycleBlowup`, `ofArcFinset`, `permArcs`, `fixedPerPart`, `card_permFinset_fixedPerPart`, `derangementCount_cycleBlowup`, `permCount_cycleBlowup`, `derangementPermRatio_cycleBlowup` |
| §2.2 Setup: $G_{k,\ell}(m)$, $X$, $Y$, exact moments, Chebyshev concentration (lines 301–306, 332, 365–369, 415, 458) | `Papers/arxiv_2101_02995/RandomSubgraph.lean` | `subgraphsWithEdges`, `randomSubgraphMeasure`, `isProbabilityMeasure_randomSubgraphMeasure`, `derangementRV`, `permRV`, `unifExpect`, `unifExpect_eq_integral`, `unifExpect_derangementRV_eq`, `unifExpect_permRV_eq`, `unifExpect_derangementRV_sq_eq_sum`, `unifExpect_permRV_sq_eq_sum`, `variance_uniformOn_finset_eq`, `uniformOn_real_ge_le_variance_div_sq`, `uniformOn_ratio_close_ge_of_second_moment`, `randomSubgraphMeasure_ratio_close_ge`, `exists_mem_ratio_close_of_second_moment` |
| §2.2.1 Fact 2.1, Eq. (2.2), §2.2.2 Choosing $p, \ell$ (lines 311–360) | `Papers/arxiv_2101_02995/AnalyticEstimates.lean` | `choose_sub_div_choose_eq_descFactorial_div`, `choose_sub_div_choose_le_pow_div`, `choose_sub_div_choose_eq_mul_exp`, `cycleRatioSeries`, `exists_params_cycleRatioSeries_eq` |
| §2.2.1 First moments of $X, Y$: Eqs. (2.1), (2.3)–(2.5) (lines 305–344) | `Papers/arxiv_2101_02995/FirstMoments.lean` | `edgeCount`, `firstMomentScale`, `unifExpect_derangementRV_tendsto`, `unifExpect_permRV_sum_exp_error`, `unifExpect_permRV_sqrt_split`, `unifExpect_permRV_tendsto`, `unifExpect_derangementRV_div_permRV_tendsto` |
| §2.2.3 Matching avoidance Fact 2.2, Eq. (2.6) & compositions $S_b$ (lines 371–419) | `Papers/arxiv_2101_02995/AnalyticEstimates.lean` | `avoidMatchingCount`, `card_perm_avoid_eq_avoidMatchingCount`, `card_equiv_avoid_eq_avoidMatchingCount`, `avoidMatchingCount_asymp`, `compSet`, `sum_compSet_inv_prod_factorial` |
| §2.2.3 Second-moment decompositions Eqs. (2.7)–(2.8) (lines 413–462) | `Papers/arxiv_2101_02995/SecondMomentDecomp.lean` | `unifExpect_derangementRV_sq_eq_decomp`, `unifExpect_permRV_sq_le_decomp` |
| §2.2.3 Derangement second-moment concentration $\mathbb{E}[X^2] \sim \mathbb{E}[X]^2$ (lines 420–450) | `Papers/arxiv_2101_02995/SecondMomentDerang.lean` | `unifExpect_derangementRV_sq_div_sq_tendsto`, `eventually_unifExpect_derangementRV_sq_lt` |
| §2.2.3 Permutation product estimate Eq. (2.9) & concentration $\mathbb{E}[Y^2] \sim \mathbb{E}[Y]^2$ (lines 464–504) | `Papers/arxiv_2101_02995/SecondMomentAsymp.lean` | `perm_prod_avoidMatchingCount_le`, `eventually_unifExpect_permRV_sq_div_scale_sq_le`, `eventually_unifExpect_permRV_sq_lt`, `unifExpect_permRV_sq_div_sq_tendsto` |
| §2 Main proof assembly & ratio concentration Theorem 1 (lines 283–285, 292, 365–369) | `Papers/arxiv_2101_02995/Main.lean` | `tendsto_randomSubgraphMeasure_ratio_close`, `exists_ratio_close_in_cycleBlowup`, `Icc_half_subset_closure_derangementPermRatioSet`, `Icc_half_subset_closure_derangementPermRatioSet_inter`, `dense_subtype_derangementPermRatioSet`, `dense_derangementPermRatioSet_Icc`, `exists_seq_derangementPermRatio_tendsto`, `main_nonempty_loopless_witnesses` |
| Umbrella module re-exporting all submodules | `Papers/arxiv_2101_02995.lean` | Imports all 9 submodules |
