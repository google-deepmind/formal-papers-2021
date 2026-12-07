# Formalization of *Matchings with Group Fairness Constraints: Online and Offline Algorithms* (`arXiv:2105.09522`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, models, lemmas, propositions, facts, and theorems in the compiled full version (`\Fulltrue`) of `main.tex`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`, and zero megatheorem or conjecture axioms.

## Source & Attribution

- **Title**: *Matchings with Group Fairness Constraints: Online and Offline Algorithms*
- **Author(s)**: Govind S. Sankar, Anand Louis, Meghana Nasre, Prajakta Nimbhorkar
- **Copyright**: Copyright © 2021 Govind S. Sankar, Anand Louis, Meghana Nasre, Prajakta Nimbhorkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09522 (`arXiv:2105.09522v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All declarations live inside `namespace Papers.arxiv_2105_09522` and build directly on canonical upstream libraries:

- **`TauCeti.Data.Finset.Laminar`** (`Finset.NestedOrDisjoint`, `Finset.nestedOrDisjoint_def`): laminar set families for item and platform class hierarchies.
- **`Mathlib.Combinatorics.Hypergraph.Basic`** and **`PaperLib.Combinatorics.Hypergraph.Defs`** (`Hypergraph`, `Hypergraph.degree`, `Hypergraph.maxDegree`): bridged to `GMISInstance` via `GMISInstance.ofHypergraph`, `GMISInstance.degree_ofHypergraph`, and `prop_gmis_hypergraph`.
- **`CslibFrontier.Computability.Complexity.Problems.GeneralIntegerProgramming`** (`Cslib.Complexity.IntegerProgram`, `IntegerProgram.Feasible`): bridged to the constant-class type integer program (`typeIPToIntegerProgram_feasible_iff`).
- **`CslibFrontier.Computability.Complexity.Problems.IndependentSet`**, **`ThreeSATThree`**, and **`CslibFrontier.Computability.PCP.Approximation.IndependentSet`** (`IndependentSet`, `IndependentSet_npHard`, `SAT.toIndependentSet`, `ThreeSATThree_npHard`, `GapIndependentSet_npHard`, `GapIndependentSet_notMem_PromiseP`): formal Turing-machine polynomial-time MIS-to-CMM reduction, unconditional `NP`-completeness, constant-factor PCP gap hardness (`∀ s ∈ (0, 1)`), bounded-class (`Δ = 4`) `NP`-hardness, and exact size-, factor-, and degree-preserving approximation transfer theorems for Proposition 1.
- **`CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking`** (`djkWeight`, `gridKey`, `gridKey_injective`) and **`CslibFrontier.Probability.TupleSampler`** (`sum_sum_update_eq_card_nsmul_sum`): discrete `K`-grid primal-dual fitting and `K → ∞` permutation limit for Theorem 4 (`1 - e⁻¹`).

For Proposition 1, the paper cites external Maximum Independent Set inapproximability theorems (Håstad 1999 / Zuckerman 2006 `n^{ε - 1}` for general graphs; Austrin–Khot–Safra 2011 and Bansal 2015 for bounded-degree graphs) and obtains the corresponding CMM hardness via its polynomial-time reduction from MIS (`main.tex:409-425`). Rather than introducing unproved axioms for those external MIS bounds, `Hardness.lean` proves unconditionally under standard Lean axioms: (1) formal Turing-machine `ComputableInPolyTime` complexity of the reduction preserving `|A| = |V|`, `OPT = α(G)`, and `itemClassCount = degree`; (2) `NP`-completeness of single-platform unweighted CMM; (3) constant-factor `PromiseProblem.NPHard` inapproximability (`∀ s ∈ (0, 1)`) via `CslibFrontier`'s PCP theorem; (4) `NP`-hardness of bounded-class CMM at `Δ = 4` via `ThreeSATThree`; and (5) exact polynomial-time approximation transfer theorems (`prop_hardness_indset_general_transfer`, `prop_hardness_indset_bounded_degree_transfer`) transferring any general or bounded-degree MIS inapproximability factor verbatim to single-platform unweighted CMM.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2105_09522/Defs.lean` | Laminar families, `GMISInstance` (+ Mathlib/PaperLib `Hypergraph` bridge), `ManyToOneCMM` (Model 1), `ManyToManyCMM` (Model 2) |
| `Papers/arxiv_2105_09522/OfflineGreedy.lean` | Lemma 1, Proposition 2, weighted greedy, Theorem 2, Theorem 5 (+ counterexample & sharp repair), Fair Ranking, Simultaneous Matchings |
| `Papers/arxiv_2105_09522/ConstantClasses.lean` | Lemma 2, Theorem 6 (+ `{0, 1}` IP counterexample & `ℕ`-IP equivalence via `Cslib.Complexity.IntegerProgram`), Theorem 1 (`1/2`-approx and exact constant-`(k, Δ)` solver) |
| `Papers/arxiv_2105_09522/Hardness.lean` | Proposition 1: formal `ComputableInPolyTime` MIS-to-CMM reduction, `NP`-completeness, PCP gap hardness, `Δ = 4` hardness, and general/bounded-degree approximation transfers |
| `Papers/arxiv_2105_09522/OnlineGreedy.lean` | Theorem 3 (adversarial online greedy `1 / (Δ + 1)`-competitive ratio), Primal/Dual LP, weak LP duality, and Fact 1 (dual fitting) |
| `Papers/arxiv_2105_09522/OnlineLaminar.lean` | Laminar constraint systems, master laminar exchange lemma, greedy & closure monotonicity, synchronized two-run invariant, and Lemma 3 (`lemma-item`) |
| `Papers/arxiv_2105_09522/OnlineDual.lean` | Permutation and `K`-grid arrival orderings, counterexample to the child-zeroing dual update, and the telescoping marginal laminar dual |
| `Papers/arxiv_2105_09522/OnlineRandom.lean` | Theorem 4: discrete `K`-grid competitive ratio and `K → ∞` limit proving the exact `1 - e⁻¹` random-order competitive ratio |
| `Papers/arxiv_2105_09522/Witnesses.lean` | Concrete non-degenerate intended-domain joint-hypothesis non-vacuity witnesses across all models and headline theorems |
| `Papers/arxiv_2105_09522.lean` | Package root re-exporting all submodules |

## Source-to-Lean Theorem Mapping

| Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2105_09522`) | Status |
| :--- | :--- | :--- |
| Model 1 (`\label{mod:mo}`, `main.tex:167-179, 252-254`) | `ManyToOneCMM`, `ManyToOneCMM.IsFeasible` | Faithful |
| Model 2 (`\label{mod:mm}`, `main.tex:256-261`) | `ManyToManyCMM`, `ManyToManyCMM.IsFeasible`, `ManyToOneCMM.isFeasible_toManyToMany_iff` | Faithful |
| Model 3 (`\label{mod:random}`, `main.tex:269-271, 685`) | `permArrivals`, `expectedRandomOrderMatchingSize` | Faithful |
| Theorem 1 part 1 (`\label{thm:constant-classes}`, `main.tex:280-284, 597`) | `thm_constant_classes_exact` | Faithful |
| Theorem 1 part 2 (`\label{thm:constant-classes}`, `main.tex:280-284, 569`) | `thm_constant_classes_half_approx` | Faithful |
| Theorem 2 (`\label{thm:approx-delta-lam}`, `main.tex:291-295, 506-520`) | `thm_approx_delta_lam_manyToOne`, `thm_approx_delta_lam_manyToMany`, `weightedGreedyGMIS_ratio` | Faithful (unweighted & weighted) |
| Proposition 1 (`\label{prop:hardness-indset1}`, `main.tex:300-309, 409-425`) | `computableInPolyTime_misGraphToCMM`, `optCard_misGraphToCMM_eq_indepNum`, `itemClassCount_misGraphToCMM_eq_degree`, `singlePlatformCMM_npComplete`, `gapSinglePlatformCMM_npHard`, `boundedClassCMM_four_npHard`, `prop_hardness_indset_general_transfer`, `prop_hardness_indset_bounded_degree_transfer` | Faithful reduction + unconditional NP/PCP/`Δ=4` hardness & transfer |
| Theorem 3 (`\label{thm:approx-online-delta-lam}`, `main.tex:316-318, 676-679`) | `thm_approx_online_delta_lam_manyToOne`, `thm_approx_online_delta_lam_manyToMany` | Faithful |
| Theorem 4 (`\label{thm:approx-online-random}`, `main.tex:322-324, 681-875`) | `thm_approx_online_random`, `thm_approx_online_random_lp` | Faithful (see Formalization Notes §3) |
| Proposition 2 (`\label{prop:gmis}`, `main.tex:346-349`) | `prop_gmis`, `prop_gmis_hypergraph` | Faithful |
| Theorem 5 (`\label{thm:approx-avg-degree}`, `main.tex:351-354, 607-618`) | `thm_approx_avg_degree`, `thm_approx_avg_degree_of_ge_half_r`, `thm_approx_avg_degree_counterexample` | Repaired (see Formalization Notes §1) |
| Fair Ranking implication (`main.tex:357-388`) | `FairRankingInstance`, `FairRankingInstance.fairRanking_approx` | Faithful |
| Simultaneous Matchings implication (`main.tex:393-397`) | `SimultaneousMatchingInstance`, `SimultaneousMatchingInstance.simultaneousMatching_isFeasible_iff` | Faithful |
| Lemma 1 (`\label{lem:hyper-indep}`, `main.tex:451-495`) | `lemma_hyper_indep`, `card_le_mul_of_isMaximal` | Faithful |
| Remark 1 (Weights on items, `main.tex:512-520`) | `weightedGreedyGMIS_ratio`, `thm_approx_delta_lam_manyToOne`, `thm_approx_delta_lam_manyToMany` | Faithful |
| Lemma 2 (`\label{lemma:single-to-mul-platform}`, `main.tex:528-564`) | `lemma_single_to_mul_platform`, `thm_approx_delta_lam_via_lemma2` | Faithful |
| Theorem 6 (`\label{thm:constant_classes_formal}`, `main.tex:568-598`) | `typeIP_equiv_gmis`, `typeIPToIntegerProgram_feasible_iff`, `solveTypeIP_optimal`, `typeIP_zero_one_counterexample` | Repaired (see Formalization Notes §2) |
| Fact 1 (`\label{fact:dual_fitting}`, `main.tex:744-759`) | `weak_duality`, `fact_dual_fitting`, `fact_dual_fitting_matching` | Faithful |
| Lemma 3 (`\label{lemma-item}`, `main.tex:796-820`) | `onlineGreedyCMM_deleteItem_invariant`, `lemma_item` | Faithful |

## Formalization Notes

During formalization of `arXiv:2105.09522` (`main.tex`), three minor statement/proof discrepancies in the source text required clarification or repair, each documented below with a compiling witness theorem proved under standard Lean axioms.

1. **Regime boundary in Theorem 5 (`\label{thm:approx-avg-degree}`, `main.tex:351-354, 611-612`).**
   The source states an approximation guarantee of `r / (4 Δ)` for every hypergraph of average vertex degree `Δ` and `r = OPT / n`. When `0 < Δ < r / 4`, however, `r / (4 Δ) > 1`, so no feasible solution can achieve cardinality `(r / (4 Δ)) · OPT`. In the proof (`main.tex:611-612`), the induced subgraph on low-degree vertices has maximum degree `D = ⌊(2 / r) Δ⌋`, which drops to `0` when `Δ < r / 2`; applying greedy then recovers at least `1 / 2` of `OPT` rather than `r / (4 Δ)`.
   - **Witness:** `Papers.arxiv_2105_09522.thm_approx_avg_degree_counterexample` (`OfflineGreedy.lean`) exhibits a 10-vertex, 1-hyperedge GMIS instance (`edge = {0}`, `quota = 1`, `Δ = 1/10`, `OPT = 10`, `r = 1`) where `(r / (4 Δ)) · OPT = 25 > 10 = OPT`.
   - **Sharp repair:** `Papers.arxiv_2105_09522.thm_approx_avg_degree` proves the unconditional guarantee `min (1 / 2) (r / (4 Δ)) · OPT ≤ |ALG|`, and `Papers.arxiv_2105_09522.thm_approx_avg_degree_of_ge_half_r` recovers the exact literal bound `(r / (4 Δ)) · OPT ≤ |ALG|` whenever `r / 2 ≤ Δ` (in particular whenever `Δ ≥ 1 / 2`, covering all hypergraphs of average degree `≥ 1`).

2. **Variable domain and runtime expression in Theorem 6 (`\label{thm:constant_classes_formal}`, `main.tex:593-597`).**
   The type-bucket IP in `main.tex:594` prints the domain constraint `x_S ∈ {0, 1}` (and references `q_S` on line 593) instead of nonnegative integers `x_S ∈ ℕ` bounded by the bucket cardinality `|A_S|`. Restricting `x_S ∈ {0, 1}` limits the IP to selecting at most one item per class-membership signature `S`, which loses optimality whenever two items share the same classes and the quota exceeds `1`.
   - **Witness:** `Papers.arxiv_2105_09522.typeIP_zero_one_counterexample` (`ConstantClasses.lean`) exhibits a 2-item, 1-class instance (`edge = {0, 1}`, `quota = 2`) where `OPT = 2` while every `{0, 1}`-valued type vector achieves objective at most `1`.
   - **Repair & runtime note:** `typeIP_equiv_gmis` and `typeIPToIntegerProgram_feasible_iff` prove exact equivalence using `x_S ∈ {0, …, |A_S|}` over `2 ^ Δ` variables. Note also that Lenstra's (1983) / Kannan's (1987) fixed-dimension IP complexity in `d = 2 ^ Δ` variables scales as `d^{O(d)} poly(L) = 2^{O(Δ · 2^Δ)} poly(n)` (or `2^{O(d^3)} poly(L)` in Lenstra 1983) rather than literally `O(2^{2^Δ} poly(n))`; our constructive type-box solver `solveTypeIP` (`card_typeBox_le`, `thm_constant_classes_half_approx`, `thm_constant_classes_exact`) directly certifies polynomial search-space size `(n + 1)^{2^{Δ+1}}` (single-platform) and `(n + 1)^{k · 2^{k(Δ+1)}}` (multi-platform) for every fixed constant `k, Δ` without needing any external IP solver axiom.

3. **Dual update step for nested platform classes in Section 4 (`main.tex:773-774`) for Theorem 4.**
   In the proof of Theorem 4, `main.tex:773-774` specifies resetting child platform dual variables `β_j^{(k')} := 0` whenever a strictly larger enclosing class `C_j^{(k)} ⊃ C_j^{(k')}` becomes tight and setting `β_j^{(k)} := 1 - (∑_{i ∈ C_j^{(k)}, α_i ≠ 0} g(y_i)) / q(C_j^{(k)})`. On nested laminar classes, zeroing the inner class's dual variable averages the tight early arrival inside `C_j^{(k')}` with later arrivals in `C_j^{(k)} \ C_j^{(k')}`, which can drop the expected dual constraint `E[α + β]` on an edge in `C_j^{(k')}` strictly below `1 - 1 / e`.
   - **Witness:** `Papers.arxiv_2105_09522.paper_dual_zeroing_counterexample` (`OnlineDual.lean`) proves that on `C₁ = {a₀, a₁}` (`q = 1`) `⊂ C₂ = {a₀, a₁, a₂}` (`q = 2`) with `y₁ = 1/10`, `y₂ = 9/10`, and `g(y) = exp(y - 1)`, the child-zeroing update yields `E_{y₀}[α₀ + β₁ + β₂] ≤ y₁ · 1 + (1 - y₁) · (1 - (g(y₁) + g(y₂)) / 2) < 1 - e⁻¹`.
   - **Complete proof of Theorem 4:** Theorem 4 itself holds unconditionally as stated. In `OnlineDual.lean` and `OnlineRandom.lean`, we replace the child-zeroing rule with a **telescoping marginal laminar dual** (`telescopingLaminarDual`), assigning each tight platform class `C` its non-negative marginal height `h(C) - h(parent(C))` where `h(C) = 1 - g_K(max_{a ∈ S_p ∩ C} y_a)`. Ancestor sums telescope to `h(D)` while summation by parts over the laminar tree preserves `DualObj ≤ |M(y)|`, yielding an unconditional proof of `thm_approx_online_random` and `thm_approx_online_random_lp` under standard Lean axioms.
