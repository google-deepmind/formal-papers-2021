# Formalization of `arXiv:2108.06253`: *The Typical Approximate Structure of Sets with Bounded Sumset*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcelo Campos, Matthew Coulson, Oriol Serra, and Maximilian Wötzel, *"The Typical Approximate Structure of Sets with Bounded Sumset"* (`arXiv:2108.06253`), inside `namespace Papers.arxiv_2108_06253`.

All definitions, intermediate constructions, lemmas, propositions, theorems, and corollaries in `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Seven minor statement discrepancies in the source text are repaired alongside compiling genuine-carrier counterexamples; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The Typical Approximate Structure of Sets with Bounded Sumset*
- **Author(s)**: Marcelo Campos, Matthew Coulson, Oriol Serra, Maximilian Wötzel
- **Copyright**: Copyright © 2023 Marcelo Campos, Matthew Coulson, Oriol Serra, Maximilian Wötzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06253 (`arXiv:2108.06253v2`, submitted August 2021); published in *SIAM Journal on Discrete Mathematics* (2023-07-10), DOI: https://doi.org/10.1137/22m1511801
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reused Upstream Carriers & Results

- `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`: `MultiHypergraph V E`, `.degree`, `.incEdges`, `.IsSubhypergraph`, `.IsUniform`.
- `PaperLib.Combinatorics.Additive.Kneser`: `Finset.addStabilizer`, `Finset.card_add_stabilizer_add_le`.
- `PaperLib.Combinatorics.Additive.PollardDenseConvolution`: `Finset.addConvolution_dysonETransform_add`.
- `Mathlib.Combinatorics.Additive.Convolution`: `Finset.addConvolution`.
- `Mathlib.Combinatorics.Additive.ETransform`: `Finset.addDysonETransform`.
- `Mathlib.RingTheory.Binomial`: `Ring.choose`.
- `Mathlib.Algebra.GCDMonoid.Finset`: `Finset.gcd`.

## Module Inventory

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2108_06253` | Top-level public export of all modules in `Papers.arxiv_2108_06253` |
| [`Defs.lean`](Papers/arxiv_2108_06253/Defs.lean) | Shared carriers and predicates: `IsPartite`, `IsPartiteBounded`, `codegree`, `maxCodegree`, `indepSets`, `indepSetsLastBounded`, `mulTripleHypergraph`, `addTripleHypergraph`, `maxBoundedSubgroupCard`, `alphaParam`, `restrictedSumset`, `IsRegularRestricted`, `intArithProg`, `IsIntArithProg`, `natInterval`, `boundedSumsetPairs` |
| [`Supersaturation.lean`](Papers/arxiv_2108_06253/Supersaturation.lean) | Proposition 3.1 (`prop_thm3_2`, `pollard_campos_real`) and Corollary 3.2 (`cor_supersat`) |
| [`RobustKneser.lean`](Papers/arxiv_2108_06253/RobustKneser.lean) | Theorem 3.6 (`robust_kneser`) and Proposition 3.7 (`mod_gamma_isRegularRestricted`, `prop_almost1`, `prop_almost1_ite`, `prop_almost1_endpoints`) |
| [`RobustFreiman.lean`](Papers/arxiv_2108_06253/RobustFreiman.lean) | Theorem 3.3 (`prop_freiman3k4robust`), repaired Corollary 3.4 (`cor_relativestability`), and counterexample `not_cor_relativestability_without_size_bounds` |
| [`BinomialBounds.lean`](Papers/arxiv_2108_06253/BinomialBounds.lean) | Generalized binomial bounds, repaired Lemma 4.2 (`lem_binom_prod_bound`), and counterexample `not_lem_binom_prod_bound_paper_lo` |
| [`ContainerProfiles.lean`](Papers/arxiv_2108_06253/ContainerProfiles.lean) | Profiles `\mathcal{U}`, `\mathcal{V}(x)`, `\Delta_v^x` (`deltaBound`), Observation 5.2 (`deltaBound_eq_sup`), `(eq:Delta01)`–`(eq:Delta10)`, `M_v^x(G)` (`largeCodegreeSets`), and counterexample `not_obs_delta_printed_exponents` |
| [`ContainerRound.lean`](Papers/arxiv_2108_06253/ContainerRound.lean) | Single-round container algorithm `(S1)–(S4)`, Observation 5.4 (`obs_indep_roundOut`), Observation 5.5 (`obs_round_determined_by_sig`) |
| [`ContainerAnalysis.lean`](Papers/arxiv_2108_06253/ContainerAnalysis.lean) | Repaired Lemma 5.6 (`lemma_alg_analysis_degrees`) and counterexample `not_lemma_alg_analysis_degrees_at_basisVec` |
| [`ContainerProgress.lean`](Papers/arxiv_2108_06253/ContainerProgress.lean) | Repaired Lemma 5.7 (`lemma_alg_analysis_progress_sharp`, `lemma_alg_analysis_progress`) and counterexample `not_lemma_alg_analysis_progress_without_part_nonempty` |
| [`ContainerCounterexample.lean`](Papers/arxiv_2108_06253/ContainerCounterexample.lean) | Counterexample `not_thm_container_last_sig_le_b` showing `#(S_r) ≤ b` can fail when `r₀ ≥ 2` |
| [`ContainerMultiRound.lean`](Papers/arxiv_2108_06253/ContainerMultiRound.lean) | Threshold parameters `\alpha_s`, `\beta_s`, multi-round construction `(C1)–(C5)`, invariants, and stopping bound |
| [`ContainerDeterminism.lean`](Papers/arxiv_2108_06253/ContainerDeterminism.lean) | Termination (`multiRoundStopStep_spec`) and signature reconstruction (`containerTuple_apply_sig`) |
| [`ContainerSupport.lean`](Papers/arxiv_2108_06253/ContainerSupport.lean) | Sharpened threshold schedule `containerAlphaSharp` and schedule-parameterized container engine (`thm_container_of_hhit_schedule`) |
| [`ContainerAlgorithm.lean`](Papers/arxiv_2108_06253/ContainerAlgorithm.lean) | Repaired Theorem 2.1 (`thm_container`) and `r₀ ≤ 1` specialization (`thm_container_unit_last`) |
| [`ContainerFamily.lean`](Papers/arxiv_2108_06253/ContainerFamily.lean) | Tree-depth claim (`claim_treedepth`) and Theorem 2.2 (`thm_containerfamily`, `thm_containerfamily_add`) |
| [`StructureBounds.lean`](Papers/arxiv_2108_06253/StructureBounds.lean) | `β(t) = 1` in `ℤ`, progression-pair lower bound (`card_boundedSumsetPairs_ge_ringChoose`), single-container trichotomy, and type `(a)`/`(b)`/`(c)` counting estimates |
| [`StructureCounterexamples.lean`](Papers/arxiv_2108_06253/StructureCounterexamples.lean) | Genuine-carrier counterexamples `not_thm_easymain_structure_without_prog_fit`, `not_thm_approximatestructure_without_prog_fit`, and `not_thm_approximatestructure_unbounded_alpha` |
| [`AbelianCounting.lean`](Papers/arxiv_2108_06253/AbelianCounting.lean) | `countingLambda`, Theorem 4.3 (`thm_counting_abeliangroups`), and Theorem 1.2 (`thm_easymain_counting`) |
| [`ApproximateStructure.lean`](Papers/arxiv_2108_06253/ApproximateStructure.lean) | Repaired Theorem 4.1 (`thm_approximatestructure`) and Theorem 1.1 (`thm_easymain_structure`) |

## Correspondence Between Paper Results and Lean Declarations

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2108_06253.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:easymain_structure`, lines 127–130, 771–774) | `thm_easymain_structure` | Repaired with `s₂ * m ≤ (s₁ + s₂) * n`; necessity proved in `not_thm_easymain_structure_without_prog_fit` |
| Theorem 1.2 (`thm:easymain_counting`, lines 146–150) | `thm_easymain_counting` | Boundary cases `n ≤ 1`, `n < s₂`, `s₂ = 1` handled directly |
| Theorem 2.1 (`thm:container`, lines 191–203, 1203–1273) | `thm_container`, `thm_container_unit_last` | Repaired with `#(S_r) ≤ r₀ * b` (`b` when `r₀ ≤ 1`) and `y ≠ 0` degree check; no part-incidence restriction needed |
| Theorem 2.2 (`thm:containerfamily`, lines 212–294) & `claim:treedepth` | `thm_containerfamily`, `thm_containerfamily_add`, `claim_treedepth` | Covers both `[Group G]` and `[AddGroup G]` |
| Proposition 3.1 (`prop:thm3_2`, lines 304–311) | `prop_thm3_2`, `pollard_campos_real` | Real- and integer-threshold forms |
| Corollary 3.2 (`cor:supersat`, lines 316–345) | `cor_supersat` | Supersaturation in arbitrary abelian groups |
| Theorem 3.3 (`prop:freiman3k4robust`, lines 358–366, 668–752) | `prop_freiman3k4robust` | Asymmetric robust Freiman `3k - 4` theorem |
| Corollary 3.4 (`cor:relativestability`, lines 377–405) | `cor_relativestability` | Repaired with `2 / ε ≤ max(#A₁, #A₂)`; necessity proved in `not_cor_relativestability_without_size_bounds` |
| Definition 3.5 (`defn:regularrestrictedsumset`, lines 429–436) | `IsRegularRestricted` | `(K, s)`-regular restricted sumsets |
| Theorem 3.6 (`prop:robustkneser`, lines 441–515) | `robust_kneser`, `nonvacuity_robust_kneser` | Asymmetric robust Kneser theorem |
| Proposition 3.7 (`prop:almost1`, lines 526–663) & Claim | `prop_almost1`, `prop_almost1_ite`, `prop_almost1_endpoints`, `mod_gamma_isRegularRestricted`, `nonvacuity_prop_almost1_branch1`, `nonvacuity_prop_almost1_branch2` | Modular projection lower bound |
| Theorem 4.1 (`thm:approximatestructure`, lines 759–763, 789–850) | `thm_approximatestructure` | Repaired with `s₂ * m ≤ (s₁ + s₂) * n` and `α ≤ 1`; necessity proved in `StructureCounterexamples.lean` |
| Lemma 4.2 (`lem:binom_prod_bound`, lines 779–785, 1452–1510) | `lem_binom_prod_bound` | Repaired lower bound `2^10 / m² ≤ ε`; necessity proved in `not_lem_binom_prod_bound_paper_lo` |
| Theorem 4.3 (`thm:counting_abeliangroups`, lines 855–880) | `countingLambda`, `thm_counting_abeliangroups` | Handles `m = s₁ + s₂` directly via `countingLambda` |
| Definitions 5.1, 5.3 (`dfn:Delta`, `dfn:MDel`) & Obs. 5.2 (`obs:Delta`) | `deltaBound`, `deltaBound_eq_sup`, `deltaBound_basisVec_lt_last`, `deltaBound_basisVec_last`, `largeCodegreeSets` | Repaired exponents `1 - x_i - z_i` and `r₀ - x_r - z_r` |
| Observations 5.4, 5.5 (`obs:h-in-FF-Gn`, `obs:number-of-containers`) | `obs_indep_roundOut`, `obs_round_determined_by_sig` | Single-round independence and determinism |
| Lemma 5.6 (`lemma:alg-analysis-degrees`, lines 1041–1073) | `lemma_alg_analysis_degrees` | Repaired with `v - basisVec i' ∈ codegreeProfiles x'` |
| Lemma 5.7 (`lemma:alg-analysis-progress`, lines 1077–1200) | `lemma_alg_analysis_progress_sharp`, `lemma_alg_analysis_progress` | Repaired with non-empty incidence on `i' < r - 1` |

## Formalization Notes

Seven minor statement discrepancies were encountered while formalizing Marcelo Campos, Matthew Coulson, Oriol Serra, and Maximilian Wötzel, *"The Typical Approximate Structure of Sets with Bounded Sumset"* (`arXiv:2108.06253`, `main.tex`). In each case, a compiling counterexample on genuine mathematical carriers is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the sharp repaired statement is formalized, and every downstream application in the paper satisfies the repaired hypotheses.

### 1. Theorem 2.1 (`thm:container`, `main.tex:191-203`, `1224`) & Lemma 5.7 (`lemma:alg-analysis-progress`, `main.tex:1077-1160`)

#### 1(a). Signature size bound in the last part when `r₀ ≥ 2`

- **Source location**: Theorem 2.1 (`\label{thm:container}`, `main.tex:197`) and Step `(C3)` (`main.tex:1224`).
- **Discrepancy**: Theorem 2.1 states `\mathcal{S} \subset \prod_{i=1}^r \binom{V_i}{\leq b}`, requiring `|S_i| \leq b` for every part `1 \leq i \leq r`. However, Step `(C3)` (`main.tex:1224`) updates `S_{i'} \leftarrow S_{i'} \cup \{u_j : j \in S\}` at each iteration where `i' = \min \{i : x_i > 0\}` and `|S| \leq b`. For `i' = r`, up to `r₀` rounds share the last coordinate `i' = r`, giving `|S_r| \leq r₀ b` (which coincides with `b` when `r₀ \leq 1`, the case used in Theorem 2.2).
- **Counterexample**: `Papers.arxiv_2108_06253.not_thm_container_last_sig_le_b` (`ContainerCounterexample.lean`) constructs a nonempty `1`-partite simple `3`-uniform hypergraph on `Fin N` (`r = 1`, `r₀ = 3`, `b = 1`, `m = q = N`, `R = 16`) satisfying every hypothesis of Theorem 2.1—including the codegree inequality at `y = 0` and `q \leq m`—for which no signature family `\mathcal{S}` with `|S_1| \leq 1` satisfies the covering, shrinkage, and signature-inclusion conclusions.
- **Repair**: `Papers.arxiv_2108_06253.thm_container` (`ContainerAlgorithm.lean`) states `#(S i) ≤ b` for `i.val + 1 < r` and `#(S i) ≤ r₀ * b` for `i.val + 1 = r`; `Papers.arxiv_2108_06253.thm_container_unit_last` recovers `#(S i) ≤ b` for all `i` whenever `r₀ ≤ 1` (used in `thm_containerfamily`).

#### 1(b). Non-empty part incidence for `i' < r - 1` in Lemma 5.7

- **Source location**: Lemma 5.7 (`\label{lemma:alg-analysis-progress}`, `main.tex:1077-1100`, proof at `main.tex:1159-1160`).
- **Discrepancy**: At `main.tex:1159`, the proof uses `\Delta_{e_{i'}}(\mathcal{A}) \ge e(\mathcal{A}) / |V_{i'}|` when `i' < r`. Because `x`-boundedness (`main.tex:185`) only imposes `|E \cap V_i| \le x_i`, an active hyperedge of `\mathcal{A}` need not intersect `V_{i'}` if `|E \cap V_{i'}| = 0` is permitted.
- **Counterexample**: `Papers.arxiv_2108_06253.not_lemma_alg_analysis_progress_without_part_nonempty` (`ContainerProgress.lean`) constructs the `(1, 1)`-bounded `2`-partite hypergraph `progressMissCounterexampleHypergraph` on `Fin 2` (`V₁ = {0}`, `V₂ = {1}`, single hyperedge `{1}`, `m = b = q = 1`, `R = α = 1`, `I = {0}`), which satisfies every stated hypothesis of Lemma 5.7 while yielding `e(\mathcal{G}_*) = 0` and `|W| = 0`.
- **Repair**: Both `lemma_alg_analysis_progress_sharp` and `lemma_alg_analysis_progress` (`ContainerProgress.lean`) include `(G.inc e ∩ parts i').Nonempty` for `i'.val + 1 < r`. Meanwhile, Theorem 2.1 (`thm_container` and `thm_container_unit_last` in `ContainerAlgorithm.lean`) holds unconditionally without any part-incidence restriction, proved via full-support filtering with `containerAlphaSharp` (`ContainerSupport.lean`) and pigeonhole support compression.
- **Note**: `thm_container` also restricts `(deg cond)` (`main.tex:195-197`) to `y ≠ 0` and drops the unused inequality `q ≤ m`, slightly generalizing Theorem 2.1 while `not_thm_container_last_sig_le_b` satisfies both.

### 2. Observation 5.2 (`obs:Delta`, `main.tex:924-930`)

- **Source location**: Observation 5.2 (`\label{obs:Delta}`, `main.tex:928`).
- **Discrepancy**: The closed-form product inside the maximum is printed with exponents `1 - v_i - z_i` and `r_0 - v_r - z_r` instead of `1 - x_i - z_i` and `r_0 - x_r - z_r`.
- **Counterexample**: `Papers.arxiv_2108_06253.not_obs_delta_printed_exponents` (`ContainerProfiles.lean`) uses the `1`-partite `2`-bounded hypergraph `obsDeltaCounterexampleHypergraph` on `Fin 4` (`r₀ = 2`, `m = 4`, `b = 1`, `x = (2)`, `v = (1)`), where `\Delta_v^x = 1` by Definition 5.1 whereas the printed exponents evaluate to `1 / 4`.
- **Repair**: `Papers.arxiv_2108_06253.deltaBound_eq_sup` (`ContainerProfiles.lean`) proves the closed-form identity with exponents `1 - x_i - z_i` (`i < r - 1`) and `r₀ - x_{r-1} - z_{r-1}` (`i = r - 1`), matching Definition 5.1 and Equations `(eq:Delta01)`–`(eq:Delta10)`.

### 3. Lemma 5.6 (`lemma:alg-analysis-degrees`, `main.tex:1041-1043`)

- **Source location**: Lemma 5.6 (`\label{lemma:alg-analysis-degrees}`, `main.tex:1041-1043`).
- **Discrepancy**: The lemma is stated for every `v \in \mathcal{V}(x)` with `v_{i'} > 0`, without excluding `v = e_{i'}` (for which `v' = v - e_{i'} = 0 \notin \mathcal{V}(x')`). However, cleanup step `(S4)(b)` (`main.tex:998-1002`) removes active edges only for `w \in \mathcal{V}(x')` (non-empty `T`), and Definition 5.1 (`main.tex:913`) specifies `v' \in \mathcal{V}(x')`.
- **Counterexample**: `Papers.arxiv_2108_06253.not_lemma_alg_analysis_degrees_at_basisVec` (`ContainerAnalysis.lean`) exhibits `threeStarsHypergraph` (`9` vertices, `6` edges forming three disjoint two-edge stars) with `r = 1`, `r₀ = 2`, `m = 9`, `b = 3`, `R = 3`, `I` equal to the three star centers, `x = (2)`, and `v = e_0`: all degree hypotheses of Lemma 5.6 hold (`\Delta_{e_0}(G) = 2 \le 2 = \Delta_{e_0}^x`), while `\Delta_0(\mathcal{G}_*) = 6 > 4 = \Delta_0^{x'}`.
- **Repair**: `Papers.arxiv_2108_06253.lemma_alg_analysis_degrees` (`ContainerAnalysis.lean`) assumes `v - basisVec i' ∈ codegreeProfiles x'`, matching Definition 5.1 and every downstream invocation in Subsection 5.4 (`main.tex:1245`).

### 4. Corollary 3.4 (`cor:relativestability`, `main.tex:377-405`)

- **Source location**: Corollary 3.4 (`\label{cor:relativestability}`, `main.tex:377-385`, proof at `main.tex:397`).
- **Discrepancy**: The proof (`main.tex:397`) applies Theorem 3.3 (`\label{prop:freiman3k4robust}`) with `\epsilon^2` in place of `\epsilon`, which requires `\max\{|A_1|, |A_2|\} \ge 2 / \sqrt{\epsilon^2} = 2 / \epsilon` (and `\min\{|A_1|, |A_2|\} \ge 3`, which follows from `2 / \epsilon \le \max(|A_1|, |A_2|)` together with the remaining hypotheses). No size lower bound on `|A_1|, |A_2|` appears in the corollary statement.
- **Counterexample**: `Papers.arxiv_2108_06253.not_cor_relativestability_without_size_bounds` (`RobustFreiman.lean`) verifies on genuine `Finset ℤ` carriers (`s₁ = s₂ = 1`, `ε = 1 / 10000`, `A₁ = A₂ = {0, 1, 3}`, `B = {0, 1, 2, 3, 4, 6}`) that every printed hypothesis of Corollary 3.4 holds while both conclusions fail.
- **Repair**: `Papers.arxiv_2108_06253.cor_relativestability` (`RobustFreiman.lean`) includes `2 / ε ≤ max (#A₁ : ℝ) (#A₂ : ℝ)`. In Section 4 (`container_triple_trichotomy` in `StructureBounds.lean`), the container triples satisfy `|A_1| + |A_2| \ge (1 - \epsilon) m` with `m \ge (1 + \alpha)(s_1 + s_2)`, which yields `2 / \epsilon \le \max(|A_1|, |A_2|)` with room to spare.

### 5. Lemma 4.2 (`lem:binom_prod_bound`, `main.tex:779-785`, `1468`, `1474`)

- **Source location**: Lemma 4.2 (`\label{lem:binom_prod_bound}`, `main.tex:779-785`) and Appendix A (`main.tex:1468, 1474`).
- **Discrepancy**: The lower bound on `\epsilon` is stated as `2^{10} \min(s^2, t^2) / ((s + t)^2 m^2) \le \epsilon`. In the Riemann-sum estimate at `main.tex:1468, 1474`, an extra interval-length factor `b - a = t / m` is inserted, underestimating the endpoint error of `\int_0^{t/m} \frac{dx}{t/(s+t) - x}` when `t` is much smaller than `s`.
- **Counterexample**: `Papers.arxiv_2108_06253.not_lem_binom_prod_bound_paper_lo` (`BinomialBounds.lean`) verifies at `m = 2050`, `s = 1024`, `t = 1`, `α = 1`, and `ε = 2^{10} / (1025^2 * 2050^2)` that every hypothesis of Lemma 4.2 holds while the strict reverse inequality holds.
- **Repair**: `Papers.arxiv_2108_06253.lem_binom_prod_bound` (`BinomialBounds.lean`) uses the lower bound `2^10 / m^2 ≤ ε`. At the paper's sole application (`main.tex:819`), `ε = 2^8 m^{1/6} (s_1 + s_2)^{-1/3} \sqrt{\log n}` satisfies `16 ≤ α * ε * m ≤ ε * m` and `ε < 2^{-10} α^2 (s_1 / (s_1 + s_2))^2 ≤ 2^{-10}` (whence `m ≥ 2^{14}` and `ε ≥ 16 / m ≥ 2^{10} / m^2`), so this stronger hypothesis holds comfortably.

### 6. Theorem 4.1 (`thm:approximatestructure`, `main.tex:759-763`, `819`, `837`, `849`) & Theorem 1.1 (`thm:easymain_structure`, `main.tex:127-130`)

- **Source location**: Theorem 1.1 (`\label{thm:easymain_structure}`, `main.tex:127-130`) and Theorem 4.1 (`\label{thm:approximatestructure}`, `main.tex:759-763`, proof at `main.tex:819, 837, 849`).
- **Discrepancies**:
  1. **Progression-fit condition (`s₂ * m ≤ (s₁ + s₂) * n`)**: Both statements omit an upper bound ensuring that arithmetic progressions of lengths `s_1 m / (s_1 + s_2)` and `s_2 m / (s_1 + s_2)` fit inside `[n]`, as required at `main.tex:849` to obtain the lower bound `\binom{s_1 m / (s_1 + s_2)}{s_1}\binom{s_2 m / (s_1 + s_2)}{s_2}` on the total number of bounded-sumset pairs. When `s_1 + s_2 = n` and `m = 2n`, every pair `(X_1, X_2) \in \binom{[n]}{s_1} \times \binom{[n]}{s_2}` automatically has `|X_1 + X_2| \le 2n = m`, while `s_2 m / (s_1 + s_2) = 2 s_2` and a uniformly random pair is almost surely far from any progression of bounded length.
  2. **Upper bound `α ≤ 1` in Theorem 4.1**: The proof at `main.tex:819, 837` uses `\alpha \le 1` (via Lemma 4.2 and when comparing `1 + 2\epsilon` to `1 + 4\alpha^{-1}\epsilon`); without `\alpha \le 1`, taking `\alpha` arbitrarily large forces `|T_i| < 1` (`T_i = \emptyset`) while still permitting `m` large enough that almost all pairs in `\binom{[n]}{3} \times \binom{[n]}{3}` fail the resulting strict progression cover.
- **Counterexamples**:
  - `Papers.arxiv_2108_06253.not_thm_easymain_structure_without_prog_fit` (`StructureCounterexamples.lean`) constructs an infinite family (`c = 1/7`, `δ = 1/2`, `s₁ = k`, `s₂ = 7k`, `n = 8k`, `m = 16k`, `k = (1000 M)^4`) satisfying all stated conditions of Theorem 1.1 for arbitrarily large `n` and arbitrarily small `η` in `m ≤ η * s₂^2 / (log n)^3`, while fewer than half of the bounded-sumset pairs admit the claimed progression cover.
  - `Papers.arxiv_2108_06253.not_thm_approximatestructure_without_prog_fit` (`StructureCounterexamples.lean`) refutes Theorem 4.1 without `s₂ * m ≤ (s₁ + s₂) * n` at `s₁ = 2^237`, `s₂ = 7 * 2^237`, `n = 2^240`, `m = 2^241`, `α = 1`.
  - `Papers.arxiv_2108_06253.not_thm_approximatestructure_unbounded_alpha` (`StructureCounterexamples.lean`) refutes Theorem 4.1 without `α ≤ 1` (even with `s₂ * m ≤ (s₁ + s₂) * n`) at `s₁ = s₂ = 3`, `n = 2^256`, `m = 2^36`, `α = 2^26`.
- **Repairs**: `Papers.arxiv_2108_06253.thm_approximatestructure` includes `(hα₁ : α ≤ 1)` and `(hfit : s₂ * m ≤ (s₁ + s₂) * n)`, and `Papers.arxiv_2108_06253.thm_easymain_structure` includes `s₂ * m ≤ (s₁ + s₂) * n` (`ApproximateStructure.lean`).
