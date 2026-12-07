# Formalization of Chu–Lu (`arXiv:2112.04844`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lizhong Chu and Dancheng Lu, *"The $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal"* (`arXiv:2112.04844`, *Journal of Algebra and Its Applications*, DOI `10.1142/s0219498824500518`, source file `main.tex`).

Every definition and theorem in `Papers.arxiv_2112_04844` (together with its supporting `PaperLib` theory modules) is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axioms. All minor boundary and hypothesis discrepancies identified in the preprint have been proved as concrete counterexamples and repaired with sharp statements in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal*
- **Author(s)**: Lizhong Chu, Dancheng Lu
- **Copyright**: Copyright © 2022 Lizhong Chu, Dancheng Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04844 (`arXiv:2112.04844v2`); DOI: https://doi.org/10.1142/s0219498824500518; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Cited background vs. paper claims**: The introductory Theorem (`main.tex:294`) recalls a known regularity identity of Minh–Vu (`[MV]`) as motivation; all definitions, lemmas, propositions, theorems, examples, and remarks proved or introduced by Chu–Lu (`main.tex:305–795`) are formalized in `Papers/arxiv-2112.04844/`.
- **Source discrepancies & sharp repairs**: Seven minor boundary/hypothesis omissions in `arXiv:2112.04844` (`Lemma 1.1`, `Example 2.4`, `Proposition 2.8` / `Corollary 2.9`, `Theorem 2.12(3)`, `Proposition 3.2(2)`, `Proposition 3.8`, and `Introduction Proposition (1)–(4)`) are witnessed by explicit counterexamples in `Papers.arxiv_2112_04844.Errata` and proved in sharp repaired form across `LocalCohomology.lean`, `GirthAtLeastFour.lean`, and `GirthThree.lean` (see [Formalization Notes](#formalization-notes)).

## Module Map

Root export module: `Papers/arxiv-2112.04844.lean` (`Papers.arxiv_2112_04844`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2112.04844/LocalCohomology.lean` | Graded $H^0_{\mathfrak{m}}(S/I)_{\mathbf{a}}$, `aZeroInvariant`, `IsExtremalZeroCriticalExponent`, Lemma 1.1 (`takayama_aInvariant_formula`), Lemma 1.2 (`isZeroCriticalExponent_tfae`, `isZeroCriticalExponent_takayama_tfae`), depth-$0$ equivalences (`main.tex:434`), Remark 3.6, Closing Remark (`n + 1 \le a_0`). |
| `Papers/arxiv-2112.04844/ConcreteGraphs.lean` | Concrete graphs (`graphG1`, `graphG2`, `graphG1Prime`, `graphP3`, `graphPawTail`, `graphG3`, `graphG4`, `graphG5`, `graphEk`, `graphFk`, `graphG6`, `graphG7`), isomorphism `graphFk 1 ≃g graphG1`, connectivity, independence/clique numbers, and girth proofs. |
| `Papers/arxiv-2112.04844/OneDimPowerIdeal.lean` | Minimal monomial generator classification, list-sum power membership, and isomorphism invariance of $0$-th critical exponents for $(I_\Delta)^n$. |
| `Papers/arxiv-2112.04844/OddCycles.lean` | Adjacent odd cycles (`AreAdjacentCycles`, `HasNonAdjacentOddCycles`), induced odd-cycle extraction, and characterization of `HasNonAdjacentOddCycles G` via induced `\mathbb{G}_3`, `\mathbb{G}_4`, or `\mathbb{G}_5` (`Example 2.11`). |
| `Papers/arxiv-2112.04844/StructuralGraphs.lean` | Structural simple-graph lemmas: disconnected `\alpha(G) = 2` decomposition (`K_s \oplus K_t`), Ramsey `R(3,3) = 6`, induced `\mathbb{G}_1`/`\mathbb{G}_2` extraction, 4- and 5-vertex classifications, and `\mathbb{E}_3` recognition. |
| `Papers/arxiv-2112.04844/Section2Bounds.lean` | Critical-exponent machinery for Section 2: `Proposition 2.3`, `Lemma 2.5`, repaired `Proposition 2.8` & `Corollary 2.9`, `Proposition 2.10`, and `graphG3` bounds. |
| `Papers/arxiv-2112.04844/Section2Critical.lean` | Critical-exponent dichotomies for `Example 2.4`, `Example 2.6`, `Proposition 2.7`, and the `Theorem 2.12` critical-exponent bridge. |
| `Papers/arxiv-2112.04844/GirthAtLeastFour.lean` | Main `aZeroInvariant` and `Ideal.depth` formulations for Section 2 (`Lemma 2.1` through `Theorem 2.12(1)–(3)`) and `Introduction Proposition (3)–(4)`. |
| `Papers/arxiv-2112.04844/GirthThreeVanishing.lean` | Vanishing proofs for `\mathbb{G}_1` (`Example 3.3`) and `\mathbb{E}_k` (`Example 3.4`) and isomorphism-transport corollaries. |
| `Papers/arxiv-2112.04844/Proposition32And38.lean` | Critical-exponent degree bounds `3n - 1` (`Proposition 3.2`) and `3n - 3` sufficiency (`Proposition 3.8`), plus sharp `n = 2` (`K_5` / `K_4`) analysis. |
| `Papers/arxiv-2112.04844/Theorem37Sufficiency.lean` | Explicit degree `3n - 2` critical-exponent constructions for induced `\mathbb{G}'_1` and `\mathbb{F}_k` (`2 \le k \le n - 1`). |
| `Papers/arxiv-2112.04844/Section3Critical.lean` | Full `Theorem 3.7` necessity analysis and critical-exponent characterization. |
| `Papers/arxiv-2112.04844/GirthThree.lean` | Main `aZeroInvariant` and `Ideal.depth` formulations for Section 3 (`Remark 3.1`, `Proposition 3.2`, `Examples 3.3–3.4`, `Notation 3.5`, `Remark 3.6`, `Theorem 3.7`, `Proposition 3.8`, `Closing Remark 3.9`) and `Introduction Proposition (1)–(2)`. |
| `Papers/arxiv-2112.04844/Errata.lean` | Concrete counterexamples witnessing source discrepancies under all standing hypotheses. |

Shared reusable infrastructure built in `PaperLib` under standard Lean axioms includes `PaperLib.RingTheory.LocalCohomology.{Cech,CechComparison}`, `PaperLib.RingTheory.StanleyReisner.{ReducedHomology,EdgeIdealPowers,DegreeComplex,Takayama,TakayamaInvariants}`, `PaperLib.RingTheory.Depth.LocalCohomology`, and `PaperLib.RingTheory.MvPolynomial.MonomialIdeal`.

## Source Correspondence

- **Introduction Proposition (1)–(4)** (`main.tex:305–318`):
  - `(1)` (`f(n) = 3n - 1`): `aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff_embedding` (`3 \le n`), `aZeroInvariant_oneDim_sq_eq_five_iff_embedding` (`n = 2`), erratum `erratum_prop_3_2_two_and_intro_prop_1`.
  - `(2)` (`f(n) = 3n - 2`): `aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff_embedding` (`3 \le n`), erratum `erratum_intro_prop_2_n2`.
  - `(3)` (`f(n) = 2n`): `intro_prop_3_repaired`, `theorem_2_12_two_iff`, errata `erratum_intro_prop_3_n2`, `erratum_intro_prop_3_K33`.
  - `(4)` (`f(n) = 2n - 1`): `intro_prop_4_repaired_not_bipartite`, `intro_prop_4_repaired_five_le_card`, erratum `erratum_intro_prop_4`.
- **Subsection 1.3 (`a_i`-invariants & `0`-th critical monomials)** (`main.tex:347–388`):
  - Lemma 1.1 (`main.tex:361–363`): `takayama_aInvariant_formula` (repaired supremum formula), `erratum_lemma_1_1` (shift `\mathbf{a} - \mathbf{1}_F`).
  - Lemma 1.2 (`main.tex:368–377`): `isZeroCriticalExponent_tfae`, `isZeroCriticalExponent_takayama_tfae`.
  - Definition (`main.tex:384–388`): `MvPolynomial.IsZeroCriticalExponent`, `IsExtremalZeroCriticalExponent`, `aZeroInvariant_eq_of_isExtremalZeroCriticalExponent`.
- **Section 2 (`girth(\Delta) \ge 4`)** (`main.tex:390–627`):
  - Lemma 2.1: `lemma_2_1_odd_walk`.
  - Proposition 2.2: `prop_2_2_monomialOrder_lt`, `prop_2_2_goodDecomposition_squarefree`.
  - Proposition 2.3: `prop_2_3_aZeroInvariant_mem_of_indepNum_le_two`, `prop_2_3_aZeroInvariant_mem`, `prop_2_3_aZeroInvariant_sq`.
  - Example 2.4: `example_2_4_disconnected`, erratum `erratum_example_2_4`.
  - `main.tex:434` depth equivalence: `aZeroInvariant_eq_bot_tfae`.
  - Lemma 2.5: `lemma_2_5_depth_eq_zero`.
  - Example 2.6: `example_2_6_card_four_or_five`.
  - Proposition 2.7: `prop_2_7_one`, `prop_2_7_two`.
  - Proposition 2.8 & Corollary 2.9: `prop_2_8_repaired`, `cor_2_9_repaired`, `cor_2_9_repaired_dichotomy`, erratum `erratum_prop_2_8_and_cor_2_9`.
  - Proposition 2.10 & Example 2.11: `prop_2_10_aZeroInvariant_eq_two_mul`, `example_2_11_hasNonAdjacentOddCycles_iff`.
  - Theorem 2.12 (1)–(3): `theorem_2_12_one`, `theorem_2_12_two_tfae`, `theorem_2_12_two_iff`, `theorem_2_12_three_repaired_not_bipartite`, `theorem_2_12_three_repaired_five_le_card`, errata `erratum_theorem_2_12_three_graphP3`, `erratum_theorem_2_12_three_compl_C4`.
- **Section 3 (`girth(\Delta) = 3`)** (`main.tex:634–795`):
  - Remark 3.1: `exists_degree_three_minimal_generator_of_egirth_eq_three`, `not_exists_eq_edgeIdeal_of_egirth_eq_three`, `coord_le_sub_one_of_isZeroCriticalExponent_oneDim_pow`.
  - Proposition 3.2: `aZeroInvariant_oneDim_pow_le_three_mul_sub_one`, `aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff`, `aZeroInvariant_oneDim_sq_eq_five_iff`, `aZeroInvariant_top_fin_four_sq`, erratum `erratum_prop_3_2_two_and_intro_prop_1`.
  - Example 3.3: `aZeroInvariant_graphG1_pow`, `zero_lt_idealOfVars_depth_graphG1_pow`.
  - Example 3.4: `aZeroInvariant_graphEk_pow`, `zero_lt_idealOfVars_depth_graphEk_pow`.
  - Notation 3.5: `graphFk`, `graphFk_one_iso_graphG1`, `aZeroInvariant_graphFk_one_pow`.
  - Remark 3.6: `aZeroInvariant_comap_rename_subtype_ge`, `aZeroInvariant_induce_pow_ge`.
  - Theorem 3.7: `aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff`, `idealOfVars_depth_oneDim_pow_eq_zero_of_three_mul_sub_two`.
  - Proposition 3.8: `three_mul_sub_three_le_aZeroInvariant_of_embedding_G6_or_G7`, `aZeroInvariant_oneDim_pow_eq_three_mul_sub_three`, erratum `erratum_prop_3_8`.
  - Closing Remark 3.9: `add_one_le_aZeroInvariant_pow_of_ne_bot`, `add_one_le_aZeroInvariant_pow_of_depth_eq_zero`.

## Formalization Notes

This note records minor mathematical discrepancies discovered while formalizing Lizhong Chu and Dancheng Lu, *"The $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal"* (`arXiv:2112.04844`, `main.tex`). Every discrepancy is repairable: each has a concrete, `sorry`-free counterexample proved under standard Lean axioms in `Papers/arxiv-2112.04844/Errata.lean` (`namespace Papers.arxiv_2112_04844`) together with a sharp repaired theorem.

### Summary Table

| Source Location | Discrepancy in `arXiv:2112.04844` | Counterexample Witness | Sharp Repair |
| :--- | :--- | :--- | :--- |
| Lemma 1.1 (`main.tex:361–363`) | Writes $H^i_{\mathfrak{m}}(S/I)_{\mathbf{a}}$ instead of $H^i_{\mathfrak{m}}(S/I)_{\mathbf{a}-\mathbf{1}_F}$ inside the set expression for $a_i(S/I)$ | `erratum_lemma_1_1` (`I = ⊥ ⊆ ℚ[x_0]`, `i = 1`, `a = 0`, `F = {0}`) | `takayama_aInvariant_formula`, `localCohomology.aInvariant_eq_sSup_takayama_formula` |
| Example 2.4 (`main.tex:431`) | Mentions `s = 2 ∨ t = 2` for $a_0 = -\infty$ and omits `s = 1 ∨ t = 1` | `erratum_example_2_4` (`K_1 ⊕ K_3`, complement `K_{1,3}`) | `example_2_4_disconnected` (`s ≤ 2 ∨ t ≤ 2` vs `3 ≤ s ∧ 3 ≤ t`) |
| Proposition 2.8 (`main.tex:527`) & Corollary 2.9 (`main.tex:552`) | Assumes adjacency only for odd cycles with $\ell(C_1) + \ell(C_2) \le n$ rather than $\le 2n$ | `erratum_prop_2_8_and_cor_2_9` (`graphG3` at `n = 3`: $a_0 = 6 = 2n$) | `prop_2_8_repaired`, `cor_2_9_repaired` ($\ell(C_1) + \ell(C_2) \le 2n$) |
| Theorem 2.12(3) (`main.tex:624`) | Omits $\Delta^c$ non-bipartite (equivalently $5 \le |V|$) when stating $a_0(S/I_\Delta^n) = 2n - 1$ for `n ≥ 3` | `erratum_theorem_2_12_three_graphP3` (`P_3`), `erratum_theorem_2_12_three_compl_C4` (`C_4^c`) | `theorem_2_12_three_repaired_not_bipartite`, `theorem_2_12_three_repaired_five_le_card` |
| Proposition 3.2(2) (`main.tex:645`) & Intro Prop (1) (`main.tex:310`) | Omits `n ≥ 3` for $a_0(S/I_\Delta^n) = 3n - 1 \iff K_4 \subseteq \Delta$ | `erratum_prop_3_2_two_and_intro_prop_1` (`K_4` at `n = 2`: $a_0 = -\infty$) | `aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff` (`3 ≤ n`), `aZeroInvariant_oneDim_sq_eq_five_iff` (`n = 2`: `5 ≤ cliqueNum`) |
| Proposition 3.8 (`main.tex:725`) | Claims $a_0(S/I_\Delta^n) = 3n - 3$ whenever $\Delta$ induces $\mathbb{G}_6$ or $\mathbb{G}_7$, without ruling out higher critical exponents | `erratum_prop_3_8` (`graphG6PlusTail`: $a_0 = 3n - 2$ for all `n ≥ 3`) | `three_mul_sub_three_le_aZeroInvariant_of_embedding_G6_or_G7`, `aZeroInvariant_oneDim_pow_eq_three_mul_sub_three` |
| Intro Proposition (2)–(4) (`main.tex:305, 312–318`) | Omits `n ≥ 3` across `(2)–(4)` and $\Delta^c$ connected / non-bipartite for `(3)–(4)` | `erratum_intro_prop_2_n2` (`graphK4PlusPendant` at `n = 2`), `erratum_intro_prop_3_n2`, `erratum_intro_prop_3_K33`, `erratum_intro_prop_4` | `aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff_embedding` (`3 ≤ n`), `intro_prop_3_repaired`, `theorem_2_12_two_iff`, `intro_prop_4_repaired_not_bipartite`, `intro_prop_4_repaired_five_le_card` |

In addition, the proof of Theorem 3.7 (`main.tex:703`) writes $|\mathrm{supp}(\mathbf{u})| \ge 5$ when deriving $\mathbb{G}'_1$ (whose vertex count is `4`); this minor typo does not affect the theorem statement, and Case `|a.support| = 4` (`\mathbb{G}'_1`) is handled separately in `Papers.arxiv_2112_04844.Section3Critical`.

### Detailed Notes

### 1. Graded piece index shift in Lemma 1.1 (`main.tex:361–363`)
The paper writes
$$a_i(S/I) = \max\bigl\{|\mathbf{a}| - |F| : \mathbf{a} \in \mathbb{N}^s,\; H^i_{\mathfrak{m}}(S/I)_{\mathbf{a}} = \widetilde{H}_{i-|F|-1}(\mathrm{Link}_{\Delta_{\mathbf{a}}(I)} F; K) \neq 0,\; F \in \Delta(I),\; F \cap \mathrm{supp}(\mathbf{a}) = \emptyset\bigr\}.$$
By Takayama's theorem, the cohomology $\widetilde{H}_{i-|F|-1}(\mathrm{Link}_{\Delta_{\mathbf{a}}(I)} F; K)$ matches the shifted graded piece $H^i_{\mathfrak{m}}(S/I)_{\mathbf{a}-\mathbf{1}_F}$, not $H^i_{\mathfrak{m}}(S/I)_{\mathbf{a}}$. The scalar formula for $a_i(S/I)$ remains true. For $S = \mathbb{Q}[x_0]$, $I = (0)$, $i = 1$, $\mathbf{a} = 0$, and $F = \{0\}$, `erratum_lemma_1_1` proves that $\widetilde{H}_{-1}(\mathrm{Link}_{\Delta_0(0)}\{0\}; \mathbb{Q}) \neq 0$, whereas $H^1_{\mathfrak{m}}(S)_0 = 0$ and $H^1_{\mathfrak{m}}(S)_{-1} \neq 0$.

### 2. Boundary case `s = 1` or `t = 1` in Example 2.4 (`main.tex:431`)
When $G = \mathbb{K}_s \sqcup \mathbb{K}_t$ is a disconnected simple graph with $\alpha(G) = 2$, $\Delta = G^c = K_{s,t}$ has no isolated vertices whenever $s, t \ge 1$. The vanishing $a_0(S/I(G)^n) = -\infty$ for all $n$ holds whenever $s \le 2$ or $t \le 2$, including `s = 1` or `t = 1`. `erratum_example_2_4` verifies this for $G = \mathbb{K}_1 \sqcup \mathbb{K}_3$ ($\Delta = K_{1,3}$), and `example_2_4_disconnected` covers the complete `s, t ≥ 1` dichotomy.

### 3. Length bound `2n` in Proposition 2.8 & Corollary 2.9 (`main.tex:527, 552`)
Proposition 2.8 asserts that if every pair of odd cycles $C_1, C_2$ in $G$ with $\ell(C_1) + \ell(C_2) \le n$ are adjacent, then every $0$-th critical monomial of $I(G)^n$ has remainder degree $\le 1$ (so $a_0(S/I(G)^n) \le 2n - 1$). Because every simple cycle has length $\ge 3$, for $n = 3$ any two cycles satisfy $\ell(C_1) + \ell(C_2) \ge 6 > 3$, making the hypothesis vacuous. In `erratum_prop_2_8_and_cor_2_9`, `G = graphG3` at `n = 3` satisfies all hypotheses (with `graphG3ᶜ` having girth `4` and no isolated vertices) yet admits a good decomposition of remainder degree `2` and achieves $a_0(S/I(\mathbb{G}_3)^3) = 6 = 2n$. The proof argument yields the sharp condition $\ell(C_1) + \ell(C_2) \le 2n$, formalized in `prop_2_8_repaired` and `cor_2_9_repaired`.

### 4. Non-bipartite complement in Theorem 2.12(3) (`main.tex:624`)
Under the standing assumptions (`\Delta` has no isolated vertices, $\mathrm{girth}(\Delta) \ge 4$, $G = \Delta^c$ connected) and `n ≥ 3`, Theorem 2.12(3) states that $a_0(S/I_\Delta^n) = 2n - 1$ iff $G$ has no non-adjacent odd cycles. This fails when $G$ is bipartite (equivalently $|V| \le 4$ under connectivity and $\mathrm{girth}(\Delta) \ge 4$), where $a_0(S/I_\Delta^n) = -\infty$. Both valid four-vertex bipartite complements — `graphP3` (`P_3`, complement isomorphic to `P_3`) and `(cycleGraph 4)ᶜ` (complement `C_4`) — are verified in `erratum_theorem_2_12_three_graphP3` and `erratum_theorem_2_12_three_compl_C4`. Adding `¬ Δᶜ.IsBipartite` (or `5 ≤ Fintype.card V`) yields the sharp equivalence (`theorem_2_12_three_repaired_not_bipartite`, `theorem_2_12_three_repaired_five_le_card`).

### 5. Power `n ≥ 3` in Proposition 3.2(2) and Intro Proposition (1) (`main.tex:310, 645`)
At `n = 2`, the complete graph $\mathbb{K}_4$ has $\mathrm{girth}(\mathbb{K}_4) = 3$, $\mathrm{clique}(\mathbb{K}_4) = 4$, and no isolated vertices, yet `erratum_prop_3_2_two_and_intro_prop_1` proves $a_0(S/I_{\mathbb{K}_4}^2) = -\infty \neq 5$. For `n = 2`, the sharp condition for $a_0(S/I_\Delta^2) = 5$ is $\mathrm{clique}(\Delta) \ge 5$ (`aZeroInvariant_oneDim_sq_eq_five_iff`), whereas $\mathrm{clique}(\Delta) \ge 4$ is sharp for `n ≥ 3` (`aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff`).

### 6. Upper bound exclusions in Proposition 3.8 (`main.tex:725`)
An induced copy of $\mathbb{G}_6$ or $\mathbb{G}_7$ guarantees the lower bound $3n - 3 \le a_0(S/I_\Delta^n)$ for `n ≥ 3` (`three_mul_sub_three_le_aZeroInvariant_of_embedding_G6_or_G7`), not equality $a_0(S/I_\Delta^n) = 3n - 3$. The six-vertex graph `graphG6PlusTail` (`\mathbb{G}_6` together with a single pendant edge `{3, 5}`) has no isolated vertices, $\mathrm{girth} = 3$, $\mathrm{clique} = 3$, an induced copy of $\mathbb{G}_6$ on `{0, 1, 2, 3, 4}`, and an induced copy of $\mathbb{G}'_1$ on `{0, 1, 2, 5}`; `erratum_prop_3_8` proves $a_0(S/I_\Delta^n) = 3n - 2$ for all `n ≥ 3`. Equality $a_0(S/I_\Delta^n) = 3n - 3$ holds once $\Delta$ has $\mathrm{clique}(\Delta) \le 3$ and avoids induced $\mathbb{G}'_1$ and $\mathbb{F}_k$ (`2 ≤ k ≤ n - 1`) (`aZeroInvariant_oneDim_pow_eq_three_mul_sub_three`).

### 7. Extra hypotheses in Introduction Proposition (2)–(4) (`main.tex:305, 312–318`)
- For `f(n) = 3n - 2`, the summary in Introduction Proposition (2) states *"For $n \ge 2$"*, but at `n = 2` the connected five-vertex graph `graphK4PlusPendant` ($\mathbb{K}_4$ on `{0, 1, 2, 3}` with pendant edge `{3, 4}`) has no isolated vertices, $\mathrm{girth} = 3$, and **contains** an induced $\mathbb{K}_4 \in B_{3n-2}$, yet `erratum_intro_prop_2_n2` proves $a_0(S/I_\Delta^2) = 4 = 3 \cdot 2 - 2$ (witnessed by the $0$-th critical monomial $x_0 x_1 x_2 x_4$ together with $\mathrm{clique}(\Delta) = 4 < 5$). Restricting to `n ≥ 3` yields the sharp equivalence `aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff_embedding`.
- For `f(n) = 2n`, the summary in Introduction Proposition (3) requires `n ≥ 3` (`erratum_intro_prop_3_n2` on `graphG3ᶜ` at `n = 2`: $a_0 = -\infty$) and $\Delta^c$ connected (`erratum_intro_prop_3_K33` on `K_{3,3}` for `n ≥ 3`: $a_0 = 2n$ despite having only 6 vertices and thus no induced $\overline{\mathbb{G}_3}$, $\overline{\mathbb{G}_4}$, or $\overline{\mathbb{G}_5}$).
- For `f(n) = 2n - 1`, Introduction Proposition (4) likewise requires `n ≥ 3` and $\Delta^c$ non-bipartite (`erratum_intro_prop_4` on `graphP3` and `(cycleGraph 4)ᶜ`).
