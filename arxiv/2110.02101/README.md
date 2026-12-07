# Formalization of *The transformation of edge-regular and pseudo strongly regular graphs under graph operations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `main.tex` (*The transformation of edge-regular and pseudo strongly regular graphs under graph operations*, Jeepamol J Palathingal, Aparna Lakshmanan S, Greg Markowsky, `arXiv:2110.02101v1`, submitted `2021-10-05`). Only compiled text before `\end{document}` (excluding `%`-comments and the disabled `\if2 ... \fi` block on lines 319–332) is covered below. Every item is backed by compiling Lean counterexample theorems on finite `SimpleGraph` carriers and sharp amended theorems under `Papers.arxiv_2110_02101`.

---

### 1. Section 2 — Merged Copies of `R(Cₙ)` (`arXiv:2110.02101v1` `main.tex` lines 82, 88)

- **Note**: Observation 3 (line 82) and the following complement remark (line 88) assert for a cycle `Cₙ` without a lower bound on `n` that merging two copies of the semi-total point graph `R(Cₙ)` along their degree-`2` vertices produces a `(3n, 4, 1)`-edge-regular graph whose complement is `(3n, 3n - 5, 3n - 7)`-pseudo strongly regular. At `n = 3`, `C₃` contains a triangle, so two adjacent original vertices inside the same copy of `C₃` share `2` common neighbors (the third original vertex and the merged subdivision vertex), whereas an original vertex and an adjacent subdivision vertex share only `1` common neighbor.
- **Lean counterexample**: [`Papers/arxiv_2110_02101/Examples.lean`](Papers/arxiv_2110_02101/Examples.lean) — `not_isEdgeRegular_mergedDoubleSemiTotalCycle_three` proves `¬ (mergedDoubleSemiTotal (cycleGraph 3)).IsEdgeRegular`, while `isRegularOfDegree_mergedDoubleSemiTotal` shows it is `4`-regular on `9` vertices.
- **Amended statements**: `isEdgeRegularWith_mergedDoubleSemiTotalCycle` and `isPseudoSRGWith_compl_mergedDoubleSemiTotalCycle` (in [`Papers/arxiv_2110_02101/Examples.lean`](Papers/arxiv_2110_02101/Examples.lean)) establish the exact `(3n, 4, 1)` and `(3n, 3n - 5, 3n - 7)` parameters for all `4 ≤ n` (more generally, `isEdgeRegularWith_mergedDoubleSemiTotal` and `isPseudoSRGWith_compl_mergedDoubleSemiTotal` hold for every nonempty finite triangle-free `2`-regular graph `G`).

### 2. Section 4 — Cartesian Product (`arXiv:2110.02101v1` `main.tex` lines 117–119, 126–128)

- **Statement discrepancy (Theorem 4.1, lines 117–119)**: The forward direction "if `G₁ □ G₂` is edge-regular with parameters `(n₁ n₂, k₁ + k₂, λ)`, then `λ₁ = λ₂ = λ`" requires positive degrees `0 < k₁` and `0 < k₂`. When `k₁ = 0` (`G₁ = ⊥`), `G₁ □ G₂` contains no edges in the first coordinate, so `λ₁` is unconstrained: for example, `⊥₂` is `(2, 0, 0)`-edge-regular (indeed `(2, 0, λ₁)`-edge-regular for any `λ₁`) and `K₃` is `(3, 2, 1)`-edge-regular, yet `⊥₂ □ K₃` is `(6, 2, 1)`-edge-regular despite `λ₁ = 0 ≠ 1`.
- **Statement discrepancy (Theorem 4.2, lines 126–128)**: First, line 126 states the hypothesis that `G₁` and `G₂` are *edge-regular* while using pseudo strongly regular parameter notation `(nᵢ, kᵢ, μᵢ)` ([`Papers/arxiv_2110_02101/CartesianProduct.lean`](Papers/arxiv_2110_02101/CartesianProduct.lean) proves the exact five-case characterization `isPseudoStronglyRegular_boxProd_iff` for all nonempty finite regular graphs and specializes it to both edge-regular factors `isPseudoStronglyRegular_boxProd_iff_of_edgeRegular` and pseudo strongly regular factors `isPseudoStronglyRegular_boxProd_iff_of_pseudoSRG`). Second, even when both `G₁` and `G₂` are edge-regular and pseudo strongly regular, the "only if" assertion that one factor must be complete and the other totally disconnected fails in four regimes:
  1. Both factors complete of order `≥ 2` (`K₂ □ K₂` is `(4, 2, 2)`-PSRG and `K₂ □ K₃` is `(6, 3, 2)`-PSRG, neither factor totally disconnected);
  2. Both factors totally disconnected of order `≥ 2` (`⊥₂ □ ⊥₂` is `(4, 0, 0)`-PSRG, neither factor complete);
  3. One factor totally disconnected of order `≥ 2` and the other a disjoint union of equal-order cliques with `≥ 2` components (`(2K₂) □ ⊥₂` is `(8, 1, 0)`-PSRG, where `2K₂` is not complete and `⊥₂` is not complete);
  4. One factor of order `1` (e.g. `K₁ □ C₅ ≃ C₅`, where `C₅` is neither complete nor totally disconnected).
- **Lean counterexamples**: [`Papers/arxiv_2110_02101/CartesianProduct.lean`](Papers/arxiv_2110_02101/CartesianProduct.lean) —
  - `bot_fin_two_boxProd_top_fin_three_isEdgeRegularWith` (`⊥₂ □ K₃` is `(6, 2, 1)`-edge-regular);
  - `top_fin_two_boxProd_top_fin_two_isPseudoSRGWith` (`K₂ □ K₂`);
  - `top_fin_two_boxProd_top_fin_three_isPseudoSRGWith` (`K₂ □ K₃`, `(6, 3, 2)`-PSRG and not edge-regular);
  - `bot_fin_two_boxProd_bot_fin_two_isPseudoSRGWith` (`⊥₂ □ ⊥₂`);
  - `twoK2_boxProd_bot_fin_two_isPseudoSRGWith` (`(2K₂) □ ⊥₂`);
  - `top_fin_one_boxProd_cycleGraph_five_isPseudoSRGWith` (`K₁ □ C₅`).
- **Amended statements**: `isEdgeRegularWith_boxProd_iff`, `isEdgeRegularWith_boxProd_iff_of_pos`, `isEdgeRegular_boxProd_iff_of_pos`, `isPseudoStronglyRegular_boxProd_iff`, and `isPseudoStronglyRegular_boxProd_iff_of_pseudoSRG` in [`Papers/arxiv_2110_02101/CartesianProduct.lean`](Papers/arxiv_2110_02101/CartesianProduct.lean).

### 3. Section 5 — Direct Product (`arXiv:2110.02101v1` `main.tex` line 141)

- **Note**: Line 141 asserts that `G₁ × G₂` is pseudo strongly regular if and only if `G₁, G₂` are strongly regular with `λ₁ = μ₁ = k₁` and `λ₂ = μ₂ = k₂`, and concludes that no such graphs exist because `λ ≤ k - 1`. In fact, four families of regular graphs produce pseudo strongly regular direct products:
  1. Either factor is edgeless (`k₁ = 0` or `k₂ = 0`, e.g. `⊥₂ × K₃ ≃ ⊥₆`, which is `(6, 0, 0)`-PSRG);
  2. Both factors are `1`-regular (`k₁ = k₂ = 1`, giving a `1`-regular product with `μ = 0`, e.g. `K₂ × K₂` and `K₂ × 2K₂`);
  3. Both factors are complete graphs of the same order (`Kₙ × Kₙ`, e.g. `K₃ × K₃`, which is `(9, 4, 1, 2)`-strongly regular and `(9, 4, 2)`-PSRG because the missing pairs within the same row or column have `(n - 1)(n - 2)` common neighbors, matching across rows and columns precisely when `|V₁| = |V₂|`).
- **Lean counterexamples**: [`Papers/arxiv_2110_02101/DirectProduct.lean`](Papers/arxiv_2110_02101/DirectProduct.lean) —
  - `bot_fin_two_tensorProd_top_fin_three_isPseudoSRGWith` (`⊥₂ × K₃`);
  - `top_fin_two_tensorProd_top_fin_two_isPseudoSRGWith` (`K₂ × K₂`);
  - `top_fin_two_tensorProd_twoK2_isPseudoSRGWith` (`K₂ × 2K₂`);
  - `top_fin_three_tensorProd_top_fin_three_isPseudoSRGWith` (`K₃ × K₃`).
- **Amended statements**: `isPseudoStronglyRegular_tensorProd_iff` gives the exact four-case characterization for all nonempty finite regular graphs; `not_isPseudoStronglyRegular_tensorProd_of_ne_top` and `not_isPseudoStronglyRegular_tensorProd_of_ne_card` isolate the exact nonexistence regime (`0 < k₁, k₂`, `2 ≤ k₁ ∨ 2 ≤ k₂`, and either non-complete or unequal order).

### 4. Section 6 — Composition / Lexicographic Product (`arXiv:2110.02101v1` `main.tex` lines 146–166, 168–181)

- **Statement discrepancy (Theorem 6.1, lines 146–148 & proof lines 158, 165)**:
  1. For adjacent vertices `(uᵢ, vₗ)` and `(uⱼ, vₘ)` with `uᵢ ~ uⱼ` in `G₁`, the common neighbors in the `uᵢ`-fiber are all vertices `(uᵢ, y)` with `y ~ vₗ` (`k₂` vertices, not `λ₂`), and in the `uⱼ`-fiber are all vertices `(uⱼ, y)` with `y ~ vₘ` (`k₂` vertices, not `λ₂`). Thus the cross-fiber common-neighbor count is `λ₁ n₂ + 2 k₂`, not `λ₁ n₂ + 2 λ₂`. Whenever `0 < k₁` and `0 < k₂`, the source equation `λ₁ n₂ + 2 λ₂ = k₁ n₂ + λ₂` is impossible (`ne_source_lexProd_edgeRegular_condition_of_pos`), whereas `K₂[K₃] ≃ K₆` is `(6, 5, 4)`-edge-regular satisfying `0 * 3 + 2 * 2 = 1 * 3 + 1 = 4`.
  2. As in Section 4, the forward implication also requires `0 < k₁` and `0 < k₂`: `⊥₂[K₃]` (`k₁ = 0`) is `(6, 2, 1)`-edge-regular and `K₃[⊥₂]` (`k₂ = 0`) is `(6, 4, 2)`-edge-regular.
- **Statement discrepancy (Theorem 6.2, lines 168–170)**: When `G₁` or `G₂` is complete, non-adjacent pairs between distinct fibers (for `G₁ = ⊤`) or within a fiber (for `G₂ = ⊤`) do not exist, so `μ₁ = k₁` and `μ₂ = 0` are not necessary: `K₂[C₅]` is `(10, 7, 6)`-PSRG (`μ₂ = 1 ≠ 0`) and `C₅[K₂]` is `(10, 5, 2)`-PSRG (`μ₁ = 1 ≠ 2 = k₁`).
- **Lean counterexamples**: [`Papers/arxiv_2110_02101/Composition.lean`](Papers/arxiv_2110_02101/Composition.lean) —
  - `top_fin_two_lexProd_top_fin_three_isEdgeRegularWith` (`K₂[K₃]` is `(6, 5, 4)`-edge-regular while `0 * 3 + 2 * 1 ≠ 1 * 3 + 1`);
  - `ne_source_lexProd_edgeRegular_condition_of_pos` (general impossibility of the source condition for `0 < k₁, 0 < k₂`);
  - `bot_fin_two_lexProd_top_fin_three_isEdgeRegularWith` (`⊥₂[K₃]`);
  - `top_fin_three_lexProd_bot_fin_two_isEdgeRegularWith` (`K₃[⊥₂]`);
  - `top_fin_two_lexProd_cycleGraph_five_isPseudoSRGWith` (`K₂[C₅]`);
  - `cycleGraph_five_lexProd_top_fin_two_isPseudoSRGWith` (`C₅[K₂]`).
- **Amended statements**: `isEdgeRegularWith_lexProd_iff`, `isEdgeRegularWith_lexProd_iff_of_pos`, `isPseudoSRGWith_lexProd_iff`, `isPseudoSRGWith_lexProd_iff_of_ne_top`, and `isPseudoStronglyRegular_lexProd_iff_of_ne_top` in [`Papers/arxiv_2110_02101/Composition.lean`](Papers/arxiv_2110_02101/Composition.lean).

### 5. Section 7 — Strong Product (`arXiv:2110.02101v1` `main.tex` lines 187–189, 226)

- **Statement discrepancy (Theorem 7.1, lines 187–189)**: The forward direction requires `0 < k₁` and `0 < k₂`. When `k₁ = 0`, `⊥₂ ⊠ K₃` has no Type-(ii) or Type-(iii) edges and is `(6, 2, 1)`-edge-regular (`λ₁ = 0`, while `0 + 2 * 0 + 2 * 2 = 4 ≠ 1` and `0 * 1 + 2 * 1 + 2 * 0 + 2 = 4 ≠ 1`).
- **Statement discrepancy (Line 226 remark)**: Line 226 asserts that `G₁ ⊠ G₂` is pseudo strongly regular if and only if `G₁, G₂` are strongly regular with `μ₂ = 1 + k₂` and `μ₁ = k₁` (hence no such graphs exist). In fact, for non-adjacent vertices `(u₁, v₁)` and `(u₂, v₂)` with `u₁ = u₂` and `v₁ ≁ v₂`, the common neighbors in `(G₁ ⊠ G₂)` count `(1 + k₁) μ₂` (not `k₁ (μ₂ - 1)` or `k₁ + μ₂`), and there are three valid PSRG families:
  1. `G₁ = ⊤` and `G₂` is PSRG (`(n₁ n₂, n₁(k₂ + 1) - 1, n₁ μ₂)`-PSRG, e.g. `K₂ ⊠ C₅`, which is `(10, 5, 2)`-PSRG, and `K₂ ⊠ C₆ᶜ`, which is `(12, 7, 4)`-PSRG even though `C₆ᶜ` is not strongly regular);
  2. Symmetrically `G₂ = ⊤` and `G₁` is PSRG;
  3. Both `G₁` and `G₂` are PSRG with `μ₁ = μ₂ = 0` (`(C₄ᶜ) ⊠ (C₄ᶜ) ≃ 4K₄` is `(16, 3, 0)`-PSRG with neither factor complete or edgeless).
- **Lean counterexamples**: [`Papers/arxiv_2110_02101/StrongProduct.lean`](Papers/arxiv_2110_02101/StrongProduct.lean) —
  - `isEdgeRegularWith_bot_two_strongProd_top_three` (`⊥₂ ⊠ K₃`);
  - `isPseudoSRGWith_top_two_strongProd_cycleGraph_five` (`K₂ ⊠ C₅`);
  - `isPseudoSRGWith_top_two_strongProd_compl_cycleGraph_six` (`K₂ ⊠ C₆ᶜ`);
  - `isPseudoSRGWith_compl_cycleGraph_four_strongProd` (`C₄ᶜ ⊠ C₄ᶜ`);
  - `isPseudoSRGWith_top_two_strongProd_top_two` (`K₂ ⊠ K₂`).
- **Amended statements**: `isEdgeRegularWith_strongProd_iff`, `isEdgeRegularWith_strongProd_iff_of_pos`, `isPseudoSRGWith_strongProd_iff`, and `isPseudoStronglyRegular_strongProd_iff` in [`Papers/arxiv_2110_02101/StrongProduct.lean`](Papers/arxiv_2110_02101/StrongProduct.lean).

### 6. Section 8 — Join (`arXiv:2110.02101v1` `main.tex` lines 232–234, 241–243)

- **Statement discrepancy (Theorem 8.1, lines 232–234)**: The forward conditions `λ₁ + n₂ = λ` and `λ₂ + n₁ = λ` hold only when internal edges exist (`0 < k₁` and `0 < k₂` respectively). In particular, the paper's own octahedral example `C₄ ∨ 2K₁` from Section 2 is `(6, 4, 2)`-edge-regular even though `2K₁ = ⊥₂` has `k₂ = 0, λ₂ = 0` and `λ₂ + n₁ = 0 + 4 = 4 ≠ 2`.
- **Statement discrepancy (Theorem 8.2, lines 241–243)**: When both `G₁` and `G₂` are complete, `G₁ ∨ G₂` is complete, so `μ₁ + n₂ = μ₂ + n₁ = μ` is unnecessary: e.g. `K₁` is `(1, 0, 0)`-PSRG and `K₂` is `(2, 1, 0)`-PSRG, and `K₁ ∨ K₂ ≃ K₃` is `(3, 2, 0)`-PSRG (for any `μ`), even though `μ₁ + n₂ = 2 ≠ 1 = μ₂ + n₁`. Requiring `G₁ ≠ ⊤` (which forces `G₂ ≠ ⊤` under `k₁ + n₂ = k₂ + n₁`) makes the stated equivalence exact.
- **Lean counterexamples**: [`Papers/arxiv_2110_02101/Join.lean`](Papers/arxiv_2110_02101/Join.lean) —
  - `isEdgeRegularWith_cycleGraph_four_join_bot_two` (`C₄ ∨ ⊥₂`);
  - `isPseudoSRGWith_top_one_join_top_two` (`K₁ ∨ K₂`).
- **Amended statements**: `isEdgeRegularWith_join_iff`, `isEdgeRegularWith_join_iff_of_pos`, `isPseudoSRGWith_join_iff`, `isPseudoSRGWith_join_iff_of_ne_top`, and `isPseudoStronglyRegular_join_iff_of_ne_top` in [`Papers/arxiv_2110_02101/Join.lean`](Papers/arxiv_2110_02101/Join.lean).

### 7. Section 9 — Line Graph (`arXiv:2110.02101v1` `main.tex` lines 250–254, 261–263, 267–281)

- **Statement discrepancy (Theorem 9.1 & line 250)**:
  1. The theorem's "complete graph" alternative and line 250's claim `λ ∈ {0, n - 2}` assume connectedness (`G` is `K_{1,2}`-free, i.e. every connected component is complete, which equals `G = ⊤` only when `G` is connected). For the disconnected graph `2K₃ := K₃ ⊕g K₃`, `2K₃` is `(6, 2, 1)`-edge-regular with `0 < k = 2`, is neither `K₃`-free nor complete (`λ = 1 ∉ {0, 4}`), and yet `L(2K₃) ≃g 2K₃` is `(6, 2, 1)`-edge-regular.
  2. When `k = 0` (`G = ⊥₂`), `G` is `K₃`-free and `(2, 0, 0)`-edge-regular, yet `L(⊥₂)` has `0` vertices and is not edge-regular (so `0 < k` is needed for the `K₃`-free converse).
- **Statement discrepancy (Lemma 9.2, Lemma 9.3, and Theorem 9.4(1)–(3), lines 261–281)**: Every non-adjacent-pair assertion on `L(G)` requires `L(G) ≠ ⊤` (`G.lineGraph ≠ ⊤`). When `L(G) = ⊤` (for example `G = K₃`, where `L(K₃) ≃ K₃` is complete on `3` vertices), `L(G)` has no distinct non-adjacent vertices, so `L(K₃)` is `(3, 2, μ)`-pseudo strongly regular for *every* `μ : ℕ`:
  - at `μ = 5 > 4`, giving a counterexample to the unqualified bound `μ ≤ 4` of Lemma 9.2;
  - at `μ = 3`, giving a counterexample to the unqualified nonexistence claim of Lemma 9.3;
  - at `μ = 4` (with `n = 3 < 4`), `μ = 2` (without `C₄`s), and `μ = 1` (without `P₄`s), giving a counterexample to the unqualified "only if" directions of Theorem 9.4(1)–(3).
  In the Note on line 267, `K_{1,n}` fails regularity for `n ≥ 2` (for `n = 1`, `K_{1,1} ≃ K₂` is `1`-regular).
- **Lean counterexamples**: [`Papers/arxiv_2110_02101/LineGraph.lean`](Papers/arxiv_2110_02101/LineGraph.lean) and [`Papers/arxiv_2110_02101/LineGraphPSRG.lean`](Papers/arxiv_2110_02101/LineGraphPSRG.lean) —
  - `isEdgeRegularWith_twoKThree`, `isEdgeRegularWith_lineGraph_twoKThree`, `not_cliqueFree_three_twoKThree`, `ne_top_twoKThree` (`2K₃`);
  - `not_isEdgeRegular_lineGraph_bot_fin_two` (`⊥₂` for `k = 0`);
  - `isPseudoSRGWith_lineGraph_top_three` (`L(K₃)` for arbitrary `μ : ℕ`).
- **Amended statements**: `isEdgeRegular_lineGraph_iff` (`K₃`-free or `K_{1,2}`-free for `0 < k`), `isEdgeRegular_lineGraph_iff_of_connected`, `eq_zero_or_eq_sub_two_of_isEdgeRegular_lineGraph`, `lineGraph_isPseudoSRGWith_mu_le_four`, `not_isPseudoSRGWith_three_lineGraph_of_regular`, `exists_isPseudoSRGWith_four_lineGraph_iff`, `exists_isPseudoSRGWith_two_lineGraph_iff`, and `exists_isPseudoSRGWith_one_lineGraph_iff` (with explicit `G.lineGraph ≠ ⊤` guards).

### 8. Section 10 — Subdivision Graph (`arXiv:2110.02101v1` `main.tex` lines 290–292, 297)

- **Statement discrepancy (Theorem 10.1, lines 290–292)**: When `k = 0` (`G = ⊥ₙ` on `n ≥ 1` vertices), `G` is `(n, 0, 0)`-edge-regular and its subdivision `S(⊥ₙ)` has no subdivision vertices (`S(⊥ₙ) ≃g ⊥ₙ`), so `S(⊥ₙ)` is `(n, 0, 0)`-edge-regular even though `⊥ₙ` is not `2`-regular (not a disjoint union of cycles). Requiring `0 < k` (equivalently `G ≠ ⊥`) makes the characterization exact.
- **Statement discrepancy (Non-PSRG claim and `C₅` remark, line 297)**:
  1. For `G = ⊥ₙ` (`n ≥ 1`), `S(⊥ₙ) ≃g ⊥ₙ` is `(n, 0, 0)`-pseudo strongly regular, so `G ≠ ⊥` (or `0 < k`) is required for `S(G)` not to be pseudo strongly regular.
  2. The proof prose on line 297 also states that among disjoint unions of cycles, only `C₅` is pseudo strongly regular; in fact `C₃` (`(3, 2, 0)`-PSRG), `C₄` (`(4, 2, 2)`-PSRG), and `C₃ ⊕g C₃` (`(6, 2, 0)`-PSRG) are also `2`-regular pseudo strongly regular graphs (none of which has a pseudo strongly regular subdivision either, by `not_isPseudoStronglyRegular_oneSubdivision_of_ne_bot`).
- **Lean counterexamples**: [`Papers/arxiv_2110_02101/Subdivision.lean`](Papers/arxiv_2110_02101/Subdivision.lean) —
  - `isEdgeRegularWith_oneSubdivision_bot_fin_two` (`S(⊥₂)` is `(2, 0, 0)`-edge-regular);
  - `isPseudoStronglyRegular_oneSubdivision_bot_fin_two` (`S(⊥₂)` is PSRG);
  - `isPseudoSRGWith_cycleGraph_three`, `isPseudoSRGWith_cycleGraph_four`, `isPseudoSRGWith_two_cycleGraph_three`, and `not_iso_cycleGraph_five_witnesses`.
- **Amended statements**: `isEdgeRegular_oneSubdivision_iff_cycles_of_ne_bot`, `isEdgeRegular_oneSubdivision_iff_cycles_of_isEdgeRegularWith_pos`, `isEdgeRegular_oneSubdivision_iff_bot_or_cycles`, `not_isPseudoStronglyRegular_oneSubdivision_of_ne_bot`, and `not_isPseudoStronglyRegular_oneSubdivision_of_isEdgeRegularWith_pos` in [`Papers/arxiv_2110_02101/Subdivision.lean`](Papers/arxiv_2110_02101/Subdivision.lean).

---

#### Minor Routine Typos in Source Prose (Informational)

A few minor typographical slips appear in proofs/transitional prose without affecting the mathematical statements above:
- Proof of Theorem 3.1 (line 102): writes `(n, n - k - 1, λ)` in place of `(n, n - k - 1, n - 2k + λ)` for `Gᶜ` and "Hence `Gᶜ` is an edge-regular graph" in place of "`G`".
- Section 5 (line 132): writes "`u₁` is adjacent to `v₁`" instead of "`u₁` is adjacent to `u₂`".
- Section 6 (lines 144, 165, 168, 173): defines adjacency via `u₁ ~ v₁` / `u₂ ~ v₂` on line 144; writes `G₁ □ G₂` on line 165 and `G₁ × G₂` on line 173 instead of `G₁[G₂]`; reuses the duplicate TeX label from Theorem 5.1 on Theorem 6.2 (line 168).
- Section 7 (line 185): writes "composition product" in place of "strong product".
- Section 8 (line 245): writes "edge-regular" in place of "pseudo strongly regular".

## Source & Attribution

- **Title**: *The transformation of edge-regular and pseudo strongly regular graphs under graph operations*
- **Author(s)**: Jeepamol J Palathingal, Aparna Lakshmanan S, Greg Markowsky
- **Copyright**: Copyright © 2021 Jeepamol J Palathingal, Aparna Lakshmanan S, Greg Markowsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02101 (`arXiv:2110.02101v1`); arXiv math.CO (2021-10-05)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact staged source**: `main.tex` (`arXiv:2110.02101v1`, submitted `2021-10-05`).
- **Compiled TeX boundary**: Formalizes all mathematical content before `\end{document}` (lines 1–302 and bibliography), excluding `%`-commented draft fragments and the disabled `\if2 ... \fi` block (lines 319–332).
- **Section coverage**: All formalizable definitions, observations, lemmas, theorems, and corollaries in Sections 2–10 are covered. Section 1 (Introduction) introduces the definitions formalized in `SimpleGraph.IsEdgeRegularWith`, `SimpleGraph.IsPseudoSRGWith`, and `SimpleGraph.IsSRGWith`; Section 11 (Concluding remarks) contains prose discussion only.
- **Note on Section 2 figure**: the source archive does not include the image file `pseudostronglyregular.jpg` referenced on line 85 of `main.tex`. The merged semi-total point graph construction on which Section 2 Observation 3 and its complement remark depend is specified in full in the compiled text (line 82) and formalized directly as `mergedDoubleSemiTotal`.
- **Amended statements and boundary conditions**: Several theorems and remarks in the preprint omit boundary hypotheses (`0 < k`, `G ≠ ⊤`, `G ≠ ⊥`, `G.lineGraph ≠ ⊤`, connectedness, or `4 ≤ n` for `R(Cₙ)`) or contain parameter/nonexistence discrepancies (notably `λ₁ n₂ + 2 k₂` vs. `λ₁ n₂ + 2 λ₂` for composition products in Section 6, and counterexamples to nonexistence or uniqueness claims in Sections 4, 5, 7, 9, and 10). The formalization proves the sharp unrestricted equivalences, the exact source statements under their valid hypotheses, and compiling Lean counterexamples for each discrepancy; see `## Formalization Notes`.

## Section-to-Module Mapping

All paper-specific declarations are namespaced under `Papers.arxiv_2110_02101` and re-exported by [`Papers/arxiv_2110_02101.lean`](Papers/arxiv_2110_02101/).

| Source section | Lean module | Main results & highlights |
|:--- |:--- |:--- |
| Core definitions (Sec. 1 & 3) | [`PaperLib/Combinatorics/SimpleGraph/PseudoStronglyRegular.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/PseudoStronglyRegular.lean) | `SimpleGraph.IsPseudoSRGWith`, `SimpleGraph.IsPseudoStronglyRegular`, `μ = 0` clique-component characterization, `0 < μ` connectedness & diameter `2`, complement duality (`isEdgeRegularWith_iff_compl_isPseudoSRGWith`, `isPseudoSRGWith_iff_compl_isEdgeRegularWith`) |
| Section 2 (Examples) | [`Papers/arxiv_2110_02101/Examples.lean`](Papers/arxiv_2110_02101/Examples.lean) | Triangle-free regular graphs (`isEdgeRegularWith_of_cliqueFree_three`); octahedral graph `C₄ ∨ 2K₁` and complement `3K₂` (`cycleFourJoinTwoKOneIsoOctahedron`, `isEdgeRegularWith_octahedronGraph`, `isPseudoSRGWith_compl_octahedronGraph`); semi-total point graph `semiTotalPointGraph` and merged copies `mergedDoubleSemiTotal` (`isEdgeRegularWith_mergedDoubleSemiTotalCycle` and `isPseudoSRGWith_compl_mergedDoubleSemiTotalCycle` for `4 ≤ n`, plus `n = 3` counterexample `not_isEdgeRegular_mergedDoubleSemiTotalCycle_three`) |
| Section 3 (Complement) | [`Papers/arxiv_2110_02101/Complement.lean`](Papers/arxiv_2110_02101/Complement.lean) | Exact natural-number and integer complement dualities (`compl_isPseudoSRGWith_of_isEdgeRegularWith`, `isEdgeRegularWith_iff_compl_isPseudoSRGWith_int`, `isPseudoSRGWith_iff_compl_isEdgeRegularWith_int`, `isEdgeRegular_iff_compl_isPseudoStronglyRegular`, `compl_isSRGWith_of_isSRGWith`, `compl_isStronglyRegular_iff`) |
| Section 4 (Cartesian product) | [`Papers/arxiv_2110_02101/CartesianProduct.lean`](Papers/arxiv_2110_02101/CartesianProduct.lean) | `isEdgeRegularWith_boxProd_iff`, `isEdgeRegularWith_boxProd_iff_of_pos`, `isEdgeRegular_boxProd_iff_of_pos` (`0 < k₁, 0 < k₂` guards); `isPseudoStronglyRegular_boxProd_iff` classifying all five PSRG regimes (`⊤ □ ⊤`, `|V₁| = 1`, `|V₂| = 1`, `⊥ □ G₂` with `μ₂ = 0`, `G₁ □ ⊥` with `μ₁ = 0`) and counterexample witnesses |
| Section 5 (Direct product) | [`Papers/arxiv_2110_02101/DirectProduct.lean`](Papers/arxiv_2110_02101/DirectProduct.lean) | `isEdgeRegularWith_tensorProd`, `isEdgeRegular_tensorProd`; exact PSRG classification `isPseudoStronglyRegular_tensorProd_iff` (`k₁ = 0`, `k₂ = 0`, `k₁ = k₂ = 1`, or equal-order `⊤ × ⊤`), `not_isPseudoStronglyRegular_tensorProd_of_ne_top`, `not_isPseudoStronglyRegular_tensorProd_of_ne_card`, and counterexamples (`K₂ × K₂`, `K₂ × 2K₂`, `K₃ × K₃`, `⊥₂ × K₃`) |
| Section 6 (Composition) | [`Papers/arxiv_2110_02101/Composition.lean`](Papers/arxiv_2110_02101/Composition.lean) | `isEdgeRegularWith_lexProd_iff`, `isEdgeRegularWith_lexProd_iff_of_pos`, `isEdgeRegular_lexProd_iff_of_pos` (with corrected cross-fiber count `l₁ * n₂ + 2 * k₂`), impossibility proof `ne_source_lexProd_edgeRegular_condition_of_pos`; sharp PSRG equivalences `isPseudoSRGWith_lexProd_iff` and `isPseudoStronglyRegular_lexProd_iff_of_ne_top`, clique-component corollary, and `K₂[C₅]`, `C₅[K₂]` witnesses |
| Section 7 (Strong product) | [`Papers/arxiv_2110_02101/StrongProduct.lean`](Papers/arxiv_2110_02101/StrongProduct.lean) | `isEdgeRegularWith_strongProd_iff`, `isEdgeRegularWith_strongProd_iff_of_pos`, `isEdgeRegular_strongProd_iff_of_pos`, `isEdgeRegularWith_bot_strongProd`; exact PSRG characterization `isPseudoSRGWith_strongProd_iff` and `isPseudoStronglyRegular_strongProd_iff` (`G₁ = ⊤`, `G₂ = ⊤`, or `μ₁ = μ₂ = 0`), with counterexamples `K₂ ⊠ C₅`, `K₂ ⊠ C₆ᶜ`, `C₄ᶜ ⊠ C₄ᶜ`, `K₂ ⊠ K₂` |
| Section 8 (Join) | [`Papers/arxiv_2110_02101/Join.lean`](Papers/arxiv_2110_02101/Join.lean) | `isEdgeRegularWith_join_iff`, `isEdgeRegularWith_join_iff_of_pos`, `isEdgeRegular_join_iff_of_pos`; `isPseudoSRGWith_join_iff`, `isPseudoSRGWith_join_iff_of_ne_top`, `isPseudoStronglyRegular_join_iff_of_ne_top`; octahedral join `C₄ ∨ 2K₁`, `C₄ ∨ C₄`, and complete-join witness `K₁ ∨ K₂` |
| Section 9 (Line graph, Part I) | [`Papers/arxiv_2110_02101/LineGraph.lean`](Papers/arxiv_2110_02101/LineGraph.lean) | Line-graph degree and common-neighbor formulas; `isEdgeRegular_lineGraph_iff`, `isEdgeRegular_lineGraph_iff_of_connected`, `eq_zero_or_eq_sub_two_of_isEdgeRegular_lineGraph` (plus `C₄`, `K₄` positive witnesses and `2K₃`, `⊥₂` counterexamples); Lemma 9.2 (`μ ≤ 4`, `lineGraph_isPseudoSRGWith_mu_le_four`); `μ = 0` (`exists_isPseudoSRGWith_zero_lineGraph_iff`) and `starGraph` boundary (`not_isRegular_starGraph`, `isSRGWith_lineGraph_starGraph`); Lemma 9.3 (`μ ≠ 3`, `not_isPseudoSRGWith_three_lineGraph_of_regular`) |
| Section 9 (Line graph, Part II) | [`Papers/arxiv_2110_02101/LineGraphPSRG.lean`](Papers/arxiv_2110_02101/LineGraphPSRG.lean) | `EdgesBelongToCycleFour`, `EdgesBelongToPathFour`; Theorem 9.4 parts (1)–(3) (`exists_isPseudoSRGWith_four_lineGraph_iff`, `exists_isPseudoSRGWith_two_lineGraph_iff`, `exists_isPseudoSRGWith_one_lineGraph_iff`, and `IsPseudoSRGWith` forms); witnesses `L(K₄)`, `L(C₄)`, `L(C₅)`, and completeness boundary `L(K₃) = ⊤` |
| Section 10 (Subdivision graph) | [`Papers/arxiv_2110_02101/Subdivision.lean`](Papers/arxiv_2110_02101/Subdivision.lean) | `isRegularOfDegree_two_iff_forall_connectedComponent_iso_cycleGraph`; `isEdgeRegular_oneSubdivision_iff_cycles_of_ne_bot`, `isEdgeRegular_oneSubdivision_iff_bot_or_cycles`; `not_isPseudoStronglyRegular_oneSubdivision_of_ne_bot`; positive witnesses `S(C₅) ≃ C₁₀` and `S(C₃ ⊕g C₄)`, plus `⊥₂`, `C₃`, `C₄`, `C₃ ⊕g C₃` formalization notes witnesses |
| Umbrella module | [`Papers/arxiv_2110_02101.lean`](Papers/arxiv_2110_02101/) | Public re-export of core pseudo-SRG infrastructure and Sections 2–10 |

## Verification Summary

All modules build cleanly with zero `sorry`s, pass `lake exe runLinter --no-build` and `lake exe module-system`, and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) as verified by `lake exe axioms --module`.
