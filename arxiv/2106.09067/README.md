# Very Well-Covered Graphs with the Erdős–Ko–Rado Property (`arXiv:2106.09067v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Very Well-Covered Graphs with the Erdős-Ko-Rado Property*
- **Author(s)**: Jessica De Silva, Adam B. Dionne, Aidan Dunkelberg, Pamela E. Harris
- **Copyright**: Copyright © 2021 Jessica De Silva, Adam B. Dionne, Aidan Dunkelberg, Pamela E. Harris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.09067v2 (`arXiv:2106.09067v2`); DOI: https://doi.org/10.2140/involve.2023.16.35; Involve 16 (2023) 35-47
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of De Silva, Dionne, Dunkelberg, and Harris (`arXiv:2106.09067v2`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General Graph EKR, Escape Paths, Well-Coveredness, and Unit-Leaf Coronas** (`PaperLib.Combinatorics.SimpleGraph.ErdosKoRado`, `PaperLib.Combinatorics.SimpleGraph.WellCovered`, and `Papers.arxiv_2106_09067.PendantPath`):
   - Uniform independent-set families $\mathcal{I}^{(r)}(G)$, independent $r$-stars $\mathcal{I}_v^{(r)}(G)$, closed-neighborhood star deletion $\mathcal{I}_v^{(r)}(G) \simeq \mathcal{I}^{(r-1)}(G - N_G[v])$, and the $r$-EKR and strict $r$-EKR properties.
   - Escape paths and the Estrugo–Pastine star monotonicity theorem (Theorem 3): $|\mathcal{I}_v^{(r)}(G)| \leq |\mathcal{I}_p^{(r)}(G)|$.
   - Well-covered and very well-covered graphs, pendant-edge perfect matchings, unit-leaf coronas $G^* = G \circ K_1$ (`SimpleGraph.coronaK1`), and the Holroyd–Talbot conjecture (Conjecture 1).
2. **Pendant Complete Graphs $K_n^*$** (`Papers.arxiv_2106_09067.PendantComplete`):
   - Classical Erdős–Ko–Rado and strict Erdős–Ko–Rado theorems on edgeless graphs $E_n$ (Theorem 1).
   - Exact independent-set counts $|\mathcal{I}^{(r)}(K_n^*)| = (r+1)\binom{n}{r}$ (Lemma 1) and pendant star deletion $|\mathcal{I}_p^{(r)}(K_n^*)| = |\mathcal{I}^{(r-1)}(K_{n-1}^*)| = r\binom{n-1}{r-1}$ (Lemma 2).
   - Iterated compression (Lemma 3) eliminating base-clique intersections ($B_1 \cap B_2 \not\subseteq V(K_n)$) while preserving family size and intersection.
   - Main theorem (Theorem 4): $K_n^*$ is $r$-EKR for $1 \leq n$ and $2r \leq n$, and strictly $r$-EKR for $2r < n$.
3. **Pendant Path Graphs $P_n^*$** (`Papers.arxiv_2106_09067.PendantPath` and `Papers.arxiv_2106_09067.PendantPathMax`):
   - Four-term star recurrence (Lemma 4) $|\mathcal{I}_{p_i}^{(r)}(P_n^*)| = |\mathcal{I}_{p_i}^{(r)}(P_{n-1}^*)| + |\mathcal{I}_{p_i}^{(r-1)}(P_{n-1}^*)| + |\mathcal{I}_{p_i}^{(r-1)}(P_{n-2}^*)| + |\mathcal{I}_{p_i}^{(r-2)}(P_{n-2}^*)|$ for $1 \leq r$ and $i \leq n - 2$ (0-indexed `i + 2 < n`), reflection symmetry for $p_n$ and $p_{n-1}$ (Remark 1), and base-vs-pendant star monotonicity (Lemma 5).
   - Shifted Fibonacci numbers $F(n) = \mathrm{Nat.fib}(n + 2)$ ($F(0) = 1$, $F(1) = 2$), top-slice counts $|\mathcal{I}^{(n)}(P_n^*)| = F(n)$ (Lemma 6) and $|\mathcal{I}_{p_k}^{(n)}(P_n^*)| = F(k-1)F(n-k)$ (Lemma 7), and maximization at $k = 2$ and $k = n - 1$ for $n \geq 2$ (Lemma 8 and Corollary 1).
   - Main theorem (Theorem 5): for $n \geq 2$ and all $r \in \mathbb{N}$ (in particular $1 \leq r \leq n$), the $r$-stars centered at the two pendant vertices attached to the second outermost vertices of $P_n$ have maximum cardinality among all $r$-stars of $P_n^*$.
   - Non-$n$-EKR theorem (Lemma 9): $P_n^*$ is not $n$-EKR (hence not strictly $n$-EKR) for all $n \geq 4$, with sharpness verified for $1 \leq n \leq 3$.
   - Future-work conjecture (Conjecture 2): the conjectured $r$-EKR regime $1 \leq r$, $2r \leq n$ for $P_n^*$ is formulated as `PendantPathEKRConjecture` and derived from `SimpleGraph.HolroydTalbotConjecture`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `SimpleGraph.HolroydTalbotConjecture` (`PaperLib.Combinatorics.SimpleGraph.WellCovered`), passed as an explicit hypothesis `(hHT : HolroydTalbotConjecture)` to `Papers.arxiv_2106_09067.pendantPathEKRConjecture_of_holroydTalbot`, which deduces the Section 4 open conjecture `Papers.arxiv_2106_09067.PendantPathEKRConjecture` (Conjecture 2).

## Module & Theorem Map

| Module | Source Section | Key Declarations (`namespace Papers.arxiv_2106_09067`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2106_09067/PendantComplete.lean` | Sections 1–2 | `not_isEKR_bot_fin_zero`, `isEKR_bot_fin`, `isEKR_bot_fin_of_one_le`, `isStrictlyEKR_bot_fin`, `card_indepSetsOfCard_coronaK1_top`, `card_indepSetsOfCard_coronaK1_top_ite`, `coronaK1TopInduceComplInrIso`, `not_card_indepStar_eq_card_indepSetsOfCard_at_zero`, `card_indepStar_coronaK1_top_inr`, `card_indepStar_coronaK1_top_inr_eq_Z`, `exists_intersectingIndepFamily_coronaK1_top_inter_not_subset_inl`, `not_isEKR_coronaK1_top_zero_zero`, `isEKR_coronaK1_top`, `isEKR_coronaK1_top_of_one_le`, `isStrictlyEKR_coronaK1_top`, `pendantComplete_witness_five_two` |
| `Papers/arxiv_2106_09067/PendantPath.lean` | Sections 1, 3 | `isVeryWellCovered_coronaK1_paper`, `card_indepStar_coronaK1_le_pendant`, `card_indepStar_coronaK1_pathGraph_inl_le_inr`, `pathGraphRevIso`, `coronaK1Iso`, `card_indepStar_coronaK1_pathGraph_inr_rev`, `card_indepStar_coronaK1_pathGraph_recurrence`, `card_indepStarZ_coronaK1_pathGraph_recurrence`, `card_indepStar_coronaK1_pathGraph_symmetry`, `shiftedFib`, `shiftedFib_eq_fib_add_two`, `card_indepSetsOfCard_coronaK1_pathGraph_self`, `card_indepStar_coronaK1_pathGraph_self`, `not_two_le_one_and_sub_one_eq_zero`, `shiftedFib_mul_le_two_mul_shiftedFib`, `shiftedFib_prod_le_second`, `card_indepStar_coronaK1_pathGraph_self_le_second` |
| `Papers/arxiv_2106_09067/PendantPathMax.lean` | Sections 3–4 | `card_indepStar_coronaK1_pathGraph_one`, `card_indepStar_coronaK1_pathGraph_two`, `card_indepStar_coronaK1_pathGraph_one_vertex`, `card_indepStar_coronaK1_pathGraph_le_second`, `not_isEKR_coronaK1_pathGraph_self`, `not_isStrictlyEKR_coronaK1_pathGraph_self`, `isEKR_coronaK1_pathGraph_self_of_le_three`, `PendantPathEKRConjecture`, `pendantPathEKRConjecture_of_holroydTalbot` |

## Formalization Notes

Below we document minor boundary conventions and edge cases encountered during formalization—specifically at $n = 0$ (empty vertex sets in non-strict $0$-EKR), $r = 0$ (the `Nat.sub` index guard in star deletion), and $n = 1$ (absence of second outermost vertices in $P_1$).

All notes below refer to the compiled source `Well_Covered_Graphs_with_the_EKR_Property.tex` (`arXiv:2106.09067v2`, published in *Involve* 16 (2023), 35–47).

### 1. Empty-Graph Boundary Case `(n, r) = (0, 0)` in Non-Strict `r`-EKR Statements (Theorem 1 and Theorem 4)

- **Source locations**:
  - Section 1, Theorem 1 (*Erdős–Ko–Rado*): *"If $E_n$ is the empty graph of order $n$, then $E_n$ is $r$-EKR for $n \geq 2r$ and strictly so when $n > 2r$."*
  - Section 1, Theorem 4 (proved in Section 2): *"The pendant complete graph $K_n^*$ is $r$-EKR for $n \geq 2r$, and strictly so for $n > 2r$."*
- **Formalization note**: Under $0 \in \mathbb{N}$, the inequality $n \geq 2r$ holds at $(n, r) = (0, 0)$. However, both $E_0$ and $K_0^*$ have empty vertex sets, so there is no vertex $v \in V(G)$ to center a $0$-star (the unique intersecting family of $0$-sets is $\emptyset$, of cardinality $0$; $0$-EKR fails on $E_0$ and $K_0^*$ solely because $V(G)$ is empty). Note that the strict inequality $n > 2r$ automatically forces $n \geq 1$, so the strict statements require no additional hypothesis.
- **Lean boundary witnesses and formalizations** (`Papers/arxiv_2106_09067/PendantComplete.lean`):
  - Boundary witnesses: `Papers.arxiv_2106_09067.not_isEKR_bot_fin_zero` and `Papers.arxiv_2106_09067.not_isEKR_coronaK1_top_zero_zero`.
  - Sharp formulations: adding `1 ≤ n` (`Papers.arxiv_2106_09067.isEKR_bot_fin`, `Papers.arxiv_2106_09067.isEKR_coronaK1_top`) or `1 ≤ r` (`Papers.arxiv_2106_09067.isEKR_bot_fin_of_one_le`, `Papers.arxiv_2106_09067.isEKR_coronaK1_top_of_one_le`).

### 2. Index Convention at `r = 0` in Pendant Star Deletion (Lemma 2)

- **Source location**: Section 2, Lemma 2: *"Let $p$ be a pendant vertex of $K_n^*$ and suppose $r \leq n$, then $|\mathcal{I}^{(r)}_p(K_n^*)| = |\mathcal{I}^{(r-1)}(K_{n-1}^*)| = r\binom{n-1}{r-1}$."*
- **Formalization note**: Mathematically, with the standard convention $\mathcal{I}^{(-1)}(G) = \emptyset$, the $\mathbb{Z}$-indexed identity holds at $r = 0$ as well (both sides equal $0$). In Lean, however, truncated natural-number subtraction (`Nat.sub`) evaluates `0 - 1 = 0`, so at $(n, r) = (1, 0)$ the `ℕ`-indexed expression `indepSetsOfCard (0 - 1)` evaluates to $|\mathcal{I}^{(0)}(K_0^*)| = 1$, whereas $|\mathcal{I}_p^{(0)}(K_1^*)| = 0$. Adding `1 ≤ r` serves as a standard convention and `Nat.sub` guard for the `ℕ`-indexed statement.
- **Lean formalization** (`Papers/arxiv_2106_09067/PendantComplete.lean`):
  - `Nat.sub` truncation witness: `Papers.arxiv_2106_09067.not_card_indepStar_eq_card_indepSetsOfCard_at_zero`.
  - Formalized statements: `Papers.arxiv_2106_09067.card_indepStar_coronaK1_top_inr` (with the `1 ≤ r` guard for `ℕ`-indexed slices) and `Papers.arxiv_2106_09067.card_indepStar_coronaK1_top_inr_eq_Z` (indexing slices over $\mathbb{Z}$, which holds for all $r \in \mathbb{N}$).

### 3. Single-Vertex Path Boundary Case `n = 1` in Lemma 8, Corollary 1, and Theorem 5

- **Source locations**:
  - Section 3, Lemma 8: *"Fix $n \geq 1$ and $1 \leq k \leq n$. Define $f(k) \coloneqq F(k-1)F(n-k)$. The function $f(k)$ is maximized when $k = 2$ or $k = n - 1$."*
  - Section 3, Corollary 1: *"$|\mathcal{I}^{(n)}_{p_k}(P_n^*)|$ is maximized when $k = 2$ or $k = n - 1$."*
  - Section 1, Theorem 5 (proved in Section 3): *"Let $1 \leq r \leq n$. The $r$-stars whose centre is one of the two pendant vertices appended to the second outermost vertices on the base graph $P_n$ are maximum size $r$-stars of $P_n^*$."*
- **Formalization note**: When $n = 1$, the range $1 \leq k \leq n$ consists solely of $k = 1$, so neither $k = 2$ nor $n - 1 = 0$ lies in $\{1, \dots, n\}$, and the single-vertex base path $P_1$ has no second outermost vertices ($p_2$ and $p_{n-1}$ do not exist in $P_1^*$). For all $n \geq 2$, the second outermost vertices of $P_n$ exist (distinct at $n = 2$, coinciding at $n = 3$, and distinct for $n \geq 4$), and the statements hold as written.
- **Lean witnesses and repairs** (`Papers/arxiv_2106_09067/PendantPath.lean` and `Papers/arxiv_2106_09067/PendantPathMax.lean`):
  - Boundary witness: `Papers.arxiv_2106_09067.not_two_le_one_and_sub_one_eq_zero`, together with the complete single-vertex analysis `Papers.arxiv_2106_09067.card_indepStar_coronaK1_pathGraph_one_vertex`.
  - Sharp repairs for $n \geq 2$: `Papers.arxiv_2106_09067.shiftedFib_prod_le_second`, `Papers.arxiv_2106_09067.card_indepStar_coronaK1_pathGraph_self_le_second`, and `Papers.arxiv_2106_09067.card_indepStar_coronaK1_pathGraph_le_second`.
