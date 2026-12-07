# Faster Algorithms for $k$-Subset Sum and Variations (`arXiv:2112.04244`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Faster Algorithms for $k$-Subset Sum and Variations* by Antonis Antonopoulos, Aris Pagourtzis, Stavros Petsalakis, and Manolis Vasilakis (`arXiv:2112.04244v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Faster Algorithms for $k$-Subset Sum and Variations*
- **Author(s)**: Antonis Antonopoulos, Aris Pagourtzis, Stavros Petsalakis, Manolis Vasilakis
- **Copyright**: © 2021 Antonis Antonopoulos, Aris Pagourtzis, Stavros Petsalakis, and Manolis Vasilakis
- **Source**: https://arxiv.org/abs/2112.04244v2 (`arXiv:2112.04244v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- `Mathlib.Combinatorics.Additive.SubsetSum` (`Finset.subsetSum`)
- `CslibFrontier.Algorithms.Lean.Query.Arith.FFT.{Defs,Correctness,Cost}` (`Cslib.Query.fft`, `Cslib.Query.ifft`, `FreeM (ArithQuery α)`, `eval_fft`, `eval_ifft_dft`, `cost_fft`, `cost_ifft`)
- `CslibFrontier.Foundations.Algebra.DFT` (`Cslib.dft`, `Cslib.cyclicConv`, `Cslib.dft_cyclicConv`)
- `CslibFrontier.Probability.{Product,Chernoff,PMF.Event,PMF.Uniform,PMF.EventBind}` (`Cslib.Probability.PMF.pi`, `pi_sum_ge_one_add_mul`, `toOuterMeasure_uniformOfFintype_toReal`, `uniformOfFintype_pi_map_comp_embedding`, `toOuterMeasure_bind_failure_toReal_le`)

## Formalized Results & Module Map

All declarations live in `namespace Papers.arxiv_2112_04244` and are re-exported by `Papers/arxiv_2112_04244.lean`.

| Paper Reference | Description | Lean Module & Declaration(s) |
| :--- | :--- | :--- |
| Section 2 | Core predicates, capped sumsets, multivariate polynomials, $l$-layer instances | `Defs.lean`: `HasKSubsetSum`, `HasKSubsetSumCard`, `cappedSumset`, `setToMvPoly`, `packPair`, `IsLayerInstance` |
| Section 2.2, Lemma 1 | $d$-dimensional FFT capped sumset in $O_d(t^d \log t)$ arithmetic queries | `MultiDimFFT.lean`: `mdFft`, `mdIfft`, `mdFftSumset`, `lemma_multidim_fft` |
| Section 3.1, Algorithm 1 | Bellman DP for $k$-Subset Sum in $O(n t^k)$ | `Deterministic.lean`: `bellmanTable`, `bellmanDecide`, `bellman2Decide`, `bellmanDecide_iff`, `bellmanSteps_le` |
| Section 3.1, Algorithms 2–3, Lemma 2, Theorem 1 | `DisjointSC`, `DisjointSS`, deterministic $\tilde{O}(n^{k/(k+1)} t^k)$ $k$-Subset Sum | `Deterministic.lean`: `disjointSC`, `disjointSS`, `lemma_disjointness`, `theorem_deterministic_kss` |
| Section 3.2.1, Algorithm 4 & Lemma 3 | Repaired `ColorCoding` in $O_k(c^2 \log(1/\delta) t^k \log t)$ + counterexample to $c^2$ buckets | `ColorCoding.lean`: `colorCoding`, `lemma_colorCoding`, `colorCodingOrig_prob_zero_of_lt`, `colorCodingOrig_fails_counterexample` |
| Section 3.2.2, Algorithm 5 & Lemma 4 | Balls-into-bins Chernoff bound, `ColorCodingLayer`, dominance counterexample, repaired bound | `ColorCoding.lean`: `prob_bucket_card_ge_le`; `RandomizedLayer.lean`: `colorCodingLayer`, `colorCodingLayer_complexity_not_dominated`, `lemma_colorCodingLayer` |
| Section 3.2.3, Algorithm 6 & Theorem 2 | Dyadic layering `kSubsetSum` in randomized $\tilde{O}(n + t^k)$ w.p. $\ge 1 - \delta$ | `RandomizedKSS.lean`: `dyadicLayer`, `kSubsetSumRand`, `theorem_randomized_kss` |
| Section 4.1, Algorithm 7 & Theorem 3 | Deterministic cardinality-constrained $k$-Subset Sum `CardDisjointSS` in $\tilde{O}((n^k c^{k^2})^{1/(k+1)} t^k)$ | `DeterministicCard.lean`: `cardDisjointSS`, `mem_eval_cardDisjointSS_iff`, `theorem_deterministic_kss_card` |
| Section 4.2, Algorithm 8 | Repaired `CardColorCoding` in $O_k(c^{k+2} \log(1/\delta) t^k \log(tc))$ | `ColorCoding.lean`: `cardColorCoding`, `lemma_cardColorCoding` |
| Section 4.2, `CardColorCodingLayer` & Theorem 4 | Counterexample to literal $2\gamma t / c$ cap + repaired `cardColorCodingLayer` in $\tilde{O}(n + t^k c^k)$ | `RandomizedCard.lean`: `cardColorCodingLayerOrig_fails_counterexample`, `cardColorCodingLayer`, `theorem_randomized_kss_card` |
| Section 5 | `SSR`, `kSSR`, $k$-way Number Partitioning ($t = \max(Z) + \lfloor \Sigma(Z)/k \rfloor$ reduction for all 4 objectives), `MSS`, cardinality-constrained versions, and non-vacuity witnesses | `Variations.lean`: `theorem_deterministic_ssr`, `theorem_randomized_ssr`, `theorem_deterministic_kssr`, `theorem_randomized_kssr`, `exists_bounded_kPartition_dominating`, `theorem_deterministic_kPartition`, `theorem_randomized_kPartition`, `theorem_deterministic_mss`, `theorem_randomized_mss`, `theorem_deterministic_card_variations`, `theorem_randomized_card_variations`, `witness_main_kss_nonvacuous`, `witness_layer_and_partition_nonvacuous` |

## Formalization Notes

During formalization of `arXiv:2112.04244v2`, we identified three repairable discrepancies in intermediate algorithm specifications/analyses, each accompanied by a formal counterexample theorem under standard Lean axioms and a sharp repair that preserves all headline complexity theorems of the paper:

1. **Bucket count in `ColorCoding` and `CardColorCoding` (Algorithms 4 and 8, Lemma 3, `arXiv:2112.04244v2`)**:
   - *Observation*: Algorithm 4 partitions `Z` into $c^2$ buckets and lifts each bucket $Z_i$ into $Z'_i = (Z_i \times \{0\}^{k-1}) \cup \dots \cup (\{0\}^{k-1} \times Z_i)$, permitting at most one element per bucket across all $k$ coordinates combined. Thus a single random partition recovers $(\Sigma(Y_1), \dots, \Sigma(Y_k))$ only when the *union* $Y_1 \cup \dots \cup Y_k$ (of cardinality up to $kc$) is split, rather than each $Y_j$ independently. Whenever $1 \le c < k$ and $\sum |Y_j| = kc > c^2$, no output tuple can use more than $c^2$ elements, so literal `ColorCoding` succeeds with probability $0$ for every repetition count $r$. (Note also a minor typographical slip in Lemma 3 writing `ColorCoding(Z, t, k, δ)` instead of `ColorCoding(Z, t, c, δ)`.)
   - *Counterexample*: `Papers.arxiv_2112_04244.colorCodingOrig_prob_zero_of_lt` (all $1 \le c < k$ and all $r \in \mathbb{N}$) and concrete witness `Papers.arxiv_2112_04244.colorCodingOrig_fails_counterexample` ($k = 2, c = 1, Z = \{1, 2\}, t = 2, Y_0 = \{1\}, Y_1 = \{2\}$).
   - *Repair*: Partition `Z` into $(kc)^2$ buckets (`colorCodingBuckets k c = max 1 ((k * c)^2)`), which remains $O_k(c^2)$ for fixed $k$, guarantees union-splitting probability $\ge 1/2$ per trial (`prob_splits_ge_half`), and achieves probability $\ge 1 - \delta$ in the exact stated complexities $O_k(c^2 \log(1/\delta) t^k \log t)$ (`lemma_colorCoding`) and $O_k(c^{k+2} \log(1/\delta) t^k \log(tc))$ (`lemma_cardColorCoding`).

2. **Binary-tree combination dominance in `ColorCodingLayer` (Algorithm 5, Lemma 4, `arXiv:2112.04244v2`)**:
   - *Observation*: In the complexity proof of Lemma 4 (Section 3.2.2), combining the $m$ bucket outputs takes $O(t^k \log t)$, and the proof asserts that this term is dominated by the $O(t^k \log t \cdot \log^{k+2}(l/\delta) / l^{k-1})$ cost of computing $S_1, \dots, S_m$. For $k \ge 2$, $\log^{k+2}(l/\delta) / l^{k-1} \to 0$ as $l \to \infty$, so $t^k \log t$ strictly exceeds any constant multiple of the leaf term for sufficiently large $l$.
   - *Counterexample*: `Papers.arxiv_2112_04244.colorCodingLayer_complexity_not_dominated` (for every $k \ge 2$, $\delta \in (0, 1/2^{k+1}]$, and $C > 0$, exhibiting $l \ge 1$ and $t \ge 2$ where the binary-tree term exceeds $C$ times the stated bound).
   - *Repair*: The sharp complexity of `ColorCodingLayer` is $O_k(t^k (\log t + 1) (1 + (\log(l/\delta) + 1)^{k+2} / l^{k-1}))$ (`lemma_colorCodingLayer`). Theorem 2 (`theorem_randomized_kss`, Section 3.2.3) is unaffected and remains $\tilde{O}(n + t^k)$, since summing the additive $1$ over $\lceil \log n \rceil$ dyadic layers contributes $O(t^k \log t \log n)$, which is already accounted for in the proof of Theorem 2.

3. **Leaf sum cap in `CardColorCodingLayer` (Section 4.2, Theorem 4, `arXiv:2112.04244v2`)**:
   - *Observation*: Section 4.2 notes that layering is unnecessary when cardinality bounds $c_i \le c$ are given, and defines `CardColorCodingLayer(Z, t, c, δ)` identically to `ColorCodingLayer`, retaining the leaf sum cap $\lfloor 2\gamma t / c \rfloor$. Because an arbitrary input $Z$ is not a $c$-layer instance, a valid solution can contain an element $z > 2\gamma t / c$, which is discarded by every leaf with probability $1$.
   - *Counterexample*: `Papers.arxiv_2112_04244.cardColorCodingLayerOrig_fails_counterexample` ($k = 2, c_1 = 1, c_2 = 128, c = 128, t_1 = 100000, t_2 = 8256, t = 100000, \delta = 1/8$, $Z = \{100000\} \cup \{1, \dots, 128\}$, where $\lfloor 2\gamma t / c \rfloor = 93750 < 100000$ and the literal algorithm fails with probability $1$).
   - *Repair*: Keep sum cap $t$ in each leaf call `CardColorCoding(Z_j, t, γ, δ / c)` and cap cardinalities at $\min(c, 2^h \gamma)$ at binary-tree level $h$ (`cardColorCodingLayer`). This yields exact one-sided soundness, success probability $\ge 1 - \delta$ on all valid instances, and complexity $O_k(n + t^k \log(tc) (c^k + c \log^{k+2}(c/\delta))) = \tilde{O}(n + t^k c^k)$, establishing Theorem 4 (`theorem_randomized_kss_card`).
