# Formalization of arXiv:2112.02436v2 — *On the Number of High-Dimensional Partitions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Cosmin Pohoata and Dmitriy Zakharov, *On the number of high-dimensional partitions* ([arXiv:2112.02436v2](https://arxiv.org/abs/2112.02436v2), submitted 2021-12-04, updated 2024-01-21)
- **Source**: `main.tex` (`arXiv:2112.02436v2`)
- **Root umbrella**: [`Papers/arxiv_2112_02436.lean`](Papers/arxiv_2112_02436/) (`Papers.arxiv_2112_02436`)
- **Supporting `PaperLib` Infrastructure**:
  - `PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Shifted` ([`Shifted.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/CentralLimitTheorem/LatticeLocal/Shifted.lean), `PaperLib/Probability/CentralLimitTheorem`)
  - `PaperLib.Combinatorics.Optimization.FixedSizeMatching` ([`FixedSizeMatching.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Optimization/FixedSizeMatching.lean), `PaperLib/Combinatorics/Optimization`)
  - `PaperLib.Order.Chain.PosetContainer` ([`PosetContainer.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Chain/PosetContainer.lean), `PaperLib/Order/Chain`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

All differences from the source statements and omitted boundary hypotheses in
`main.tex` (*On the number of high-dimensional partitions*, Cosmin Pohoata and Dmitriy Zakharov,
`arXiv:2112.02436v2`) are documented below: (1) exact source location using compiled LaTeX
numbering, (2) mathematical explanation of the discrepancy, (3) compiling Lean 4 counterexample
satisfying all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Dropped Factor $n / \sqrt{n^2 - 1}$ in Equation (1.1) and Theorem 1.1 (Abstract, lines 83–85; Section 1, lines 109–120, 137–139)

1. **Source location**:
   - `main.tex`, Abstract, lines 83–85.
   - `main.tex`, Theorem 1.1, lines 109–112.
   - `main.tex`, Equation (1.1), lines 117–119, and lines 137–138.
2. **Counterexample explanation**:
   Equation (1.1) (`main.tex:118`) applies the local central limit theorem for the sum of $d + 1$
   independent uniform random variables on $\{1, \dots, n\}$ (variance $(n^2 - 1)/12$) to obtain
   $$N_{d+1, n} = \sqrt{\frac{6}{\pi (n^2 - 1)(d + 1)}} \cdot n^{d+1} (1 + o_{d \to \infty}(1)),$$
   and then immediately asserts that this is asymptotically equivalent as $d \to \infty$ (for fixed
   $n$) to $\sqrt{\frac{6}{(d + 1)\pi}} \cdot n^d$. Likewise, Theorem 1.1 (`main.tex:84, 111`) and
   line 138 replace $\sqrt{\frac{6}{\pi (n^2 - 1)(d + 1)}} \cdot n^{d+1}$ with
   $\sqrt{\frac{6}{(d + 1)\pi}} \cdot n^d$.

   However, for every fixed $n \ge 2$,
   $$\frac{\sqrt{\frac{6}{\pi (n^2 - 1)(d + 1)}} \cdot n^{d+1}}{\sqrt{\frac{6}{(d + 1)\pi}} \cdot n^d} = \frac{n}{\sqrt{n^2 - 1}} > 1,$$
   which is a constant strictly greater than $1$ independent of $d$ (for instance, $2 / \sqrt{3} \approx 1.1547 \ne 1$ when $n = 2$, matching $N_{d+1, 2} = \binom{d+1}{\lfloor (d+1)/2 \rfloor} \sim \sqrt{\frac{2}{\pi(d+1)}} 2^{d+1} = \frac{2}{\sqrt{3}} \sqrt{\frac{6}{(d+1)\pi}} 2^d$). Thus neither $N_{n, d+1}$ nor $\log_2 P_d(n)$ has ratio tending to $1$ against $\sqrt{\frac{6}{(d+1)\pi}} \cdot n^d$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2112_02436/MainTheorems.lean`):
   - `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_succ_div_paperFormula` (exact limit $n / \sqrt{n^2 - 1}$)
   - `Papers.arxiv_2112_02436.not_tendsto_boxMiddleLayerCard_succ_div_paperFormula_one` (shows that Equation (1.1) does not hold as written for all $n \ge 2$)
   - `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_paperFormula` (exact limit $n / \sqrt{n^2 - 1}$)
   - `Papers.arxiv_2112_02436.not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_of_ge_two` (shows that Theorem 1.1 does not hold as written for all $n \ge 2$)
4. **Sharp amended theorems** (`Papers/arxiv_2112_02436/MainTheorems.lean`):
   Retaining the exact local CLT factor $\sqrt{\frac{6}{\pi (n^2 - 1)(d + 1)}} \cdot n^{d+1}$ yields the true asymptotics for all $n \ge 2$:
   - `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_div_clt` and `Papers.arxiv_2112_02436.tendsto_boxMiddleLayerCard_succ_div_clt`
   - `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_clt`
   - `Papers.arxiv_2112_02436.highDimPartitionCount_eq_two_rpow_one_add_littleO`
   - `Papers.arxiv_2112_02436.tendsto_logb_monotonePathRamsey3_div_clt` and `Papers.arxiv_2112_02436.monotonePathRamsey3_eq_two_rpow_one_add_littleO`

---

### 2. Theorem 1.1 at $n = 1$ (Abstract, line 85; Section 1, lines 110–112)

1. **Source location**:
   - `main.tex`, Abstract, lines 84–85 ("holds for all $n \ge 1$").
   - `main.tex`, Theorem 1.1, lines 109–112 ("For every $n \ge 1$").
2. **Counterexample explanation**:
   When $n = 1$, a $1 \times \dots \times 1$ $d$-dimensional partition with entries in $\{0, 1\}$ has only one coordinate tuple, so $P_d(1) = 2$ for every $d \ge 0$ (`Papers.arxiv_2112_02436.highDimPartitionCount_one_right`). Hence $\log_2 P_d(1) = 1$, whereas $\sqrt{\frac{6}{(d+1)\pi}} \cdot 1^d \to 0$ as $d \to \infty$ (and the CLT denominator $\sqrt{n^2 - 1}$ vanishes at $n = 1$). Consequently, the ratio $\log_2 P_d(1) / \bigl(\sqrt{6 / ((d + 1)\pi)} \cdot 1^d\bigr) = \sqrt{(d + 1)\pi / 6} \to +\infty$, not $1$. Note also that Section 1 immediately restricts to $n \ge 2$ in Theorem 1.2 (`main.tex:125`) and the local CLT variance $(n^2 - 1)/12$ is only positive for $n \ge 2$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2112_02436/MainTheorems.lean`):
   - `Papers.arxiv_2112_02436.not_tendsto_logb_highDimPartitionCount_div_paperFormula_one_at_one`
4. **Sharp amended theorems**:
   - For $n \ge 2$, the repaired CLT asymptotic holds: `Papers.arxiv_2112_02436.tendsto_logb_highDimPartitionCount_div_clt` and `Papers.arxiv_2112_02436.highDimPartitionCount_eq_two_rpow_one_add_littleO` (`Papers/arxiv_2112_02436/MainTheorems.lean`).
   - For $n = 1$, exact closed forms hold for all $d$: `Papers.arxiv_2112_02436.highDimPartitionCount_one_right` ($P_d(1) = 2$, `Defs.lean`) and `Papers.arxiv_2112_02436.monotonePathRamsey3_one_right` ($N_3(d + 1, 1) = 3$, `Ramsey.lean`).

---

### 3. Theorem 1.2 and Equation (2.1) at $d = 1$ and $D = 1$ (Section 1, lines 124–129; Section 2, lines 150–154)

1. **Source location**:
   - `main.tex`, Theorem 1.2, lines 124–129 (unstated lower bound on $d$).
   - `main.tex`, Equation (2.1), lines 150–154 (unstated lower bound on $D$).
2. **Counterexample explanation**:
   Because $\log 1 = 0$, the factor $1 + C_n \frac{\log D}{\sqrt{D}}$ (respectively $1 + C_n \frac{\log d}{\sqrt{d}}$) collapses to $1$ at $D = 1$ (respectively $d = 1$), regardless of the value of $C_n > 0$.
   - At $D = 1$: $N_{n, 1} = 1$, so the right-hand side is $2^1 = 2$, while $\mathcal{A}_{1, n} = n + 1 \ge 3 > 2$ for every $n \ge 2$.
   - At $d = 1$ ($D = 2$): $N_{n, 2} = n$, so the right-hand side of Theorem 1.2 is $2^n$, while $\mathcal{A}_{2, n} = \binom{2n}{n} > 2^n$ for every $n \ge 2$ (e.g., $\mathcal{A}_{2, 2} = 6 > 4$).
   (At $d = 0$, $\log 0 / \sqrt{0}$ is undefined in standard real analysis and $0$ in Lean, giving the same failure $\mathcal{A}_{1, n} = n + 1 > 2 = 2^1$.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_2112_02436/MainTheorems.lean`):
   - `Papers.arxiv_2112_02436.not_boxAntichainCount_le_two_rpow_at_one` (counterexample to Equation (2.1) at $D = 1$ for every $n \ge 2$ and every $C : \mathbb{R}$)
   - `Papers.arxiv_2112_02436.not_boxAntichainCount_succ_le_two_rpow_at_one` (counterexample to Theorem 1.2 at $d = 1$ for every $n \ge 2$ and every $C : \mathbb{R}$)
4. **Sharp amended theorems** (`Papers/arxiv_2112_02436/MainTheorems.lean`):
   - `Papers.arxiv_2112_02436.exists_boxAntichainCount_le_two_rpow` (holds for all $n \ge 2$ and all $D \ge 2$)
   - `Papers.arxiv_2112_02436.exists_boxAntichainCount_succ_le_two_rpow` and `Papers.arxiv_2112_02436.exists_highDimPartitionCount_le_two_rpow` (hold for all $n \ge 2$ and all $d \ge 2$)

---

### 4. Minor Source Precision Clarifications and Sharpness Notes (Non-Counterexample)

- **Integer floor for the middle-layer rank** (`main.tex:116, 148, 295`): `main.tex:116, 148` write $(d+1)(n+1)/2$ and $\frac{n-1}{2}D$ without floor brackets, which `main.tex:295` makes exact for odd $(n - 1)D$ via $k = \lfloor \frac{n-1}{2} D \rfloor$; `Papers.arxiv_2112_02436.boxMiddleLayerCard` uses integer division `((n - 1) * D) / 2`.
- **Theorem 2.1 conventions and sharpness of $a \ge 1$** (`main.tex:158–160, 327`): `main.tex:159` explicitly assumes positive integers $a$ and $b$. The formalization generalizes $b$ to all $b \in \mathbb{R}$ and covers all $1 \le n, 1 \le D$: `Papers.arxiv_2112_02436.card_comparablePairs_ge_of_card_ge` proves the strict comparable-pair bound for all $1 \le a$, `Papers.arxiv_2112_02436.not_card_comparablePairs_ge_at_zero` witnesses that the paper's positivity hypothesis $a \ge 1$ is sharp for strict comparable pairs (at $a = 0, n = 2, D = 2, b = 2$, the middle layer $V_1$ is an antichain with $0$ strict comparable pairs), and `Papers.arxiv_2112_02436.card_rankGapComparablePairs_ge` also proves the weak-order rank-gap bound (`main.tex:327`) for all $a \in \mathbb{N}$ (including $a = 0$ via diagonal pairs).

## Source & Attribution

- **Title**: *On the number of high-dimensional partitions*
- **Author(s)**: Cosmin Pohoata, Dmitriy Zakharov
- **Copyright**: Copyright © 2021 Cosmin Pohoata, Dmitriy Zakharov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02436v2 (`arXiv:2112.02436v2`, submitted 2021-12-04, updated 2024-01-21); DOI: https://doi.org/10.1112/plms.12586
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **Shifted Lattice Local CLT (`Shifted.lean`)**:
   - Proved the shifted lattice local central limit theorem on `Measure.infinitePi` for bounded span-1 i.i.d. integer random variables, specializing to uniform sums on `Fin D → Fin n` (`tendsto_sqrt_pi_mul_card_filter_sum_fin_eq`) to rigorously derive Equation (1.1) with its exact variance $(n^2 - 1)/12$.
2. **Fixed-Size Bipartite Matching Polytopes (`FixedSizeMatching.lean`)**:
   - Proved vertex-edge incidence total unimodularity (`isTotallyUnimodular_incMatrix`), Hoffman–Kruskal integer-hull exactness (`fixedSizeFractionalMatchingPolytope_eq_convexHull`), and marginal-preserving probability distributions on fixed-cardinality matchings (`exists_bipartiteRel_matching_distribution`, `exists_bipartiteRel_matching_distribution_ite`) for general bipartite multigraphs (Lemma 2.1).
3. **Iterated Poset Containers (`PosetContainer.lean`)**:
   - Formalized comparable-pair counts (`Order.comparablePairs`), greedy maximum-degree isolated-fingerprint peeling (`exists_posetContainer_step`), multi-scale iterated container families (`exists_posetContainers_real`, `exists_posetContainers_nat_sub_one` for Lemma 2.3), and real-exponent antichain union bounds (`card_antichain_le_rpow_of_containers`).
4. **Partitions, Box Antichains, Fixed-Sum Partitions, and Ramsey Identity (`Defs.lean`, `FixedSumPartitions.lean`, `Ramsey.lean`)**:
   - Established the slice-height down-set bijection `lowerSetEquivHighDimPartition` and $\mathcal{A}_{d+1, n} = P_d(n)$, exact counts ($P_1(n) = \binom{2n}{n}$, $P_2(2) = 20$), Sperner property via symmetric chain decomposition, fixed-sum partitions $p_1(N) = p(N)$ and $p_d(n) \sim \binom{d}{n - 1}$, and Moshkovitz–Shapira's identity $N_3(d + 1, n) = P_d(n) + 1$.
5. **Weighted Layer Matchings, Supersaturation, and Main Asymptotics (`LayerMatchings.lean`, `Supersaturation.lean`, `MainTheorems.lean`)**:
   - Constructed the weighted comparability graphs $G_i$ with weights $w_{vu} = u_t(n - u_t)$ and reflection symmetry (`exists_layerMatching_distribution_all`, Lemma 2.2), the chain-root forest (`card_chainRoots_le_middleLayer`, Equation (2.8)), probabilistic pigeonhole supersaturation (`card_rankGapComparablePairs_ge`, `card_comparablePairs_ge_of_card_ge`, Theorem 2.1), the two-scale Section 2.2 container bound (`exists_boxAntichainCount_le_two_rpow`, Theorem 1.2 / Equation (2.1)), and the sharp $d \to \infty$ asymptotics for both $P_d(n)$ and $N_3(d + 1, n)$ (Theorem 1.1).

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Primary Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (`92–95`, `105`), $p_d(N)$ | `FixedSumPartitions.lean` | `HighDimSumPartition`, `equivFinsupp`, `highDimSumPartitionCount_one_dim`, `tendsto_highDimSumPartitionCount_div_choose` |
| Sec. 1 (`83, 96–102`), $P_d(n)$ | `Defs.lean` | `HighDimPartition`, `highDimPartitionCount`, `highDimPartitionCount_one_dim`, `highDimPartitionCount_two_two` |
| Sec. 1 (`114–117, 133–137, 148`) | `Defs.lean` | `boxAntichainCount`, `oneIndexedBoxOrderIso`, `lowerSetEquivHighDimPartition`, `boxAntichainCount_succ_eq_highDimPartitionCount`, `card_antichain_le_boxMiddleLayerCard` |
| Sec. 1 (`85, 144–145`), $N_3(d+1, n)$ | `Ramsey.lean`, `MainTheorems.lean` | `Hyperedge3`, `IsMonotonePathRamsey3`, `monotonePathRamsey3_succ_eq`, `monotonePathRamsey3_two_eq`, `tendsto_logb_monotonePathRamsey3_div_clt` |
| Sec. 1 (`117–119`), Equation (1.1) | `Shifted.lean`, `MainTheorems.lean` | `tendsto_sqrt_pi_mul_card_filter_sum_fin_eq`, `tendsto_boxMiddleLayerCard_div_clt`, `not_tendsto_boxMiddleLayerCard_succ_div_paperFormula_one` |
| Sec. 2.1 (`182–185`), Lemma 2.1 | `FixedSizeMatching.lean`, `LayerMatchings.lean` | `BipartiteMatching.exists_bipartiteRel_matching_distribution`, `BipartiteMatching.exists_bipartiteRel_matching_distribution_ite`, `BipartiteMatching.fixedSizeFractionalMatchingPolytope_eq_convexHull`, `exists_bipartiteRel_matching_distribution_witness` |
| Sec. 2.1 (`216–285`), Lemma 2.2 | `LayerMatchings.lean` | `boxCoverEdges`, `coverEdgeWeight`, `boxOutWeight`, `intCast_boxOutWeight_eq`, `exists_layerMatching_distribution_all`, `exists_layerMatching_distribution_fin_two_two` |
| Sec. 2.1 (`158–160, 289–330`), Equation (2.8), Theorem 2.1 | `Supersaturation.lean` | `ReachesAlong`, `chainRoots`, `card_chainRoots_le_middleLayer`, `card_rankGapComparablePairs_ge`, `card_comparablePairs_ge_of_card_ge`, `not_card_comparablePairs_ge_at_zero` |
| Sec. 2.2 (`335–342`), Lemma 2.3 | `PosetContainer.lean`, `MainTheorems.lean` | `Order.exists_posetContainer_step`, `Order.exists_posetContainers_real`, `Order.exists_posetContainers_nat_sub_one`, `Order.card_antichain_le_rpow_of_containers`, `exists_posetContainers_witness_fin_two_two` |
| Sec. 1 & 2.2 (`84, 109–129, 151–153, 346–359`), Theorem 1.1, Theorem 1.2, Equation (2.1) | `MainTheorems.lean` | `exists_boxAntichainContainers_eventually`, `exists_boxAntichainCount_le_two_rpow`, `exists_highDimPartitionCount_le_two_rpow`, `tendsto_logb_highDimPartitionCount_div_clt`, `highDimPartitionCount_eq_two_rpow_one_add_littleO`, `mainTheorems_witness_two` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/Optimization/FixedSizeMatching.lean` | 1,325 |
| `PaperLib/Order/Chain/PosetContainer.lean` | 1,000 |
| `PaperLib/Probability/CentralLimitTheorem/LatticeLocal/Shifted.lean` | 1,357 |
| `Papers/arxiv_2112_02436.lean` | 119 |
| `Papers/arxiv_2112_02436/Defs.lean` | 1,328 |
| `Papers/arxiv_2112_02436/FixedSumPartitions.lean` | 957 |
| `Papers/arxiv_2112_02436/Ramsey.lean` | 917 |
| `Papers/arxiv_2112_02436/LayerMatchings.lean` | 1,482 |
| `Papers/arxiv_2112_02436/Supersaturation.lean` | 1,365 |
| `Papers/arxiv_2112_02436/MainTheorems.lean` | 1,238 |
| **Total** | **11,088** |
