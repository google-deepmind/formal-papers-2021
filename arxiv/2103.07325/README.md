# The Giant Component After Percolation of Product Graphs (`arXiv:2103.07325v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Lyuben Lichev**, *The giant component after percolation of product graphs*
(`arXiv:2103.07325v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2103_07325`.

## Source & Attribution

- **Title**: *The giant component after percolation of product graphs*
- **Author(s)**: Lyuben Lichev
- **Copyright**: Copyright © 2021 Lyuben Lichev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07325 (`arXiv:2103.07325v3`); DOI: https://doi.org/10.1002/jgt.22758; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, equation, observation, lemma, claim, corollary, and theorem in Sections 1–4 of
`arXiv:2103.07325v3` is formalized and proved in `Papers/arxiv_2103_07325/` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), built on `SimpleGraph.piBoxProd`,
`SimpleGraph.edgeIsoperimetricConst`, `SimpleGraph.largestComponentOrder`, `SimpleGraph.bondMeasure`,
`SimpleGraph.bondOpenGraph`, and `SimpleGraph.bondCluster`. Section 5 of the paper discusses
generalizations and poses three open questions (Questions 5.1–5.3), which are research problems
rather than proved claims.

One minor exponent shift in a preliminary branching-process citation (Lemma 2.3,
`main.tex:205–214`: $\exp(-(k-1)h_\nu)$ in place of $\exp(-k h_\nu)$ for $k \ge 1$) is documented in
`## Formalization Notes` below with a counterexample theorem on $\mathrm{Bin}(1, 1/2)$ and the sharp
Kemperman–Dwass bound; Corollary 2.4 and all downstream results hold verbatim as stated in the paper.

## Formalization Notes

- **Lemma 2.3 (`main.tex:205–214`, `arXiv:2103.07325v3`) — Exponent Shift `k - 1` in the Subcritical BGW Progeny Tail Bound**:
  For a subcritical Bienaymé–Galton–Watson tree $T$ with offspring random variable $X \sim \nu$
  satisfying $\mathbb{E}[X] < 1$ and $\mathbb{E}[s^X] < +\infty$ for some $s > 1$, with Cramér rate
  $h_\nu = \sup_{\theta > 0} (\theta - \log \mathbb{E}[\exp(\theta X)])$, the preliminary citation
  in Lemma 2.3 writes $\mathbb{P}(|V(T)| \ge k) \le \exp(-k h_\nu)$ for every $k \ge 1$. Because
  the root vertex is always present in $T$, $|V(T)| \ge 1$ holds with probability $1$, whereas
  $h_\nu > 0$ makes $\exp(-1 \cdot h_\nu) < 1$; more generally, for $\nu = \mathrm{Bin}(1, 1/2)$
  ($\mathbb{E}[X] = 1/2 < 1$, $\mathbb{E}[2^X] = 3/2 < \infty$, $h_\nu = \log 2$), one has
  $\mathbb{P}(|V(T)| \ge k) = 2^{-(k-1)} > 2^{-k} = \exp(-k h_\nu)$ for every integer $k \ge 1$.
  - Exact evaluation on $\mathrm{Bin}(1, 1/2)$:
    `Papers.arxiv_2103_07325.gwTreeMeasure_real_le_gwTotalProgeny_binomial_one_half`
  - Counterexample theorem under all hypotheses of Lemma 2.3 (standard Lean axioms):
    `Papers.arxiv_2103_07325.exists_subcritical_bgw_counterexample_literal_size_lem`
  - Sharp repair and downstream impact: by the Kemperman–Dwass identity and Chernoff tilting on the
    Łukasiewicz random walk (where total progeny $\ge k$ requires the sum of the first $k - 1$
    offspring counts to be at least $k - 1$), the sharp upper bound valid for every $k \ge 1$ is
    $\mathbb{P}(|V(T)| \ge k) \le \exp(-(k - 1) h_\nu)$, formalized in
    `Papers.arxiv_2103_07325.gwTreeMeasure_le_gwTotalProgeny_subcritical` (and
    `Papers.arxiv_2103_07325.gwTreeMeasure_le_gwTotalProgeny_le_exp`). Since $k - 1 = (1 - 1/k)k$
    and $k - 1 \ge k / 2$ for all $k \ge 2$, both bounds in Corollary 2.4 (`main.tex:232–241`)
    and Theorem 1.1(a) (`main.tex:157`) hold verbatim as stated in the paper
    (`gwTreeMeasure_real_le_gwTotalProgeny_binomial_asymptotic`,
    `exists_nat_gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp_div_two`, and
    `tendsto_bondMeasure_largestComponentOrder_subcritical`).
- **Equation (2) and Corollary 2.4 (`main.tex:228–241`, `arXiv:2103.07325v3`) — Subcritical Binomial Rate Function**:
  Equation (2) defines $\phi(\varepsilon) = \sup_{\theta > 0}(\theta + 1 - \varepsilon - (1-\varepsilon)\exp(\theta))$
  (`Papers.arxiv_2103_07325.binSubcritRate`), which evaluates explicitly to
  $\phi(\varepsilon) = -\varepsilon - \log(1 - \varepsilon) > 0$ for $\varepsilon \in (0, 1)$
  (`binSubcritRate_eq`, `binSubcritRate_pos`; note that the `v1` preprint typo
  $\varepsilon + \log(1-\varepsilon)$ is already corrected to the supremum definition in `v2`
  `main.tex:228–230`).

## Module Architecture

- `PaperLib/Combinatorics/SimpleGraph/BoxProductIsoperimetry.lean`: reusable theory of the
  unnormalized finite-graph edge-isoperimetric constant `SimpleGraph.edgeIsoperimetricConst`,
  coordinate-slice degree and boundary decompositions on `SimpleGraph.piBoxProd`, the Chung–Tetali
  two-sided product isoperimetric inequality, and `SimpleGraph.largestComponentOrder` with the
  balanced-cut cluster-merging bound.
- `Papers/arxiv_2103_07325/Defs.lean`: exterior vertex neighborhoods (`extNeighborSet`), probability
  clamping (`clampedUnitProb`), product invariants and Equation (1), `Fin n` Chung–Tetali bounds
  (Theorem 2.5, Corollary 2.6), balanced-cut merging (Observation 2.7), sharp $(C-1)$-Lipschitz
  degree bounds (Observation 4.1, Corollary 4.2), connected subset trimming, greedy disjoint edge
  matching, and hypercube / heterogeneous path-product factor families.
- `Papers/arxiv_2103_07325/BranchingBounds.lean`: additive binomial Chernoff bounds (Lemma 2.1),
  McDiarmid bounded-differences inequality (Theorem 2.2), BGW total-progeny Cramér tail bounds and
  $\mathrm{Bin}(1, 1/2)$ counterexample for Lemma 2.3, and subcritical binomial rate
  `binSubcritRate` (Equation (2)) with Corollary 2.4.
- `Papers/arxiv_2103_07325/ExplorationDomination.lean`: upper and lower graph-exploration couplings
  to BGW trees and sequential adaptive fresh-coordinate Bernoulli trial bounds.
- `Papers/arxiv_2103_07325/SlicePercolation.lean`: vertex-degree concentration in `piBoxProd`
  (Equation (3)), subcube coordinate slice embeddings, bond-percolation restriction and two-round
  sprinkling pushforward (`map_bondUnion_bondMeasure`), and Harris–FKG monotonicity.
- `Papers/arxiv_2103_07325/SubcriticalShells.lean`: open-cluster closure `bondClusterClosure` and
  iterated BFS distance shells `bondDistShell` with subcritical expectation decay.
- `Papers/arxiv_2103_07325/Subcritical.lean`: subcritical largest-component upper bound
  (Theorem 1.1(a)) and specializations to hypercubes and path products.
- `Papers/arxiv_2103_07325/LinearCells.lean`: local linear survival (Lemma 4.3), Property $P_p$ and
  slice-range cells (Lemma 4.4), and Property $\overline{P}_p$ (Corollary 4.5).
- `Papers/arxiv_2103_07325/SprinklingMerger.lean`: stochastic monotonicity of `bondMeasure`,
  disjoint edge-block factorization, adaptive two-round cell-growth engine (`sprinklingCellGrowth`),
  and Case 1 / Case 2 balanced-partition connection bounds.
- `Papers/arxiv_2103_07325/QuadraticCells.lean`: $k$-th order polynomial component-neighbor and
  disjoint-cell predicates (`HasLargeComponentNeighbors`, `HasPropertyPpk`, `HasPropertyPpkBar`),
  unified two-round cell-growth step, and Lemma 4.6.
- `Papers/arxiv_2103_07325/PolynomialCells.lean`: recursive slack $\beta_k = 32^{k-1}$ (`aksBeta`),
  Claim 4.8, Claim 4.9, and Lemma 4.7.
- `Papers/arxiv_2103_07325/Supercritical.lean`: supercritical giant-component lower bound
  (Theorem 1.1(b)), combined sharp-threshold Theorem 1.1 (`main_theorem`), hypercube specialization
  (Erdős–Spencer + Ajtai–Komlós–Szemerédi), bounded-length heterogeneous path-product
  specialization, and non-regular alternating path-product witness
  (`exists_nonregular_product_sharp_threshold`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2103_07325` |
| :--- | :--- |
| Equation (1) (line 150) | `averageDegree_piBoxProd_of_connected` |
| Theorem 1.1 (lines 154–160) | `main_theorem`, `tendsto_bondMeasure_largestComponentOrder_subcritical`, `tendsto_bondMeasure_largestComponentOrder_supercritical` |
| Lemma 2.1 (lines 176–182) | `measureReal_ge_integral_add_binomial_le_exp`, `measureReal_le_integral_sub_binomial_le_exp`, `measureReal_binomial_chernoff_additive` |
| Theorem 2.2 (lines 189–198) | `measureReal_abs_sub_integral_ge_le_two_mul_exp`, `measureReal_abs_sub_integral_ge_le_two_mul_exp_fin` |
| Lemma 2.3 (lines 205–214) | `gwTreeMeasure_le_gwTotalProgeny_subcritical`, `exists_subcritical_bgw_counterexample_literal_size_lem` (see `## Formalization Notes`) |
| Equation (2) (lines 228–230) | `binSubcritRate`, `binSubcritRate_eq`, `binSubcritRate_pos`, `tendsto_gwCramerRate_binomial_subcritical` |
| Corollary 2.4 (lines 232–241) | `gwTreeMeasure_real_le_gwTotalProgeny_binomial_asymptotic`, `exists_nat_gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp_div_two` |
| Theorem 2.5 (lines 247–251) | `chung_tetali_edgeIsoperimetricConst_piBoxProd` |
| Corollary 2.6 (lines 255–257) | `rpow_neg_div_two_le_edgeIsoperimetricConst_piBoxProd` |
| Observation 2.7 (lines 264–266) | `div_three_lt_largestComponentOrder_of_fin_balanced_cut`, `div_three_lt_largestComponentOrder_of_reachable_balanced_cut` |
| Equation (3) (lines 274–276) | `card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_half_le_exp` |
| Observation 4.1 (lines 318–324) | `abs_degree_piBoxProd_sub_le_sub_one_of_eq_off_singleton` |
| Corollary 4.2 (lines 329–331) | `div_sub_one_le_dist_piBoxProd`, `abs_degree_piBoxProd_sub_le_sub_one_mul_dist` |
| Lemma 4.3 (lines 335–337) | `bondMeasure_real_ncard_bondCluster_ge_aksLem1`, `bondMeasure_real_ncard_bondCluster_ge_aksLem1_fintype` |
| Property $P_p$ & Lemma 4.4 (lines 352–360) | `HasPropertyPp`, `bondMeasure_real_hasPropertyPp_aksLem2` |
| Corollary 4.5 (lines 387–389) | `HasPropertyPpBar`, `bondMeasure_real_hasPropertyPpBar_akmCor2Bar`, `bondMeasure_real_hasPropertyPpBar_akmCor2Bar_asymptotic` |
| Lemma 4.6 (lines 407–409) | `bondMeasure_real_hasLargeComponentNeighbors_aksLem3`, `bondMeasure_real_hasLargeComponentNeighbors_aksLem3_asymptotic` |
| Property $P_{p,k}$ & Claim 4.8 (lines 449–457) | `HasPropertyPpk`, `bondMeasure_real_hasPropertyPpk_aksClaim2` |
| Claim 4.9 (lines 469–471) | `HasPropertyPpkBar`, `bondMeasure_real_hasPropertyPpkBar_aksClaim2Bar` |
| Lemma 4.7 (lines 439–441) | `bondMeasure_real_hasLargeComponentNeighbors_aksLemmaPlus`, `bondMeasure_real_hasLargeComponentNeighbors_aksLemmaPlus_asymptotic` |
