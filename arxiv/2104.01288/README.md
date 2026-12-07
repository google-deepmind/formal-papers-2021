# Distance Signless Laplacian Spectral Radius and Perfect Matching in Graphs and Bipartite Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chang Liu and Jianping Li, *"Distance signless Laplacian spectral radius and perfect matching in graphs and bipartite graphs"* (`arXiv:2104.01288`, submitted `2021-04-02`; staged metadata records the base identifier without a `vN` suffix).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Chang Liu and Jianping Li, *"Distance signless Laplacian spectral radius and perfect matching in graphs and bipartite graphs"* (`arXiv:2104.01288`, submitted `2021-04-02`; staged metadata records the base identifier without a `vN` suffix, corresponding to `v1`; all references below are to compiled prose in `main.tex` before `\end{document}`).

### 1. Bipartite Quotient Matrix, Quartic Polynomial, and Spectral Threshold

- **Source location**: `main.tex`, Section 1, Theorem `` (lines 139–141), and Section 4 (lines 354–426).
- **Note**: For the balanced bipartite graph $\Gamma_{s,s-1} = K_{n,n} - E(S, Y \setminus N(S))$ with vertex partition $\{S, X \setminus S, N(S), Y \setminus N(S)\}$ of block sizes $(s, n - s, s - 1, n - s + 1)$ ($2 \le s \le n - 1$), every vertex $u \in S$ has distance $2$ to the remaining $s - 1$ vertices in $S$, distance $2$ to the $n - s$ vertices in $X \setminus S$, distance $1$ to the $s - 1$ vertices in $N(S)$, and distance $3$ to the $n - s + 1$ vertices in $Y \setminus N(S)$, giving vertex transmission $5n - 2s$ and $(1,1)$-quotient entry
  $$(5n - 2s) + 2(s - 1) = 5n - 2.$$
  Similarly, every vertex in $N(S)$ is at distance $2$ from all $n - s + 1$ vertices in $Y \setminus N(S)$, giving $(3,4)$-quotient entry
  $$2(n - s + 1) = 2n - 2s + 2.$$
  The preprint instead prints $(1,1)$-entry $7n - 2s - 2$ and $(3,4)$-entry $2n - 2s + 3$ (and at $s = n - 1$ prints $(1,1)$-entry $5n$ and $(3,4)$-entry $5$ instead of $5n - 2$ and $4$). These two entries change the characteristic polynomial of the quotient matrix from the true quartic `hGammaPoly n s` to the preprint's $h(x)$ (and at $s = n - 1$ from `kappaPoly n` to $\tilde{h}(x)$, i.e., `kappaPaperPoly n`), inflating its largest real root from $\kappa(n)$ to `kappaPaper n`.
  (In passing, line 404 of Section 4 also prints $\mathbf{1}^T \mathcal{Q}(\Gamma_{n-1,n-2})\mathbf{1} = 12n^2 + 8n - 8$ with subscript $\Gamma_{n,n-1}$ whereas the true value for $\Gamma_{n-1,n-2}$ is $12n^2 + 8n - 16$, and line 350 omits the nonnegative $+2s(s - k - 1)z_3^2$ term; neither affects the subsequent inequalities.)
- **Counterexample (`n = 3`)**: Since `kappa 3 < 21 < kappaPaper 3` (`kappa_three_lt_twentyOne`, `twentyOne_lt_kappaPaper_three` in [`Polynomials.lean`](Papers/arxiv_2104_01288/Polynomials.lean)), the connected balanced bipartite graph $\Gamma_{2,1}$ (`gammaGraph 3 2 1`) on $2 \cdot 3 = 6$ vertices has no perfect matching (its first $2$ left vertices are adjacent only to the first $1$ right vertex) while strictly satisfying the unamended condition $\eta_1(\Gamma_{2,1}) < \text{kappaPaper}(3)$. This is formalized on `Fin 3 ⊕ Fin 3` in [`Theorem2.lean`](Papers/arxiv_2104_01288/Theorem2.lean) as `counterexample_paper_theorem2`.
- **Amended formalization**: Using the true equitable quotient matrix `gammaQuotient n s` (`isEquitablePartition_gammaGraph`, `charpoly_gammaQuotient` in [`Theorem2.lean`](Papers/arxiv_2104_01288/Theorem2.lean)), its characteristic polynomial factors explicitly as
  $$(x - (3n - 4))(x - (4n - 4))\bigl(x^2 - (11n - 6)x + 30n^2 - 32n + 8 - 12s(n + 1 - s)\bigr)$$
  (`hGammaPoly_eq_factor` in [`Polynomials.lean`](Papers/arxiv_2104_01288/Polynomials.lean)), giving the sharp threshold
  $$\kappa(n) = \frac{11n - 6 + \sqrt{n^2 + 92n - 92}}{2}$$
  (`kappa_eq_closed_form`) and the amended theorem `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_kappa` / `bipartite_perfectMatching_of_distSignlessLapSpectralRadius_lt` together with equality attainment `sharpness_theorem2` on $\Gamma_{n-1,n-2}$ for all $n \ge 3$.

### 2. Proof Step in Section 3 for Equal Largest Odd Components (`n₁ = n₂`)

- **Source location**: `main.tex`, Section 3 (line 215).
- **Note**: After ordering the odd component sizes of $G - S$ as $n_1 \ge n_2 \ge \dots \ge n_q \ge 1$ and restricting to $n_2 \ge 3$ (written $n_1 \ge 3$ in the line 182 reduction), line 215 asserts `$n_1 > n_2 \ge \dots \ge n_q > 1$ and $n_1 - n_2 \ge 2$`. Because component orders can tie at the top, $n_1 = n_2$ is possible, and later components $n_i$ ($i \ge 2$) may equal $1$ when $n_2 \ge 3$. This does not affect Theorem 1 (``), because the inequality `(n - s - q + 2) - 2 R^2 > 0` already follows directly from `rLower_lt_distSignlessLapSpectralRadius_doublePrimeGraph` using $n_1 \ge n_i$ for each $i \ge 2$ with $n_i > 1$ (formalized without assuming $n_1 > n_2$ in `distSignlessLapSpectralRadius_doublePrimeGraph_lt_clusterJoin` in [`ClusterJoin.lean`](Papers/arxiv_2104_01288/ClusterJoin.lean)).
- **Counterexample (`n = 8, s = 1, q = 3`)**: On `clusterJoin 1 ![3, 3, 1]`, the graph is connected of even order $8$, admits no perfect matching, and deleting $S = \{\text{inl } 0\}$ leaves $3$ odd components of nonincreasing sizes $(3, 3, 1)$ with $a_1 = 3 \ge 3$, yet $a_0 = a_1 = 3$ (failing $n_1 > n_2$ and $n_1 - n_2 \ge 2$) and $a_2 = 1$ (failing $n_q > 1$). Nevertheless $\eta_1(G'') < \eta_1(G)$. This is formalized in [`Theorem1.lean`](Papers/arxiv_2104_01288/Theorem1.lean) as `counterexample_section3_equal_components`.

## Source & Attribution

- **Title**: *Distance signless Laplacian spectral radius and perfect matching in graphs and bipartite graphs*
- **Author(s)**: Chang Liu, Jianping Li
- **Copyright**: Copyright © 2021 Chang Liu, Jianping Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01288 (`arXiv:2104.01288v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable results of the source preprint (`main.tex` prior to `\end{document}`) are formalized in `namespace Papers.arxiv_2104_01288` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

- **General graphs (Section 1 Theorem 1 & Section 3)**: Proved verbatim as `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt` and `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_cases`, together with sharpness witnesses across all even orders `n ≥ 4` (`sharpness_theorem1`) and non-complete non-vacuity witnesses (`nonvacuity_theorem1_completeBipartite_fin2`, `nonvacuity_theorem1_completeBipartite_fin3`, `nonvacuity_theorem1_doublePrime_fin12`). Note that the source preprint's general-graph condition assumes connectivity implicitly (as stated at the start of Section 1); the Lean theorems make `G.Connected` explicit so the distance matrix and spectral radius are well-defined.
- **Balanced bipartite graphs (Section 1 Theorem 2 & Section 4, amended)**: Because of entry misprints in the `4 × 4` quotient matrix of $\Gamma_{s,s-1}$ in Section 4 of the preprint (detailed in `## Formalization Notes`), the unamended threshold `kappaPaper n` exceeds the true distance signless Laplacian spectral radius of the extremal graph $\Gamma_{n-1,n-2}$ for all $n \ge 3$ (verified formally on `Fin 3 ⊕ Fin 3` in `counterexample_paper_theorem2`). We formalize the amended theorem using the true quotient matrix `gammaQuotient` and the sharp threshold $\kappa(n) = (11n - 6 + \sqrt{n^2 + 92n - 92})/2$ (`hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_kappa`, `bipartite_perfectMatching_of_distSignlessLapSpectralRadius_lt`, and `sharpness_theorem2`).

## Section-to-Module Mapping

| Source section / label | Module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (``, ``) | [`Preliminaries.lean`](Papers/arxiv_2104_01288/Preliminaries.lean) | `oddComponentCount`, `tutte_one_factor`, `exists_tutte_violator_all_odd_of_connected`, `neighborsOf`, `hall_matching_covers`, `hall_perfectMatching_of_balanced`, `exists_hall_violator_of_connected_balanced` |
| Section 2 (``, ``, ``, ``) | [`Preliminaries.lean`](Papers/arxiv_2104_01288/Preliminaries.lean) | `rayleighQuotient`, `isGreatest_rayleighQuotient_maxEigenvalue`, `realSpectralRadius_mono_of_nonneg`, `distSignlessLapSpectralRadius_anti`, `distSignlessLapSpectralRadius_strictAnti`, `quotientMatrix`, `IsPartition`, `IsEquitableBlockPartition`, `equitable_realSpectralRadius_eq`, `quotientMatrix_realSpectralRadius_eq` |
| Threshold polynomials & determinant bounds | [`Polynomials.lean`](Papers/arxiv_2104_01288/Polynomials.lean) | `cubicThetaPoly`, `thetaPoly`, `theta`, `bipartiteCliqueThreshold`, `matchingThreshold`, `matchingThreshold_eq_min`, `det_rLower_sub_doublePrimeQuotient_lt_zero`, `hGammaPoly`, `kappaPoly`, `kappa`, `kappa_eq_closed_form`, `kappaPaperPoly`, `kappaPaper` |
| Section 3 extremal graphs & quotient spectra | [`ClusterJoinBasic.lean`](Papers/arxiv_2104_01288/ClusterJoinBasic.lean) | `disjointCliques`, `clusterJoin`, `doublePrimeGraph`, `triplePrimeGraph`, `fourPrimeGraph`, `fivePrimeGraph`, `rLower_lt_distSignlessLapSpectralRadius_doublePrimeGraph`, `theta_lt_distSignlessLapSpectralRadius_triplePrimeGraph`, `distSignlessLapSpectralRadius_fourPrimeGraph`, `distSignlessLapSpectralRadius_fivePrimeGraph` |
| Section 3 spectral comparisons (`G'` → `G''` → `G'''`) | [`ClusterJoin.lean`](Papers/arxiv_2104_01288/ClusterJoin.lean) | `distSignlessLapSpectralRadius_doublePrimeGraph_lt_clusterJoin`, `distSignlessLapSpectralRadius_triplePrimeGraph_lt_doublePrimeGraph`, `matchingThreshold_le_distSignlessLapSpectralRadius_clusterJoin` |
| Section 1 (``) & Section 3 main theorem | [`Theorem1.lean`](Papers/arxiv_2104_01288/Theorem1.lean) | `clusterJoinEquivOfDeleteVerts`, `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt`, `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_cases`, `sharpness_theorem1`, `nonvacuity_theorem1_completeBipartite_fin2`, `nonvacuity_theorem1_completeBipartite_fin3`, `nonvacuity_theorem1_doublePrime_fin12` |
| Section 1 (``) & Section 4 (amended) | [`Theorem2.lean`](Papers/arxiv_2104_01288/Theorem2.lean) | `gammaGraph`, `gammaPart`, `gammaQuotient`, `isEquitablePartition_gammaGraph`, `charpoly_gammaQuotient`, `distSignlessLapSpectralRadius_gammaGraph_extremal`, `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_kappa`, `bipartite_perfectMatching_of_distSignlessLapSpectralRadius_lt`, `sharpness_theorem2`, `counterexample_paper_theorem2` |
| Umbrella module | [`../arxiv-2104.01288.lean`](Papers/arxiv_2104_01288/) | Re-exports all six submodules |
