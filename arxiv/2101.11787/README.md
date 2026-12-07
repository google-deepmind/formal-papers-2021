# Joint Transmission Scheme and Coded Content Placement in Cluster-centric UAV-aided Cellular Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zohreh HajiAkhondi-Meybodi, Arash Mohammadi, Jamshid Abouei, Ming Hou, and Konstantinos N. Plataniotis, *"Joint Transmission Scheme and Coded Content Placement in Cluster-centric UAV-aided Cellular Networks"* (`arXiv:2101.11787v2`, `Parastoo_IoT_vf.tex`, updated July 15, 2021).

## Formalization Notes

The notes below record discrepancies and modeling conventions identified between verbatim displayed expressions in `Parastoo_IoT_vf.tex` (`arXiv:2101.11787`, updated July 15, 2021) and the paper's stated definitions, optimality claims, and probability bounds, together with compiling counterexamples and amended formulations.

### 1. Mediocre Content Index Upper Bound

- **Source location**: `Parastoo_IoT_vf.tex`, Subsection II-A (line 131) and Subsection II-B (line 158) vs. Subsection III-A.2 (line 279) and Subsection III-C.1 (Eq. (22), line 340).
- **Note**: Lines 131 and 158 write the mediocre content index range as $\lfloor \alpha C_f \rfloor + 1 \le l \le N_s (C_f - \lfloor \alpha C_f \rfloor)$, whereas line 279 defines $N_a = N_s (C_f - \lfloor \alpha C_f \rfloor)$ as the *cardinality* of mediocre contents and Eq. (22) sums mediocre contents over $N_p + 1 \le l \le N_a + N_p$. Whenever $(N_s + 1)\lfloor \alpha C_f \rfloor \ge N_s C_f$ with $\lfloor \alpha C_f \rfloor < C_f$, the unshifted upper endpoint $N_a$ is at most $N_p$, making the index set empty despite $N_a > 0$.
- **Counterexample & repair (`Defs.lean`)**: `literalMediocreRange_discrepancy_example` proves that for $N_s = 7$, $C_f = 10$, and $\alpha = 9 / 10$, $N_p = 9$ and $N_a = 7 > 0$ while the unshifted interval $\{l \in \mathbb{N} \mid 10 \le l \le 7\}$ is empty. `mediocreTier` uses the shifted upper endpoint $N_p + N_a$ (capped at $N_c$) from Eq. (22), forming a pairwise disjoint three-tier partition of $\{1, \ldots, N_c\}$ (`popularTier_union_mediocreTier_union_nonPopularTier`).

### 2. Missing Disjoint-Category Constraint in Femtocell Binary Content Placement

- **Source location**: `Parastoo_IoT_vf.tex`, Subsection III-A.2 (Eq. (17), lines 268–277) and Algorithm 1 (lines 407–413).
- **Note**: Eq. (17) minimizes the separable objective $\sum_{l=1}^{N_c} w_l y_l + \sum_{l=1}^{N_c} w_l z_l$ over $y_l, z_l \in \{0, 1\}$ subject only to C1–C3 ($\sum (1 - y_l) \le N_p$ and $\sum (1 - z_l) \le N_a$), omitting a cross-tier coupling constraint $1 \le y_l + z_l$ (equivalently $(1 - y_l) + (1 - z_l) \le 1$) to prevent caching the same file simultaneously as a complete popular file ($y_l = 0$) and as a coded mediocre file ($z_l = 0$). Because C1–C3 decouple $y$ and $z$, whenever $N_p \ge 1$, $N_a \ge 1$, and weights $w_l$ are strictly positive and strictly decreasing, every global minimizer of C1–C3 places the top-ranked file $l = 1$ in both tiers ($y_1 = 0$ and $z_1 = 0$).
- **Counterexample & repair (`CachingOptimization.lean`)**: `fapPlacement_decoupled_overlap_at_one` and `fapPlacement_decoupled_overlap_zipf_example` ($N_c = 10, N_s = 7, C_f = 2, \alpha = 1/2, \gamma = 1/2$) prove that every global minimizer of `fapPlacementCost` over `IsFeasibleFapPlacement` satisfies $y_1 = 0 \land z_1 = 0$. `IsDisjointFapPlacement` adds $1 \le y_l + z_l$, and `fapPlacementCost_disjoint_optimal` proves that the contiguous two-tier indicators `(popularMissIndicator α C_f, mediocreMissIndicator N_s α C_f)` globally minimize `fapPlacementCost` among all disjoint feasible placements.

### 3. Inter-Cluster Hexagonal Reuse Shift Notation

- **Source location**: `Parastoo_IoT_vf.tex`, Subsection III-B (Eq. (19), lines 307–313), Fig. 2, and Algorithm 1 (line 415).
- **Note**: Eq. (19) writes $\bm{Z}^{(f_k)} = \bm{Z}^{(f_i)}$ if $k = w^2 + w z + z^2$. Read literally as a single fixed femtocell index $k$ independent of $i$, this would equate every $\bm{Z}^{(f_i)}$ in an inter-cluster to the same matrix $\bm{Z}^{(f_k)}$, which is incompatible with the row-orthogonality condition Eq. (18) whenever $N_b \ge 2$ and $N_a \ge 1$. As described in the prose immediately following Eq. (19) and illustrated in Fig. 2, $N = w^2 + w z + z^2$ is the cellular cluster reuse factor, whereas the co-content cell associated with cell $p$ is reached by moving $w$ cells along a hexagonal lattice direction and $z$ cells after a $60^\circ$ counter-clockwise rotation.
- **Counterexample & repair (`SpatialClustering.lean`)**: `not_isOrthogonalSegmentPlacement_of_const_index` (and `not_isOrthogonalSegmentPlacement_seven_const` at $N_b = N_s = 7$) proves that equating all $\bm{Z}^{(f_i)}$ to a constant index $k$ contradicts `IsOrthogonalSegmentPlacement`. `hexReuseFactor`, `hexReuseShift`, and `hexTiledPlacement7` formalize the 2D hexagonal lattice shift and $7$-cell $(w, z) = (2, 1)$ periodic tiling, proving `hexReuseFactor_two_one`, `hexTiledPlacement7_hexReuseShift`, `dotProduct_hexTiledPlacement7_eq_zero`, and `sum_hexTiledPlacement7_hexSevenCellCluster`.

### 4. Random-Walk Coded Success Probability Normalization, Initial Exponent, and Upper Limit

- **Source location**: `Parastoo_IoT_vf.tex`, Subsection III-C.2 (Eq. (28), lines 385–388).
- **Note**: Eq. (28) displays
  $$p_{cc}[n = N_s, t = T] = \sum_{l=1}^{N_p} p_l + \sum_{n=1}^{N_s} \frac{(N_s - 2)^{n - 2}}{(N_s - 1)^{n - 2}} \left(\sum_{l = N_p + 1}^{N_s (C_f - \lfloor \alpha C_f \rfloor)} p_l\right),$$
  which (i) omits the $1 / N_s$ per-contact averaging factor across the $N_s$ time slots, (ii) applies the $n_0 > 2$ closed form $((N_s - 2) / (N_s - 1))^{n - 2}$ from Eq. (27) at $n = 1$ (evaluating to $(N_s - 1)/(N_s - 2) > 1$ rather than $p_{ns}[1] = 1$ stated on line 362), and (iii) writes the upper summation limit $N_a = N_s(C_f - \lfloor \alpha C_f \rfloor)$ instead of $N_p + N_a$.
- **Counterexample & repair (`RandomWalkMobility.lean`)**: `one_lt_literalDisplayedRwCodedProb_example` proves that on the paper's standing Section IV parameter regime ($N_s = 7, C_f = 10, \alpha = 1/5 \in [0.2, 0.4], \gamma = 1/2 \in [0.5, 0.6], N_c = 100$), `literalDisplayedRwCodedProb` strictly exceeds $1$ (and exceeds `codedSimpleSuccessProb`). `repairedRwCodedSuccessProb` weights the mediocre-tier probability sum $\sum_{l = N_p + 1}^{N_p + N_a} p_l$ by the per-contact average $\bar{p}_{ns}(N_s) = \frac{1}{N_s}\sum_{n=1}^{N_s} p_{ns}[n]$ of the exact contact probabilities from Eqs. (25)–(27) (`randomWalkNewSegmentProb_one`, `randomWalkNewSegmentProb_eq_pow_div`), satisfying $0 \le p_{\mathrm{rw}}^{\mathrm{rep}} \le p_{cc} \le 1$ for every finite Zipf law (`repairedRwCodedSuccessProb_bounds_zipf`), alongside the exact collision-free full-download probability `allDistinctWalkProb_eq_factorial_div`.

### 5. Unsquared Euclidean Distance vs. Squared $K$-Means Centroid Update and Voronoi Tie-Breaking

- **Source location**: `Parastoo_IoT_vf.tex`, Subsection III-D (Eqs. (29)–(31), lines 446–463).
- **Note**: Eq. (29) minimizes the sum of *unsquared* Euclidean distances $\sum_{k=1}^{N_u} \sum_{j=1}^{N_g^k} \|\bm{l}_j(t) - \bm{l}_k(t)\|$ (the Fermat–Weber / geometric median objective), whereas Eq. (30) updates each UAV coordinate to the arithmetic mean $\bm{l}_k(t) = \frac{1}{N_g^k} \sum_{j=1}^{N_g^k} \bm{l}_j(t)$ (the unique minimizer of squared within-cluster sum of squares, WCSS) and invokes the $K$-means algorithm of Kanungo et al. In addition, Eq. (31) assigns ground users to Voronoi cells via strict inequality $\|\bm{l}_j(t), P_k\| < \|\bm{l}_j(t), P_r\|$ for all $r \neq k$, leaving equidistant ties unassigned.
- **Counterexample & repair (`SpatialClustering.lean`)**: `exists_unsquaredDist_lt_uavClusterCentroid` constructs three pairwise distinct, affinely independent (non-collinear) ground user positions in $\mathbb{R}^2$ for which updating $(0, 0)$ to the cluster mean Eq. (30) strictly *increases* the unsquared objective Eq. (29) while strictly *decreasing* squared WCSS. The formalization pairs Eq. (30) with the canonical squared-WCSS $K$-means objective (`clusterWCSS_uavClusterCentroid_le`, `clusterWCSS_eq_uavClusterCentroid_iff`), resolves equidistant Voronoi ties deterministically via `genVoronoiAssign` (agreeing with `IsStrictNearestCenter` on strict cells in `genVoronoiAssign_eq_of_isStrictNearestCenter`), proves simultaneous Voronoi optimality for both objectives (`voronoiCluster_le_both_objectives`), monotone Lloyd descent (`partitionWCSS_uavLloydStep_le`), unconditional finite-step convergence to an exact centroidal Voronoi tessellation (`exists_isGenCVTStopped_iterate_uav`), and the Cauchy–Schwarz bound linking unsquared and squared objectives (`uavUnsquaredDistObj_le_sqrt_card_mul_partitionWCSS`).

### 6. Notation and Modeling Conventions

- **Logarithm base and subscript conventions in Eqs. (12)–(13) and (15)–(16)** (`CachingOptimization.lean`): Bare $\log$ in Eqs. (12)–(13) and (16) is formalized using the natural logarithm `Real.log` (equivalent to base-2 up to the positive constant $\ln 2$); Eqs. (12)–(13) transcribe the printed $10^{\overline{\mathcal{L}}/10}$ factor verbatim; and the subscript $p_k^{(h)}, p_k^{(m)}$ in Eq. (15) is read as the femtocell cache hit and miss probabilities (`pHit` and `1 - pHit`).
- **RSSI path-loss sign convention in Remark 1, Eq. (20)** (`Defs.lean`): Remark 1 prints $\mathrm{RSSI}_p(\mathrm{dB}) = \mathrm{RSSI}(d_0) + 10 \eta \log_{10}(d / d_0) + X_\sigma$ with a `+` sign rather than `-`; `rssiDb` transcribes the printed expression verbatim and proves reference-distance evaluation (`rssiDb_self_dist`), fading monotonicity (`rssiDb_mono_fading`), and coverage symmetry (`inFapCoverage_comm`) without asserting distance decay.
- **Femtocell handover routing predicate in Section IV** (`PerformanceAnalysis.lean`): `TriggersFapHandover` models the routing-level condition that `ccufTransmissionMode` assigns a user to a terrestrial femtocell mode (ST, JT, or PT), yielding a sound sufficient condition for proving zero FAP handovers for outdoor High-Speed Users with normalized velocity ratio $\zeta = \upsilon / \upsilon_{\mathrm{th}} \ge 1$ (`not_triggersFapHandover_of_one_le_velocityRatio`).

## Source & Attribution

- **Title**: *Joint Transmission Scheme and Coded Content Placement in Cluster-centric UAV-aided Cellular Networks*
- **Author(s)**: Zohreh HajiAkhondi-Meybodi, Arash Mohammadi, Jamshid Abouei, Ming Hou, Konstantinos N. Plataniotis
- **Copyright**: Copyright © 2021 Zohreh HajiAkhondi-Meybodi, Arash Mohammadi, Jamshid Abouei, Ming Hou, Konstantinos N. Plataniotis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11787 (`Parastoo_IoT_vf.tex`, submitted 2021-01-27, updated 2021-07-15); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized inside `namespace Papers.arxiv_2101_11787` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Every analytical equation, clustering construction, binary placement optimization problem, random-walk success-probability derivation, and performance metric in Sections II–IV and Algorithm 1 of `arXiv:2101.11787` (`Parastoo_IoT_vf.tex`) is formalized and proved.
- Five displayed index, constraint, reuse-notation, normalization, and objective discrepancies in the preprint (together with minor notation conventions) are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.
- Numerical plots generated by MATLAB simulations in Section IV are represented by exact closed-form formulas, analytical monotonicity and low- versus high-skewness crossover theorems, and a joint intended-domain instantiation on the benchmark 7-cell hexagonal network (`ccuf_intended_domain_nonvacuity`).

## Module Map

- [`Papers/arxiv_2101_11787.lean`](Papers/arxiv_2101_11787/): root entry module re-exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2101_11787/Defs.lean): system time discretization ($T = N_s \delta_t$), finite Zipf content popularity law $p_l$ built on `TauCeti.Probability.finiteZipfMeasure`, three-tier content partition (popular, mediocre, non-popular), femtocell SINR and RSSI coverage predicates, and indoor/outdoor CoMP (ST, JT, PT) and UAV transmission mode selection.
- [`SpatialClustering.lean`](Papers/arxiv_2101_11787/SpatialClustering.lean): inter-cluster orthogonal segment placement matrices ($\bm{z}_l^{(f_i)} (\bm{z}_l^{(f_j)})^T = 0$), hexagonal cellular reuse lattices ($N = w^2 + w z + z^2$), $60^\circ$ counter-clockwise lattice rotation, periodic $7$-cell $(2, 1)$ segment tiling, and two-dimensional UAV intra-cluster deployment via $K$-means Lloyd alternating minimization.
- [`CachingOptimization.lean`](Papers/arxiv_2101_11787/CachingOptimization.lean): three-dimensional air-to-ground LoS/NLoS path loss, logistic elevation-angle LoS probability, server-to-UAV path loss, UAV and femtocell cache-hit/cache-miss delays, and binary integer linear placement optimality for UAVs and disjoint-tier femtocells.
- [`RandomWalkMobility.lean`](Papers/arxiv_2101_11787/RandomWalkMobility.lean): simple-movement uncoded and coded success probabilities ($p_{uc}, p_{cc}$), content growth factor $\varkappa$, finite non-backtracking random-walk trajectory ensemble and path-reversal derivation of $p_{ns}[n_0] = ((N_s - 2)/(N_s - 1))^{n_0 - 2}$, per-contact normalized random-walk success probability, low- versus high-skewness Zipf crossovers, and stationary Parallel Transmission segment coverage.
- [`PerformanceAnalysis.lean`](Papers/arxiv_2101_11787/PerformanceAnalysis.lean): inter-cluster cache diversity $\mathcal{CD}$, maximum non-redundant cache capacity ratio $\beta_{\max}$, UAV LoS/NLoS energy consumption $E_{u_k}^{(LoS/NLoS)}(t)$, normalized velocity ratio $\zeta = \upsilon / \upsilon_{\mathrm{th}}$ with femtocell handover elimination for High-Speed Users, and simultaneous intended-domain non-vacuity (`ccuf_intended_domain_nonvacuity`).
