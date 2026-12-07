# Weighted Mean Topological Dimension (`arXiv:2109.11786v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of Yunping Wang's *Weighted mean topological dimension* (`main.tex`, `arXiv:2109.11786v1`).

## Formalization Notes

The notes below record four statement discrepancies in Yunping Wang, *Weighted mean topological dimension* (`main.tex`, `arXiv:2109.11786v1`), together with their mathematical counterexamples, compiling Lean disproofs under standard Lean axioms, and amended statements.

---

### 1. Scale Comparison at $2\varepsilon$ (`main.tex`, line 286)

- **Source location**: `main.tex` (`arXiv:2109.11786v1`), Section `\ref{3}`, line 286:
  $$r^{\mathbf{a}}(X_1, \epsilon) \ge S^{\mathbf{a}}(X_1, 2\epsilon) \ge r^{\mathbf{a}}(X_1, 2\epsilon).$$
- **Mathematical note and counterexample**: Open covers contributing to $S^{\mathbf{a}}(X_1, 2\epsilon)$ require $\mathrm{mesh}(\alpha, d_n^{\mathbf{a}}) < 2\epsilon$, whereas points in an $(\mathbf{a}, n, \epsilon)$-spanning set satisfy $d_n^{\mathbf{a}}(x, y) \le \epsilon$, so open balls of radius $r > \epsilon$ can have diameter $\ge 2\epsilon$ (and closed balls need not be open). Consider the two-level compact metric shift tower $X_0 = \mathbb{Z} \to \mathrm{Fin}\,3$ over $X_1 = \mathrm{Unit}$ with $\mathbf{a} = (1, 1)$, $\varepsilon = 1/2$, and metric on $\mathrm{Fin}\,3$ given by $d(0, 2) = 1$ and $d(0, 1) = d(2, 1) = 1/2$ (extended dyadically to $\mathbb{Z} \to \mathrm{Fin}\,3$ with tail factor $1/8$). The constant sequence $y_0 \equiv 1$ spans $X_0$ at radius $1/2$ for every $n$, giving $r^{\mathbf{a}}(X_0, 1/2) = 0$, whereas the $2^n$ sequences in $\{0, 2\}^n$ have pairwise $d_n^{\mathbf{a}}$-distances equal to $1$, forcing every open cover of mesh strictly less than $2 \cdot (1/2) = 1$ to have cardinality at least $2^n$ and hence $S^{\mathbf{a}}(X_0, 1) \ge \log 2 > 0$.
- **Lean 4 counterexample and formalization**:
  `Papers.arxiv_2109_11786.not_weightedMeshRate_two_mul_le_weightedSpanRate` (`Papers/arxiv_2109_11786/ScaleCounterexamples.lean:241`).
- **Amended Lean theorems**:
  Covering $X_0$ by open weighted Bowen balls of radius $\frac{4}{3}\varepsilon$ (extended diameter $\le \frac{8}{3}\varepsilon < 3\varepsilon$) gives
  - `Papers.arxiv_2109_11786.weightedMeshMincard_three_mul_le_weightedSpanMincard` (`Papers/arxiv_2109_11786/WeightedMetricMeanDim.lean:262`),
  - `Papers.arxiv_2109_11786.weightedMeshRate_three_mul_le_weightedSpanRate` (`Papers/arxiv_2109_11786/WeightedMetricMeanDim.lean:337`),
  which combine with `Papers.arxiv_2109_11786.weightedSpanRate_le_weightedMeshRate` to establish the exact spanning-rate equivalence `Papers.arxiv_2109_11786.weightedMetricMeanDim_eq_liminf_span` (`Papers/arxiv_2109_11786/WeightedMetricMeanDim.lean:455`).

---

### 2. Preliminary Cover-Order Shift and Separation Hypotheses (`main.tex`, lines 132, 140, 142, 159, 166, 169)

- **Source locations**: `main.tex` (`arXiv:2109.11786v1`), Section `\ref{2}` (Preliminaries):
  - **Lines 132 & 140** (Definitions of $\mathrm{ord}(\alpha)$, $D(\alpha)$, $\dim(X)$): writes $\mathrm{ord}(\alpha) = \max_{x \in X} \sum_{U \in \alpha} 1_U(x)$ and $\dim(X) = \sup_\alpha D(\alpha)$ without subtracting $1$ (and omits "open" in line 142). Without the $-1$ shift, even on a compact metric singleton space `Unit` one obtains `1` instead of Lebesgue covering dimension `0`, conflicting with $\dim K = k$ in Proposition `\ref{2.4}` (line 171) and $(D + \epsilon)N + 1$ in line 436.
  - **Lines 158–172** (Propositions `\ref{ad}`, `\ref{b}`, `\ref{2.4}`): although Section `\ref{2}` opens with compact metric $X$ in line 128 (where normality and Hausdorffness hold automatically), lines 138–172 state Propositions `\ref{ad}`, `\ref{b}`, and `\ref{2.4}` over general topological spaces $X, Y, K$ without recording normality (`[NormalSpace X]`) in Proposition `\ref{ad}`, Hausdorffness (`[T2Space Y]`) in Proposition `\ref{b}`, or normality/Hausdorffness (`[NormalSpace X]`, `[T2Space K]`) in Proposition `\ref{2.4}`.
- **Counterexamples**:
  - *Unshifted cover order on `Unit`*: the unique cover `{\mathrm{Set.univ}}` of `Unit` has unshifted multiplicity `1`, whereas `coveringDim Unit = 0`.
  - *Separation sharpness on general topological spaces*: on `ZeroPointNat` (non-normal $T_1$), two binary open covers with $D \le 1$ have join with $D \ge 3 > 1 + 1$; on compact Hausdorff $X = \mathbb{N} \to \mathrm{Bool}$ mapping continuously via $\mathrm{id}$ to cofinite $Y = (\mathbb{N} \to \mathrm{Bool}, \text{cofinite})$, singleton fibers refine a binary clopen cover yet $\mathrm{id}$ is not cover-compatible; and adjoining a focal point $\infty$ to $[0, 1]^2$ gives compact non-Hausdorff $K$ with $\dim K = 0$ compatible with a cover of $[0, 1]^2$ having $D(\mathcal{U}) = 2$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2109_11786.not_coverDim_singleton_eq_coveringDim_punit` (`Papers/arxiv_2109_11786/ScaleCounterexamples.lean:386`),
  - `Topology.not_coverMinOrder_finsetCoverInter_le_zeroPointNat` (`PaperLib/Topology/Dimension/CoverAlgebra.lean:1008`),
  - `Topology.not_isCoverCompatible_cofinite_of_not_t2Space` (`PaperLib/Topology/Dimension/CoverAlgebra.lean:482`),
  - `Topology.not_coverMinOrder_le_of_isCoverCompatible_nonHausdorff` (`PaperLib/Topology/Dimension/CoverAlgebra.lean:787`).
- **Amended Lean theorems**:
  - `Topology.coverMinOrder` (`PaperLib/Topology/Dimension/CoverAlgebra.lean:245`) with `Topology.coverMinOrder_add_one_eq_coverDim` (`CoverAlgebra.lean:251`) and `Topology.coveringDim_eq_iSup_coverMinOrder` (`CoverAlgebra.lean:315`).
  - `Topology.coverMinOrder_finsetCoverInter_le` (`CoverAlgebra.lean:936`, `[NormalSpace X]`), `Topology.IsCoverCompatible.of_fiber_preimage` (`CoverAlgebra.lean:452`, `[CompactSpace X] [T2Space Y]`), `Topology.coverMinOrder_le_of_isCoverCompatible` (`CoverAlgebra.lean:578`, `[CompactSpace X] [T2Space K]`), and `Topology.coverMinOrder_le_iff_exists_isCoverCompatible` (`CoverAlgebra.lean:736`).

---

### 3. Level-Wise Lipschitz Weights, Volume Threshold, and Continuity in Theorem `\ref{thm1}` (`main.tex`, lines 313–360, 381–428)

- **Source locations**: `main.tex` (`arXiv:2109.11786v1`), Section `\ref{3}` (Proof of Theorem `\ref{thm1}`):
  - **Lines 313–338 & 358–360**: refines $\tau_{i-1}^{-1}\alpha_i$ into binary open covers on $X_1$, defines $w_{i, j} : X_1 \to [0, 1]$ using $d_1$, and evaluates $F(N, x)$ at $w_{i, j}(T_1^\ell x)$ for $0 \le \ell < \lceil (a_1 + \dots + a_i) N \rceil$, claiming $\|F(N, x) - F(N, y)\|_\infty \le C_L \delta$ on $B_N^{\mathbf{a}}(x, \delta)$.
  - **Lines 350 & 375–377** (Claim `\ref{1.5.13}`): writes $(2 C_L)^{2D}$ in place of $(2 C_L)^{D + \epsilon}$ in the selection threshold for $\delta$.
  - **Lines 381–409** (Claim `\ref{1.5.4}`): omits continuity of $\pi$ (`Continuous π`), omits $\tau_{i-1}^{-1}$ in $W_{m_i, n_i}$, and writes $1 \le n_i < r_i$ instead of $1 \le n_i \le r_i$; lines 421–428 also omit the case where the ambient cube dimension is already at most $\lfloor (D + \epsilon) N \rfloor + 1$.
- **Counterexamples**:
  - *Ambient $X_1$-Lipschitz weights*: on $X_0 = [0, 1]^{\mathbb{Z}}$ over $X_1 = \mathrm{Unit}$ with $\mathbf{a} = (1, 2)$, one has $\mathrm{mdim}_M^{\mathbf{a}}(X_0, d) = 1$, yet the $1$-Lipschitz map $w(x) = x_0$ on $X_0$ evaluated along $w(T_0^j x) = x_j$ for $0 \le j < 3N$ surjects onto $(0, 1)^{3N}$, giving a counterexample to Claim `\ref{1.5.13}` at $|S| = 3N \ge (1 + 1/2)N$. Because $B_N^{\mathbf{a}}(x, \delta)$ only controls $d_i(T_i^j \tau_{i-1} x, T_i^j \tau_{i-1} y)$ for $0 \le j < \lceil (a_1 + \dots + a_i) N \rceil$, the coordinate weights at level $i$ must be defined and Lipschitz on $(X_i, d_i)$ and evaluated at $T_i^j \tau_{i-1} x = \tau_{i-1}(T_0^j x)$.
  - *Volume threshold $(2 C_L)^{2D}$ at $D = 0$*: on the compact metric tower $X_0 = X_1 = [0, 1]$ with identity dynamics and $\mathbf{a} = (1, 1)$, one has $D = \mathrm{mdim}_M^{\mathbf{a}} = 0$ and $S^{\mathbf{a}}(X_0, 1/4) = 0$; at $R_{\mathrm{sum}} = 1$, $C_L = 2$, and $\epsilon = 2$, $\delta = 1/4 < 1/2 = (2^1 (4)^0)^{-2/2}$ satisfies both selection conditions of lines 350–351, yet $2^N (1/4)^{-N} (4 \cdot 1/4)^{2N} = 8^N \ge 1$ for every $N \ge 1$.
  - *Continuity of $\pi$ in Claim `\ref{1.5.4}`*: for $F : [0, 1] \to [0, 1]^1$, $F(x) = (x)$ (compatible with $\{[0, 1), (0, 1]\}$), setting $\rho(\xi) = \xi$ when $\xi_0 \in \{0, 1\}$ and $\rho(\xi) = (1/2)$ otherwise preserves $\{0, 1\}$ coordinates while making $\rho \circ F$ discontinuous and hence not cover-compatible.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2109_11786.not_claim_1_5_13_of_ambient_weights` (`Papers/arxiv_2109_11786/ClaimCounterexamples.lean:232`),
  - `Papers.arxiv_2109_11786.not_claim_1_5_13_volume_bound_of_two_mul_D` (`Papers/arxiv_2109_11786/ClaimCounterexamples.lean:367`),
  - `Papers.arxiv_2109_11786.not_claim_1_5_4_without_continuity` (`Papers/arxiv_2109_11786/ClaimCounterexamples.lean:296`).
- **Amended Lean theorems**:
  - `Papers.arxiv_2109_11786.weightedCubeMap` (`Papers/arxiv_2109_11786/WeightedCubeMap.lean:197`), `Papers.arxiv_2109_11786.dist_weightedCubeMap_le_of_mem_weightedBowenBall` (`WeightedCubeMap.lean:323`), and `Papers.arxiv_2109_11786.eventually_exists_avoiding_point_weightedCubeMap` (`WeightedCubeMap.lean:501`),
  - `Papers.arxiv_2109_11786.isCoverCompatible_comp_weightedCubeMap` (`WeightedCubeMap.lean:613`), and
  - `Papers.arxiv_2109_11786.weightedMeanDim_le_weightedMetricMeanDim` (`Papers/arxiv_2109_11786/MetricUpperBound.lean:675`), establishing Theorem `\ref{thm1}` in full generality.

---

### 4. Section 5 Shift Example Value Is $3$ Rather Than $4$ (`main.tex`, lines 495–507)

- **Source location**: `main.tex` (`arXiv:2109.11786v1`), Section `\ref{5}` (Example, lines 488–508):
  - **Line 507**: states $\mathrm{mdim}_M^{(1,1)}(X_1, d) = 4$ for $X_1 = ([0, 1]^2)^{\mathbb{Z}}$ over $X_2 = [0, 1]^{\mathbb{Z}}$ with two-sided shifts $T_1, T_2$, first-coordinate projection $\tau_1((x_m^1, x_m^2)_m) = (x_m^1)_m$, and $\mathbf{a} = (1, 1)$.
  - **Lines 499–505**: constrains both coordinates $(x_m^1, x_m^2)$ up to $2n + l$ in the upper bound (obtaining exponent $4n + 4l + 2$ instead of $3n + 4l$) and asserts in the lower bound that distinct points supported on $0 \le m < 2n$ with coordinates in $\{0, \epsilon, \dots, \lfloor 1/\epsilon \rfloor \epsilon\}^2$ satisfy $d_n^{\mathbf{a}}(x, y) \ge \epsilon$ (line 495 also prints $|n| \le l$ for the tail $|n| > l$).
- **Mathematical note and counterexample**: For $\mathbf{a} = (1, 1)$, the base shift $T_1$ acts up to time $0 \le j < \lceil a_1 n \rceil = n$ (constraining both $x_m^1$ and $x_m^2$ on $0 \le m < n$, giving $2n$ coordinates), while the factor shift $T_2$ acts up to time $0 \le j < \lceil (a_1 + a_2) n \rceil = 2n$ on $\tau_1(x) = (x_m^1)_m$ (constraining only $x_m^1$ on $n \le m < 2n$, giving $n$ additional coordinates). Thus $d_n^{(1,1)}$ resolves $3n$ unit-interval degrees of freedom rather than $4n$, so $\mathrm{mdim}_M^{(1,1)}(X_1, d) = 3 \ne 4$. In particular, at $n = 1$ and $\varepsilon = 1/4$, the two sequences differing only at $m = 1$ in the second coordinate by $1/4$ (and equal to $0$ elsewhere) lie in the stated grid on $0 \le m < 2$ yet satisfy $d_1^{(1,1)}(x, y) = 2^{-1} \cdot \frac{1}{4} = \frac{1}{8} < \frac{1}{4}$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2109_11786.weightedMetricMeanDim_shiftExample_ne_four` (`Papers/arxiv_2109_11786/ShiftExample.lean:598`),
  - `Papers.arxiv_2109_11786.not_shiftExample_lowerBound_dist_ge` (`Papers/arxiv_2109_11786/ShiftExample.lean:606`).
- **Amended Lean theorem**:
  - `Papers.arxiv_2109_11786.weightedMetricMeanDim_shiftExample_eq_three` (`Papers/arxiv_2109_11786/ShiftExample.lean:591`).

## Source & Attribution

- **Title**: *Weighted mean topological dimension*
- **Author(s)**: Yunping Wang
- **Copyright**: Copyright © 2021 Yunping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11786 (`arXiv:2109.11786v1`); DOI: https://doi.org/10.1016/j.jmaa.2020.124524; *Journal of Mathematical Analysis and Applications* 494 (2021), 124524.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Full paper coverage**: All definitions, propositions, claims, theorems, corollaries, and the worked Section 5 shift example in `main.tex` (`arXiv:2109.11786v1`) are formalized inside `namespace Papers.arxiv_2109_11786` on top of reusable topological dimension and topological dynamics infrastructure in `PaperLib`. Four statement discrepancies in the source text are documented with genuine-carrier counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

### Shared `PaperLib` Prerequisites

- [`PaperLib/Topology/Dimension/CoverAlgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Dimension/CoverAlgebra.lean): finite cover joins (`Topology.finsetCoverInter`, `Topology.finsetCoverInterFin`), cover preimages (`Topology.finsetCoverPreimage`), reduced cover order (`Topology.coverMinOrder`), cover compatibility (`Topology.IsCoverCompatible`), compact-Hausdorff fiber criterion (`Topology.IsCoverCompatible.of_fiber_preimage`), nerve realization into compact metric simplex skeletons (`Topology.coverMinOrder_le_iff_exists_isCoverCompatible`), join subadditivity on normal spaces (`Topology.coverMinOrder_finsetCoverInter_le`), binary open-cover refinement (`Topology.exists_binary_open_cover_refinement`), Lipschitz binary coordinate weights (`Topology.binaryCoverWeight`), and non-Hausdorff/non-normal sharpness counterexamples.
- [`PaperLib/Dynamics/Topological/SmallBoundary.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Topological/SmallBoundary.lean): orbit visitation sums (`Dynamics.orbitCapSum`), Fekete orbit capacity (`Dynamics.orbitCap`), small sets (`Dynamics.IsSmallSet`), the small boundary property (`Dynamics.HasSmallBoundaryProperty`), zero-dimensionality sufficiency, positive/negative witnesses on `Bool` and `[0, 1]`, and the Lindenstrauss–Weiss small-boundary partition of unity (`Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity`, `Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity_iterate_bound`).

### Paper Modules (`Papers/arxiv_2109_11786/`)

- [`Papers/arxiv_2109_11786.lean`](Papers/arxiv_2109_11786/): umbrella module re-exporting all submodules.
- [`Papers/arxiv_2109_11786/WeightedBowenMetric.lean`](Papers/arxiv_2109_11786/WeightedBowenMetric.lean): composed tower projections, weighted time horizons, weighted Bowen distance, open Bowen balls, and metric-space topology compatibility.
- [`Papers/arxiv_2109_11786/WeightedEntropy.lean`](Papers/arxiv_2109_11786/WeightedEntropy.lean): pushforward invariance and ergodicity along factor towers, weighted Kolmogorov–Sinai measure-theoretic entropy, spanning and separated cardinalities, scale rates, and weighted topological entropy.
- [`Papers/arxiv_2109_11786/WeightedMeanDim.lean`](Papers/arxiv_2109_11786/WeightedMeanDim.lean): classical and weighted mean topological dimension and Fekete convergence of classical dynamical cover order.
- [`Papers/arxiv_2109_11786/IterateScaling.lean`](Papers/arxiv_2109_11786/IterateScaling.lean): classical coincidence at `(1, 0, ..., 0)`, iterate scaling, and finite-covering-dimension vanishing.
- [`Papers/arxiv_2109_11786/WeightedMetricMeanDim.lean`](Papers/arxiv_2109_11786/WeightedMetricMeanDim.lean): weighted cover mesh, weighted metric mean dimension, repaired `3ε` scale inequalities, spanning/separated characterizations, and finite-entropy vanishing of weighted metric mean dimension.
- [`Papers/arxiv_2109_11786/WeightedCubeMap.lean`](Papers/arxiv_2109_11786/WeightedCubeMap.lean): Lebesgue-volume avoiding-point lemma, level-wise weighted cube map, Lipschitz control on weighted Bowen balls, and fiber-preimage cover compatibility.
- [`Papers/arxiv_2109_11786/MetricUpperBound.lean`](Papers/arxiv_2109_11786/MetricUpperBound.lean): cubical skeletons, iterated radial retraction, Theorem `\ref{thm1}` (`weightedMeanDim ≤ weightedMetricMeanDim`), and finite-entropy vanishing of weighted mean dimension.
- [`Papers/arxiv_2109_11786/SmallBoundaryVanishing.lean`](Papers/arxiv_2109_11786/SmallBoundaryVanishing.lean): affine coordinate grid subspaces, orbit-wise small-boundary realization, Theorem `\ref{thm3}` (SBP implies `weightedMeanDim = 0`), classical Lindenstrauss–Weiss specialization, and the Cantor-shift intended-domain witness.
- [`Papers/arxiv_2109_11786/ShiftExample.lean`](Papers/arxiv_2109_11786/ShiftExample.lean): worked Section 5 shift tower with exact `weightedMetricMeanDim = 3`, grid-separation counterexample, and the infinite-dimensional shift intended-domain witness.
- [`Papers/arxiv_2109_11786/ScaleCounterexamples.lean`](Papers/arxiv_2109_11786/ScaleCounterexamples.lean): genuine-carrier counterexamples for the `2ε` scale inequality and the unshifted preliminary cover-dimension convention.
- [`Papers/arxiv_2109_11786/ClaimCounterexamples.lean`](Papers/arxiv_2109_11786/ClaimCounterexamples.lean): genuine-carrier counterexamples for ambient `X 0`-Lipschitz weights, missing continuity in Claim `\ref{1.5.4}`, and the `(2 C_L)^{2D}` volume exponent at `D = 0`.

## Source Correspondence

All declarations in `Papers/arxiv_2109_11786/` live in `namespace Papers.arxiv_2109_11786`.

| Source item (`main.tex`, `arXiv:2109.11786v1`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Tower & factor maps $\tau_i$ (lines 70–77) | `towerProj`, `continuous_towerProj`, `semiconj_towerProj`, `towerProj_iterate` | Faithful |
| Invariant/ergodic measures & $h_\mu^{\mathbf{a}}(T_1)$ (lines 78–82) | `measurePreserving_towerProj_map`, `ergodic_towerProj_map`, `weightedMeasureEntropy`, `weightedMeasureEntropy_iterate` | Faithful |
| Def `` & $d_n^{\mathbf{a}}$ (lines 83–95) | `weightedBowenBall`, `weightedBowenDist`, `weightedBowenMetricSpaceWithTopology` | Faithful |
| Def `` spanning & separated sets, $h^{\mathbf{a}}$ (lines 96–106, 275–283) | `IsWeightedSpanning`, `weightedSpanMincard`, `IsWeightedSeparated`, `weightedSepMaxcard`, `weightedTopEntropy`, `weightedTopEntropy_eq_sSup_sep` | Faithful |
| Theorem `` (lines 115–119, 302–440) | `weightedMeanDim_le_weightedMetricMeanDim`, `weightedMeanDim_eq_zero_of_weightedTopEntropy_lt_top` | Faithful (proof steps repaired in Note 3) |
| Theorem `` (lines 122–124, 460–485) | `weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty`, `topMeanDim_eq_zero_of_hasSmallBoundaryProperty` | Generalizes (`[T2Space (X 0)]`) |
| Sec `\ref{2}` `ord`/`D`/`dim` (lines 129–143) | `Topology.coverMinOrder`, `Topology.coveringDim_eq_iSup_coverMinOrder` | Note 2 repaired |
| Def `` classical `mdim` (lines 144–148) | `dynCoverJoin`, `topCoverMeanDim`, `topCoverMeanDim_eq_ofReal_lim`, `topMeanDim` | Faithful |
| Def & Prop pullback $D(f^{-1}\beta) \le D(\beta)$ (lines 149–157) | `Topology.IsCoverCompatible`, `Topology.coverMinOrder_finsetCoverPreimage_le` | Faithful |
| Prop `` join subadditivity (lines 158–163) | `Topology.coverMinOrder_finsetCoverInter_le`, `Topology.coverMinOrder_finsetCoverInterFin_le` | Note 2 repaired (`[NormalSpace X]`) |
| Prop `` fiber criterion (lines 165–167) | `Topology.IsCoverCompatible.of_fiber_preimage` | Note 2 repaired (`[T2Space Y]`) |
| Prop `` nerve characterization (lines 168–172) | `Topology.coverMinOrder_le_of_isCoverCompatible`, `Topology.coverMinOrder_le_iff_exists_isCoverCompatible` | Note 2 repaired |
| Def `` & Remark (lines 178–188) | `weightedDynCover`, `weightedCoverMeanDim`, `weightedMeanDim`, `weightedMeanDim_eq_topMeanDim_of_weight_first` | Faithful |
| Prop iterate scaling (lines 190–237) | `weightedMeanDim_iterate` | Generalizes |
| Prop finite covering dim vanishing (lines 239–255) | `weightedMeanDim_eq_zero_of_hasFiniteCoveringDim` | Generalizes |
| Def `` & $S^{\mathbf{a}}$ (lines 257–274) | `weightedCoverMesh`, `weightedMeshMincard`, `weightedMeshRate`, `weightedMetricMeanDim` | Faithful |
| Scale inequalities & equivalence (lines 284–291) | `weightedSpanRate_le_weightedMeshRate`, `weightedMeshRate_three_mul_le_weightedSpanRate`, `weightedMetricMeanDim_eq_liminf_span`, `weightedMetricMeanDim_eq_liminf_sep` | Note 1 repaired (`3ε`) |
| Prop & Cor finite entropy vanishing (lines 292–297) | `weightedTopEntropy_eq_top_of_weightedMetricMeanDim_ne_zero`, `weightedMetricMeanDim_eq_zero_of_weightedTopEntropy_lt_top` | Faithful |
| Defs `ocap`, small sets, SBP & Prop `` (lines 444–458) | `Dynamics.orbitCap`, `Dynamics.IsSmallSet`, `Dynamics.HasSmallBoundaryProperty`, `Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity` | Faithful |
| Sec `\ref{5}` shift example (lines 488–508) | `ShiftExampleSpace`, `weightedMetricMeanDim_shiftExample_eq_three`, `weightedMetricMeanDim_shiftExample_ne_four` | Note 4 repaired (`= 3`, not `4`) |

## Intended-Domain Non-Vacuity

- `Papers.arxiv_2109_11786.exists_thm1_intended_domain_witness` ([`ShiftExample.lean`](Papers/arxiv_2109_11786/ShiftExample.lean)): instantiates Theorem `\ref{thm1}` (`weightedMeanDim_le_weightedMetricMeanDim`) on the infinite-dimensional two-level shift tower $([0, 1]^2)^{\mathbb{Z}} \to [0, 1]^{\mathbb{Z}}$ (`Surjective`, non-`Injective`, `¬ HasFiniteCoveringDim (X 0)`, `weightedMetricMeanDim = 3`, `weightedMeanDim ≤ 3`).
- `Papers.arxiv_2109_11786.exists_thm3_intended_domain_witness` ([`SmallBoundaryVanishing.lean`](Papers/arxiv_2109_11786/SmallBoundaryVanishing.lean)): instantiates Theorem `\ref{thm3}` (`weightedMeanDim_eq_zero_of_hasSmallBoundaryProperty`) on the uncountable zero-dimensional Cantor shift tower `ℤ → Bool × Bool` over `ℤ → Bool` (`Surjective`, non-`Injective`, `HasCoveringDimLE (X 0) 0`, `HasSmallBoundaryProperty (T 0)`, `weightedMeanDim = 0`).
