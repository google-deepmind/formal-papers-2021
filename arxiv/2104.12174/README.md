# Demystification of Few-shot and One-shot Learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2104.12174v2` (*Demystification of Few-shot and One-shot Learning*, Ivan Y. Tyukin, Alexander N. Gorban, Muhammad H. Alkhudaydi, and Qinghua Zhou).

## Formalization Notes

The notes below record three repairable statement discrepancies in Section III.B of `arXiv:2104.12174v2` (*Demystification of Few-shot and One-shot Learning*, Tyukin–Gorban–Alkhudaydi–Zhou), together with explicit counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [Counterexamples.lean](Papers/arxiv_2104_12174/Counterexamples.lean) and the sharp amended statements formalized across the paper's modules.

---

### 1. Spherical-Cap Volume Scaling in Lemma 1 for Radius $v > 1$

- **Source Location**: `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`), Section III.B, Lemma 1 (Eq. (8), Eq. (10)–(11), lines 319–338) and Eq. (13) (line 368) in its proof; propagated via $R_\delta$ and $R_{\varepsilon, \delta}$ to Lemma 2 (Eq. (19)–(20), lines 464–496) and Theorem 2 (Eq. (22), lines 512–542).
- **Description of the Discrepancy**:
  In the proof of Lemma 1, for $\tilde{\mathbf{x}}_i = \mathbf{x}_i - \mathbf{c} \in \mathbb{B}_n(v, \mathbf{0})$ and $\delta \in (0, 1)$, the proof defines the spherical cap of $\mathbb{B}_n(v, \mathbf{c})$ at absolute cutoff height $\delta$:
  $$\mathcal{C}_n(\mathbf{z}, \mathbf{c}, v, \delta) = \left\{\mathbf{x} \in \mathbb{B}_n(v, \mathbf{c}) \;\middle|\; \left(\frac{\mathbf{z}}{\|\mathbf{z}\|}, \mathbf{x} - \mathbf{c}\right) > \delta\right\},$$
  and writes in Eq. (13) (line 368):
  $$2 V_n\big(\mathcal{C}_n(\tilde{\mathbf{x}}_1, \mathbf{c}, v, \delta)\big) \le V_n(\mathbb{B}_n) \left[v (1 - \delta^2)^{1/2}\right]^n.$$
  Geometrically, a hyperplane at distance $\delta$ from the center $\mathbf{c}$ of a ball of radius $v$ intersects the ball in a disk of radius $(v^2 - \delta^2)^{1/2}$ (whereas $v (1 - \delta^2)^{1/2} = (v^2 - (\delta v)^2)^{1/2}$ corresponds to scaled cutoff distance $\delta v$). Thus the sharp half-ball inclusion gives
  $$2 V_n\big(\mathcal{C}_n(\mathbf{z}, \mathbf{c}, v, \delta)\big) \le V_n(\mathbb{B}_n) \left[(v^2 - \delta^2)^{1/2}\right]^n.$$
  - When $0 < v \le 1$, $(v^2 - \delta^2)^{1/2} \le v (1 - \delta^2)^{1/2}$, so Eq. (13) and all statements of Lemma 1, Lemma 2, and Theorem 2 hold verbatim.
  - When $v > 1$, $v (1 - \delta^2)^{1/2} < (v^2 - \delta^2)^{1/2}$ for $\delta \in (0, 1)$, and the unscaled lower bounds in Lemma 1 and Lemma 2 can fail even when $\rho v (1 - \delta^2)^{1/2} < 1$, $\rho v (1 - \varepsilon) < 1$, and $1 - R_{\varepsilon, \delta} > 0$.
- **Counterexamples in Lean 4** (`Papers/arxiv_2104_12174/Counterexamples.lean`):
  1. `Papers.arxiv_2104_12174.exists_counterexample_orthogonality_gt_one`: on `EuclideanSpace ℝ (Fin 1)` ($n = 1$, $k = 2$, $c = 0$, $v = 25 > 1$, $C_{\mathrm{new}} = 1$, $\rho = 1/25$, $\delta = 4/5$, $P = \mathrm{TauCeti.Probability.uniformBallMeasure}\ 0\ 25$), $\rho v (1 - \delta^2)^{1/2} = 3/5 < 1$, yet $P^{\otimes 2}(A_1) \le 9/25 < 2/5 = 1 - R_\delta$.
  2. `Papers.arxiv_2104_12174.exists_counterexample_orthogonality_joint_gt_one`: extends the same construction with $\varepsilon = 999/1000 \in (0, 1)$ ($\rho v (1 - \varepsilon) = 1/1000 < 1$), giving $P^{\otimes 2}(A_1 \cap A_2) \le 9/25 < 199/500 = 1 - R_{\varepsilon, \delta}$.
  3. `Papers.arxiv_2104_12174.exists_counterexample_centering_gt_one`: on `EuclideanSpace ℝ (Fin 1)` ($n = 1$, $k = 3$, $c = 0$, $v = 100$, $C_{\mathrm{new}} = 1$, $\rho = 1/15$, $\delta = 9999/10001$, $\varepsilon = 999/1000$, $P = \mathrm{TauCeti.Probability.uniformBallMeasure}\ (85 e_0)\ 15$), all non-degeneracy bounds hold ($\rho v (1 - \delta^2)^{1/2} < 1$, $\rho v (1 - \varepsilon) < 1$, $1 - R_\delta \ge 1 - R_{\varepsilon, \delta} > 0$), yet both Lemma 2 events $L(3, \delta, \varepsilon) \le \|\bar{x} - c\|^2 \le U(3, \delta)$ and $\|\bar{x} - c\|^2 \le U(3, \delta)$ have probability $0$.
- **Amended Statements Formalized in Lean 4**:
  All three sound regimes are formalized across [SphericalCap.lean](Papers/arxiv_2104_12174/SphericalCap.lean), [PairwiseOrthogonality.lean](Papers/arxiv_2104_12174/PairwiseOrthogonality.lean), [QuasiOrthogonality.lean](Papers/arxiv_2104_12174/QuasiOrthogonality.lean), [CentroidConcentration.lean](Papers/arxiv_2104_12174/CentroidConcentration.lean), [FewShotGeneralization.lean](Papers/arxiv_2104_12174/FewShotGeneralization.lean), and [JointGeneralization.lean](Papers/arxiv_2104_12174/JointGeneralization.lean):
  1. **Original formulas for $0 < v \le 1$**: `*_of_le_one` (`measureReal_quasiOrthogonalEvent_ge_of_le_one`, `measureReal_centroid_upper_ge_of_le_one`, `measureReal_learning_from_few_examples_sample_ge_of_le_one`, `measureReal_learning_from_few_examples_joint_ge_of_le_one`, and `iIndepFun` variants).
  2. **Arbitrary $v > 0$ with $(v^2 - \delta^2)^{1/2}$**: `*_general` (`two_mul_measureReal_openBallSphericalCap_le`, `measureReal_quasiOrthogonalEvent_ge_general`, `measureReal_centroid_upper_ge_general`, `learning_from_few_examples_general`, `measureReal_learning_from_few_examples_joint_ge_general`, and `iIndepFun` variants).
  3. **Arbitrary $v > 0$ with homogeneously scaled inner product $|\langle x_i - c, x_j - c \rangle| \le \delta v^2$**: `two_mul_measureReal_openBallSphericalCap_mul_le`, `measureReal_quasiOrthogonalScaledEvent_ge`, `measureReal_quasiOrthogonalScaled_and_annulus_ge`, `measureReal_centroidScaled_twoSided_ge`, `measureReal_centroidScaled_upper_ge`, and `iIndepFun` variants.

---

### 2. Sample-Centering Condition in the Realization-Level Reading of Theorem 2

- **Source Location**: `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`), Section III.B, Theorem 2 (lines 512–542) and its proof (lines 543–570).
- **Description of the Discrepancy**:
  Theorem 2 is phrased for a fixed sample $\mathcal{U}_{\mathrm{new}} = \{\mathbf{u}_1, \dots, \mathbf{u}_k\}$ and empirical mean $\bar{\mathbf{x}}$ satisfying $\Delta = \|\bar{\mathbf{x}}\| - U(k, \delta)^{1/2} > 0$, concluding that the single-sample classifier $g^\ast$ solves Problem 2 with parameters $(p_n, p_e)$ in Eq. (22). The proof (lines 543–549) invokes Lemma 2 to place the true center $\mathbf{c}$ within $U(k, \delta)^{1/2}$ of $\bar{\mathbf{x}}$ with sample probability at least $1 - R_\delta$, and then conditions on that centering event. Without explicitly either (a) adding the centering hypothesis $\|\bar{\mathbf{x}} - \mathbf{c}\|^2 \le U(k, \delta)$ to a fixed-realization theorem, or (b) stating the guarantee over the random i.i.d. sample draw $P_{\mathrm{new}}^{\otimes k}$ (or the joint law $P_{\mathrm{new}}^{\otimes k} \otimes P_{\mathrm{new}}$ under uniform center separation), an arbitrary deterministic realization $\mathbf{x}_1, \dots, \mathbf{x}_k \in \mathbb{B}_n(v, \mathbf{c})$ with $\Delta > 0$ need not have $\bar{\mathbf{x}}$ aligned near $\mathbf{c}$.
- **Counterexample in Lean 4** (`Papers/arxiv_2104_12174/Counterexamples.lean`):
  `Papers.arxiv_2104_12174.exists_counterexample_learning_from_few_without_centering`: in dimension $n = 26$ with $v = 1$, $P_u = P_{\mathrm{new}} = \mathrm{TauCeti.Probability.uniformBallMeasure}\ 0\ 1$ ($c = 0$), $k = 10$, $\delta = 3/5$, and $x_i = e_0 \in \mathbb{B}_{26}$, we have $\Delta = \theta = 1/5 > 0$, $\theta \in [\max(\Delta - v, 0), \Delta]$, and $R_\delta = 45 (4/5)^{26} < 1/5 < 1$, giving $p_n = \frac{1}{2}(1 - 45 (4/5)^{26}) > 2/5$ whereas $P_{\mathrm{new}}(g^\ast(f(u)) = \ell_{\mathrm{new}}) \le \frac{1}{2}(24/25)^{13} < 3/10$.
- **Amended Statements Formalized in Lean 4**:
  1. **Fixed-realization Theorem 2 with centering**: `learning_from_few_examples_cond`, `learning_from_few_examples`, and `learning_from_few_examples_general` in [FewShotGeneralization.lean](Papers/arxiv_2104_12174/FewShotGeneralization.lean) explicitly assume `‖empiricalMean (f ∘ u_new) - c‖ ^ 2 ≤ centroidUpperBound k v δ`.
  2. **Sample-distribution Theorem 2**: `measureReal_learning_from_few_examples_sample_ge_of_le_one`, `measureReal_learning_from_few_examples_sample_ge_general` (and their `iIndepFun` forms) prove that the centering + Problem 2 event holds with probability at least $1 - R_\delta$ over `Measure.pi (fun _ : Fin k ↦ P_new)`.
  3. **Unconditional joint product-distribution Theorem 2**: `measureReal_learning_from_few_examples_joint_ge_of_le_one` and `measureReal_learning_from_few_examples_joint_ge_general` in [JointGeneralization.lean](Papers/arxiv_2104_12174/JointGeneralization.lean) eliminate any sample-centering assumption completely, proving under deterministic center separation $\Delta_0 + 2 \sqrt{U(k, \delta)} \le \|c\|$ that `(Measure.pi P_new).prod P_new` achieves the exact Eq. (22) product bound `newClassProbBound n k C_new_x ρ v δ Δ₀ θ`.

---

### 3. Double-Negative Product Artifact ($R_\delta > 1$ and Negative Conditional Factor) in Eq. (22)

- **Source Location**: `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`), Section III.B, Theorem 2 (Eq. (22), lines 534–541), relative to Problem 2 (line 201).
- **Description of the Discrepancy**:
  Eq. (22) expresses the new-class lower bound as
  $$p_n = \left(1 - \frac{C_{\mathrm{new},x}}{2}\left[\rho\left(v^2 - (\Delta - \theta)^2\right)^{1/2}\right]^n\right)\left(1 - R_\delta\right)$$
  without restricting $R_\delta \le 1$ (or requiring non-negativity of at least one factor). When both factors are negative, their product is positive and can exceed $1$, violating $p_n \in (0, 1]$ and failing to lower-bound any probability measure.
- **Counterexample in Lean 4** (`Papers/arxiv_2104_12174/Counterexamples.lean`):
  `Papers.arxiv_2104_12174.exists_counterexample_learning_from_few_neg_factors`: for $n = 1$, $k = 2$, $c = 2 e_0$, $v = 1$, $C_{\mathrm{new},x} = 10$, $\rho = 1$, $\delta = 3/5$, $x_1 = x_2 = c$, and $\theta = \Delta = 2 - \sqrt{4/5} > 0$, all centering and threshold-interval conditions hold, yet $p_n = (1 - 5)(1 - 8) = 28 > 1$, so `IsFewShotGeneralizationSolution` is impossible.
- **Amended Guards Formalized in Lean 4**:
  The realization theorems `learning_from_few_examples` and `learning_from_few_examples_general` include the hypothesis `orthogonalityErrorBound n k C_new_x v ρ δ ≤ 1` (resp. `generalOrthogonalityErrorBound ... ≤ 1`), while the unconditional joint Theorem 2 (`measureReal_learning_from_few_examples_joint_ge_of_le_one`, `measureReal_learning_from_few_examples_joint_ge_general`) uses the sharp disjunction `0 ≤ newClassCondProbBound n C_new_x ρ v Δ₀ θ ∨ R ≤ 1`.

## Source & Attribution

- **Title**: *Demystification of Few-shot and One-shot Learning*
- **Author(s)**: Ivan Y. Tyukin, Alexander N. Gorban, Muhammad H. Alkhudaydi, Qinghua Zhou
- **Copyright**: Copyright © 2021 Ivan Y. Tyukin, Alexander N. Gorban, Muhammad H. Alkhudaydi, Qinghua Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12174 (`arXiv:2104.12174v2`); DOI: https://doi.org/10.1109/IJCNN52387.2021.9534395; In 2021 International Joint Conference on Neural Networks (IJCNN) 2021 Jul 18 (pp. 1-7). IEEE
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, spherical-cap geometry, concentration bounds, and main theorems of `arXiv:2104.12174v2` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical $n$-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` equipped with Lebesgue volume (`MeasureTheory.volume`), canonical unit-ball volume `Metric.unitBallVolume`, normalized direction `NormedSpace.normalize`, and uniform ball probability measure `TauCeti.Probability.uniformBallMeasure`.

- **Section II (Classifier Framework, Problems 1–2, Assumptions 1–2, Remark 1)**:
  - Composite classifiers $F[g \circ f] : \mathcal{U} \to \mathcal{L}$ (`compositeClassifier`) with latent representation map $f : \mathcal{U} \to \mathbb{R}^n$ and decision head $g : \mathbb{R}^n \to \mathcal{L}$.
  - Problem 1 (*Learning few examples*, `IsFewShotMemorizationSolution`) and Problem 2 (*Learning from few examples*, `IsFewShotGeneralizationSolution`).
  - Assumption 1 (`IsBoundedUnitBallDensityMeasure`) on $P_x$ supported on the unit ball $\mathbb{B}_n$ with density bounded by $\frac{C_x}{V_n(\mathbb{B}_n)} r^n$, and Assumption 2 (`IsBoundedBallDensityMeasure`) on $P_{\mathrm{new}, x}$ supported on $\mathbb{B}_n(v, c)$ with density bounded by $\frac{C_{\mathrm{new}, x}}{V_n(\mathbb{B}_n)} \rho^n$, together with Remark 1 (`isBoundedBallDensityMeasure_uniformBallMeasure`, `isBoundedUnitBallDensityMeasure_uniformBallMeasure`) showing that `TauCeti.Probability.uniformBallMeasure` satisfies both assumptions with $C_x = 1, r = 1$ and $C_{\mathrm{new}, x} = 1, \rho = v^{-1}$.
- **Section III.A (Learning Few Examples / Few-Shot Memorization)**:
  - Theorem 1 (`learning_few_examples`, `learning_few_examples_latent`): the linear threshold hyperplane head `linearThresholdHead` with empirical-mean direction $\bar{x} / \|\bar{x}\|$ (requiring $\bar{x} \ne 0$) and threshold $\theta = \min_i \langle \frac{\bar{x}}{\|\bar{x}\|}, x_i \rangle$ (`minInnerThreshold`) memorizes all $k$ examples while preserving $F[g \circ f]$ on $P_u$ with probability at least $p_e = 1 - \frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n$.
  - Remark 2 (`tendsto_preserveProbBound_one`, `preserveProbBound_mono_theta`, `mul_sqrt_one_sub_sq_lt_one_of_le`, `tendsto_inv_sqrt_one_sub_sq_atTop`): exponential convergence $p_e \to 1$ as $n \to \infty$ when $r (1 - \theta^2)^{1/2} < 1$, monotonicity in $\theta$, and broadening of the admissible range $r < (1 - \theta^2)^{-1/2}$ as $\theta \to 1^-$.
  - Remark 3 (`convex_halfSpace`, `convexHull_range_subset_halfSpace`, `linearThresholdHead_eq_of_mem_convexHull`, `compositeClassifier_eq_of_mem_convexHull_affine`): memorization of the convex hull of the new sample representations in $\mathbb{R}^n$ (and of the inputs when $f$ is affine).
  - Non-vacuity witness (`exists_learning_few_examples_witness`): joint inhabitation in every dimension $n \ge 1$.
- **Section III.B (Learning From Few Examples / Few-Shot Generalization)**:
  - Lemma 1 (`measureReal_quasiOrthogonalEvent_ge_of_le_one`, `measureReal_quasiOrthogonal_and_annulus_ge_of_le_one`, `measureReal_quasiOrthogonalEvent_ge_general`, `measureReal_quasiOrthogonal_and_annulus_ge_general`, `measureReal_quasiOrthogonalScaledEvent_ge`, `measureReal_quasiOrthogonalScaled_and_annulus_ge`, plus `ProbabilityTheory.iIndepFun` variants): pairwise quasi-orthogonality and spherical-shell concentration across all three valid radius-$v$ scaling regimes.
  - Remark 4 (`abs_inner_div_norm_mul_norm_le`, `measureReal_cosine_quasiOrthogonal_ge_of_le_one`, `tendsto_one_sub_jointOrthogonalityErrorBound_exp_one`, `tendsto_one_sub_jointOrthogonalityErrorBound_floor_pow_one`): cosine quasi-orthogonality and typicality for both fixed and exponentially growing cardinality $k(n) \le K b^n$.
  - Lemma 2 (`norm_empiricalMean_sub_sq_eq`, `measureReal_centroid_twoSided_ge_of_le_one`, `measureReal_centroid_upper_ge_of_le_one`, `measureReal_centroid_twoSided_ge_general`, `measureReal_centroid_upper_ge_general`, `measureReal_centroidScaled_twoSided_ge`, `measureReal_centroidScaled_upper_ge`, plus `iIndepFun` variants): empirical centroid concentration $L(k, \delta, \varepsilon) \le \|\bar{x} - c\|^2 \le U(k, \delta)$.
  - Theorem 2 (`learning_from_few_examples_cond`, `learning_from_few_examples`, `learning_from_few_examples_general`, `measureReal_learning_from_few_examples_sample_ge_of_le_one`, `measureReal_learning_from_few_examples_joint_ge_of_le_one`, `measureReal_learning_from_few_examples_joint_ge_general`): realization-level, sample-distribution, and unconditional joint `(Measure.pi P_new).prod P_new` solutions to Problem 2, with non-vacuity witnesses (`exists_learning_from_few_examples_witness`, `exists_learning_from_few_examples_joint_witness`).
  - Remark 5 (`tendsto_newClassCondProbBound_one`, `tendsto_orthogonalityErrorBound_zero`, `tendsto_newClassProbBound_one`): exponential convergence $p_n \to 1$ as $n \to \infty$.
  - Explicit counterexamples (`Counterexamples.lean` and `## Formalization Notes`) documenting the three repairable discrepancies in Section III.B under standard Lean axioms.

Sections I (Introduction), III.C (narrative comparison with matching/prototypical networks and stochastic configuration networks), and IV (Conclusion) contain qualitative discussion with no formal theorems or empirical benchmarks.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II: Classifiers, Problems 1–2, Assumptions 1–2 | [Defs.lean](Papers/arxiv_2104_12174/Defs.lean) | `compositeClassifier`, `IsFewShotMemorizationSolution`, `IsFewShotGeneralizationSolution`, `IsBoundedBallDensityMeasure`, `IsBoundedUnitBallDensityMeasure`, `empiricalMean`, `minInnerThreshold`, `linearThresholdHead` |
| Section II Remark 1 & Spherical-Cap Geometry | [SphericalCap.lean](Papers/arxiv_2104_12174/SphericalCap.lean) | `volume_closedBall_eq_mul_unitBall`, `closedBallSphericalCap_subset_shiftedHalfBall`, `two_mul_measureReal_closedBallSphericalCap_le`, `measureReal_unitSphericalCap_le`, `isBoundedBallDensityMeasure_uniformBallMeasure` |
| Section III.A: Theorem 1, Remarks 2–3, Witness | [FewShotMemorization.lean](Papers/arxiv_2104_12174/FewShotMemorization.lean) | `learning_few_examples`, `learning_few_examples_latent`, `tendsto_preserveProbBound_one`, `preserveProbBound_mono_theta`, `tendsto_inv_sqrt_one_sub_sq_atTop`, `linearThresholdHead_eq_of_mem_convexHull`, `exists_learning_few_examples_witness` |
| Section III.B: Fubini Pair Bounds & Boole Union Bounds | [PairwiseOrthogonality.lean](Papers/arxiv_2104_12174/PairwiseOrthogonality.lean) | `measurableSet_quasiOrthogonalEvent`, `measureReal_iIndepFun_eq_pi`, `IsBoundedBallDensityMeasure.measureReal_prod_abs_inner_gt_le`, `measureReal_compl_quasiOrthogonalEvent_le_general`, `measureReal_compl_annulusNormEvent_le` |
| Section III.B: Lemma 1 & Remark 4 | [QuasiOrthogonality.lean](Papers/arxiv_2104_12174/QuasiOrthogonality.lean) | `measureReal_quasiOrthogonalEvent_ge_of_le_one`, `measureReal_quasiOrthogonalEvent_ge_general`, `measureReal_quasiOrthogonalScaledEvent_ge`, `abs_inner_div_norm_mul_norm_le`, `tendsto_one_sub_jointOrthogonalityErrorBound_exp_one` |
| Section III.B: Lemma 2 (Centroid Concentration) | [CentroidConcentration.lean](Papers/arxiv_2104_12174/CentroidConcentration.lean) | `norm_empiricalMean_sub_sq_eq`, `measureReal_centroid_twoSided_ge_of_le_one`, `measureReal_centroid_upper_ge_of_le_one`, `measureReal_centroid_twoSided_ge_general`, `measureReal_centroidScaled_twoSided_ge`, `measureReal_iIndepFun_centroid_upper_ge_of_le_one` |
| Section III.B: Theorem 2 (Realization & Sample Bounds) | [FewShotGeneralization.lean](Papers/arxiv_2104_12174/FewShotGeneralization.lean) | `inner_normalize_empiricalMean_center_ge`, `learning_from_few_examples_cond`, `learning_from_few_examples`, `learning_from_few_examples_general`, `measureReal_learning_from_few_examples_sample_ge_of_le_one` |
| Section III.B: Joint Theorem 2, Remark 5, Witnesses | [JointGeneralization.lean](Papers/arxiv_2104_12174/JointGeneralization.lean) | `measureReal_learning_from_few_examples_joint_ge_of_le_one`, `measureReal_learning_from_few_examples_joint_ge_general`, `tendsto_newClassProbBound_one`, `exists_learning_from_few_examples_witness`, `exists_learning_from_few_examples_joint_witness` |
| Section III.B Formalization notes Counterexamples | [Counterexamples.lean](Papers/arxiv_2104_12174/Counterexamples.lean) | `exists_counterexample_orthogonality_gt_one`, `exists_counterexample_orthogonality_joint_gt_one`, `exists_counterexample_centering_gt_one`, `exists_counterexample_learning_from_few_without_centering`, `exists_counterexample_learning_from_few_neg_factors` |
