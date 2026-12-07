# A Note on Weighted Simultaneous Diophantine Approximation on Manifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Demi Allen and Baowei Wang, *A note on weighted simultaneous Diophantine
approximation on manifolds* (`arXiv:2103.06822v1`), verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero unproved
hypotheses.

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing Demi Allen and
Baowei Wang, *A note on weighted simultaneous Diophantine approximation on manifolds*
(`arXiv:2103.06822v1`, `main.tex`) under standard Lean axioms,
together with a brief proof-level observation in Subsection 3.3. Each statement adjustment is
accompanied by a compiling counterexample on canonical carriers in
`Papers/arxiv_2103_06822/ErrataCounterexamples.lean`.

---

### 1. Weight-Sum Threshold $1 \le \sum_{k=1}^n \tau_k$ in Theorem 1.1

- **Source location**: `main.tex` (`arXiv:2103.06822v1`), Section 1,
  Theorem 1.1 (lines 238–243), and Subsection 3.3, Case 2, Eq. (16)
  (lines 537–540).
- **Observation**: Theorem 1.1 states for positive weights
  $\tau = (\tau_1, \dots, \tau_n) \in \mathbb{R}_{>0}^n$ ($n = d + m$) satisfying
  $\tau_1 \ge \dots \ge \tau_d \ge \max_{d+1 \le i \le n} \tau_i$ and
  $\sum_{j=1}^m \tau_{d+j} < 1$ that
  $$\dim_{\mathrm{H}}(W_n(\tau) \cap \mathcal{M}) \ge
    \min_{1 \le i \le d} \left\{
      \frac{n + 1 + \sum_{k=i}^n (\tau_i - \tau_k)}{\tau_i + 1} - m \right\}.$$
  In Subsection 3.3 (Case 2, Eq. (16), line 538), the proof selects the largest
  integer $1 \le K \le d$ satisfying
  $$\tau_K > \frac{1 - \sum_{j=1}^m \tau_{d+j} - (\tau_{K+1} + \dots + \tau_d)}{K}.$$
  At $K = 1$, this inequality is equivalent to $\sum_{k=1}^n \tau_k > 1$. When
  $\sum_{k=1}^n \tau_k < 1$ (where Dirichlet's theorem already gives approximation on all of
  $\mathbb{R}^n$), no such $1 \le K \le d$ exists, and every candidate term in the printed minimum
  satisfies
  $$\frac{n + 1 + \sum_{k=i}^n (\tau_i - \tau_k)}{\tau_i + 1} - m
    = d + \frac{1 - (i - 1)\tau_i - \sum_{k=i}^n \tau_k}{\tau_i + 1}
    \ge d + \frac{1 - \sum_{k=1}^n \tau_k}{\tau_i + 1} > d = \dim_{\mathrm{H}} \mathcal{M}$$
  (`Papers.arxiv_2103_06822.dim_lt_manifoldApproxDimBound_of_sum_lt_one`), exceeding the ambient
  Hausdorff dimension of $\mathcal{M}$.
- **Counterexample in Lean**: `Papers.arxiv_2103_06822.counterexample_conjectureW_sum_lt_one`
  evaluates the curved planar parabola $f(x_1) = x_1^2$ (`curvedParabola`, with nonvanishing second
  derivative `curvedParabola_hessian_ne_zero`) over $U = B(0, 1) \subset \mathbb{R}^1$ ($d = 1$,
  $m = 1$) at $\tau = (1/4, 1/4)$ (`subcriticalWeights`). All printed hypotheses of
  Theorem 1.1 hold ($\tau_1 = 1/4 \ge \tau_2 = 1/4 > 0$ and $\tau_2 = 1/4 < 1$), while
  $\dim_{\mathrm{H}}(W_2(\tau) \cap \mathcal{M}) \le \dim_{\mathrm{H}} \mathcal{M} = 1 < 7/5 =
  \mathrm{manifoldApproxDimBound}(1, 1, \tau)$.
- **Formalized resolution**:
  - `Papers.arxiv_2103_06822.le_dimH_weightedPowerApproxSet_inter_mongeManifold` proves the
    printed lower bound under $1 \le \sum_{k=1}^{d+m} \tau_k$ (extending Case 2's strict inequality
    $1 < \sum_k \tau_k$ to the critical boundary $\sum_k \tau_k = 1$ by weight monotonicity and
    right-hand continuity).
  - `Papers.arxiv_2103_06822.dimH_weightedPowerApproxSet_inter_mongeManifold_eq_of_sum_le_one`
    proves $\dim_{\mathrm{H}}(W_{d+m}(\tau) \cap \mathcal{M}) = d$ whenever
    $\sum_{k=1}^{d+m} \tau_k \le 1$.
  - `Papers.arxiv_2103_06822.le_dimH_weightedPowerApproxSet_inter_mongeManifold_min_dim` proves
    the unconditional bound $\dim_{\mathrm{H}}(W_{d+m}(\tau) \cap \mathcal{M}) \ge
    \min(d, \mathrm{manifoldApproxDimBound}(d, m, \tau))$ for all positive weight vectors $\tau$.

---

### 2. Nonempty Interior of $\mathcal{U}$ in Theorem 2.1

- **Source location**: `main.tex` (`arXiv:2103.06822v1`), Section 2,
  Theorem 2.1 (lines 274–292).
- **Observation**: Theorem 2.1 lets $\mathcal{U} = \prod_{i=1}^n \mathcal{U}_i
  \subset \mathbb{R}^n$ with each $\mathcal{U}_i$ locally compact in $\mathbb{R}$ and assumes
  $\lambda_n(W_{\mathbf{a}}^c) = \lambda_n(\mathcal{U})$. In the underlying result of Wang and Wu
  (2019, Theorem 3.4), the ambient region is open (or has nonempty interior, as in
  Subsection 3.3 line 482 where each $\mathcal{U}_i$ is a nondegenerate closed interval). A compact
  subset $\mathcal{U}_1 \subset \mathbb{R}$ is automatically locally compact in $\mathbb{R}$, yet
  if $\mathcal{U}_1$ is chosen to have positive Lebesgue measure and empty interior (for instance,
  avoiding a dense $G_\delta$ set of Lebesgue measure zero of higher-order rational approximations),
  every shrunk rectangle can miss $\mathcal{U}$ after finitely many denominators even though
  $W_{\mathbf{a}}^c = \mathcal{U}$ has positive measure.
- **Counterexample in Lean**:
  `Papers.arxiv_2103_06822.exists_compact_pos_volume_rationalRectShrunkSet_lt_wangWuDim` (and
  `exists_compact_empty_interior_rationalRectShrunkSet_lt_wangWuDim`) constructs for $n = 1$,
  $\mathbf{a} = (1)$, $\mathbf{t} = (2)$, and $c = c' = 1$ a compact (hence locally compact) subset
  $\mathcal{U}_1 \subseteq [0, 1]$ with $0 < \lambda_1(\mathcal{U}) < \infty$ and
  $\lambda_1(W_{\mathbf{a}}^1) = \lambda_1(\mathcal{U})$ (in fact $W_{\mathbf{a}}^1 = \mathcal{U}$),
  while $W_{\mathbf{a}}^1(\mathbf{t}) = \emptyset$ and hence
  $\dim_{\mathrm{H}}(W_{\mathbf{a}}^1(\mathbf{t})) = 0 < \mathrm{wangWuDim}(\mathbf{a}, \mathbf{t})$.
- **Formalized resolution**: `Papers.arxiv_2103_06822.le_dimH_rationalRectShrunkSet_pi` assumes
  `(interior (U_coord i)).Nonempty` for each $1 \le i \le n$ (and
  `Papers.arxiv_2103_06822.le_dimH_rationalRectShrunkSet` assumes `(interior U).Nonempty`),
  requiring no finiteness or measurability restriction on $\mathcal{U}$ thanks to the
  Cassels–Gallagher zero-one law
  (`Papers.arxiv_2103_06822.volume_rationalRectApproxSet_univ_eq_zero_or_compl_eq_zero`).

---

### 3. Non-Strict Ordering $a_K \ge a_{K+1}$ in Subsection 3.3 (Proof Detail Only)

- **Source location**: `main.tex` (`arXiv:2103.06822v1`),
  Subsection 3.3, line 561.
- **Note**: In the displayed ordering of $\mathcal{A}$ in Case 2 (lines 559–565), maximality of $K$
  in Eq. (16) implies
  $\tau_{K+1} \le (1 - \sum_{j=1}^m \tau_{d+j} - \sum_{k=K+2}^d \tau_k) / (K + 1)$, which is
  algebraically equivalent to $a_{K+1} \le a_K$ rather than strict $a_K > a_{K+1}$ (equality occurs
  whenever $\tau_{K+1}$ equals that threshold). Because $t_k = 0$ for all $k \ge K + 1$
  (Eq. (17)), any tie $a_k = a_K$ for $k \ge K + 1$ merely shifts indices with $t_k = 0$ from
  $\mathcal{K}_2$ into $\mathcal{K}_1$, leaving both $\mathcal{K}_1 \cup \mathcal{K}_2 = \{1, \dots, d\}$
  and $\sum_{k \in \mathcal{K}_2} t_k = 0$ unchanged (`wangWuCandidate_caseTwo_of_le` in
  `Papers/arxiv_2103_06822/WeightCaseAnalysis.lean`). No theorem statement is affected.

## Source & Attribution

- **Title**: *A note on weighted simultaneous Diophantine approximation on manifolds*
- **Author(s)**: Demi Allen, Baowei Wang
- **Copyright**: Copyright © 2024 Demi Allen, Baowei Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.06822 (`arXiv:2103.06822v1`, `arXiv:2103.06822`); DOI: https://doi.org/10.5802/jtnb.1263; *Journal de Théorie des Nombres de Bordeaux* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2103.06822v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, remark, intermediate reduction, and theorem of `arXiv:2103.06822v1`
(`main.tex`) is formalized under standard Lean axioms inside
`namespace Papers.arxiv_2103_06822` on Mathlib's `EuclideanSpace ℝ (Fin d)`, $C^2$ Fréchet
calculus (`ContDiffOn ℝ 2 f U`), Lebesgue measure (`MeasureTheory.volume`), and Hausdorff measures
and dimension (`μH[s]`, `dimH`), together with `MeasureTheory.wangWuDim` for the Wang–Wu weighted
rectangle dimension formula:

1. **Main Hausdorff Dimension Bound on $C^2$ Manifolds (Theorem 1.1)**:
   For any nonempty open $U \subseteq \mathbb{R}^d$ ($d \ge 1$), $C^2$ map $f : U \to \mathbb{R}^m$
   defining the Monge manifold $\mathcal{M} = \{(x, f(x)) : x \in U\} \subseteq \mathbb{R}^{d+m}$,
   and positive weight vector $\tau \in \mathbb{R}_{>0}^{d+m}$ with
   $\tau_1 \ge \dots \ge \tau_d \ge \max_{1 \le j \le m} \tau_{d+j}$ and
   $\sum_{j=1}^m \tau_{d+j} < 1$:
   - Under $1 \le \sum_{k=1}^{d+m} \tau_k$,
     `le_dimH_weightedPowerApproxSet_inter_mongeManifold` proves
     $$\dim_{\mathrm{H}}(W_{d+m}(\tau) \cap \mathcal{M}) \ge
       \min_{1 \le i \le d} \left\{
         \frac{d + m + 1 + \sum_{k=i}^{d+m} (\tau_i - \tau_k)}{\tau_i + 1} - m \right\}.$$
   - Under $\sum_{k=1}^{d+m} \tau_k \le 1$,
     `dimH_weightedPowerApproxSet_inter_mongeManifold_eq_of_sum_le_one` proves the exact identity
     $\dim_{\mathrm{H}}(W_{d+m}(\tau) \cap \mathcal{M}) = d$.
   - Across all positive weights $\tau$ without any lower bound on $\sum_{k=1}^{d+m} \tau_k$,
     `le_dimH_weightedPowerApproxSet_inter_mongeManifold_min_dim` proves the sharp unconditional
     bound $\dim_{\mathrm{H}}(W_{d+m}(\tau) \cap \mathcal{M}) \ge \min(d, \mathrm{manifoldApproxDimBound}(d, m, \tau))$.

2. **Mass Transference Principles for Balls and Rectangles (Section 2)**:
   - `hausdorffMeasure_ball_inter_limsup_scaledEuclideanBall_eq` proves the Beresnevich–Velani
     Mass Transference Principle for Euclidean balls (unnumbered Mass Transference Principle),
     accompanied by `exists_pos_hausdorffMeasure_euclideanSpace_eq_smul_volume` (Remark on
     proportionality of $\mathcal{H}^n$ and Lebesgue measure).
   - `le_dimH_rationalRectShrunkSet_pi` and `le_dimH_rationalRectShrunkSet` prove the Wang–Wu
     rectangle-to-rectangle Mass Transference Principle (Theorem 2.1) from first
     principles via dyadic-shell $3r$-Vitali Cantor branching together with the Cassels–Gallagher
     zero-one law (`volume_rationalRectApproxSet_univ_eq_zero_or_compl_eq_zero`).

3. **Weighted Dirichlet Theorem and Taylor Containment on $C^2$ Manifolds (Subsections 3.1–3.2)**:
   - `exists_dirichlet_manifold_approx` and `infinite_dirichlet_manifold_approx` establish the
     finite-scale and infinite-scale weighted Dirichlet theorems on $C^2$ Monge manifolds
     (Theorem 3.1) via Minkowski's theorem for systems of linear forms and
     multivariate second-order Taylor remainder bounds.
   - `volume_manifoldResonantApproxSet_eq`, `dimH_manifoldBaseLimsup_eq_dimH_manifoldLiftedLimsup`,
     `manifoldLiftedLimsup_subset_inter_of_deriv_bounds`, and
     `exists_pos_image_inter_manifoldBaseLimsup_subset` establish full Lebesgue measure of the
     resonant $\limsup$ set, bi-Lipschitz projection invariance of Hausdorff dimension, and
     Taylor containment into $W_{d+m}(\tau) \cap \mathcal{M}$ (Eq. (14)).

4. **Case 1 / Case 2 Exponent Optimization and Curved-Manifold Specialization (Subsection 3.3)**:
   - `manifoldApproxDimBound_le_wangWuDim_caseOne`,
     `manifoldApproxDimBound_le_wangWuDim_caseTwo`, and `exists_dirichlet_exponents_le_wangWuDim`
     formalize both Case 1 (the Beresnevich–Levesley–Ward regime) and Case 2 (Allen–Wang's
     threshold $K$ in Eq. (16) and Subcases (i)–(iii)).
   - `le_dimH_allenWangRegime_paraboloid3D` instantiates the main theorem on the curved paraboloid
     $f(x_1, x_2) = x_1^2 + x_2^2$ over $B(0, 1) \subseteq \mathbb{R}^2$ (`paraboloid3D`, verified
     curved via `paraboloid3D_hessian_ne_zero`) with weights $\tau = (4/5, 3/10, 1/4)$ strictly in
     Case 2 ($3/10 < (1 - 1/4)/2 = 3/8$), yielding $\dim_{\mathrm{H}}(W_3(\tau) \cap \mathcal{M}) \ge 65 / 36$.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2103.06822v1`) | Module | Primary Lean Declarations |
|:--- |:--- |:--- |
| Section 1: $W_n(\psi)$, $W_n(\Psi)$, $W_n(\tau)$, Monge manifold $\mathcal{M}$ (Eq. (1)) | `WeightedApproximation.lean` | `wellApproxSet`, `weightedApproxSet`, `weightedPowerApproxSet`, `mongeEmbed`, `mongeProj`, `mongeManifold`, `dimH_mongeManifold_eq` |
| Theorem 1.1 (lines 238–243) | `MainTheorem.lean` | `le_dimH_weightedPowerApproxSet_inter_mongeManifold`, `dimH_weightedPowerApproxSet_inter_mongeManifold_eq_of_sum_le_one`, `le_dimH_weightedPowerApproxSet_inter_mongeManifold_min_dim` |
| Mass Transference Principle & Remark (lines 256–268) | `MassTransferenceBalls.lean` | `scaledEuclideanBall`, `scaledEuclideanBall_dim`, `hausdorffMeasure_ball_inter_limsup_scaledEuclideanBall_eq`, `exists_pos_hausdorffMeasure_euclideanSpace_eq_smul_volume` |
| Theorem 2.1 (lines 274–292) | `DyadicRectangles.lean`, `RectangleMassTransference.lean` | `rationalRectApproxSet`, `rationalRectShrunkSet`, `le_dimH_rationalRectShrunkSet_pi`, `le_dimH_rationalRectShrunkSet`, `le_dimH_rationalRectShrunkSet_Icc` |
| Theorem 3.1 (lines 303–322) | `DirichletManifolds.lean` | `exists_dirichlet_manifold_approx`, `infinite_dirichlet_manifold_approx` |
| Subsection 3.2: $\mathcal{N}(f, \tau)$, $W$, $W'$, Eq. (14) (lines 422–478) | `ManifoldPreparations.lean` | `manifoldResonantSet`, `resonantBox`, `manifoldResonantApproxSet`, `volume_manifoldResonantApproxSet_eq`, `dimH_manifoldBaseLimsup_eq_dimH_manifoldLiftedLimsup`, `manifoldLiftedLimsup_subset_inter_of_deriv_bounds`, `exists_pos_image_inter_manifoldBaseLimsup_subset` |
| Subsection 3.3: Case 1, Case 2 (Eqs. (16)–(17), Subcases (i)–(iii)) | `WeightCaseAnalysis.lean` | `caseOneA`, `caseOneT`, `caseTwoThreshold`, `caseTwoA`, `caseTwoT`, `manifoldApproxDimBound_le_wangWuDim_caseOne`, `manifoldApproxDimBound_le_wangWuDim_caseTwo`, `exists_dirichlet_exponents_le_wangWuDim` |
| Discrepancy counterexamples & Case 2 curved witness | `ErrataCounterexamples.lean`, `MainTheorem.lean` | `counterexample_conjectureW_sum_lt_one`, `exists_compact_pos_volume_rationalRectShrunkSet_lt_wangWuDim`, `paraboloidManifold_caseTwo_witness`, `le_dimH_allenWangRegime_paraboloid3D` |

## Module Structure

- `Papers/arxiv_2103_06822.lean` — Umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2103_06822/WeightedApproximation.lean` — Monge geometry, weighted Diophantine sets, and candidate dimension bounds.
- `Papers/arxiv_2103_06822/MassTransferenceBalls.lean` — Beresnevich–Velani Mass Transference Principle for Euclidean balls.
- `Papers/arxiv_2103_06822/DyadicRectangles.lean` — Full-measure dyadic-shell rectangle Mass Transference Principle on $[0, 1]^d$.
- `Papers/arxiv_2103_06822/RectangleMassTransference.lean` — General-constant, resonant-set, and Wang–Wu rational rectangle Mass Transference Principles.
- `Papers/arxiv_2103_06822/DirichletManifolds.lean` — Weighted Dirichlet approximation theorem on $C^2$ Monge manifolds.
- `Papers/arxiv_2103_06822/ManifoldPreparations.lean` — Resonant $\limsup$ sets, full measure, projection invariance, and Taylor containment.
- `Papers/arxiv_2103_06822/WeightCaseAnalysis.lean` — Case 1 and Case 2 Wang–Wu dimension analysis and boundary continuity.
- `Papers/arxiv_2103_06822/ErrataCounterexamples.lean` — Counterexamples to omitted hypotheses and curved-manifold Case 2 witnesses.
- `Papers/arxiv_2103_06822/MainTheorem.lean` — Completion of the main Hausdorff dimension theorem across all weight regimes.
