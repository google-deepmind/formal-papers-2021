# Global Optimisation in Hilbert Spaces using the Survival of the Fittest Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew Yu. Morozov, Oleg Kuzenkov, and Simran K. Sandhu, *Global Optimisation in Hilbert Spaces using the Survival of the Fittest Algorithm* (`arXiv:2101.01485`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three proof-step discrepancies observed when formalizing Section 3.1 of Andrew Yu. Morozov, Oleg Kuzenkov, and Simran K. Sandhu, *Global Optimisation in Hilbert Spaces using the Survival of the Fittest Algorithm* (`main.tex`, `arXiv:2101.01485`). In each case, the theorem statements (Theorem 1 and Theorem 2) remain true as stated, and [`Errata.lean`](Papers/arxiv_2101_01485/Errata.lean) formalizes both a Lean counterexample satisfying the paper's standing assumptions and the amended bound used in [`Theorem1.lean`](Papers/arxiv_2101_01485/Theorem1.lean) and [`Theorem2.lean`](Papers/arxiv_2101_01485/Theorem2.lean).

---

### 1. Boundary truncation in the one-step cylinder probability bound (Section 3.1, line 318)

- **Source location**: `main.tex` (`arXiv:2101.01485`), Proof of Theorem 1, line 318.
- **Note**: For a target point $z = (x_1, \dots, x_n, \dots) \in \Pi$ and finite-coordinate box $\omega = \{y \in \Pi : |y_n - x_n| \le \varepsilon/2^n,\; n = 1, \dots, N\}$, line 318 writes
  $$P_{k+1}(\omega) = \prod_{n=1}^N \frac{\int_{x_n - \varepsilon/2^n}^{x_n + \varepsilon/2^n} (k+1)^{f(|y_n - \bar{x}_n|)}\,dy_n}{\int_{-c_n/2}^{c_n/2} (k+1)^{f(|y_n - \bar{x}_n|)}\,dy_n} \ge (k+1)^{-1/2} \prod_{n=1}^N \frac{2\varepsilon}{c_n 2^n}.$$
  Because $\omega$ is intersected with $\Pi$, each coordinate integration domain is restricted to $[a_n - c_n/2, a_n + c_n/2] \cap [x_n - \varepsilon/2^n, x_n + \varepsilon/2^n]$ (and similarly $[-c_n/2, c_n/2] \cap [x_n - \varepsilon/2^n, x_n + \varepsilon/2^n]$ when $a = 0$). When $z$ lies on or near a boundary face of $\Pi$ (for example $x_1 = c_1/2$), half of $[x_1 - \varepsilon/2, x_1 + \varepsilon/2]$ lies outside $[-c_1/2, c_1/2]$, leaving an interval of length at most $\min(\varepsilon/2, c_1)$ rather than $\varepsilon$, so the ratio can fall strictly below $(k+1)^{-1/2} \frac{2\varepsilon}{c_1 2^1}$ (and when $2\varepsilon/2^n > c_n$, the factor $\frac{2\varepsilon}{c_n 2^n}$ exceeds $1$).
- **Lean counterexample**: `Papers.arxiv_2101_01485.erratum_line318_boundary_counterexample` in [`Errata.lean`](Papers/arxiv_2101_01485/Errata.lean) exhibits $c = 1$, $R = 101/100$, $\varepsilon = 1/4 < 1/2$ (with $R^2 - c^2 \le \varepsilon^2 / 2$), $x = c/2 = 1/2$, $\bar{x} = 0$, $k = 1$, where the truncated probability ratio on $[3/8, 1/2]$ is strictly less than $2^{-1/2} \cdot \frac{2\varepsilon}{c \cdot 2}$.
- **Formalization**: Truncating the lower bound on each coordinate interval length to $\min(\varepsilon/(c_n 2^{n+1}), 1)$ (using $0$-based indexing with half-width $\varepsilon/2^{n+1}$, where $\sum_{n=0}^{N-1} (\varepsilon/2^{n+1})^2 < \varepsilon^2/2$) yields a uniform, $k$-independent constant $\mu^* \in (0, 1]$ valid for all $z, \bar{z} \in \Pi(a, c)$ (`line318_repaired_bound` in [`Errata.lean`](Papers/arxiv_2101_01485/Errata.lean) and `muStar`, `sofaStepKernel_omegaBox_ge` in [`Theorem1.lean`](Papers/arxiv_2101_01485/Theorem1.lean)).

---

### 2. Omitted cardinality factor in the reference-point selection bound (Section 3.1, line 347)

- **Source location**: `main.tex` (`arXiv:2101.01485`), Proof of Theorem 2, line 347.
- **Note**: With $J_0 = \sup_{z \in \Pi \setminus \omega(z^*)} J(z)$, $z_p \in \omega(z^*)$ satisfying $J(z_p) > J_0$, and $\overline{I_k} = \{j \in \{1, \dots, k\} : z_j \notin \omega(z^*)\}$, line 347 writes
  $$\frac{\sum_{j \in \overline{I_k}} J^k(z_j)}{\sum_{j=1}^k J^k(z_j)} \le \frac{\sum_{j \in \overline{I_k}} J_0^k J^{-k}(z_p)}{\sum_{j=1}^k J^k(z_j) J^{-k}(z_p)} < \left(\frac{J_0}{J(z_p)}\right)^k.$$
  Bounding each term $J^k(z_j) \le J_0^k$ over $j \in \overline{I_k}$ introduces the factor $|\overline{I_k}|$ in the numerator. When $|\overline{I_k}| \ge 2$ and the extra outer terms outweigh $J(z_p)^k$, omitting $|\overline{I_k}|$ reverses the inequality.
- **Lean counterexamples**:
  - `Papers.arxiv_2101_01485.erratum_line347_counterexample`: finite $4$-point configuration with $k = 4$, $J(z_0) = 2$, $J(z_1) = J(z_2) = J(z_3) = J_0 = 3/2$.
  - `Papers.arxiv_2101_01485.erratum_line347_hilbertCube_counterexample`: full infinite-dimensional realization on $\Pi(0, c)$ with $c_0 = 1$, $c_{n+1} = \frac{1}{8} 2^{-n}$ ($n \ge 0$), $\varepsilon = 1/4 < 1/2$ (satisfying $\sum_{m=0}^\infty c_{1+m}^2 = 1/48 \le \varepsilon^2 / 2$), strictly positive continuous objective $J(z) = 2 / (1 + \frac{64}{3}\|z\|^2)$ uniquely maximized at $z^* = 0$, coordinate cylinder $\omega = \Pi(0, c) \cap \{y : |y_0| \le 1/8\} \subseteq O_\varepsilon(0)$, exact off-neighborhood supremum $J_0 = \sup_{\Pi \setminus \omega} J = 3/2$, and $4$ distinct feasible points $z_0, \dots, z_3 \in \Pi(0, c)$ violating the bound without $|\overline{I_k}|$.
- **Formalization**: Restoring the cardinality factor gives the sharp upper bound $|\overline{I_k}| \cdot (J_0 / J(z_p))^k \le k \cdot (J_0 / J(z_p))^k$ (`line347_repaired_bound`), which still tends to $0$ as $k \to \infty$ because $0 \le J_0 / J(z_p) < 1$ (`line347_repaired_tendsto`).

---

### 3. Error-function normalization, $-\infty$ limit, $1/\sqrt{2}$ scaling, coordinate product, and uniform interior margin (Section 3.1, lines 354–368)

- **Source location**: `main.tex` (`arXiv:2101.01485`), Proof of Theorem 2, lines 354–368.
- **Discrepancies**:
  1. **Error-function definition, $-\infty$ limit, and missing $1/2$ factor (lines 356–368)**: Line 359 defines $\Phi(t) = \frac{2}{\sqrt{\pi}} \int_0^t e^{-\tau^2}\,d\tau = \operatorname{erf}(t)$, which is odd and tends to $-1$ as $t \to -\infty$ (not $0$ as stated at line 366). Consequently, the difference $\Phi(t^+) - \Phi(t^-)$ tends to $2$ rather than $1$, exceeding $1$ when the factor $1/2$ from $\Phi(b^+) - \Phi(b^-) < 2$ in the denominator is omitted (along with omitting the product $\prod_{n=1}^N$ and boundary truncation at line 356).
  2. **Missing $1/\sqrt{2}$ scaling inside $\Phi$ (lines 356–368)**: From $(k+1)^{-(y - \bar{x}_n)^2/(2R^2)} = \exp\!\left(-\left(\frac{y - \bar{x}_n}{R}\sqrt{\frac{\ln(k+1)}{2}}\right)^2\right)$, the exact change of variables introduces $\sqrt{\ln(k+1)/2}$ rather than $\sqrt{\ln(k+1)}$ inside $\operatorname{erf}$. Even after restoring the $1/2$ prefactor and coordinate product, omitting the $1/\sqrt{2}$ factor inside $\operatorname{erf}$ overestimates the probability ratio.
  3. **Uniform interior condition for $\bar{z}$ (lines 362–368)**: Lines 362 and 366 assert $x_n^* + \varepsilon/2^n - \bar{x}_n > 0$ and $x_n^* - \varepsilon/2^n - \bar{x}_n < 0$ for $\bar{z} \in \omega(z^*)$. However, $\bar{z}$ ranges over a growing prefix $I_k \subset \omega(z^*)$ as $k \to \infty$, and $\omega(z^*)$ is closed, so points $\bar{z} \in \omega(z^*)$ can lie on or arbitrarily close to the faces $|\bar{x}_n - x_n^*| = \varepsilon/2^n$, preventing a uniform bound away from $0$ for $(x_n^* \pm \varepsilon/2^n - \bar{x}_n)\sqrt{\ln(k+1)/2}$. Moreover, when $z^*$ lies on a boundary face of $\Pi(a, c)$, one endpoint of the truncated interval coincides with $x_n^*$, requiring both $1/\sqrt{2}$ scaling and boundary-safe reflection bounds.
- **Lean counterexamples**:
  - `Papers.arxiv_2101_01485.tendsto_paperPhi_atBot`: $\Phi(t) \to -1$ as $t \to -\infty$.
  - `Papers.arxiv_2101_01485.erratum_line359_368_erf_limit_and_ineq`: for $c = 1/4$, $R = 9/32$, $\varepsilon = 1/4 < 1/2$ (with $R^2 - c^2 \le \varepsilon^2 / 2$), $x^* = \bar{x} = 0$, $k = 20000$, the true 1D ratio is $\le 1$ while the unnormalized $\Phi(t^+) - \Phi(t^-)$ exceeds $1$ and converges to $2$ as $m \to \infty$.
  - `Papers.arxiv_2101_01485.erratum_line354_missing_sqrt2_counterexample`: with $N = 1$, $c_0 = 2$, $R = 401/200$, $\varepsilon = 1/4$, $x^* = \bar{x} = 0$, $k = 60000$ (satisfying all standing and local conditions including tail sum $\le \varepsilon^2/2$), the true 1D ratio is strictly smaller than the $\sqrt{\ln(k+1)}$-scaled expression even with the $1/2$ prefactor and coordinate product included.
- **Formalization**:
  - `oneDim_gaussian_ratio_eq`, `oneDim_gaussian_ratio_ge`, and `line356_repaired_product_ge` establish the exact $\operatorname{erf}$ identity and boundary-truncated lower bound with the $1/2$ prefactor, $1/\sqrt{2}$ scaling, and product over $n$.
  - `line356_repaired_uniform_interior_tendsto` proves that whenever $\bar{z}$ lies in the half-radius subcylinder $|\bar{x}_n - x_n^*| \le \varepsilon/2^{n+2}$ (`omegaHalf` in [`Theorem2.lean`](Papers/arxiv_2101_01485/Theorem2.lean)), the truncated 1D ratio is bounded below uniformly in $\bar{x}_n$ (even when $x_n^*$ lies on the boundary $a_n \pm c_n/2$) by a nonnegative quantity converging to $1$ as $k \to \infty$.

---

### Formalization Conventions

* **Indexing and center**: The source preprint uses $1$-based indexing $z_1, z_2, \dots$ and writes $\Pi_k = [-c_1/2, c_1/2] \times \cdots$ in Section 2.1 (lines 99–118) after defining $\Pi = \{z : |x_n - a_n| \le c_n/2\}$ at line 93. The formalization adopts $0$-based indexing (`k : ℕ`, with `ω 0` drawn in $1$-dimensional projection `embedBox a 0` and `ω (k + 1)` drawn in $(k + 2)$-dimensional projection `embedBox a (k + 1)` with base `(k : ℝ) + 2` and selection exponent `k + 1`) and retains the general center $a \in \ell^2$ throughout.
* **Characteristic equation notation**: In equation (`eq:fitness`, line 196), the source writes $a_2$ for the adult-stage mortality $a_A$ and writes $\tau_1$ beside $\tau_Y$; [`DVMModels.lean`](Papers/arxiv_2101_01485/DVMModels.lean) uses `aA` for the adult-stage mortality and preserves `τ₁` and `τY` as distinct parameters in `characteristicRhs` and `SatisfiesCharacteristicEq`.

## Source & Attribution

- **Title**: *Global Optimisation in Hilbert Spaces using the Survival of the Fittest Algorithm*
- **Author(s)**: Andrew Yu. Morozov, Oleg Kuzenkov, Simran K. Sandhu
- **Copyright**: Copyright © 2021 Andrew Yu. Morozov, Oleg Kuzenkov, Simran K. Sandhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01485 (`arXiv:2101.01485v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

**Formalized content:**
- The Hilbert parallelepiped $\Pi(a, c) \subset \ell^2(\mathbb{N}, \mathbb{R})$, its compactness, finite-coordinate affine embeddings $\Pi_{k+1} \hookrightarrow \Pi(a, c)$, Borel measurable structure, and the optimisation evaluation metrics (`functionError` and `probConvergence`).
- The full infinite-dimensional Survival of the Fittest Algorithm (SoFA) stochastic process constructed via Ionescu–Tulcea's theorem (`sofaLaw` on `ℕ → Ell2`), pairing fitness-power parent selection $J(u_i)^{k+1} / \sum_j J(u_j)^{k+1}$ with $(k+2)$-dimensional truncated Gaussian mutation.
- **Theorem 1** (almost-sure density): hitting probability tending to $1$ for every metric ball around any $z \in \Pi(a, c)$ (`tendsto_sofaLaw_hit_ball_one`) and almost-sure density of the trajectory range in $\Pi(a, c)$ (`ae_dense_range_sofaLaw`, `ae_closure_range_eq_hilbertCube_sofaLaw`).
- **Theorem 2** (convergence to the global maximizer): convergence in probability of the iterates $\omega_k$ to the unique maximizer $z^*$ of any positive continuous functional $J$ on $\Pi(a, c)$ (`tendsto_sofaLaw_mem_ball_maximizer`), convergence of `probConvergence` to $1$ (`tendsto_probConvergence_sofaLaw`), and an infinite-dimensional non-vacuity witness on `hilbertCube 0 harmonicDecaySeq` (`nonvacuous_sofa_harmonicDecaySeq`).
- Supporting biological and algorithmic models from Sections 2.1, 2.2, 3.2, and Appendix A: the discrete competing-subpopulation selection model and competitive exclusion theorem (`popStep`, `popOrbit`, `tendsto_popOrbit_unique_max`), Fourier and five-phase piecewise linear diel vertical migration (DVM) trajectories, the three-stage von-Foerster characteristic eigenvalue equation (`SatisfiesCharacteristicEq`, `dominantCharacteristicRoot`, `re_le_dominantCharacteristicRoot`), and the simplified finite-box Cauchy-kernel SoFA process (`simplifiedSoFALaw`) with `fastSchedule` feasibility.
- Compiling counterexamples and adjusted formulations for three proof-step inequalities in Section 3.1 (detailed in `## Formalization Notes`).

**Out of scope / not formalized:**
- Empirical MATLAB numerical simulations, parameter calibrations omitted from the source text (referencing Table 1 of Morozov et al., 2019), comparative runs against ESCH/CRS/MLSL, and numerical plots (Figures 1–4 of the preprint; image files are not included in the source archive).

## Source-to-Module Mapping

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2.1 (`sec:Algorithm`): $\ell^2$, $\Pi(a,c)$, $f(r)$, $\Pi_{k+1}$ | [`HilbertBox.lean`](Papers/arxiv_2101_01485/HilbertBox.lean) | `Ell2`, `hilbertCube`, `isCompact_hilbertCube`, `finBox`, `embedBox`, `auxExponent`, `harmonicDecaySeq` |
| Section 2.2 (`Def:Function_Error`, `def:Probability_of_Convergence`) | [`HilbertBox.lean`](Papers/arxiv_2101_01485/HilbertBox.lean) | `functionError`, `probConvergence`, `exists_ball_measureReal_le_probConvergence` |
| Section 2.1 Remark 2 (subpopulation selection) | [`DVMModels.lean`](Papers/arxiv_2101_01485/DVMModels.lean) | `popStep`, `popOrbit`, `popOrbit_eq_explicit`, `tendsto_popOrbit_unique_max`, `selectionProb` |
| Section 2.1 Remark 1, Appendix A, Section 3.2 (`fastSchedule`) | [`DVMModels.lean`](Papers/arxiv_2101_01485/DVMModels.lean) | `cauchyWeight`, `cauchyBoxMeasure`, `simplifiedSoFAStepKernel`, `simplifiedSoFALaw`, `fastSchedule`, `simplifiedSoFAUniformLaw_fastSchedule_feasible` |
| Section 2.2 (`eq:fitness1`, `eq:fitness`, `eq:fouier`, `eq:linear`) | [`DVMModels.lean`](Papers/arxiv_2101_01485/DVMModels.lean) | `fourierTrajectory`, `piecewiseLinearTrajectory`, `SatisfiesCharacteristicEq`, `dominantCharacteristicRoot`, `re_le_dominantCharacteristicRoot`, `evolutionaryFitness` |
| Section 2.1 Steps 1–5 (`eq:probability`) | [`SoFAProcess.lean`](Papers/arxiv_2101_01485/SoFAProcess.lean) | `gaussWeight`, `gaussCoordMeasure`, `gaussBoxMeasure`, `gaussBoxMeasure_eq_jointWithDensity`, `sofaMutationMeasure`, `sofaInitialMeasure`, `sofaStepKernel`, `sofaLaw`, `ae_mem_hilbertCube_sofaLaw` |
| Section 3.1 (`sec:proof`, lines 318, 347, 354–368) | [`Errata.lean`](Papers/arxiv_2101_01485/Errata.lean) | `erratum_line318_boundary_counterexample`, `line318_repaired_bound`, `erratum_line347_hilbertCube_counterexample`, `line347_repaired_bound`, `erratum_line359_368_erf_limit_and_ineq`, `erratum_line354_missing_sqrt2_counterexample`, `line356_repaired_uniform_interior_tendsto` |
| Section 3.1 Theorem 1 (`sec:proof`, lines 299–328) | [`Theorem1.lean`](Papers/arxiv_2101_01485/Theorem1.lean) | `omegaBox`, `muStar`, `sofaStepKernel_omegaBox_ge`, `sofaLaw_miss_omegaBox_le`, `tendsto_sofaLaw_hit_ball_one`, `ae_dense_range_sofaLaw`, `ae_closure_range_eq_hilbertCube_sofaLaw` |
| Section 3.1 Theorem 2 (`sec:proof`, lines 330–369) | [`Theorem2.lean`](Papers/arxiv_2101_01485/Theorem2.lean) | `omegaHalf`, `tendsto_sofaLaw_mem_ball_maximizer`, `tendsto_probConvergence_sofaLaw`, `tendsto_sofaLaw_mem_ball_unique_max`, `nonvacuous_sofa_harmonicDecaySeq` |
| Umbrella module | [`../arxiv-2101.01485.lean`](Papers/arxiv_2101_01485/) | Re-exports all six submodules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2101_01485'
```
