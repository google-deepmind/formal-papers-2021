# Formalization of `arXiv:2102.03040v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes documenting printed intermediate inequalities, asymptotic terms, constants, and equalities in Dalia Popescu, Philippe Jacquet, and Bernard Mans, *Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR infrastructure* (`arXiv:2102.03040v1`), together with their Lean 4 repairs and compiling counterexamples in `Papers.arxiv_2102_03040.Errata` under all standing paper assumptions.

---

### 1. Threshold scaling in the proof of Theorem 3.1 (`Section 3.1`, line 556)

- **Printed statement (`arXiv:2102.03040v1`, Section 3.1, line 556)**: During the proof of Theorem 3.1, after defining $V_n = \lceil \log_2 \sqrt{n} \rceil$ as the smallest integer satisfying $2^{V_n} \ge \sqrt{n}$, the paper writes $V_n \ge \log_2 n$, $(q'/2)^{V_n} \le n^{-d_r/4}$, and deduces $I_n(H) \le \exp(-n^{\theta - d_r/4} p' (q'/2)^H)$ from $I_n(H) = \exp(-\rho p' (q'/2)^{V_n+H})$.
- **Mathematical note**: Since $2^{V_n} \ge \sqrt{n}$ and $V_n$ is minimal, one has $V_n \ge \frac{1}{2}\log_2 n$ (rather than $\log_2 n$) and $2^{V_n} < 2\sqrt{n}$, which yields the opposite *lower* bound $(q'/2)^{V_n} > (q'/2)\, n^{-d_r/4}$. Conversely, $(q'/2)^{V_n} \le n^{-d_r/4}$ reverses the sign needed to upper-bound $\exp(-\rho p' (q'/2)^{V_n+H})$ whenever $\sqrt{n}$ is not a power of $2$.
- **Compiling counterexample**: `Errata.counterexample_theorem31_intermediate_step` verifies `(dyadicThreshold 4 : ℝ) < Real.log 4 / Real.log 2` (`1 < 2`) and, for $n = 3$, $p' = 1/2$, $\theta = 2 > d_r/4 = 1$, $H = 0$, verifies `Real.exp (-3 ^ (2 - d_r / 4) * (1 / 2) * ((1 - 1 / 2) / 2) ^ 0) < streetIsolationUpperBound 3 ((3 : ℝ) ^ (2 : ℝ)) (1 / 2) 0` ($\exp(-3/2) < \exp(-9/8)$).
- **Amended formalization**: `SupercriticalRegime.one_sub_div_two_mul_rpow_le_pow_dyadicThreshold` and `SupercriticalRegime.expectedIsolationProb_le_harmonicIsolationSum` prove the valid scaled upper bound using $(1 - p')/2$, while `DroneConnectivity.expectedIsolationProb_le_harmonicIsolationSum_tight` proves the unscaled Equation (5) (line 560) directly via the self-similar dyadic mass bound `TwoLegVoidBounds.streetIsolationProb_le_exp_rpow`.

---

### 2. Log-periodic oscillation in Equation (6) and the Appendix (`Section 3.1` line 566; `Appendix` lines 1186–1190)

- **Printed statement (`arXiv:2102.03040v1`, Eq. (6), line 566; `Appendix`, lines 1186–1190)**:
  $$\sum_{H \ge 0} p q^H \exp(-p'(q'/2)^H y) = \frac{p (p')^{-\delta}}{\log(2/q')} \Gamma(\delta)\, y^{-\delta} (1 + o(1)) \qquad (y \to \infty).$$
- **Mathematical note**: As noted qualitatively at the end of the Appendix, the Mellin transform $f^*(s)$ has infinitely many simple poles on the abscissa $\mathrm{Re}(s) = \delta$ at $s_k = \delta + 2\pi i k / \log(2/q')$ ($k \in \mathbb{Z}$). Rather than decaying as $o(1)$, the $k \neq 0$ residues sum to a non-constant $\log(2/q')$-periodic function $\Phi(\log y)$ with $y^{\delta} f(y) = \Phi(\log y) + O(y^{-1})$.
- **Compiling counterexamples**:
  - `Errata.periodicMellinProfile_31_15_log_four_lt_zero`: at $p = 31/32$, $p' = 15/16$ ($\delta = 1$, period $\log 32$), `periodicMellinProfile (31 / 32) (15 / 16) (Real.log 4) < periodicMellinProfile (31 / 32) (15 / 16) 0`.
  - `Errata.counterexample_appendix_no_limit`: `y ^ isolationExponent p p' * harmonicIsolationSum p p' y` has no limit as $y \to \infty$ at $p = 31/32$, $p' = 15/16$.
  - `Errata.counterexample_appendix_not_tendsto_printed_constant`: the ratio to the printed leading term fails to tend to $1$.
- **Amended formalization**: `MellinAsymptotics.exists_dyadic_bounds_harmonicIsolationSum` and `MellinAsymptotics.isTheta_harmonicIsolationSum` establish uniform two-sided bounds $c_1 y^{-\delta} \le f(y) \le c_2 y^{-\delta}$ for all $y \ge 1$, and `MellinAsymptotics.isBigO_rpow_mul_harmonicIsolationSum_sub_periodicMellinProfile` proves the exact log-periodic expansion.

---

### 3. Generating-functional bounds in Lemmas 1–3 (`Section 3.1`, lines 580–602)

- **Printed Lemma 1 (`lines 580–585`)**: $P_V(u_0, \dots, u_{V-1}) \ge 1 - \frac{2^V}{\sqrt{n}}$.
  - **Mathematical note**: Along $[0, 1]$, each of the $\sum_{i < V} 2^i = 2^V - 1$ intersections excludes an interval $(x_i - R_n, x_i + R_n)$ of width $2 R_n = 2 / \sqrt{n}$, so the sharp void-measure bound is $1 - 2(2^V - 1)/\sqrt{n} \ge 1 - 2^{V+1}/\sqrt{n}$.
  - **Compiling counterexample**: `Errata.counterexample_lemma1_voidMeasure` ($n = 64$, $V = 2$, $u_i = 1/10$).
- **Printed Lemma 2 (`lines 586–594`)**: $P(u_0, \dots) \ge \prod_{V \ge V_n} u_V^{2^{V - V_n + 1}} P_{V_n}(u_0, \dots, u_{V_n - 1})$ for $u_i \le 1$.
  - **Mathematical note**: Because the coverage neighborhood $(x - R_n, x + R_n)$ has length $2 R_n$ and contains at most $\lfloor 2^{V+1} R_n \rfloor + 1$ level-$V$ dyadic midpoints, the count satisfies $N_V(x) \le 2^{V - V_n + 2}$ (rather than $2^{V - V_n + 1}$) for $V \ge V_n$.
  - **Compiling counterexample**: `Errata.counterexample_lemma2_tailExponent` ($n = 5$, $V_5 = 2$, $u_V = 1/2$ at $V = 2$ and $1$ otherwise).
- **Printed Lemma 3 (`lines 595–602`)**: $P_V(u_0, \dots, u_{V-1}) \ge u_{V-1} P_{V-1}(u_0, \dots, u_{V-2})$ for $V \le V_n$.
  - **Mathematical note**: At the boundary $V = V_n$, $2^{V_n - 1} < \sqrt{n}$ permits spacing $2^{-(V_n - 1)} < 2 / \sqrt{n}$, so two adjacent level-$(V_n - 1)$ intersections can both lie within distance $1 / \sqrt{n}$ of $x = 1/2$, giving $N_{V_n - 1}(x) \le 2$ (and $P_{V_n} \ge u_{V_n - 1}^2 P_{V_n - 1}$), while $N_{V-1}(x) \le 1$ holds for $V < V_n$.
  - **Compiling counterexample**: `Errata.counterexample_lemma3_boundaryPeeling` ($n = 9$, $V = V_9 = 2$, $u_1 = 1/2$ and $u_i = 1$ otherwise).
- **Amended formalization**: `IntersectionPgf.pgfIntersectionsTrunc_ge_one_sub`, `IntersectionPgf.pgfIntersections_ge_tprod_mul_pgfIntersectionsTrunc`, `IntersectionPgf.pgfIntersectionsTrunc_ge_sq_mul`, `IntersectionPgf.pgfIntersectionsTrunc_ge_mul_of_lt`, and `SubcriticalRegime.tendsto_coveredFraction_zero` prove Theorem 3.2 unconditionally on the sharp bounds.

---

### 4. Two-leg void bound in Lemma 5 (`Section 3.2`, lines 650–681)

- **Printed statement (`arXiv:2102.03040v1`, Section 3.2, lines 650–681)**:
  $$J(R) \le \exp\!\left(-\rho\, p' q'\, \frac{R^{d_r}}{1 + d_r/2}\right) \qquad (q' = 1 - p').$$
- **Mathematical note**: Two separate issues affect this bound:
  1. For $R > 1$, the intensity $\Lambda(\text{horizTwoLegBall})$ is bounded above by the total gNB intensity $\rho$ on $[0, 1]^2$, whereas $R^{d_r} \to \infty$ as $R \to \infty$; the valid spatial scaling uses $\min(R, 1)^{d_r}$.
  2. For $R \le 1$ as $p' \to 1$, both legs of the two-leg neighborhood contribute a factor of $q'/2 = (1 - p')/2$ through $((R/2)^{d_r/2})^2 = ((1 - p')/2)^2 R^{d_r}$, whereas the printed exponent carries only a single factor $p'(1 - p')/(1 + d_r/2)$.
- **Compiling counterexamples**:
  - `Errata.counterexample_lemma5_large_radius`: $\rho = 1$, $p' = 1/2$, $H = 0$, $j = 0$, $x = 0$, $R = 2 > 1$.
  - `Errata.counterexample_lemma5_small_radius_near_one`: $\rho = 1$, $p' = 1 - 2^{-48}$, $H = 0$, $j = 0$, $x = 0$, $R = 3/4 \le 1$.
- **Amended formalization**: `TwoLegVoidBounds.twoLegIsolationProb_le_exp_rpow` and `TwoLegVoidBounds.twoLegIsolationProb_le_exp_min_rpow` prove the sharp universal bound $\exp(-\rho ((1 - p')/2)^2 \min(R, 1)^{d_r})$ for all $\rho \ge 0$, $0 < p' < 1$, and $R \ge 0$.

---

### 5. Exact equality in Theorem 3.3 (`Section 3.2`, lines 627–632, 713–722)

- **Printed statement (`arXiv:2102.03040v1`, Theorem 3.3, line 630)**:
  $$D_n = n I_n \left(1 + \sum_{k \ge 1} (k+1)^{2 - d_F} \exp(-p' q' n^{\theta - d_r/2} k^{d_r})\right).$$
- **Mathematical note**: As reflected in the proof (`lines 713–722`), this expression is an asymptotic upper estimate rather than a finite-$n$ identity. Moreover, under the empty-infrastructure boundary convention `minCanyonDrones = 0` when $\Xi = 0$ (`Nat.sInf ∅ = 0`, which occurs with probability $e^{-\rho}$), the lower bound `expectedDrones_ge` carries a $-n e^{-\rho} = o(n I_n)$ shift and `CanyonDroneChains.expectedDrones_one` gives $D_1 = I_1 - e^{-\rho} < I_1$. Furthermore, in `DroneConnectivity.twoLegIsolationProb_truncated_le`, the repaired two-leg bound's $((1 - p')/2)^2$ exponent prefactor is multiplied by $(1/2)^{d_r} = ((1 - p')/2)^2$ from truncating $\min((k + 1) R_n, 1) \ge (k + 1) R_n / 2$, yielding the exponent constant $((1 - p')/2)^4$, and comparing the level-summed street tail to $n I_n$ carries a constant $C_1 > 0$ from Mellin oscillation.
- **Compiling counterexample**: `Errata.counterexample_theorem33_exact_equality` verifies at $n = 1$, $p = p' = 1/2$, $\theta = 2 > d_r / 4$ that the correction series converges and `expectedDrones 1 p ((1 : ℝ) ^ θ) p' < expectedIsolatedNodes 1 p ((1 : ℝ) ^ θ) p' * (1 + ∑' k, tail k)`.
- **Amended formalization**: `DroneConnectivity.exists_const_expectedDrones_le_repaired`, `DroneConnectivity.expectedDrones_ge_rpow`, and `DroneConnectivity.campbell_expectedDrones_repaired` prove the universal two-sided bounds for all $\theta > d_r / 4$, while `DroneConnectivity.expectedDrones_isEquivalent_expectedIsolatedNodes`, `DroneConnectivity.expectedDrones_isTheta_expectedIsolatedNodes_of_three_lt_dim`, and `DroneConnectivity.campbell_minCanyonDrones_ge_rpow_le` establish the $\theta > d_r / 2$ equivalence and $d_F > 3$ / power-law consequences.

---

### 6. Unit-square radius guard in Lemma 4 (`Section 3.2`, lines 635–643, Eq. (9)) and Remark 2 notation (`Section 2.2.2`, lines 475, 495)

- **Lemma 4 (`Section 3.2`, lines 635–643, Eq. (9))**: The printed one-leg bound $I(H, R) \le \exp(-\rho p' (q'/2)^H R^{d_r/2})$ holds verbatim on the unit square for $0 \le R \le 1$ (`TwoLegVoidBounds.streetIsolationProb_le_exp_rpow`), and with $\min(R, 1)^{d_r/2}$ for all $R \ge 0$ (`TwoLegVoidBounds.streetIsolationProb_le_exp_min_rpow`), whereas it fails for $R > 1$ because the total gNB intensity on $[0, 1]^2$ is bounded by $\rho$.
- **Remark 2 notation (`Section 2.2.2`, lines 475, 495)**: Equation (2) (`line 475`) includes $\rho$ inside $p(h, v)$, whereas Remark 2 (`line 495`) and `line 552` write $1 - \exp(-\rho p(h, v))$ with $\rho$ factored out. `HyperfractalProcesses` separates the normalized probability `intersectionProb p' h v` from the Poisson mean `intersectionMean ρ p' h v = ρ * intersectionProb p' h v`.

## Source & Attribution

- **Title**: *Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR infrastructure*
- **Author(s)**: Dalia Popescu, Philippe Jacquet, Bernard Mans
- **Copyright**: Copyright © 2021 Dalia Popescu, Philippe Jacquet, Bernard Mans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03040 (`arXiv:2102.03040v1`); arXiv cs.DC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the mathematical constructions, analytical estimates, phase-transition theorems, UAV canyon relay dimensioning, and garage-elimination guarantees of **Sections 2–4** and the **Appendix** of Popescu, Jacquet, and Mans (`arXiv:2102.03040v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

- **Stochastic-geometry and analytical carriers**: constructed on `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `EuclideanSpace.unitCube 2`, `TauCeti.Probability.IsPoissonRandomMeasure`, `Measure.poissonLaw`, `Measure.voidProb`, `mellin`, `MellinConvergent`, and `Complex.Gamma`.
- **Printed statement discrepancies**: where intermediate lemmas, asymptotic terms, constants, or finite-$n$ equalities in `arXiv:2102.03040v1` fail as printed, the companion Lean modules prove the repaired sharp statements and `Papers.arxiv_2102_03040.Errata` proves explicit counterexamples satisfying all standing assumptions (see `## Formalization Notes`).
- **Simulation section**: Section 5 (*Numerical Evaluations*) consists exclusively of MATLAB simulation figures and empirical plots without mathematical theorem statements; its sole mathematical remark (that zero elimination radius leaves every relay as a garage, Section 5.2) is proved in `isRemainingGarage_of_nonpos`, while the empirical plots themselves are outside formal proof scope.

## Module Structure

| Module | Mathematical Content | Source Section |
|:--- |:--- |:--- |
| [`HyperfractalGrid.lean`](Papers/arxiv_2102_03040/HyperfractalGrid.lean) | Dyadic street grid $\mathcal{X} = \bigcup_l \mathcal{X}_l$, intersections, Manhattan ($\ell_1$) & Chebyshev ($\ell_\infty$) metrics, $R_n = 1/\sqrt{n}$, dimensions $d_F, d_r$ | Section 2.1, Section 2.2 (Remarks 1 & 3) |
| [`IntersectionCounting.lean`](Papers/arxiv_2102_03040/IntersectionCounting.lean) | Open/closed perpendicular street intersection counts $N_V(x)$ and dyadic threshold bounds $V_n = \lceil \log_2 \sqrt{n} \rceil$ | Section 3.1, Section 3.2 |
| [`MellinAsymptotics.lean`](Papers/arxiv_2102_03040/MellinAsymptotics.lean) | Strip Mellin transform of the harmonic isolation sum, dyadic $\Theta(y^{-\delta})$ bounds, and log-periodic $\Phi(\log y) + O(y^{-1})$ asymptotic | Section 3.1 (Eq. (6)), Appendix |
| [`HyperfractalProcesses.lean`](Papers/arxiv_2102_03040/HyperfractalProcesses.lean) | Hyperfractal mobile Poisson process $\Phi$, gNB auxiliary Poisson process $\Phi_r$, support measure $\Xi$, and independent Bernoulli occupancy | Section 2.2.1–2.2.2 (Eqs. 1–2, Remark 2) |
| [`IsolationCampbell.lean`](Papers/arxiv_2102_03040/IsolationCampbell.lean) | One-leg/two-leg void balls, spatial canyon ball, Campbell expectation linkage for `expectedIsolatedNodes` | Section 2.2, Section 3.1–3.2 |
| [`SupercriticalRegime.lean`](Papers/arxiv_2102_03040/SupercriticalRegime.lean) | Repaired street threshold scaling, Big-$O$ isolation decay for $\theta > d_r/4$, vanishing isolated fraction | Section 3.1 (Theorem 3.1, Remark 4) |
| [`SupercriticalTheta.lean`](Papers/arxiv_2102_03040/SupercriticalTheta.lean) | Excised-interval lower bound and matching `=Θ[atTop]` isolation rates for $\theta > d_r/4$ | Section 3.1 (Theorem 3.1, Eq. (5)) |
| [`IntersectionPgf.lean`](Papers/arxiv_2102_03040/IntersectionPgf.lean) | Street-intersection PGFs `pgfIntersections` / `pgfIntersectionsTrunc` and repaired finite/tail peeling bounds | Section 3.1 (amended Lemmas 1–3) |
| [`SubcriticalRegime.lean`](Papers/arxiv_2102_03040/SubcriticalRegime.lean) | Uniform street isolation convergence to $1$ and vanishing covered fraction for $\theta < d_r/4$ | Section 3.1 (Theorem 3.2) |
| [`DroneGarages.lean`](Papers/arxiv_2102_03040/DroneGarages.lean) | Flight-to-coverage latency, bounded $k$-hop drone chains, diagonal/axis quadrant covering transfer, sequential garage elimination | Section 4 (Lemma 7, Figs. 3–4), Section 5.2 |
| [`TwoLegVoidBounds.lean`](Papers/arxiv_2102_03040/TwoLegVoidBounds.lean) | Self-similar dyadic mass bounds for one-leg and sharp repaired two-leg gNB void probabilities | Section 3.2 (Lemma 4, amended Lemma 5) |
| [`CanyonDroneChains.lean`](Papers/arxiv_2102_03040/CanyonDroneChains.lean) | Multi-hop canyon chains, two-leg Manhattan factorization, joint measurability, Campbell expected drone count, $n=1$ exact identity | Section 3.2 (Lemma 6, Theorem 3.3 setup) |
| [`DroneConnectivity.lean`](Papers/arxiv_2102_03040/DroneConnectivity.lean) | Unscaled tight isolation bound, repaired expected drone dimensioning ($\theta > d_r/4$), exponential equivalence ($\theta > d_r/2$), heavy-tail ($d_F > 3$) & power-law bounds | Section 3.1 (Eq. (5)), Section 3.2 (amended Theorem 3.3, Remarks 5–6) |
| [`Errata.lean`](Papers/arxiv_2102_03040/Errata.lean) | Compiling counterexamples to printed claims in `arXiv:2102.03040v1` | Section 3.1, Section 3.2, Appendix |
| [`../arxiv-2102.03040.lean`](Papers/arxiv_2102_03040/) | Umbrella module re-exporting all 14 paper modules | All |

## Main Formalized Results

1. **Hyperfractal Geometry & Point Processes** (`HyperfractalGrid`, `HyperfractalProcesses`, `IsolationCampbell`):
   - `mobileFractalDim_rpow`, `gnbFractalDim_rpow`, `two_lt_mobileFractalDim`, `two_lt_gnbFractalDim`: exact scaling relations $(1/2)^{d_F} = (1-p)/4$ and $(1/2)^{d_r} = ((1-p')/2)^2$.
   - `isPoissonRandomMeasure_mobilePoissonLaw`, `isPoissonRandomMeasure_gnbPoissonLaw`, `gnb_single_occupancy_prob`, `gnb_void_indepFun_of_disjoint`: Poisson point process realizations with independent Bernoulli occupancy at grid intersections.
   - `campbell_expectedIsolatedNodes`: Campbell's formula equating the joint expected count of isolated mobile points to `expectedIsolatedNodes n p ρ p'`.
2. **Supercritical & Subcritical Phase Transitions Without Drones** (`MellinAsymptotics`, `SupercriticalRegime`, `SupercriticalTheta`, `IntersectionPgf`, `SubcriticalRegime`, `DroneConnectivity`):
   - `mellin_harmonicIsolationSum`, `isTheta_harmonicIsolationSum`, `isBigO_rpow_mul_harmonicIsolationSum_sub_periodicMellinProfile`: exact Mellin transform, two-sided dyadic bounds, and log-periodic expansion $\Phi(\log y) + O(y^{-1})$ with period $\log(2/(1-p'))$.
   - `expectedIsolationProb_isTheta`, `expectedIsolatedNodes_isTheta`, `campbell_expectedIsolatedNodes_isTheta`, `tendsto_expectedIsolationProb_zero`: two-sided `=Θ[atTop]` supercritical isolation decay for $\theta > d_r/4$, plus the unscaled comparison `expectedIsolationProb_le_harmonicIsolationSum_tight`.
   - `tendsto_expectedIsolationProb_one`, `tendsto_coveredFraction_zero`: subcritical convergence of the covered mobile node fraction to $0$ for $\theta < d_r/4$.
3. **Connectivity Extension with Canyon UAV Chains** (`TwoLegVoidBounds`, `CanyonDroneChains`, `DroneConnectivity`):
   - `streetIsolationProb_le_exp_rpow`, `twoLegIsolationProb_le_exp_rpow`, `gnb_minCanyonDrones_ge_prob_le`: one-leg, repaired two-leg, and combined $k$-drone tail bounds.
   - `campbell_expectedDrones_repaired`, `expectedDrones_sub_expectedIsolatedNodes_isBigO`, `expectedDrones_div_expectedIsolatedNodes_tendsto_one`, `gnb_two_le_minCanyonDrones_prob_le`, `gnb_two_le_minCanyonDrones_cond_prob_le`: repaired $\theta > d_r/4$ upper/lower bounds and exponential convergence $D_n / (n I_n) \to 1$ for $\theta > d_r/2$.
   - `expectedDrones_isTheta_expectedIsolatedNodes_of_three_lt_dim`, `campbell_minCanyonDrones_ge_rpow_le`: $D_n = \Theta(n I_n)$ for $d_F > 3$ and $k^{2 - d_F}$ power-law tail bounds.
4. **Drone Garages and Sequential Elimination** (`DroneGarages`):
   - `exists_boundedDroneChain_iff`: equivalence between $k$-hop Manhattan drone chains and $\mathrm{manhattanDist}(\mathrm{ue}, \mathrm{gnb}) < (k + 1) R$.
   - `exists_remainingGarage_manhattan_diag`, `exists_remainingGarage_chebyshev_axis`, `exists_remainingGarage_manhattan_axis_half`, `isRemainingGarage_of_nonpos`: well-founded minimum-index descent for sequential garage elimination across diagonal $\ell_1$-cone quadrants, axis-aligned Chebyshev quadrants, and half-radius axis-aligned Manhattan quadrants.

## Verification

Build, linter, module-system, and axiom checks for this directory:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_03040'
lake exe axioms --module 'Papers.arxiv_2102_03040'
```
