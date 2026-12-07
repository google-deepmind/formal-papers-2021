# Asynchronous Stochastic Optimization Robust to Arbitrary Delays (`arXiv:2106.11879v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:2106.11879v2` (submitted 2021-06-22: `arxiv_main.tex`, `paper_main.tex`, `experiments.tex`, `supplementary_neurips.tex`). Every amended statement and accompanying counterexample in `Papers.arxiv_2106_11879.ErrataAndWitnesses` is verified under standard Lean axioms.

---

### 1. Inner-Product Typo in Smooth Convex Inequality (``, `supplementary_neurips.tex:89`)

- **Source text (`arXiv:2106.11879v2`, `supplementary_neurips.tex:86-91`)**: Equation (`eq:convex-fact`) writes
  $$\frac{1}{2\beta}\|\nabla f(x)\|^2 \le f(x) - f(x_\star) \le \nabla f(x) \cdot (f(x) - f(x_\star)).$$
- **Note**: For dimension $d \ge 2$, $\nabla f(x) \in \mathbb{R}^d$ whereas $f(x) - f(x_\star) \in \mathbb{R}$, so the dot product on the right-hand side has mismatched dimensions. Even in dimension $d = 1$, where the product is scalar multiplication, the inequality fails: for $f(z) = z^2$ ($\beta = 2$, $x_\star = 0$) at $x = 1/4$, we have $f(x) - f(x_\star) = 1/16 > 1/32 = \nabla f(x)(f(x) - f(x_\star))$. As used later in `supplementary_neurips.tex:149`, the intended standard first-order convexity bound is $f(x) - f(x_\star) \le \langle \nabla f(x), x - x_\star \rangle$.
- **Lean declarations**:
  - Amended inequality: `Papers.arxiv_2106_11879.convex_smooth_subopt_bounds` (`ConvexModel.lean`)
  - Counterexample: `Papers.arxiv_2106_11879.erratum_convex_fact_false_1d` (`ErrataAndWitnesses.lean`)

---

### 2. Threshold and Intermediate Bound in Convex Local Improvement (``, `supplementary_neurips.tex:98-118`)

- **Source text (`arXiv:2106.11879v2`, `supplementary_neurips.tex:98-118`)**: Lemma 9 (``) assumes $\|x - x'\| \le \epsilon / (4\beta)$ and states both the intermediate inequality
  $$\mathbb{E}\|x - \eta(\nabla f(x') + N) - x_\star\|^2 - \|x - x_\star\|^2 \le -\frac{\eta}{2}\|\nabla f(x')\|^2 + \frac{\eta^2}{2}(\sigma^2 + \|\nabla f(x')\|^2)$$
  and the suboptimality descent bound (``)
  $$\mathbb{E}\|x - \eta(\nabla f(x') + N) - x_\star\|^2 - \|x - x_\star\|^2 \le -\frac{\eta}{4}(f(x') - f(x_\star))$$
  whenever $f(x') - f(x_\star) > \epsilon$ and $\eta = \min\{1/(16\beta),\, \epsilon/(8\sigma^2)\}$.
- **Note**:
  1. **Staleness threshold**: Algorithm 2 (``, `supplementary_neurips.tex:26`) tests $\|x_t - x_{t-d_t}\| \le \sqrt{\epsilon / (8\beta)}$, and the proof of Lemma 9 (`supplementary_neurips.tex:171`) explicitly uses $\|x - x'\| \le \sqrt{\epsilon / (8\beta)}$. When $\epsilon > 2\beta$, the printed hypothesis $\|x - x'\| \le \epsilon / (4\beta)$ is strictly weaker than $\sqrt{\epsilon / (8\beta)}$, and both conclusions of Lemma 9 fail on $\mathbb{R}^2$: for $f(v) = \frac{1}{2}\|v\|^2$ ($\beta = 1$, $x_\star = 0$), $\epsilon = 100$, $\sigma = 1$, $\eta = \min\{1/16,\, 100/8\} = 1/16$, $x' = (15, 0)$, $x = (-10, 0)$, and fair-coin zero-mean noise $N = (\pm 1, 0)$ ($\mathbb{E}\|N\|^2 = 1 = \sigma^2$), we have $\|x - x'\| = 25 = \epsilon/(4\beta)$ and $f(x') - f(x_\star) = 225/2 > 100$, while $\mathbb{E}\|x - \eta(\nabla f(x') + N) - x_\star\|^2 - \|x - x_\star\|^2 = 2513/128 > 0$.
  2. **Intermediate quadratic expansion**: Expanding $\|x - \eta(\nabla f(x') + N) - x_\star\|^2 - \|x - x_\star\|^2$ produces $-2\eta\langle \nabla f(x'), x - x_\star \rangle + \eta^2(\|\nabla f(x')\|^2 + \mathbb{E}\|N\|^2)$ (with prefactors $2$ and $1$ rather than $1$ and $1/2$), and smoothness relates $\|\nabla f(x')\|^2$ to $f(x') - f(x_\star)$ with a $1/\beta$ factor (`supplementary_neurips.tex:149-189`). Consequently, even at $x = x' = (1, 0)$ on $\mathbb{R}^2$ for $f(v) = 50\|v\|^2$ ($\beta = 100$, $x_\star = 0$, $\epsilon = 1$, $\sigma = 1$, $\eta = \min\{1/1600,\, 1/8\} = 1/1600$) with fair-coin zero-mean noise $N = (\pm 1, 0)$, the printed intermediate bound fails (`-31/256 + 1/2560000 > -25/8 + 10001/5120000`). Using the exact expansion from the proof under Algorithm 2's threshold $\|x - x'\| \le \sqrt{\epsilon / (8\beta)}$ yields both the valid intermediate bound $(-\eta/(2\beta))\|\nabla f(x')\|^2 + \eta^2(\sigma^2 + \|\nabla f(x')\|^2)$ (for all $\eta \ge 0$) and the exact main conclusion (`eq:convex-descent`) $(-\eta/4)(f(x') - f(x_\star))$ (for $\eta = \mathrm{pickyConvexStepSize}(\beta, \epsilon, \sigma)$), leaving all downstream convex lemmas and Theorem 8 (``) unchanged.
- **Lean declarations**:
  - Amended lemmas: `Papers.arxiv_2106_11879.convex_local_improvement_pointwise`, `Papers.arxiv_2106_11879.convex_local_improvement_expectation`, `Papers.arxiv_2106_11879.convex_local_improvement_condExp` (`ConvexModel.lean`)
  - Counterexamples: `Papers.arxiv_2106_11879.erratum_convex_local_improvement_threshold_false`, `Papers.arxiv_2106_11879.erratum_convex_local_improvement_intermediate_false` (`ErrataAndWitnesses.lean`)

---

### 3. Intermediate `1/2`-Factor Step in Improvements Tradeoff Proofs (`paper_main.tex:716-718` & `supplementary_neurips.tex:415-417`)

- **Source text (`arXiv:2106.11879v2`, `paper_main.tex:716-718` and `supplementary_neurips.tex:415-417`)**: In the proofs of Lemma 5 (``) and Lemma 11 (``), after bounding $\sum_{t=1}^T a_t$ from below by $\frac{1}{2}\sum_{t \in G} (a_t + \frac{1}{2\tau}\sum_{i=t-d_t}^{t-1} a_i)$ on the set $G = \{t : d_t \le 2\tau\}$ where each summand is $\ge C$, the displayed derivation writes $\ge |G| C$, omitting the factor $1/2$.
- **Note**: While the displayed intermediate step $\frac{1}{2}\sum_{t \in G} b_t \ge |G| C$ fails for causal delays (for example, $T = 2$, causal delays $(d_0, d_1) = (0, 1)$ with $\tau = 1/2$, $C = 1$, and $(a_0, a_1) = (1, 0)$, where $G = \{0, 1\}$, both summands equal $1 \ge C$, and $\frac{1}{2}\sum_{t \in G} b_t = 1 < 2 = |G| C$), both Lemma 5 (``) and Lemma 11 (``) remain **true with their exact published constants** (`500` in the non-convex case and `1600` in the convex case) because tightening the history-drop split threshold in the parametric descent bound supplies enough slack (`1/480 \ge 1/500` in the non-convex proof and `1/1024 \ge 1/1600` in the convex proof) to absorb the factor of $1/2$ directly. Both lemmas are therefore proved in Lean with their verbatim published constants.
- **Lean declarations**:
  - Verbatim theorems: `Papers.arxiv_2106_11879.improvements_tradeoff_sum_ge`, `Papers.arxiv_2106_11879.high_noise_horizon_le` (`NonconvexAnalysis.lean`), `Papers.arxiv_2106_11879.convex_improvements_tradeoff` (`ConvexAnalysis.lean`)
  - Intermediate-step counterexample: `Papers.arxiv_2106_11879.erratum_improvements_tradeoff_half_factor_step` (`ErrataAndWitnesses.lean`)

---

### 4. Boundary and Final-Flush Details in Single-Machine Simulator (``, `supplementary_neurips.tex:502, 505, 518-530`)

- **Source text (`arXiv:2106.11879v2`, `supplementary_neurips.tex:502-531`)**: The prose accompanying Algorithm 5 (`Simulate Async`, ``) states that in a sorted sequence $Q$ produced by `Generate Async Sequence` (``), the gradient computation at stage $r$ only happens for the first appearance of $r$ (`line 502`) and during the catch-up loop `while S < r`, the stored read stage satisfies $F[S] = r' < S$ (`line 505`); Algorithm 5 (`lines 518-530`) then terminates immediately after the `for [r, w] in Q` loop.
- **Note**: When $n \ge 2$ workers start at initial stage $S = 0$ in `alg:simgen`, multiple workers can read $S = 0$ before the first write increments $S$, producing distinct pairs $(0, 0)$ and $(0, 2)$ with shared read stage $r = 0$, and at $S = 0$ the catch-up step has $F[0] = 0 = S$ (so $r' \le S$ rather than $r' < S$). Moreover, because the `while S < r` loop inside `for [r, w] in Q` only advances $S$ up to $\max_{(r, w) \in Q} r < T$, buffered writes with $w \ge \max r$ remain unapplied in $F$ when the `for` loop exits; appending the final catch-up flush (`while S < T`) applies the remaining buffered updates and makes the simulated trajectory agree identically with `pickyNonconvexIter` at all stages $0 \le t \le T$.
- **Lean declarations**:
  - Simulator with final flush & equivalence: `Papers.arxiv_2106_11879.simLoop`, `Papers.arxiv_2106_11879.simComplete`, `Papers.arxiv_2106_11879.simCompleteTrajectory_eq_pickyNonconvexIter` (`SimulationModel.lean`, `AsyncSimulation.lean`)
  - Reachable 2-worker witness (`Q = [(0, 0), (0, 2), (1, 1)]`, $T = 3$): `Papers.arxiv_2106_11879.erratum_simulateAsync_loop_incomplete` (`ErrataAndWitnesses.lean`)

## Source & Attribution

- **Title**: *Asynchronous Stochastic Optimization Robust to Arbitrary Delays*
- **Author(s)**: Alon Cohen, Amit Daniely, Yoel Drori, Tomer Koren, Mariano Schain
- **Copyright**: Copyright © 2021 Alon Cohen, Amit Daniely, Yoel Drori, Tomer Koren, Mariano Schain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11879 (`arXiv:2106.11879v2`, submitted 2021-06-22); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical definitions, algorithms, lemmas, corollaries, and convergence theorems of `arXiv:2106.11879v2`, verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or unproven conjecture hypotheses.

All declarations reside inside `namespace Papers.arxiv_2106_11879` and are stated on real Hilbert spaces `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`, generalizing finite-dimensional $\mathbb{R}^d$), using `TauCeti.HasLipschitzGrad`, `ConvexOn`, `IsMinOn`, and `MeasureTheory` probability spaces and discrete filtrations `Filtration ℕ mΩ`.

- **Formalized mathematical content**:
  - **Sections 2–4 (`paper_main.tex`)**: Smooth non-convex setup (`eq:smoothness`), arbitrary causal delay model (`IsDelayedStochasticGrad`), Picky SGD (`alg:sgd-with-delays`), stopped analysis process, local improvement lemma (`lem:loacl_improvement`, `eq:descent`), update-count lower bound (`lem:update-lower-bound`), low-noise regime (`lem:no-noise`), martingale-difference staleness bound (`lem:staleness-bound`), descent guarantee (`corr:descent-guarantee`), improvements tradeoff (`lem:improvements-tradeoff`), main non-convex convergence theorem (`thm:main`), and high-probability `1 - δ` amplification via independent repetitions.
  - **Appendix A (`supplementary_neurips.tex`, ``)**: Smooth convex Picky SGD (`alg:sgd-convex-with-delays`), smooth convex suboptimality inequalities (`eq:convex-fact`), convex local improvement (`lem:convex-loacl_improvement`, `eq:convex-descent`), low-noise regime (`lem:convex-no-noise`), convex staleness bound (`lem:convex-staleness-bound`), convex descent guarantee (`corr:convex-descent-guarantee`), convex improvements tradeoff (`lem:convex-improvements-tradeoff`), main convex convergence theorem (`thm:convex-main`), and high-probability `1 - δ` amplification.
  - **Appendix B.1 & Appendix C (`supplementary_neurips.tex`, ``, ``)**: Multi-worker schedule generator (`alg:simgen`, `alg:simgenmaster`), single-machine asynchronous simulator (`alg:simgalg`) with exact trajectory equivalence to `pickyNonconvexIter`, and lock-free distributed worker execution (`alg:sgd-with-delays-worker`) with trace-level equivalence to centralized Picky SGD and query-overhead verification.
  - **Statement discrepancies & intended-domain witnesses**: Concrete counterexamples for compiled-source statement discrepancies documented in `## Formalization Notes`, together with 2D stochastic non-vacuity witnesses (`EuclideanSpace ℝ (Fin 2)`) jointly satisfying all main-theorem hypotheses.
- **Unformalized empirical sections**: Section 5 (`experiments.tex`) and Appendix B.2 (`supplementary_neurips.tex`, lines 534–627) report empirical CIFAR-10 / ResNet56 training curves, delay histograms, and accuracy tables (`table:results`, `table:acc_results`, `fig:algs`, `fig:delay`, `fig:algstop`, `fig:algseval2`, `fig:algseval_cd`) without mathematical theorems or propositions.

## Formalization Conventions

- **0-based discrete time indexing**: Following Lean and Mathlib conventions (`Finset.range T`, `Filtration ℕ mΩ`), iteration steps are 0-indexed (`t = 0, 1, …, T - 1` with initial iterate `x 0 = x₀`), corresponding in 1-to-1 bijection to the paper's 1-indexed steps `t = 1, 2, …, T` initialized at `x₁`. Causal delays satisfy `d t ≤ t`, so the stale evaluation step is `t - d t` without out-of-bounds truncation.
- **Guarded step-size formulas**: To avoid Lean's totalized division-by-zero behavior at `σ = 0` (`x / 0 = 0`), `pickyNonconvexStepSize β ε σ` is defined piecewise as `if σ ≤ ε then 1 / (4 * β) else ε ^ 2 / (4 * β * σ ^ 2)` (equaling `(1 / (4 * β)) * min 1 (ε ^ 2 / σ ^ 2)` whenever `0 < β`, `0 < ε`, and `0 < σ`), and `pickyConvexStepSize β ε σ` is defined piecewise as `if σ ^ 2 ≤ 2 * β * ε then 1 / (16 * β) else ε / (8 * σ ^ 2)` (equaling `min (1 / (16 * β)) (ε / (8 * σ ^ 2))` whenever `0 < β` and `0 < σ`), agreeing with the paper's expressions across both positive-noise (`σ > 0`) and noiseless (`σ = 0`) regimes.
- **Parameter-server check-and-commit step**: In Appendix C (``), `ClusterStep` models each worker's server query, threshold test, conditional gradient send, and local update (`lines 4–9`) as an atomic check-and-commit turn with the parameter server.

## Module Structure & Source Correspondence

| Module | Paper Section / Labels | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_11879.lean` | Umbrella export | Re-exports all eight modules under `namespace Papers.arxiv_2106_11879` |
| `NonconvexModel.lean` | Sec. 2–3, Sec. 4 intro (`eq:smoothness`, `alg:sgd-with-delays`, `lem:loacl_improvement`, `eq:descent`) | `IsDelayedStochasticGrad`, `pickyNonconvexStepSize`, `pickyNonconvexIter`, `pickyNonconvexStoppedIter`, `local_improvement_pointwise`, `local_improvement_expectation`, `local_improvement_condExp`, `sum_nonconvexStepDrop_integral_le` |
| `NonconvexAnalysis.lean` | Sec. 3, Sec. 4.1–4.3 (`lem:update-lower-bound`, `lem:no-noise`, `lem:staleness-bound`, `corr:descent-guarantee`, `lem:improvements-tradeoff`, `thm:main`) | `update_count_lower_bound`, `failure_implies_many_updates`, `no_noise_horizon_le`, `staleness_bound_norm_sub`, `nonconvex_descent_guarantee`, `improvements_tradeoff_sum_ge`, `high_noise_horizon_le`, `picky_sgd_nonconvex_convergence`, `picky_sgd_nonconvex_high_prob_delta` |
| `ConvexModel.lean` | App. A (`alg:sgd-convex-with-delays`, `eq:convex-fact`, `lem:convex-loacl_improvement`, `eq:convex-descent`) | `pickyConvexStepSize`, `pickyConvexIter`, `pickyConvexStoppedIter`, `convex_smooth_subopt_bounds`, `convex_local_improvement_pointwise`, `convex_local_improvement_expectation`, `convex_local_improvement_condExp`, `sum_convexStepDrop_integral_le` |
| `ConvexAnalysis.lean` | App. A (`lem:convex-no-noise`, `lem:convex-staleness-bound`, `corr:convex-descent-guarantee`, `lem:convex-improvements-tradeoff`, `thm:convex-main`) | `convex_update_count_lower_bound`, `convex_no_noise_horizon_le`, `convex_staleness_bound_norm_sub`, `convex_descent_guarantee`, `convex_improvements_tradeoff`, `pickyConvex_convergence`, `pickyConvex_convergence_avgDelay`, `pickyConvex_high_prob_delta` |
| `SimulationModel.lean` | App. B.1 (`alg:simgen`, `alg:simgenmaster`, `alg:simgalg`) & App. C (`alg:sgd-with-delays-worker`) | `ValidSchedule`, `asyncTraj`, `SimGenStep`, `sortLex`, `simLoop`, `simComplete`, `simCompleteTrajectory`, `ClusterStep`, `execWorkerSched` |
| `AsyncSimulation.lean` | App. B.1 schedule generation & simulation equivalence | `simgenmaster_valid_schedule`, `simComplete_eq_asyncTraj`, `simCompleteTrajectory_eq_pickyNonconvexIter`, `witness_simGen_and_simulateAsync` |
| `WorkerCluster.lean` | App. C distributed worker equivalence | `cluster_commit_eq_pickyNonconvexIter`, `cluster_worker_no_extra_query`, `execWorkerSched_eq_pickyNonconvexIter`, `workerSched_matches_nonconvexModel` |
| `ErrataAndWitnesses.lean` | Discrepancy counterexamples & 2D witnesses | `erratum_convex_fact_false_1d`, `erratum_convex_local_improvement_threshold_false`, `erratum_convex_local_improvement_intermediate_false`, `erratum_improvements_tradeoff_half_factor_step`, `erratum_simulateAsync_loop_incomplete`, `intended_domain_nonconvex_main_witness`, `intended_domain_convex_main_witness` |
