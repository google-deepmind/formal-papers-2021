# Formalization of *SVRG Meets AdaGrad: Painless Variance Reduction* (`arXiv:2102.09645v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benjamin Dubois-Taine, Sharan Vaswani, Reza Babanezhad, Mark Schmidt, and Simon Lacoste-Julien, *"SVRG Meets AdaGrad: Painless Variance Reduction"* (`arXiv:2102.09645v2`).

## Scope

- The formalization covers 100% of the compiled mathematical definitions, algorithms, lemmas, propositions, theorems, and corollaries up to `\end{document}` in the source archive, covering the scalar, diagonal, and full-matrix variants of AdaGrad and AdaSVRG.
- Heuristic algorithms without theorem statements in the paper (`alg:adasvrg-at-test` and `alg:hybrid`) are faithfully defined in `Defs.lean`, while empirical benchmarks, step-size heuristics, and experimental figures in Section 5 (`Experiments.tex`), Appendix B (`Interpolation.tex`), and Appendix L (`Additional-Experiments.tex`) lie outside formal proof scope.
- Six compiled-source mathematical discrepancies are documented with explicit counterexamples and amended theorem statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2102_09645/Defs.lean) | Constants (`adaRho`, `adaRhoPrime`, `adaNu*`, `adaPhaseT0*`), `AdaVariant`, `svrgGrad`, `adaSVRG*`, `multiStageAdaSVRG`, `adaGradInner*`, `adaSVRGAdaptiveExpectation`, `adaSVRGAdaptiveTerm`, `hybridAdaGradAdaSVRG`, `unifMeasure`, and expectation/Jensen helpers |
| [`HelperLemmas.lean`](Papers/arxiv_2102_09645/HelperLemmas.lean) | `lem:quad_ineq`, Duchi–Hazan–Singer (2011) Lemma 8 (`duchi_lemma_8`), `lem:telescoping`, `lem:trace-ineq`, Kovalev et al. (2020) SVRG variance bound (`svrgGrad_expected_norm_sq_le`), and generic `m`-step AdaGrad trajectory bounds |
| [`Counterexample.lean`](Papers/arxiv_2102_09645/Counterexample.lean) | `alg:SVRG-Armijo` (`svrgArmijo*`) and 1-dimensional Armijo counterexample (`prop:line-search-counterexample`) |
| [`AdaSVRG.lean`](Papers/arxiv_2102_09645/AdaSVRG.lean) | `lemma:adasvrg-outerloop`, `lemma:adasvrg-outerloop-general`, `apdx:prop:adasvrg`, `thm:adasvrg-main`, `thm:adasvrg-main-general`, complexity corollaries, and `thm:adasvrg-doubling` |
| [`PhaseTransition.lean`](Papers/arxiv_2102_09645/PhaseTransition.lean) | `thm:phase_trns`, `thm:phase_trns-general`, and `cor:phase_trns` across deterministic, pre-transition, and post-transition regimes |
| [`AdaptiveTermination.lean`](Papers/arxiv_2102_09645/AdaptiveTermination.lean) | `thm:adasvrg-at` and `thm:adasvrg-at-general` (cases `b1` and `b2`), plus non-vacuity joint domain witness (`exists_nontrivial_joint_witness`) |
| [`ErrorWitnesses.lean`](Papers/arxiv_2102_09645/ErrorWitnesses.lean) | Formal counterexamples for all six discrepancies recorded in `## Formalization Notes` |

## Paper-to-Lean Theorem Index

| Paper Reference | Formalization (`namespace Papers.arxiv_2102_09645`) | Notes |
|:--- |:--- |:--- |
| `prop:line-search-counterexample` (`Problem-Setup.tex:20-26`, `Proofs-Counterexample.tex:23-25`) | `prop_line_search_counterexample`, `prop_line_search_counterexample_of_le`, `prop_line_search_counterexample_trajectory` | Uses component $f_{i_t}$ Armijo per `alg:SVRG-Armijo` |
| `alg:adasvrg`, `alg:adasvrg-general`, `alg:ms-adasvrg` (`AdaSVRG.tex`, `Proofs-AdaSVRG.tex`) | `adaSVRGOuter`, `adaSVRGOuterSeq`, `adaSVRGAvg`, `multiStageAdaSVRG`, `multiStageGradCalls` | Scalar, diagonal, and full-matrix variants |
| `lemma:adasvrg-outerloop`, `lemma:adasvrg-outerloop-general` (`AdaSVRG.tex:56-62`, `Proofs-AdaSVRG.tex:36-46, 116`) | `lemma_adasvrg_outerloop_scalar`, `lemma_adasvrg_outerloop_matrix` | Repairs component convexity, $\nabla f(w^*) = 0$, and missing $\rho'$ factor |
| `apdx:prop:adasvrg` (`Proofs-AdaSVRG.tex:130-141`) | `apdx_prop_adasvrg_scalar`, `apdx_prop_adasvrg_matrix_sharp`, `apdx_prop_adasvrg_matrix` | Both sharper $1\cdot\rho'$ and paper $2\cdot\rho'$ forms |
| `thm:adasvrg-main`, `thm:adasvrg-main-general` (`AdaSVRG.tex:70-77`, `Proofs-AdaSVRG.tex:212-223`) | `thm_adasvrg_main_scalar`, `thm_adasvrg_main_matrix` | $m = n$, $1 \leq K \leq n$ |
| Complexity Corollary (`Proofs-AdaSVRG.tex:244-246`) | `cor_adasvrg_main_complexity_scalar`, `cor_adasvrg_main_complexity_matrix` | Explicit $K = \lceil c / \varepsilon \rceil$ complexity |
| `thm:adasvrg-doubling` (`AdaSVRG.tex:85-88`, `Proofs-AdaSVRG.tex:280-282`) | `thm_adasvrg_doubling_scalar`, `thm_adasvrg_doubling_matrix` | Suboptimality and gradient call bounds for $0 < \varepsilon \leq 1$, $K \geq 3$ |
| `thm:adasvrg-at`, `thm:adasvrg-at-general` (`Adaptive-Termination.tex:7-13`, `Proofs-AdaSVRG.tex:440-447`) | `thm_adasvrg_at_b1_scalar`, `thm_adasvrg_at_b1_matrix`, `thm_adasvrg_at_b1_*_of_ge`, `thm_adasvrg_at_b2_scalar`, `thm_adasvrg_at_b2_matrix` | Repaired `max` bound for `(b1)` and Markov expectation bound for `(b2)` |
| `thm:phase_trns`, `thm:phase_trns-general` (`Adaptive-Termination.tex:25-29`, `Proofs-Adaptive-termination.tex:6-11`) | `thm_phase_trns_scalar_master`, `thm_phase_trns_scalar`, `thm_phase_trns_matrix_master`, `thm_phase_trns_matrix` | Covers $\sigma = 0$, $t \leq T_0$, and $O(1 + \sqrt{t - T_0})$ for $t \geq T_0$ |
| `cor:phase_trns` (`Adaptive-Termination.tex:32`, `Proofs-Adaptive-termination.tex:189-199`) | `cor_phase_trns_scalar_master`, `cor_phase_trns_scalar`, `cor_phase_trns_matrix_master`, `cor_phase_trns_matrix` | Direct Kovalev bound for AdaSVRG inner loop |
| `alg:adasvrg-at-test`, `alg:hybrid` (`Adaptive-Termination.tex:38-62`, `Interpolation.tex:4-27`) | `adaSVRGStopTime`, `adaSVRGAdaptiveTerm`, `hybridSwitchTime`, `hybridAdaGradAdaSVRG` | Heuristic stopping-time algorithms |
| `lem:telescoping`, `lem:trace-ineq`, `lem:quad_ineq` (`Proofs-Helper-lemmas.tex:4-178`) | `lem_telescoping_*`, `lem_trace_ineq_*`, `lem_quad_ineq`, `duchi_lemma_8` | Full elementary proofs under standard Lean axioms |
| Joint non-vacuity & formalization notes witnesses | `exists_nontrivial_joint_witness`, `erratum_*` | Verified non-empty domain witness and all 6 formalization notes disproofs |

## Formalization Notes

The notes below record compiled mathematical discrepancies identified in *SVRG Meets AdaGrad: Painless Variance Reduction* (`arXiv:2102.09645v2`) together with explicit formal counterexamples in `Papers.arxiv_2102_09645.ErrorWitnesses` and the sharp amended statements formalized across the project modules.

1. **Missing individual component convexity for the SVRG variance bound (`Problem-Setup.tex:6`, `Proofs-AdaSVRG.tex:94-97`)**
   - **Note**: Section 2 states that individual component functions $f_i$ need not be convex as long as their average $f = \frac{1}{n}\sum_{i=1}^n f_i$ is convex, while `Proofs-AdaSVRG.tex:96` invokes the Kovalev et al. (2020) bound $\mathbb{E}\|g_t\|^2 \leq 4 L_{\max}(f(w_k) - f^*) + 4 L_{\max}(f(x_t) - f^*)$. Without convexity of each $f_i$, this variance bound does not hold.
   - **Counterexample (`erratum_kovalev_without_component_convexity`)**: On $\mathbb{R}$ ($n = 2$, $X = [-1, 1]$) with $f_0(u) = -u^2$, $f_1(u) = \frac{101}{100} u^2$, $f(u) = \frac{1}{200} u^2$ (globally convex and $\frac{202}{100}$-smooth with global minimizer $w^* = 0$), taking $w = 0$ and $x = 1$ gives $\frac{1}{2} \sum_{i=0}^1 \|g_i\|^2 = \frac{40402}{10000} > \frac{404}{10000} = 4 L_{\max}(f(w) - f^*) + 4 L_{\max}(f(x) - f^*)$.
   - **Formalization**: Require `∀ i : Fin n, ConvexOn ℝ univ (f i)` in `svrgGrad_expected_norm_sq_le` and all SVRG-based theorems (`AdaSVRG`, `PhaseTransition`, `AdaptiveTermination`).

2. **Constrained minimizer $w^* \in X$ without unconstrained optimality $\nabla f(w^*) = 0$ (`Problem-Setup.tex:6`, `AdaSVRG.tex`, `Adaptive-Termination.tex`)**
   - **Note**: Section 2 assumes that $w^* \in X$ minimizes $f$ over the compact convex constraint set $X$, without explicitly stating unconstrained global optimality $\nabla f(w^*) = 0$ on $\mathbb{R}^d$. The smoothness bounds $\frac{1}{2L_{\max}} \|\nabla f_i(x) - \nabla f_i(w^*)\|^2$ and $\|\nabla f(x)\|^2 \leq 2 L_{\max}(f(x) - f^*)$ used in the proofs require $\nabla f(w^*) = 0$, so `lemma:adasvrg-outerloop`, `thm:adasvrg-main`, and `thm:phase_trns` do not hold as stated when $\nabla f(w^*) \neq 0$.
   - **Counterexample (`erratum_constrained_minimizer_breaks_adasvrg`)**: For $n = 1, d = 1$, $X = [0, 1]$, $f_0(x) = 100 x + \frac{1}{2} x^2$ (1-smooth, convex, constrained minimizer $w^* = 0 \in X$, $w_0 = 1$, $\eta = (\sqrt{2})^{-1}$, stochastic variance $\sigma = 0$), the stated bounds fail for `lemma:adasvrg-outerloop` ($m = 1$ and $m = 2$), `thm:adasvrg-main` ($m = n = 1, K = 1$), and `thm:phase_trns` (at $T = 1$ and asymptotically, since $\mathbb{E}\|G_T\|_* \geq 100 \sqrt{T} \to \infty$).
   - **Formalization**: Require `IsMinOn (TauCeti.finiteSumObj f) univ wStar` together with `wStar ∈ X` in all convergence and phase-transition theorems.

3. **Missing factor $\rho'$ in the matrix/diagonal outer-loop lemma (`Proofs-AdaSVRG.tex:43` vs. `Proofs-AdaSVRG.tex:116`)**
   - **Note**: In `lemma:adasvrg-outerloop-general` (`Proofs-AdaSVRG.tex:43`), the constant numerator for the diagonal and full-matrix variants is written as $(\rho')^2 + \sqrt{\frac{d\delta}{4L_{\max}}}$, omitting the factor $\rho'$ present at the conclusion of the paper's own proof (`Proofs-AdaSVRG.tex:116`: $\tau^2 + \tau\sqrt{b / (4 L_{\max})}$ with $\tau = \rho'$).
   - **Counterexample (`erratum_outerloop_general_missing_rho_prime`)**: For $d = 1, n = 1$, $X = [-1, 1]$ ($D = 2$), $f_0(x) = 500 x^2$ ($L_{\max} = 1000$, $w^* = 0$), $w = 1$, $\eta = 1$, $\delta = 10^{16}$, and $m = 10000$, every inner iterate remains in $[9/10, 1]$ for both `.full` and `.diag`, yielding $\mathbb{E}[f(w_1) - f^*] \geq 405 > 210 > ((\rho')^2 + \sqrt{d\delta/(4 L_{\max})})/m + \rho' \sqrt{f(w) - f^*}/\sqrt{m}$.
   - **Formalization**: Formalize `lemma_adasvrg_outerloop_matrix` with the proof-derived numerator $(\rho')^2 + \rho' \sqrt{d\delta / (4 L_{\max})}$. (In `apdx:prop:adasvrg` and `thm:adasvrg-doubling`, the factor $\rho'$ is present in the paper; furthermore, keeping $4(b/(4L_{\max})) = b/L_{\max}$ at `Proofs-AdaSVRG.tex:164` establishes `thm:adasvrg-doubling` with exact constant $(\rho')^2(1+\sqrt{5}) + \rho'\sqrt{d\delta / L_{\max}}$ as stated in `Proofs-AdaSVRG.tex:281`.)

4. **Missing $\varepsilon \leq \mathbb{E}[f(w_k) - f^*]$ side condition in `thm:adasvrg-at` case (b1) (`Adaptive-Termination.tex:8-11`, `Proofs-AdaSVRG.tex:441-444, 490`)**
   - **Note**: Theorem `thm:adasvrg-at` (and `thm:adasvrg-at-general`) case (b1) claims $\mathbb{E}[f(w_K) - f^*] \leq (3/4)^K (f(w_0) - f^*)$ unconditionally for fixed inner-loop length $m_k = \lceil \nu / \varepsilon \rceil$, whereas the proof (`Proofs-AdaSVRG.tex:490`) relies on $\varepsilon \leq \mathbb{E}[f(w_k) - f^*]$. Once the error approaches $\varepsilon$, or initially when $\varepsilon > f(w_0) - f^*$, linear contraction below $\frac{3}{4}\varepsilon$ cannot hold unconditionally.
   - **Counterexample (`erratum_adaptive_termination_b1_unconditional`)**: For $n = 2, d = 1$, $X = [-1, 1]$, $f_i(x) = (x \mp 1)^2 / 2$, $w_0 = 1$, $\eta = \sqrt{2}$, $\nu = 128$, and $\varepsilon = 128$ ($m = \lceil \nu/\varepsilon \rceil = 1$, $K = 1$), $\mathbb{E}[f(w_1) - f^*] = \frac{1}{2} > \frac{3}{8} = (3/4)^1 (f(w_0) - f^*)$.
   - **Formalization**: Prove the unconditional sharp bound $\mathbb{E}[f(w_K) - f^*] \leq \max\bigl((3/4)^K (f(w_0) - f^*),\, \frac{3}{4}\varepsilon\bigr)$ in `thm_adasvrg_at_b1_*`, alongside the conditional `(3/4)^K (f w₀ - f*)` rate under `∀ k < K, ε ≤ E[f w_k - f*]` in `thm_adasvrg_at_b1_*_of_ge`.

5. **Phase-transition $O(\sqrt{t - T_0})$ bound at $t = T_0$ (`Adaptive-Termination.tex:28`, `Proofs-Adaptive-termination.tex:9, 98-106`)**
   - **Note**: `thm:phase_trns` and `thm:phase_trns-general` write $\mathbb{E}\|G_t\|_* = O(\sqrt{t - T_0})$ for $t \geq T_0$ (and similarly `cor:phase_trns` at `Proofs-Adaptive-termination.tex:196`). When $t = T_0 \in \mathbb{N}$ and $\mathbb{E}\|G_{T_0}\|_* > 0$, $\sqrt{t - T_0} = 0$ so no constant multiple of $\sqrt{t - T_0}$ can upper-bound $\mathbb{E}\|G_{T_0}\|_*$.
   - **Counterexample (`erratum_phase_trns_at_T0`)**: For $n = 2, d = 1$, $X = [-1, 1]$, $f_i(x) = (x \mp 1)^2 / 2$, $x_0 = 0$, $\eta = \sqrt{2}$, and $\sigma^2 = 1$, we have $T_0 = \rho^2 L_{\max} / \sigma^2 = 32$, whereas $\mathbb{E}\|G_{32}\|_* \geq 1 > 0 = C \sqrt{32 - T_0}$ for every $C \in \mathbb{R}$.
   - **Formalization**: Formalize the proved $O(1 + \sqrt{t - T_0})$ and $O(\sqrt{t})$ bounds for $t \geq T_0$ in `thm_phase_trns_*` and `cor_phase_trns_*` (following `Proofs-Adaptive-termination.tex:98-106`).

6. **Full-objective vs. component Armijo condition in `prop:line-search-counterexample` (`Problem-Setup.tex:23` vs. `Proofs-Counterexample.tex:16`)**
   - **Note**: Section 2 writes the Armijo condition on the full objective $f(x_t - \eta_t g_t) \leq f(x_t) - c\eta_t \|g_t\|^2$, whereas `alg:SVRG-Armijo` (`Proofs-Counterexample.tex:16`) and its proof test the sampled component $f_{i_t}(x_t - \eta_t g_t) \leq f_{i_t}(x_t) - c\eta_t \|g_t\|^2$. On the paper's quadratic construction $f(x) = a(x^2 + 1)$, testing the full objective $f$ yields linear progress whenever $0 < c < 1$.
   - **Counterexample (`erratum_armijo_full_obj_misprint`)**: On $f_i(x) = a(x \mp 1)^2$ with $c = 1/2$, full-objective Armijo gives $|x_{\mathrm{next}}| < |x|$ for every $x \neq 0$ and $\eta_{\max} > 0$ (and $x_{\mathrm{next}} = 0$ whenever $\eta_{\max} \geq \frac{1}{2a}$).
   - **Formalization**: Formalize `alg:SVRG-Armijo` and `prop:line-search-counterexample` in `Counterexample.lean` using the component condition $f_{i_t}$ from Appendix K (`Proofs-Counterexample.tex:16`).

## Source & Attribution

- **Title**: *SVRG Meets AdaGrad: Painless Variance Reduction*
- **Author(s)**: Benjamin Dubois-Taine, Sharan Vaswani, Reza Babanezhad, Mark Schmidt, Simon Lacoste-Julien
- **Copyright**: Copyright © 2021 Benjamin Dubois-Taine, Sharan Vaswani, Reza Babanezhad, Mark Schmidt, Simon Lacoste-Julien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09645 (`arXiv:2102.09645v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
