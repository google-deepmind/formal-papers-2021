# Formalization of *A derivative-free approach to optimal control problems with a piecewise constant Mayer cost function*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pierre-Yves Bouchet, Charles Audet, and Loïc Bourdin, *A derivative-free approach to optimal control problems with a piecewise constant Mayer cost function* (`arXiv:2112.00413v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`, 2021-12-01).

### 1. Sign restriction in Example 2.10 (`manuscript.tex` line 713)

- **Compiled source statement**: In Section 2.3, building on Example 2.8 (`\varphi(y, z) = \lvert y \rvert + z^2`, `c(y, z) = (1 - y - z, 1 - y + z)`), Example 2.10 states that for any `y < 1`, Subproblem `\S(y)` is infeasible and the two-phase numerical procedure returns `\tilde{\mu}_y = 2(1 - y)^2` and `\varphi(y, \tilde{z}^*_y) = y`.
- **Note**: For every `y < 1`, the unique Phase-1 and Phase-2 minimizer is `\tilde{z}^*_y = 0`, giving `\varphi(y, \tilde{z}^*_y) = \lvert y \rvert`. While this agrees with `y` along `[0, 1)` (including the descent path from `y = 0` toward `y = 1` discussed in the subsequent sentences), it equals `-y \neq y` whenever `y < 0`.
- **Lean formalization & counterexample**: In [`GenericReformulation.lean`](Papers/arxiv_2112_00413/GenericReformulation.lean), `example2_10_twoPhase_exact` proves the exact general formula `\varphi(y, 0) = \lvert y \rvert` for all `y < 1` together with `\varphi(y, 0) = y` restricted to `y \in [0, 1)`. `example2_10_neg_y_counterexample` constructs the concrete witness `y = -1 < 1` where `\S(y)` is infeasible, `z = 0` is the unique Phase-2 minimizer, and `\varphi(-1, 0) = 1 \neq -1`.

### 2. Interval-length and parameter hypotheses in Remark 3.1 (`manuscript.tex` lines 918–926)

- **Compiled source statement**: For integers `a < b` and parameter `\tau > 0`, Remark 3.1 defines
  $$\lfloor x \rfloor_{\tau; a, b} = a + \sum_{q = a + 1}^{b - 1} \exp(-e^{-\tau(x - q)})$$
  and states that `\lfloor \cdot \rfloor_{\tau; a, b}` is not constant on the intervals `[q, q + 1)` (`q \in \mathbb{Z}`) and does not reach integer values when `x \in \mathbb{Z}`.
- **Discrepancies**:
  1. **Degenerate integer span (`b = a + 1`)**: Although `a < a + 1`, the summation range `\ll a + 1, b - 1 \rr` is empty, so `\lfloor x \rfloor_{\tau; a, a + 1} = a` identically on `\mathbb{R}`—in particular, it is constant on every `[q, q + 1)` and takes integer value `a` everywhere.
  2. **Small strengthening factor `\tau > 0` (`a + 2 \le b`)**: Even when `b - a \ge 2`, e.g. `(a, b) = (0, 3)` at `x = 2 \in \mathbb{Z}`, choosing `\tau = -\ln(-\ln(1 - e^{-1})) > 0` gives `\exp(-e^{-\tau}) + \exp(-1) = (1 - e^{-1}) + e^{-1} = 1`, so `\lfloor 2 \rfloor_{\tau; 0, 3} = 1 \in \mathbb{Z}`.
- **Lean formalization & counterexamples**: Both counterexamples are formalized in [`SmoothFloor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/SmoothFloor.lean) and re-exported in [`SmoothingAndRK4.lean`](Papers/arxiv_2112_00413/SmoothingAndRK4.lean) as `remark3_1_succ_const_and_int_counterexample` (`b = a + 1`) and `remark3_1_small_tau_int_counterexample` (`a = 0, b = 3, x = 2`). Under the sharpened hypotheses `a + 2 \le b` (for non-constancy, `smoothFloor_not_constOn_unit_interval`) and `(b - a - 1) \exp(-\tau) \le \exp(-1)` (for non-integrality on `\mathbb{Z}`, `smoothFloor_not_int_at_integers`, and `smoothFloor_tau75_not_int` at the benchmark parameter `\tau = 75` for `b - a - 1 \le 2^{74}`), both claims hold in full.

## Source & Attribution

- **Title**: *A derivative-free approach to optimal control problems with a piecewise constant Mayer cost function*
- **Author(s)**: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin (`P. -Y. Bouchet, C. Audet, L. Bourdin`)
- **Copyright**: Copyright © 2021 Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.00413 (`arXiv:2112.00413v1`, submitted 2021-12-01; `arXiv math.OC (2021)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All definitions, characterizations, equivalence propositions, structural examples, counterexamples, $C^\infty$ floor-smoothing estimates, RK4 and left-rectangle discretization bridges, and analytical/qualitative benchmark properties across Sections 1–4 of `manuscript.tex` (`arXiv:2112.00413v1`) are formalized in `Papers.arxiv_2112_00413`.
- **Source figures, solver outputs & non-mathematical prose notes**:
  - The external figure files referenced by `\includegraphics` (`Figures/*.pdf`) are not included in the source archive. For Figure 1(b), the piecewise-constant vs. Lagrange trade-off and truncation sensitivity statements in Section 1.1 are witnessed by explicitly constructed admissible trajectories (`fig1_plateau_cost_comparison`, `fig1_constrained_optimality_and_truncation`). For the first Zermelo problem (Section 4.2, Figure 3), structural shore-infeasibility is proved generally for every stream field satisfying `s₂ ≤ 0` on the upper half of the river (`zermelo1_uncontrolled_infeasible_of_upper_repel`) and instantiated on the explicit qualitative repelling stream `zermeloRepellingStream` (`zermelo1_repellingStream_continuous_witness`, `zermelo1_repellingStream_rk4_uncontrolled_infeasible`).
  - Empirical `JuMP`/`Ipopt`/`NOMAD` solver execution logs and numerical timing comparisons in Section 4 are computational experiments rather than mathematical theorems; for the Lotka–Volterra `R^{\{N\}}` solver-trapping phenomenon in Section 4.4, `isSubproblemFeasible_glue_midFinal` and `lotkaVolterraDiscrete_subproblem_glue` formalize the underlying mathematical gluing property showing why `S(0, X₀, N, X_N)` remains feasible whenever the two half-horizon subproblems of `R^{\{N/2, N\}}` are feasible.
  - Two minor typographical notation slips in `manuscript.tex` (`\ell_k : \R^n \to \R` at line 750 instead of `\R^n \times \R^m \to \R`, and `(x_{\lambda_i})_{i=1}^p` at line 853 instead of `r`) are corrected directly in `DiscreteControlProblem` and `ControlReformulation.lean` without requiring separate formalization notes; two differences from the source statements with counterexamples are documented in `## Formalization Notes`.

## Module Overview

- [`Defs.lean`](Papers/arxiv_2112_00413/Defs.lean): Euclidean splitting/flattening equivalences, weighted Euclidean norm, `plateaus`, `SingularNLP`, two-phase subproblem predicates, `BolzaControlProblem`, and `DiscreteControlProblem`.
- [`Motivation.lean`](Papers/arxiv_2112_00413/Motivation.lean): Section 1 continuous Bolza motivation problem `(P_Motiv)`, annular plateaus, same-plateau Lagrange ordering, and Figure 1(b) witnesses.
- [`GenericReformulation.lean`](Papers/arxiv_2112_00413/GenericReformulation.lean): Section 2 generic singular optimization reformulation (`ε`-feasibility, Propositions 2.4 and 2.9, Examples 2.5–2.8, and Section 2.3 two-phase subproblem resolution and Example 2.10).
- [`ControlPartition.lean`](Papers/arxiv_2112_00413/ControlPartition.lean): Section 3.1 partition grids, `(R^\Lambda)` predicates, `partitionControlCLE`, `toSingularNLP` embedding, and block extraction/assembly equivalences.
- [`ControlReformulation.lean`](Papers/arxiv_2112_00413/ControlReformulation.lean): Section 3.1 subproblem-product correspondence, general `(R^\Lambda)` equivalence theorems, specializations `R^{\ll 1, N \rr}`, `R^{\{N\}}`, `R^{\{N/2, N\}}`, and joint non-vacuity witness.
- [`SmoothingAndRK4.lean`](Papers/arxiv_2112_00413/SmoothingAndRK4.lean): Section 3.2 uncontrolled trajectory initialization, reduced DFBBO equivalence, $C^\infty$ truncated floor smoothing (including sharpness counterexamples), and Section 4 RK4 + left-rectangle discretization.
- [`BenchmarkOscillator.lean`](Papers/arxiv_2112_00413/BenchmarkOscillator.lean): AC-to-ODE and path-constraint bridges together with Section 4.1 truncated harmonic oscillator (`harmonicOscillatorBolza`, `harmonicOscillatorDiscrete`).
- [`BenchmarkZermeloLV.lean`](Papers/arxiv_2112_00413/BenchmarkZermeloLV.lean): Sections 4.2–4.4 Zermelo river-crossing problems (`zermelo1Bolza`, `zermelo2Bolza`) and Lotka–Volterra stabilization (`lotkaVolterraBolza`, periodicity, RK4 equilibrium invariance, and subproblem gluing).
