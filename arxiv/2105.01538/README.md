# On SIR Epidemic Models with Feedback-Controlled Interactions and Network Effects

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On SIR epidemic models with feedback-controlled interactions and network effects* (`arXiv:2105.01538v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two local adjustments were identified when formalizing Section III of `arXiv:2105.01538v2`. Each item includes a compiling Lean 4 counterexample on the paper's actual ODE carriers satisfying all standing and local assumptions, together with the corresponding amended theorem.

### 1. Sign inversion in the crossing-abscissa equation (Section III, Theorem 2(c), Eq. (10))

- **Source location**: Section III, Theorem 2(c), Eq. (10) (`arXiv:2105.01538v2`).
- **Note**: The crossing abscissa $x(k)$ at which the uncontrolled $\beta$-SIR trajectory hits the threshold $y = k$ is printed in Eq. (10) as satisfying
  $$x(k) + \rho \ln x(k) - \rho \ln(1 - \varepsilon) + k - 1 = 0.$$
  However, substituting $y = k$ into the classical $\beta$-SIR orbit invariant in Eq. (5), $y = 1 - x + \rho \ln x - \rho \ln(1 - \varepsilon)$, gives opposite signs on the two logarithmic terms:
  $$x(k) - \rho \ln x(k) + \rho \ln(1 - \varepsilon) + k - 1 = 0.$$
  Whenever $\varepsilon < k \le m(\varepsilon, \rho, \bar\rho)$ (with $\rho < \bar\rho < 1 - \varepsilon$), the true crossing abscissa $x(k) \in [\bar\rho, 1 - \varepsilon)$ satisfies the second equation and fails the printed Eq. (10) (for instance, at $k = m(\varepsilon, \rho, \bar\rho)$ where $x(k) = \bar\rho$, the printed left-hand side equals $2\rho \ln(\bar\rho / (1 - \varepsilon)) < 0$).
- **Lean counterexample**: `Papers.arxiv_2105_01538.sirThreshold_ycross_sign_counterexample` (`Papers/arxiv_2105_01538/ThresholdSIR.lean`), using $\beta = 2$, $\bar\beta = 1$, $\gamma = 2/5$, $\varepsilon = 1/5$, and $k = m(1/5, 1/5, 2/5)$, where the unique Filippov solution crosses $y = k$ at $x_c = 2/5$ with $x_c - \rho \ln x_c + \rho \ln(1 - \varepsilon) + k - 1 = 0$ and $x_c + \rho \ln x_c - \rho \ln(1 - \varepsilon) + k - 1 < 0$.
- **Formalized statement**: `Papers.arxiv_2105_01538.existsUnique_sirThreshold_crossing` and `Papers.arxiv_2105_01538.sirThreshold_regime_c` establish existence, uniqueness, and the peak-infection formula in Eq. (9) using the corrected orbit relation $x_c - \rho \ln x_c + \rho \ln(1 - \varepsilon) + k - 1 = 0$.

### 2. Boundary case $\bar\rho > 1 - \varepsilon$ with $k = \varepsilon$ in regime (c) (Section III, Theorem 2(c), Eq. (9))

- **Source location**: Section III, Theorem 2(c), Eq. (8)–(9) (`arXiv:2105.01538v2`).
- **Note**: The piecewise definition in Eq. (8) sets $m(\varepsilon, \rho, \bar\rho) = \varepsilon$ whenever $1 - \varepsilon < \bar\rho$. For any parameter choice with $\rho < 1 - \varepsilon < \bar\rho$, taking $k = \varepsilon$ satisfies all stated hypotheses of regime (c) ($(1 - \varepsilon)/\rho > 1$ and $\varepsilon \le k \le m(\varepsilon, \rho, \bar\rho)$). Because $(1 - \varepsilon, \varepsilon)$ already lies in the interior of the sliding manifold $\Omega = \{(x, y) \mid \rho \le x \le \min\{\bar\rho, 1\},\, y = k\}$, the unique Filippov solution slides immediately at constant $y(t) = \varepsilon$ until $x = \rho$ and then decreases strictly to $0$. Its global maximum is therefore $y^{\max} = \varepsilon$, whereas Eq. (9) evaluates at $x(\varepsilon) = 1 - \varepsilon$ to
  $$M(\varepsilon, \bar\rho) = 1 - \bar\rho + \bar\rho \ln\frac{\bar\rho}{1 - \varepsilon} > \varepsilon.$$
  (The paper's own proof of Theorem 2(c) restricts attention to $\bar\rho < 1 - \varepsilon$.)
- **Lean counterexample**: `Papers.arxiv_2105_01538.sirThreshold_regime_c_large_rhoBar_counterexample` (`Papers/arxiv_2105_01538/ThresholdSIR.lean`), using $\beta = 2$, $\bar\beta = 1/4$, $\gamma = 2/5$, $\varepsilon = 1/5$, and $k = 1/5$ ($\rho = 1/5 < 4/5 = 1 - \varepsilon < 8/5 = \bar\rho$), showing that the unique Filippov solution attains global maximum $1/5 < M(1/5, 8/5)$.
- **Formalized statement**: `Papers.arxiv_2105_01538.sirThreshold_regime_c` adds the hypothesis $\gamma / \bar\beta < 1 - \varepsilon$, under which both the monotonicity profile and the peak formula in Eq. (9) hold for every $k \in [\varepsilon, m(\varepsilon, \rho, \bar\rho)]$.

In addition, two minor typographical slips in `arXiv:2105.01538v2` are resolved in the formalization: $\lim_{t \to 0} y(t) = 0$ in Theorem 2(b) is formalized as $\lim_{t \to +\infty} y(t) = 0$, and the network SIR dynamics in Section IV follow Eq. (12) rather than the misprinted $\dot{x}$ term in Eq. (13). Beyond the active results of `arXiv:2105.01538v2`, the module `Papers.arxiv_2105_01538.NetworkSIRBimodal` preserves archived `v1` two-node bimodality bonus results (which the authors removed from Section IV in `v2`).

## Source & Attribution

- **Title**: *On SIR epidemic models with feedback-controlled interactions and network effects*
- **Author(s)**: Martina Alutto, Giacomo Como, Fabio Fagnani
- **Copyright**: Copyright © 2021 Martina Alutto, Giacomo Como, Fabio Fagnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01538 (`arXiv:2105.01538v2`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all active mathematical results of `arXiv:2105.01538v2` (Proposition 1, Theorem 1, Remark 1, Theorem 2, Remark 2, and the Section IV network SIR model) inside `namespace Papers.arxiv_2105_01538`, with zero extra axioms beyond standard Lean axioms:

- **Section II (Smooth state-dependent contact rate)**: global forward well-posedness and simplex invariance on `ℝ × ℝ × ℝ`, large-time extinction `y(t) → 0`, forward invariance of `{R < 1}` (Proposition 1), the subthreshold/superthreshold unimodal dichotomy (Theorem 1, proved under `0 ≤ ∂f/∂x` matching `v2`, along with `0 < ∂f/∂x` specializations), and the classical Kermack–McKendrick motion invariant, orbit manifold (Eq. (5)), and peak infection formula (Remark 1, Eq. (6)), together with concrete witnesses for `f(x, y) = exp x`, `f(y) = 1 - y`, and `f(y) = (1 - y) ^ 2`.
- **Section III (Piecewise-constant threshold contact rate)**: measure-theoretic Filippov essential convexification (`PaperLib.Analysis.ODE.FilippovSolution`), attracting sliding dynamics on the switching manifold `Ω`, global Filippov existence and uniqueness, and the complete three-regime classification (Theorem 2(a)–(c) and Remark 2), including the decreasing-phase crossing-vs.-sliding dichotomy. Two local adjustments in Theorem 2(c) (a sign inversion in Eq. (10) and the missing `ρ̄ < 1 - ε` hypothesis at the boundary `k = ε = m` in Eq. (9)) are documented with compiling witnesses and proved in sharp amended form; see `## Formalization Notes`.
- **Section IV (Network SIR effects)**: general `n`-node network SIR dynamics on finite weighted directed graphs (`Matrix ι ι ℝ`, Eq. (12)–(13)), product-simplex invariance, global well-posedness, convergence to disease-free equilibria `(x*, 0, z*)` with `x* + z* = 1`, and quantitative Grönwall continuous dependence on `(A, β, γ, p₀)`. Background literature remarks summarizing prior Perron–Frobenius spectral-radius results for strongly connected networks are cited context rather than results proved in the paper and are not separately formalized.
- **Archived `v1` bonus results (`NetworkSIRBimodal.lean`)**: `Papers.arxiv_2105_01538.NetworkSIRBimodal` preserves archived `v1` two-node bimodality bonus results beyond active `v2`, including the two-node complete-graph aggregate and ratio invariants, the bimodal infection trajectory for asymmetric initial conditions `0 < ε < networkEpsBar`, an open-neighborhood bimodality perturbation theorem around asymmetric initial states, and a symmetric-trajectory unimodality check.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2105_01538.SmoothSIRBasic` | Section II (Eq. (1)–(2)) | `sirSimplex`, `sirModifiedField`, `sirClassicalField`, `IsSIRModifiedSolFrom`, `mem_sirSimplex_of_isSIRModifiedSolFrom`, `existsUnique_sirModifiedSol`, `exists_tendsto_atTop_of_isSIRModifiedSolFrom`, `tendsto_snd_fst_zero_of_isSIRModifiedSolFrom` |
| `Papers.arxiv_2105_01538.SmoothSIRThreshold` | Section II (Proposition 1, Theorem 1, Remark 1, Eq. (3), (5)–(6)) | `sirEffReprod`, `sirEffReprod_lt_one_of_nonneg_deriv`, `sirEffReprod_lt_one`, `sirModified_subthreshold_of_nonneg_deriv`, `sirModified_superthreshold_of_nonneg_deriv`, `sirModified_subthreshold`, `sirModified_superthreshold`, `sirMotionInvariant`, `sirClassical_orbit_eq`, `sirPeakInfection`, `sirClassical_peak_eq_sirPeakInfection`, `sirModified_intended_domain_witnesses` |
| `Papers.arxiv_2105_01538.ThresholdSIRBasic` | Section III (Eq. (7)) | `sirThresholdRate`, `sirThresholdField`, `sirSlidingManifold`, `sirThresholdCritical`, `IsSIRThresholdSolFrom`, `filippovSet_sirThresholdField`, `sirThreshold_sliding_vec_mem`, `mem_sirSimplex_of_isSIRThresholdSolFrom`, `sliding_unique_of_mem_slidingManifold` |
| `Papers.arxiv_2105_01538.ThresholdSIR` | Section III (Theorem 2, Remark 2, Eq. (8)–(10)) | `existsUnique_sirThreshold_crossing`, `sirThreshold_regime_a`, `sirThreshold_regime_b`, `sirThreshold_regime_c`, `sirThreshold_ycross_sign_counterexample`, `sirThreshold_regime_c_large_rhoBar_counterexample`, `sirThreshold_intended_domain_witnesses` |
| `Papers.arxiv_2105_01538.NetworkSIRBasic` | Section IV (Eq. (12)–(13)) | `networkSIRSimplex`, `networkSIRField`, `IsNetworkSIRSolFrom`, `mem_networkSIRSimplex_of_isNetworkSIRSolFrom`, `existsUnique_networkSIRSol`, `exists_tendsto_atTop_networkSIR`, `exists_nhds_networkSIRSol_close` |
| `Papers.arxiv_2105_01538.NetworkSIRBimodal` | Section IV (archived `v1` two-node bimodality bonus results beyond active `v2`) | `HasTwoMonotonicityChanges`, `IsUnimodalOnIci`, `allOnesMatrix`, `networkEpsBar`, `networkSIR_aggregate_invariant`, `networkSIR_ratio_invariant`, `networkSIR_two_node_bimodal`, `networkSIR_symmetric_unimodal_counterexample`, `networkSIR_two_node_open_bimodal`, `networkSIR_intended_domain_witness` |

Supporting library infrastructure for Filippov essential convexification and sliding-mode differential inclusions is provided in `PaperLib.Analysis.ODE.FilippovSolution`.
