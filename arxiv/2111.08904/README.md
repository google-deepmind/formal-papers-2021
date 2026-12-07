# Search for Invariant Sets of the Generalized Tent Map (`arXiv:2111.08904`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions,
theorems, and worked analytical examples from Kimberly Ayers, Dmitry Dmitrishin, Ami Radunskaya,
Alexander Stokolos, and Constantine Stokolos, *"Search for invariant sets of the generalized tent
map"* (`arXiv:2111.08904`).

## Formalization Notes

The formalization of `Tent.tex` (`arXiv:2111.08904`) preserves the
authors' results and proofs while incorporating the following mathematical refinements where the
compiled preprint statements fail as written. Each discrepancy is accompanied by a compiling
counterexample and a sharp amended theorem in namespace `Papers.arxiv_2111_08904`.

### 1. Non-strict outer bounds at $H = 2, T = 1$ in inequalities (6) and (7)

- **Source location**: `Tent.tex`, Section 2, equations (6) and (7).
- **Note**: Equations (6) and (7) write strict outer inequalities
  $$\frac{H^T + \frac{1}{H}}{H^T - 1} < \frac{5}{2} \quad \text{and} \quad \frac{1}{2} < \frac{H^T - \frac{1}{H}}{H^T + 1}.$$
  At the boundary parameters $H = 2$ and $T = 1$, equality holds in both:
  $(2^1 + 1/2)/(2^1 - 1) = 5/2$ and $(2^1 - 1/2)/(2^1 + 1) = 1/2$.
- **Lean formalization**: `posParamUpper_le_five_halves` and `half_le_negParamLower` establish the
  non-strict bounds for all $H \ge 2, T \ge 1$, while `posParamUpper_lt_five_halves` and
  `half_lt_negParamLower` prove the strict inequalities whenever $H > 2$ or $T \ge 2$.

### 2. Exit from $[0, 1]$ at $k = 2$ in Lemma 1

- **Source location**: `Tent.tex`, Section 2, Lemma 1.
- **Note**: For $\vartheta = \frac{H^T}{H^T - 1}$ and $x_0 \in (0, 1)$, Lemma 1
  states that $\{F^{(k)}(x_0)\}_{k=2}^{\infty} \in [0, 1]$. However, if $F(x_0) \ge 1$, then
  $F^{(2)}(x_0) < 0$ before hitting $0$ at step $3$. Specifically, at $H = 2, T = 1, \vartheta = 2$,
  and $x_0 = 5/8 \in (0, 1)$, one has $F(5/8) = 1$ and $F^{(2)}(5/8) = -2 \notin [0, 1]$, with
  $F^{(k)}(5/8) = 0 \in [0, 1]$ for all $k \ge 3$.
- **Counterexample and formalization**:
  - Counterexample: `tentControlMap_posParamMid_exit_counterexample` (`GlobalDynamics.lean`).
  - Amended statements: `tentControlMap_posParamMid_mem_Ioo` and
    `tentControlMap_posParamMid_mem_Ioo_ge_three` (`GlobalDynamics.lean`).

### 3. Right-endpoint stability, $\omega$-limit containment, and spurious controlled cycles in Theorems 1 and 2

- **Source location**: `Tent.tex`, Section 2, Theorems 1 and 2.
- **Discrepancies**:
  1. **Right endpoint in Theorem 1**: Theorem 1 includes the upper endpoint
     $\vartheta = \frac{H^T + 1/H}{H^T - 1}$, where the controlled cycle multiplier has modulus $1$.
     At $H = 3, T = 1, \vartheta = 5/3$, the fixed point $\eta = (0)$ of $f$ has $\mu = 3 > 0$
     and $F(x) = -x$ near $0$, so $(0)$ is not locally asymptotically stable for $F$.
  2. **$\omega$-limit containment in Theorem 1**: Theorem 1 asserts that every limit set
     is contained in $[0, H/2]$ across the entire parameter range, whereas in the upper regime
     $\frac{H^T}{H^T - 1} < \vartheta < \frac{H^T + 1/H}{H^T - 1}$ trajectories enter and remain in
     $[-H^2 + H/2, H/2]$ (Lemma 3). At $H = 3, T = 1, \vartheta = 13/8$, the points
     $303/284$ and $-183/71$ form a $2$-cycle of $F$, so $-183/71 \notin [0, 3/2]$ lies in
     $\omega(303/284)$. The amended theorem proves that every $\omega$-limit set is contained in
     $[-H^2 + H/2, H/2]$ and has non-empty intersection with $[0, H/2]$ across the open interval
     (and is contained in $[0, H/2]$ whenever $\vartheta \le \frac{H^T}{H^T - 1}$).
  3. **Quantification over cycles of $F$ vs. cycles of $f$**: Theorems 1 and 2
     state stability for any $T$-cycle of the controlled equation (5) rather than any $T$-cycle
     of the uncontrolled equation (1). Spurious $T$-cycles of $F$ that are not cycles of $f$ can
     be unstable even when $\mu > 0$ or $\mu < 0$ (e.g., at $H = 3, T = 2, \vartheta = 11/10$ for
     $\eta = [111/130, 15/26]$ and at $H = 3, T = 2, \vartheta = 22/25$ for
     $\eta = [186/395, 63/79]$).
- **Counterexample and formalization**:
  - Counterexamples: `tentControl_posUpper_endpoint_counterexample`,
    `tentControl_posUpper_omegaLimit_counterexample`,
    `tentControl_pos_spurious_cycle_counterexample`, and
    `tentControl_neg_spurious_cycle_counterexample` (`GlobalDynamics.lean`).
  - Amended statements: `tentControlMap_posParam_bounded_and_omegaLimit` and
    `tentControlMap_negParam_invariant_and_stable` (`GlobalDynamics.lean`).

### 4. Plateau value $H / (H^T + 1)$ vs. $H^T / (H^T + 1)$ at $\vartheta = H^T / (H^T + 1)$

- **Source location**: `Tent.tex`, Section 4.
- **Note**: For $\vartheta = \frac{H^T}{H^T + 1}$ and $x \ge 1 - \frac{1}{2 H^{T-1}}$, the
  auxiliary combination satisfies $\zeta(x) = \frac{H^T}{H^T + 1} > \frac{1}{2}$, so
  $$F(x) = f(\zeta(x)) = H\left(1 - \frac{H^T}{H^T + 1}\right) = \frac{H}{H^T + 1},$$
  rather than $\frac{H^T}{H^T + 1}$ as written in Section 4. Likewise, the plateau region
  begins at $x \ge 1 - \frac{1}{2 H^{T-1}}$ rather than $x_0 \ge \hat{x}$ (at $x_0 = \hat{x}$,
  $\zeta(\hat{x}) = 1/2$ and $F(\hat{x}) = H/2$).
- **Counterexample and formalization**:
  - Counterexample: `tentControl_plateau_value_counterexample` (`ResidualsAndSuperstability.lean`).
  - Amended statements: `tentControlMap_negParamMid_plateau`, `tentControlMap_negParamMid_peak`,
    and `tentControlMap_negParamMid_enters_superstableNegCycle` (`ResidualsAndSuperstability.lean`).

### 5. Inequality reference (7) vs. (6) in Theorem 3 and periodic ternary expansions in Section 6

- **Source locations**:
  1. `Tent.tex`, Section 5, Theorem 3 and its proof.
  2. `Tent.tex`, Section 6.
- **Discrepancies**:
  1. The first sentence of Theorem 3 cites condition (7) (the negative-multiplier interval) instead
     of condition (6) (the positive-multiplier interval), and the concluding sentence of the proof
     likewise swaps (6) and (7): the first stabilizing condition ($\mu_T < 0, \mu_\tau < 0$,
     $p = T/\tau$ odd) holds for parameters $\vartheta$ satisfying (7), whereas the second and
     third stabilizing conditions ($\mu_T > 0, \mu_\tau < 0$, $p$ even; and $\mu_T > 0, \mu_\tau > 0$
     for any $p$) hold for parameters $\vartheta$ satisfying (6). At $H = 3, T = 2, \vartheta = 9/10$
     in interval (7), the $1$-cycle $\eta = (0)$ has $\mu_1 = 3 > 0$ yet is unstable for $F$.
  2. Section 6 states that points whose ternary expansion is periodic are themselves periodic points
     of $f_3$. Because $f_3$ acts on ternary expansions via `cantorTentShift` (shifting left and
     flipping $0 \leftrightarrow 2$ whenever the leading digit is $2$, so that the $T$-th iterate
     sends $\alpha_n$ to $\alpha_{n+T}$ if $\alpha_{T-1} = 0$ and to $2 - \alpha_{n+T}$ if
     $\alpha_{T-1} = 2$), a periodic ternary sequence always yields a *preperiodic* point of $f_3$,
     and yields a *$T$-periodic* point of $f_3$ ($T \ge 1$) if and only if
     `cantorTentShift^[T] α = α` (equivalently, $\alpha_{n+T} = \alpha_n$ for all $n$ when
     $\alpha_{T-1} = 0$, and $\alpha_{n+T} = 2 - \alpha_n$ for all $n$ when $\alpha_{T-1} = 2$; in
     particular, a ternary sequence of period $T$ is $T$-periodic under `cantorTentShift` if and
     only if its trailing digit $\alpha_{T-1}$ is $0$). For example, $(2, 2, 2, \dots)$ represents
     $x = 1$ ($1 \mapsto 0 \mapsto 0 \mapsto \dots$) and $(0, 2, 0, 2, \dots)$ represents $x = 1/4$
     ($1/4 \mapsto 3/4 \mapsto 3/4 \mapsto \dots$), neither of which is periodic under $f_3$.
- **Counterexample and formalization**:
  - Counterexamples: `subcycle_thm_typo_counterexample` (`Subcycles.lean`) and
    `periodic_ternary_not_periodicPt_counterexample` (`CantorSet.lean`).
  - Amended statements: `subcycle_locallyAsymptoticallyStable_of_posParam`,
    `not_subcycle_locallyAsymptoticallyStable_of_posParam`,
    `subcycle_locallyAsymptoticallyStable_of_negParam`,
    `not_subcycle_locallyAsymptoticallyStable_of_negParam` (`Subcycles.lean`), and
    `mem_periodicPts_genTentMap_three_iff`, `periodic_ternary_preperiodic_genTentMap_three`
    (`CantorSet.lean`).

## Source & Attribution

- **Title**: *Search for Invariant Sets of the Generalized Tent Map*
- **Author(s)**: Kimberly Ayers, Dmitry Dmitrishin, Ami Radunskaya, Alexander Stokolos, Constantine Stokolos
- **Copyright**: Copyright © 2021 Kimberly Ayers, Dmitry Dmitrishin, Ami Radunskaya, Alexander Stokolos, Constantine Stokolos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08904 (`arXiv:2111.08904v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2111_08904.lean`](Papers/arxiv_2111_08904/) | All | Public root module re-exporting all six formalization modules |
| [`Papers/arxiv_2111_08904/PredictiveControl.lean`](Papers/arxiv_2111_08904/PredictiveControl.lean) | Section 1 | General $m$-dimensional discrete cycles (`IsCycle`), local asymptotic stability of cycles (`IsLocallyAsymptoticallyStableCycle`), predictive control map (`predictiveControlMap`), cycle Jacobi matrix (`cycleJacobiMatrix`), multiplier polynomial (`controlMultiplierPoly`), and Proposition 1 |
| [`Papers/arxiv_2111_08904/TentControl.lean`](Papers/arxiv_2111_08904/TentControl.lean) | Section 2 | Generalized tent map (`genTentMap`), non-turning on cycles for $H \ge 2$, branch slopes and cycle multipliers (`tentCycleMultiplier`), instability criteria, two-term predictive control map (`tentControlMap`), open stabilization intervals (`posParamLower`/`posParamUpper`, `negParamLower`/`negParamUpper`), and Claim 1 |
| [`Papers/arxiv_2111_08904/GlobalDynamics.lean`](Papers/arxiv_2111_08904/GlobalDynamics.lean) | Section 2 | Midpoint, lower, and upper positive-multiplier regimes (Lemmas 1–3), global boundedness and $\omega$-limit containment (Theorem 1), negative-multiplier divergence and invariant interval $[0, H/2]$ (Lemmas 4–5 and Theorem 2), and counterexamples to un-repaired boundary/spurious-cycle clauses |
| [`Papers/arxiv_2111_08904/ResidualsAndSuperstability.lean`](Papers/arxiv_2111_08904/ResidualsAndSuperstability.lean) | Sections 3–4 | Control and periodicity residuals (`tentControlResidual`, `tentPeriodResidual`), exponential $O(H^{-T})$ decay of parameter windows, monotonicity of $\zeta(x)$ and unimodality of $F(x)$ at $\vartheta = H^T/(H^T+1)$, constant plateau $H/(H^T+1)$, super-stable cycles (`superstableNegCycle`), and analytical $H = 3$ examples |
| [`Papers/arxiv_2111_08904/Subcycles.lean`](Papers/arxiv_2111_08904/Subcycles.lean) | Section 5 | Exact $2^T$ periodic-point bijection, Möbius inversion and prime-factor inclusion-exclusion formulas, Gauss's divisibility theorem $T \mid N_T$, prime cycle count $(2^p - 2)/p$, and Theorem 3 on local asymptotic stability and instability of $\tau$-subcycles |
| [`Papers/arxiv_2111_08904/CantorSet.lean`](Papers/arxiv_2111_08904/CantorSet.lean) | Sections 1 & 6 | Maximal bounded invariant set $\Gamma_H$, divergence to $-\infty$ off $\Gamma_H$ for $H > 2$, middle-third Cantor set at $H = 3$, Hausdorff dimension $\log 2 / \log 3$, zero Lebesgue measure, uncountability, ternary shift semi-conjugacy (`cantorTentShift`), first- and second-type Cantor points, periodicity characterization, and density of periodic points |

## Scope

- All theorems and counterexamples in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- All analytical definitions, lemmas, propositions, theorems, and worked examples in `Tent.tex` are formalized. The empirical Maple density histogram plots in Sections 3 and 6 (`Fig15a`, `Fig15b`, `Fig16`) are numerical visualizations explicitly noted in the preprint as not having an analytical treatment and are outside the scope of this formalization.
- Where statements in `Tent.tex` require side-condition refinements (e.g., strict vs. non-strict endpoint bounds at $H = 2, T = 1$, restriction to cycles of $f$ rather than spurious cycles of $F$, or the plateau value $H/(H^T+1)$ vs. $H^T/(H^T+1)$), the sharp amended statements are proved alongside compiling counterexamples to the un-amended versions; see `## Formalization Notes`.
