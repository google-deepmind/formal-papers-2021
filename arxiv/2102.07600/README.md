# Formalization of `arXiv:2102.07600`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Casey Rodriguez, *Longitudinal shock waves in a class of semi-infinite
stretch-limited elastic strings* (`arXiv:2102.07600`).

## Source & Attribution

- **Title**: *Longitudinal shock waves in a class of semi-infinite stretch-limited elastic strings*
- **Author(s)**: Casey Rodriguez
- **Copyright**: Copyright © 2021 Casey Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07600 (`arXiv:2102.07600v2`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Casey Rodriguez, *Longitudinal shock waves in a class of semi-infinite stretch-limited
elastic strings*, `arXiv:2102.07600`, `LongMotionSLStrings2.tex`.

Each entry below records a mathematical discrepancy in the compiled source text where the
literally printed statement is false under the paper's standing assumptions, together with the
formally verified counterexample and the adjusted formulations proved under standard Lean axioms in
`Papers/arxiv_2102_07600/`.

---

### 1. Global $L^\infty$ velocity conditions when $\zeta > 0$ (Definitions 3.1 and 3.2)

- **Location**: `LongMotionSLStrings2.tex:947-971` (Definition 3.1),
  `LongMotionSLStrings2.tex:983-1019` (Definition 3.2).
- **Note**: Definition 3.1 requires both
  $\chi_1 \in L^\infty([0,\infty))$ and $\lim_{s \to \infty} \chi_1'(s) = \zeta$, and
  Definition 3.2 similarly requires
  $\partial_t \chi \in L^\infty([0,\infty) \times [0,T])$. When $\zeta > 0$, any
  $C^1([\sigma_0,\infty))$ function with $\chi_1'(s) \to \zeta > 0$ grows linearly as
  $s \to \infty$ and therefore cannot belong to $L^\infty([0,\infty))$ (and likewise
  $\partial_t \chi$ grows linearly in $s$ on $\mathcal{E}_\sigma$ and cannot belong to
  $L^\infty([0,\infty) \times [0,T])$).
- **Verified counterexamples**:
  - `Papers.arxiv_2102_07600.not_memLp_top_of_tendsto_deriv_pos` (`ShockData.lean`):
    no $C^1([\sigma_0,\infty))$ function with $\chi_1'(s) \to \zeta > 0$ is essentially bounded on
    $[0,\infty)$.
  - `Papers.arxiv_2102_07600.IsShockSolutionOn.not_memLp_top_partialT` (`WaveDomain.lean`):
    no classical shock solution with $\zeta > 0$ has $\partial_t \chi \in L^\infty([0,\infty) \times [0,T])$.
- **Formalization**: Interpret the velocity boundedness conditions as local boundedness
  ($L^\infty_{\mathrm{loc}}$), which holds automatically from the $C^1$/$C^2$ regularity
  requirements (`IsShockFrontInitialData` and `IsShockSolutionOn` in `ShockData.lean`); the
  tension bounds $N_0 \in L^\infty([0,\infty))$ and $N \in L^\infty([0,T]\times[0,\infty))$ follow
  automatically from $\eta < N < N_1$ on the extensible segment and the Rankine–Hugoniot formulas
  on the inextensible segment. Note also that at the shock interface $s = \sigma_0$ (respectively
  $s = \sigma(t)$), the inextensible-segment formulas $\chi_1(s) = 0$ and $N_0(s) > N_1$
  (respectively $N(s,t) > N_1$) hold on the half-open segment $[0,\sigma_0)$ (respectively
  $[0,\sigma(t))$) rather than simultaneously with the extensible-side values $\chi_1(\sigma_0^+) > 0$
  and $N_0(\sigma_0^+) < N_1$ at the interface point.

---

### 2. Missing pre-blow-up condition $T < T(\zeta)$ in the continuation criterion (Proposition 3.4)

- **Location**: `LongMotionSLStrings2.tex:1097-1115` (Proposition 3.4).
- **Note**: Proposition 3.4 asserts that a classical shock solution
  on $[0,T)$ with finite limit $\sigma(T) = \lim_{t \to T^-} \sigma(t) < \infty$,
  $\eta < \bar\chi_s(s,T) < N_1$ for all $s \in [\sigma(T),\infty)$, and
  $\bar\chi_t(\sigma(T),T)/(N_1 - \bar\chi_s(\sigma(T),T)) > 1$ extends uniquely to a classical
  shock solution on $[0,\bar T]$ for some $\bar T > T$. When $\zeta > 0$ and
  $T = T(\zeta) = (N_1 - \tau)/\zeta$, the asymptotic tension at infinity satisfies
  $\lim_{s \to \infty} \bar\chi_s(s,t) = \zeta t + \tau > N_1$ for every $t > T(\zeta)$, so no
  classical shock solution can exist past $T(\zeta)$ even when all printed hypotheses hold at
  $T = T(\zeta)$ (in particular, $\bar\chi_s(s, T(\zeta))$ can lie strictly below $N_1$ for every
  finite $s \ge \sigma(T(\zeta))$ while converging to $N_1$ from below as $s \to \infty$).
- **Counterexample**:
  - `Papers.arxiv_2102_07600.continuation_criterion_counterexample` (`Continuation.lean`):
    constructs explicit classical shock front initial data with $\zeta > 0$ and a classical shock
    solution on $[0, T(\zeta))$ satisfying $\lim_{t \to T(\zeta)^-} \sigma(t) < \infty$,
    $\eta < \bar\chi_s(s, T(\zeta)) < N_1$ for all $s \ge \sigma(T(\zeta))$, and
    $\bar\chi_t(\sigma(T(\zeta)), T(\zeta)) / (N_1 - \bar\chi_s(\sigma(T(\zeta)), T(\zeta))) > 1$,
    yet admitting no extension to any $[0,\bar T]$ with $\bar T > T(\zeta)$.
- **Formalization**: Add the hypothesis $T < T(\zeta)$ (i.e., `(T : WithTop ℝ) < p.finalTime`), proved in
  `Papers.arxiv_2102_07600.continuation_criterion` and
  `Papers.arxiv_2102_07600.continuation_criterion_of_bddAbove` (`Continuation.lean`).

---

### 3. Quantifier order on the decay exponent $r > 0$ (Theorem 4.2)

- **Location**: `LongMotionSLStrings2.tex:1267-1290` (Theorem 4.2, perturbation norm and asymptotic
  estimates).
- **Note**: The printed statement places $\exists \varepsilon_0 > 0, \exists C > 0$ before
  the choice of decay exponent $r > 0$ ("There exist $\varepsilon_0 > 0$ and $C > 0$ such that for
  all $\varepsilon < \varepsilon_0$, ... such that there exists $r > 0$ ..."). In the proof,
  however, the bound on $s^{r+1}(|\chi_{ss}| + |\chi_{st}|)$ picks up a factor
  $(s / (s - t))^{r+1}$, which grows exponentially in $r$ at any fixed $t > 0$ as $r \to \infty$;
  likewise the tail constant $1/r$ diverges as $r \to 0^+$. Thus $\varepsilon_0$ and $C$ cannot be
  chosen independently of $r > 0$.
- **Counterexample**:
  - `Papers.arxiv_2102_07600.zeroZeta_quantifier_order_counterexample` (`StabilityZeroZeta.lean`):
    shows that for every $\varepsilon_0 > 0$ and $C > 0$, there exist $\varepsilon \in (0,\varepsilon_0)$,
    $r > 0$, and classical shock front initial data with $\zeta = 0$ and $B < \varepsilon$ whose
    global solution violates the first estimate of Theorem 4.2 at $t = 1$,
    $s = \sigma(1)$.
- **Formalization**: Quantify $r > 0$ before $\exists \varepsilon_0 > 0, \exists C > 0$ (and explicitly
  require boundedness of the weighted perturbation set on $[\sigma_0,\infty)$), proved in
  `Papers.arxiv_2102_07600.zeroZeta_asymptotic_stability` and
  `Papers.arxiv_2102_07600.zeroZeta_asymptotic_stability_sSup` (`StabilityZeroZeta.lean`).

---

### 4. Perturbation norm, reference tension, mixed-derivative centering, and quantifier order when $\zeta > 0$ (Theorem 4.3)

- **Location**: `LongMotionSLStrings2.tex:1388-1415` (Theorem 4.3, perturbation norm and asymptotic
  estimates).
- **Discrepancies**:
  1. **(a) Quantifier order**: As in Theorem 4.2, $\exists \varepsilon_0 > 0, \exists C > 0$ cannot
     precede $\forall r > 0$.
  2. **(b) Uncentered perturbation norm**: The perturbation norm in Theorem 4.3 writes
     $|\chi_1(s) - \sigma_1(N_1 - \tau)| + s^{r+2}|\chi_1'(s)|$, omitting the background linear
     velocity $\zeta(s - \sigma_0)$ and its derivative $\zeta$. Since every set of classical shock
     front initial data satisfies $\chi_1'(s) \to \zeta > 0$ as $s \to \infty$, the printed
     pointwise expression diverges as $s^{r+2}\zeta \to \infty$ and is never bounded above on
     $[\sigma_0,\infty)$ for any classical shock front initial data when $\zeta > 0$. (The paper's
     own proof uses the centered tail bound in the proof of Theorem 4.3.)
  3. **(c) Missing leading $\zeta t + \tau$ in the reference tension**: The fourth estimate of
     Theorem 4.3 uses
     $[\zeta(\sigma(t)-\sigma_0)+\sigma_1^\infty(N_1-\tau)]^2/(N_1-(\zeta t + \tau))$ as the
     reference tension on $[0,\sigma(t))$ instead of the piecewise-constant inextensible tension
     $\zeta t + \tau + [\zeta(\sigma(t)-\sigma_0)+\sigma_1^\infty(N_1-\tau)]^2/(N_1-(\zeta t + \tau))$
     from Section 4.1. Even on the unperturbed piecewise-constant solution ($B = 0$), the printed
     relative error is strictly positive at $t = 0$ while the right-hand side vanishes.
  4. **(d) Uncentered mixed derivative $\chi_{st}$**: The first estimate of Theorem 4.3
     bounds $s^{r+2}(|\chi_{ss}(s,t)| + |\chi_{st}(s,t)|) \le C B$. However, on the extensible
     region $\chi_{st}(s,t) \to \zeta > 0$ as $s \to \infty$, and even on the unperturbed
     piecewise-constant solution ($B = 0$) one has $\chi_{st}(s,t) = \zeta > 0$ identically, so
     $s^{r+2}|\chi_{st}(s,t)| = \zeta s^{r+2}$ is unbounded and strictly positive.
- **Verified counterexamples** (`StabilityPosZetaErrata.lean`):
  - `Papers.arxiv_2102_07600.posZeta_quantifier_order_counterexample` (discrepancy (a)).
  - `Papers.arxiv_2102_07600.posZeta_printed_perturbation_unbounded` (discrepancy (b)).
  - `Papers.arxiv_2102_07600.posZeta_printed_tension_ref_counterexample` (discrepancy (c)).
  - `Papers.arxiv_2102_07600.posZeta_printed_mixed_deriv_counterexample` (discrepancy (d)).
- **Formalization**: Quantify $r > 0$ before $\exists \varepsilon_0 > 0, \exists C > 0$; center the
  perturbation norm around $\chi_1(s) - [\zeta(s-\sigma_0) + \sigma_1(N_1-\tau)]$ and
  $\chi_1'(s) - \zeta$ (`posZetaPerturbation`); include the leading $\zeta t + \tau$ in the
  inextensible-segment reference tension; and center the mixed derivative as
  $|\chi_{st}(s,t) - \zeta|$. Proved in
  `Papers.arxiv_2102_07600.posZeta_asymptotic_stability` and
  `Papers.arxiv_2102_07600.posZeta_asymptotic_stability_sSup` (`StabilityPosZeta.lean`),
  together with finite-time full inextensibility (`posZeta_shock_front_blowup`) and tension
  blow-up (`posZeta_tension_blowup`).

## Scope

This formalization covers all definitions, propositions, theorems, and constructions in
`LongMotionSLStrings2.tex`:

- Section 2: standing parameters, stored energy density, Rankine–Hugoniot tension jump and
  generalized Lax entropy inequality, space-time domains, and smooth 3D energy balance.
- Section 3: classical shock front initial data (Definition 3.1), classical shock solutions and
  maximal intervals of existence (Definition 3.2), local well-posedness and arbitrary-horizon
  uniqueness (Theorem 3.3), repaired continuation criterion with blow-up counterexample
  (Proposition 3.4), and mechanical energy dissipation across the shock front (Proposition 3.5).
- Section 4: the two-parameter family of piecewise-constant stretched motions and its uniqueness
  (Proposition 4.1), $L^\infty$ instability with formation of a second inextensible segment when
  $\zeta > 0$, repaired orbital asymptotic stability for $\zeta = 0$ (Theorem 4.2) and $\zeta > 0$
  (Theorem 4.3) in both pointwise and supremum forms, finite-time full inextensibility and
  tension blow-up as $t \to T(\zeta)^-$, non-vacuity witnesses, and formal counterexamples to the
  source discrepancies documented in `## Formalization Notes`.

All declarations live in `namespace Papers.arxiv_2102_07600` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source Correspondence

| TeX Item | Label | Source Span | Lean Declaration(s) |
| :--- | :--- | :--- | :--- |
| Definition 3.1 | `d:diss_data` | `LongMotionSLStrings2.tex:947-971` | `Papers.arxiv_2102_07600.IsShockFrontInitialData` |
| Definition 3.2 | `d:diss_solution` | `LongMotionSLStrings2.tex:983-1019` | `Papers.arxiv_2102_07600.IsShockSolutionOn`, `IsShockSolutionOnIco`, `IsMaximalShockSolution` |
| Theorem 3.3 | `p:wellposedness` | `LongMotionSLStrings2.tex:1025-1028` | `Papers.arxiv_2102_07600.wellposedness`, `maximal_shock_solution_exists` |
| Proposition 3.4 | `p:cont_criterion` | `LongMotionSLStrings2.tex:1097-1115` | `Papers.arxiv_2102_07600.continuation_criterion`, `continuation_criterion_of_bddAbove`, `continuation_criterion_counterexample` |
| Proposition 3.5 | `p:diss` | `LongMotionSLStrings2.tex:1121-1136` | `Papers.arxiv_2102_07600.dissipation_energy_balance` |
| Proposition 4.1 | `p:solutions_g0` | `LongMotionSLStrings2.tex:1196-1207` | `Papers.arxiv_2102_07600.piecewiseConst_isMaximalShockSolution`, `piecewiseConst_unique_maximal` |
| Theorem 4.2 | `t:asymptotic_stability` | `LongMotionSLStrings2.tex:1267-1290` | `Papers.arxiv_2102_07600.zeroZeta_asymptotic_stability`, `zeroZeta_asymptotic_stability_sSup`, `zeroZeta_quantifier_order_counterexample` |
| Theorem 4.3 | `t:asymptotic_stability_poszeta` | `LongMotionSLStrings2.tex:1388-1415` | `Papers.arxiv_2102_07600.posZeta_asymptotic_stability`, `posZeta_asymptotic_stability_sSup`, `posZeta_shock_front_blowup`, `posZeta_tension_blowup` |

## Module Map

- `Papers/arxiv_2102_07600/Defs.lean`: standing parameters (`StringParams`), `blowupTime`,
  `finalTime`, stored energy density, Rankine–Hugoniot tension jump and Lax entropy speed bound,
  space-time regions, boundary-aware partial derivatives (`partialS`, `partialT`), and unique
  differentiability on `extensibleRegion` and `charDomain`.
- `Papers/arxiv_2102_07600/HalfLineExtension.lean`: $C^1$ and $C^2$ half-line initial-data
  extensions preserving strict $(\eta, N_1)$ derivative bounds.
- `Papers/arxiv_2102_07600/ShockData.lean`: Definition 3.1 (`IsShockFrontInitialData`), simple
  initial data class, Definition 3.2 (`IsShockSolutionOn`, `IsShockSolutionOnIco`,
  `IsMaximalShockSolution`), uniqueness of the shock front, `T ≤ T(ζ)`, and the $L^\infty$
  velocity discrepancy for initial data when $\zeta > 0$.
- `Papers/arxiv_2102_07600/WaveExtension.lean`: global d'Alembert extension `barChi` via
  `TauCeti.PDE.dAlembert`, $C^2$ regularity, first and second derivatives, wave equation, and
  asymptotic/local tension bounds.
- `Papers/arxiv_2102_07600/WaveDomain.lean`: finite-speed-of-propagation identification
  `χ = barChi` on the extensible region, derivative identifications, and the $L^\infty$ velocity
  discrepancy for solutions when $\zeta > 0$.
- `Papers/arxiv_2102_07600/WellPosedness.lean`: Theorem 3.3 (`wellposedness`), arbitrary-horizon
  uniqueness (`shockSolutionOn_unique`, `shockSolutionOnIco_unique`), local continuation at
  arbitrary pre-blow-up time `T₀ < T(ζ)` via the implicit function theorem, and existence and
  uniqueness of maximal shock solutions (`maximal_shock_solution_exists`).
- `Papers/arxiv_2102_07600/Dissipation.lean`: smooth 3D energy balance (`smooth_energy_balance`)
  and Proposition 3.5 (`dissipation_energy_balance`) with non-vacuity witnesses.
- `Papers/arxiv_2102_07600/PiecewiseConstant.lean`: Proposition 4.1 (`piecewiseConst_*`),
  explicit state-variable formulas, maximal existence on `[0, T(ζ))`, and uniqueness.
- `Papers/arxiv_2102_07600/Continuation.lean`: amended Proposition 3.4
  (`continuation_criterion`, `continuation_criterion_of_bddAbove`), counterexample at `T = T(ζ)`
  (`continuation_criterion_counterexample`), and Section 4.2 $L^\infty$ instability
  (`linfty_instability_second_inextensible_segment`).
- `Papers/arxiv_2102_07600/StabilityZeroZeta.lean`: amended Theorem 4.2
  (`zeroZeta_asymptotic_stability`, `zeroZeta_asymptotic_stability_sSup`), concrete non-vacuity
  witness (`zeroZeta_asymptotic_stability_nonvacuous`), and quantifier-order counterexample
  (`zeroZeta_quantifier_order_counterexample`).
- `Papers/arxiv_2102_07600/StabilityPosZetaBootstrap.lean`: repaired and printed weighted
  perturbation norms for $\zeta > 0$, initial-data tail bounds, `barChi` error estimates,
  integrating-factor shock-front representation, and closed bootstrap on `[0, T]` (`T < T(ζ)`).
- `Papers/arxiv_2102_07600/StabilityPosZeta.lean`: amended Theorem 4.3
  (`posZeta_asymptotic_stability`, `posZeta_asymptotic_stability_sSup`), finite-time full
  inextensibility (`posZeta_shock_front_blowup`), tension blow-up (`posZeta_tension_blowup`),
  and concrete non-vacuity witness (`posZeta_asymptotic_stability_nonvacuous`).
- `Papers/arxiv_2102_07600/StabilityPosZetaErrata.lean`: formal counterexamples to the four
  discrepancies in printed Theorem 4.3 (`posZeta_printed_perturbation_unbounded`,
  `posZeta_printed_tension_ref_counterexample`, `posZeta_printed_mixed_deriv_counterexample`,
  `posZeta_quantifier_order_counterexample`).
