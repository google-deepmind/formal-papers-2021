# Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the adaptive finite-horizon stochastic linear-quadratic control problem
and bounded multiplicative regret theorem of Carruth, Eggl, Fefferman, Rowley, and Weber
(`arXiv:2109.06350`).

## Formalization Notes

The notes below record three boundary or quantifier discrepancies observed in the compiled source
`bounded_regret.tex` (`arXiv:2109.06350`, Jacob Carruth, Maximilian
F. Eggl, Charles Fefferman, Clarence W. Rowley, Melanie Weber, *"Controlling Unknown Linear
Dynamics with Bounded Multiplicative Regret"*, DOI `10.4171/rmi/1377`). All three discrepancies
are local to preliminary statements in Section 3; none affects the truth of the main theorem
(``) or Lemma ``, and each is accompanied by a verified
counterexample and sharp amended bound in `Papers/arxiv_2109_06350/ErrataCounterexamples.lean`,
`Papers/arxiv_2109_06350/PrelimExitBounds.lean`, and
`Papers/arxiv_2109_06350/PrelimCostAndTimeBounds.lean`.

---

### 1. Small-Argument Exponential Approximation (`` (a))

- **Compiled location**: `bounded_regret.tex`, Section 3, Remark
  `` (a), lines 329–332 (`arXiv:2109.06350`).
- **Compiled statement**: There exists $c \in (0, 1)$ such that whenever $|bt| \le 1/10$,
  $c(bt) \le 1 - e^{-bt} \le bt$.
- **Note**: Because $1 - e^{-x}$ is strictly concave, $1 - e^{-x} \le x$ holds for all
  $x \in \mathbb{R}$, so for negative $x = bt < 0$ we have $1 - e^{-x} < x < c x$ for every
  $c \in (0, 1)$. For instance, at $b = -1$ and $t = 1/10$,
  $1 - e^{1/10} \le -1/9 < -1/10 < c(-1/10)$.
- **Formal counterexample**: `Papers.arxiv_2109_06350.rmk_e_approx_a_counterexample` in
  `Papers/arxiv_2109_06350/ErrataCounterexamples.lean`.
- **Formalization**:
  1. On the nonnegative side $0 \le bt \le 1/10$, the two-sided inequality holds with explicit
     constant $c = 10/11$: $\frac{10}{11}(bt) \le 1 - e^{-bt} \le bt$.
  2. On the full symmetric region $|bt| \le 1/10$, the quantities actually used in subsequent
     proofs satisfy $\frac{9}{10} \le e^{-bt} \le \frac{10}{9}$ and
     $\frac{5}{6} t \le \frac{1 - e^{-2bt}}{2b} \le \frac{5}{4} t$ (`b ≠ 0`, `t ≥ 0`).
  Verified in `Papers.arxiv_2109_06350.rmk_e_approx_a_repaired` (and
  `one_sub_exp_neg_bounds_nonneg`, `ouVariance_bounds_of_abs_mul_le`).

---

### 2. Negative-Drift Epoch-Occurrence Bound as $M \to 0^+$ (``)

- **Compiled location**: `bounded_regret.tex`, Section 3, Lemma
  ``, lines 514–518 (`arXiv:2109.06350`).
- **Compiled statement**: For $0 < m < M$, integer $\nu \ge 1$, and $X \subset [0, \infty)$ such
  that $m < 2\tilde{a} - a < M$ for all $\tilde{a} \in X$,
  $\mathbb{P}(E_\nu \mid a_{\nu-1} \in X) \lesssim M \exp(-c 2^{2\nu} m)$, with constants
  depending only on $T$.
- **Note**: In the proof (line 534), the union bound sums over $N + 1$ subintervals where
  $N = \lfloor (T - \tilde{t}) / \Delta t \rfloor \le 10 T M$, so the number of terms is
  $N + 1 \le 1 + 10 T M$, which does not vanish as $M \to 0^+$ (while $M \to 0$). Taking
  $T = 1$, $\nu = 1$, $X = \{0\}$, $m = M/2$, and $a = -(3/4)M$ on standard Brownian motion,
  $\mathbb{P}(E_1 \mid a_0 \in \{0\}) \ge \mathbb{P}(|q(1/2)| \ge 2)$ remains bounded below by a
  strictly positive constant uniformly for all $M \in (0, 1]$, contradicting
  $\le C M \exp(-c 2^2 m)$ for small $M$.
- **Formal counterexample**: `Papers.arxiv_2109_06350.lem_epoch_nu_large_neg_a_counterexample` in
  `Papers/arxiv_2109_06350/ErrataCounterexamples.lean` on the canonical Wiener space
  `(stdWienerInfinitePi, gluedWienerProcess)`.
- **Formalization**: Replacing the prefactor $M$ by $1 + M$ gives the bound
  $P(A \cap E_\nu) \le 2(1 + 10 T)(1 + M)\exp(-\frac{1}{20} 2^{2\nu} m) P(A)$ valid for all
  $0 < m < M$ (`measure_inter_epochOccurs_of_neg_drift_le`, `cond_epochOccurs_of_neg_drift_le`).
  Whenever $1 \le M$ (which holds in every application in Sections 4–6), $1 + M \le 2 M$ recovers
  the original linear factor $M$ (`measure_inter_epochOccurs_of_neg_drift_le_of_one_le`).

---

### 3. Small-Drift Exit-Time Concentration at the Boundary $\tilde{t} + t' = T$ (`` (1))

- **Compiled location**: `bounded_regret.tex`, Section 3, Lemma
  ``, Part 1, lines 647–650 (`arXiv:2109.06350`).
- **Compiled statement**: For $\nu \ge 1$, $a > 0$, $\tilde{a} \le a/4$, $\tilde{t} \in [0, T)$,
  $\delta \in (0, 1)$, and $t' = (\log 2 - \log(1+\delta))/(a - 2\tilde{a})$, if
  $\tilde{t} + t' \le T$ then
  $\mathbb{P}(t' < t_\nu - \tilde{t} < t'' \mid (a_{\nu-1} = \tilde{a}) \cap (t_{\nu-1} = \tilde{t}))
  \ge 1 - C \exp(-2^{2\nu} a \delta^2 c)$.
- **Note**: By definition of the horizon-truncated stopping time (Section 3, line 260),
  $t_\nu \le T$ everywhere. At the boundary equality $\tilde{t} + t' = T$, we therefore have
  $t_\nu - \tilde{t} \le T - \tilde{t} = t'$ for every sample path, so the strict event
  $\{t' < t_\nu - \tilde{t} < t''\}$ is empty and has probability $0$, whereas
  $1 - C \exp(-2^{2\nu} a \delta^2 c) > 0$ for sufficiently large $a$.
- **Formal counterexample**: `Papers.arxiv_2109_06350.epochTime_sub_le_of_add_eq` and
  `Papers.arxiv_2109_06350.lem_prob_small_uc_1_counterexample` in
  `Papers/arxiv_2109_06350/ErrataCounterexamples.lean`.
- **Formalization**: Requiring the strict inequality $\tilde{t} + t' < T$ (leaving the boundary
  $\tilde{t} + t' = T$ to Part 2, which already assumes $\tilde{t} + t' \ge T$) makes the
  statement true verbatim (`prob_condEpochTime_mem_Ioo_of_small_uc` in
  `Papers/arxiv_2109_06350/PrelimCostAndTimeBounds.lean`). In Section 4 (``),
  the two cases $\tilde{t} + t' < T$ and $\tilde{t} + t' \ge T$ partition $[0, T)$ cleanly.

## Source & Attribution

- **Title**: *Controlling unknown linear dynamics with bounded multiplicative regret*
- **Author(s)**: Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley, Melanie Weber
- **Copyright**: Copyright © 2022 Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley, Melanie Weber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06350 (`arXiv:2109.06350v1`); DOI: https://doi.org/10.4171/rmi/1377; Revista Matemática Iberoamericana
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, remarks, asymptotic estimates, counterexamples, and the main theorem
(``) of `bounded_regret.tex` (`arXiv:2109.06350`)
are formally proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

Three local boundary/quantifier discrepancies in Section 3 of the compiled LaTeX source
(`` (a), ``, and
`` (1)) are formally shown not to hold as stated via counterexample on genuine carriers and
replaced with sharp amended statements; see `## Formalization Notes`. None of these
three local issues affects Lemma `` or Theorem ``.

## Main Results

All declarations live in `namespace Papers.arxiv_2109_06350` and are re-exported by
`Papers/arxiv_2109_06350.lean`.

| Paper item (`bounded_regret.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Controlled SDE `\eqref{eq: q ode}`, quadratic cost `\eqref{eq: intro 2}` | `CausalStrategy`, `IsAdmissibleControlPair`, `pathCostENN`, `expectedCostENN`, `expectedCost`, `linSol` | `Model.lean` |
| Optimal LQR control `\eqref{eq: intro 3}`, Section 7 (``) | `riccatiP`, `riccatiR`, `optCost`, `sigmaOpt`, `optCost_le_expectedCost`, `expectedCost_optProcess_eq` | `RiccatiLQR.lean` |
| Lemma `` (Sections 2 & 7.1–7.2) | `lemmaS0` | `RiccatiAsymptotics.lean` |
| Adaptive strategy $\sigma_*$ (`\eqref{eq: intro 4}`–`\eqref{eq: intro 9}`) & well-posedness | `sigmaStar`, `starStatePath`, `starCtrlPath`, `exists_lt_epochStartPath`, `eq_starStatePath_of_solves` | `StrategyAndWellPosedness.lean` |
| Section 3 stopping times, admissibility & cost decomposition | `epochStartTime`, `epochTime`, `epochGainVar`, `epochOccurs`, `isAdmissibleControlPair_starProcess`, `expectedCostENN_starProcess_eq_tsum_epochExpectedCostENN` | `EpochDecomposition.lean` |
| Lemma ``, Remarks `` & `` | `ouNormalizedState_hasLaw`, `measure_lt_processRunningMax_ouNormalizedState`, `ouNormalizedState_neg_eq`, `exp_neg_le_factorial_div_pow`, `measure_lt_abs_gaussianReal` | `LinearSdeMarkov.lean` |
| Strong-Markov post-stopping path & cost factorization | `measure_inter_preimage_stopped_eq`, `setLIntegral_epochCostENN_eq`, `lintegral_postEpochCostENN_le_of_neg` | `StoppedSdeFactorization.lean` |
| Section 3 discrepancy counterexamples & adjusted formulations | `rmk_e_approx_a_counterexample`, `rmk_e_approx_a_repaired`, `lem_epoch_nu_large_neg_a_counterexample`, `lem_prob_small_uc_1_counterexample` | `ErrataCounterexamples.lean` |
| Lemmas ``, ``, `` | `prob_abs_linSol_notMem_Icc_of_pos`, `prob_abs_linSol_notMem_Icc_of_small`, `cond_epochGainVar_sub_ge_le`, `measure_inter_epochOccurs_of_neg_drift_le`, `measure_inter_epochOccurs_of_neg_drift_le_of_one_le` | `PrelimExitBounds.lean` |
| Lemmas `` & `` | `setLIntegral_epochCostENN_le`, `cond_epochCostENN_le`, `prob_condEpochTime_mem_Ioo_of_small_uc`, `measure_inter_epochOccurs_of_small_uc` | `PrelimCostAndTimeBounds.lean` |
| Shared epoch-gain events (``) & series helpers | `epochGainEvent`, `epochRelOverEvent`, `epochExpectedCostENN_zero_le`, `epochExpectedCostENN_one_le`, `expectedCostENN_starProcess_split` | `EpochCostHelpers.lean` |
| Section 4: ``, ``, `` (i) | `cond_proper_or_not_occurs_ge`, `lemmaSnuPos_under`, `lemmaSnuPos_proper`, `lemmaSnuPos_over`, `lemmaSnuPos`, `lemmaMain2_large_pos` | `LargePositiveA.lean` |
| Section 5: `` (ii) (`\|a\| ≤ 1`) | `unitOverBin`, `nuStar`, `setLIntegral_epochCostENN_prev_ge_one_le`, `setLIntegral_epochCostENN_prev_lt_one_le`, `lemmaMain2_bounded` | `BoundedA.lean` |
| Section 6: `` (iii) (`a ≤ -1`) | `negOverBin`, `setLIntegral_epochCostENN_prev_ge_abs_le`, `setLIntegral_epochCostENN_prev_lt_abs_le`, `lemmaMain2_large_neg` | `LargeNegativeA.lean` |
| Lemma ``, Theorem ``, canonical Brownian witness | `additiveRegret`, `multiplicativeRegret`, `lemmaMain2`, `theoremIntro1`, `theoremIntro1_gluedWiener_witness` | `MainTheorem.lean` |

## Building

```bash
lake build
```
