# Formalization of *One Apollonius Circle is Enough for Many Pursuit-Evasion Games*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of [`arXiv:2111.09205`](https://arxiv.org/abs/2111.09205).

## Source & Attribution

- **Title**: *One Apollonius Circle is Enough for Many Pursuit-Evasion Games*
- **Author(s)**: Michael Dorothy, Dipankar Maity, Daigo Shishika, Alexander Von Moll
- **Copyright**: Copyright © 2021 Michael Dorothy, Dipankar Maity, Daigo Shishika, Alexander Von Moll (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.09205 (`arXiv:2111.09205v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved completely without `sorry` and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every result is stated on canonical Mathlib/TauCeti/PaperLib carriers (`EuclideanSpace`, `NormedAddCommGroup`, `InnerProductSpace ℝ E`, `CompleteSpace E`, `ProperSpace E`, `Metric.thickening`, `Metric.infDist`, `EReal`, `GameTheory.IsEpsNashEquilibriumOn`, `ODE.IsLocalForwardODESol`), generalizing the planar (`ℝ²`) and three-dimensional (`ℝ³`) setup to arbitrary real Hilbert spaces `E` (with `[ProperSpace E]` where compactness of the Apollonius disk is invoked).

Coverage of `arXiv:2111.09205` (compiled `ms.tex`):
- **Formalized**: every formal definition, theorem, lemma, corollary, and motivating analytical calculation in Sections 1–3 and Appendix A (including the degenerate `ν = 0` and `x_{E,0} = x_{P,0}` base cases, the pure-pursuit Apollonius leakage locus and `figs/apollonius_leakage.tex` benchmark, the two-target singular-surface separation rate and golden-ratio speed threshold, and the target-intersection escape continuation). Four mathematical discrepancies in statements or proof bounds are recorded with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).
- **Qualitative discussion / simulation plots**: Section 1.2 / Appendix A includes numerical plots (`figs/sim_2goal_b.pdf`) and qualitative discussion remarks (Answers 2 and 3) contrasting Theorem 1 with deadzone commitment, Filippov differential inclusions for chattering ODEs, and numerical viscosity PDEs; these informal remarks are outside the formal theorem scope.

## Module-to-Section Mapping

All declarations live in `namespace Papers.arxiv_2111_09205` and are exported through [`Papers/arxiv_2111_09205.lean`](Papers/arxiv_2111_09205/):

| Module | Source Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| [`Kinematics.lean`](Papers/arxiv_2111_09205/Kinematics.lean) | Sections 2–3 | `IsSimpleMotionCurve`, `IsControlTrajectory` (equivalence on finite-dimensional Hilbert spaces via Rademacher's theorem), `straightLineWait`, `unitVec` Lipschitz regularity. |
| [`Apollonius.lean`](Papers/arxiv_2111_09205/Apollonius.lean) | Sections 2–3 | Apollonius disk `apDisk` (Eq. `eq:ap_circle`), capture region `captureDisk` (Eq. `eq:capture_region`), clearances `dMin`/`dMax` (Eq. `E:d-y`), Lyapunov `lyapV`, `zPursuer`/`zEvader`, speed-ratio nesting (`apDisk_subset_interior_apDisk_of_lt`, `captureDisk_subset_interior_captureDisk_of_lt`). |
| [`PursuitDynamics.lean`](Papers/arxiv_2111_09205/PursuitDynamics.lean) | Section 2 (`Thm:pursuer_strategy`, `rem:lowSpeed`) | `pursuitFeedbackLaw`, `IsClosedLoopPursuitSol`, Fréchet derivative `hasFDerivAt_lyapG`, Grönwall capture-time bound `theorem_pursuer_strategy`, control-trajectory version `theorem_pursuer_strategy_of_control`, lower-speed generalization `theorem_pursuer_strategy_of_le_speed`. |
| [`PursuitCorollaries.lean`](Papers/arxiv_2111_09205/PursuitCorollaries.lean) | Section 2 (Cor. 1, Lemma 1, Remark 1, Cor. 2) | Degenerate base cases (`pursuit_strategy_zero_speed`, `pursuit_strategy_init_capture`), `lemma_distance_strictly_decreasing`, state/time continuity (`continuousAt_pursuitFeedbackLaw`, `remark_one_state_well_defined_and_continuous`, `pursuitFeedbackLaw_continuousOn_time`, `remark_one_of_pursuit`), `corollary_mobile_sensing_game`, repaired Corollary 1 (`corollary_capture_clearance`, `corollary_capture_neighborhood_repaired`), universal `erratum_corollary_one_counterexample`. |
| [`Examples.lean`](Papers/arxiv_2111_09205/Examples.lean) | Section 1.1 (`sec:ex1`, `figs/apollonius_leakage.tex`) | Pure-pursuit first integral & exact capture radius `purePursuitCaptureRadius`, strict leakage `pure_pursuit_capture_not_mem_apDisk`, `target_leakage_witness`, `ex1_figure_benchmark`. |
| [`TwoTargetExample.lean`](Papers/arxiv_2111_09205/TwoTargetExample.lean) | Section 1.2 (`sec:ex2`), Appendix A (`sec:twoGoal`) | Two-target geometry (`twoGoal_critPts_mem_apCircle`, `twoGoal_symmetry_distances`, `twoGoal_cos_psi`), separation derivative `twoGoal_separation_rate`, golden-ratio threshold `twoGoal_positive_separation_iff`, general `evader_escapes_symm_twoGoal` (`ν > goldenSeparationThreshold`), `erratum_appendix_separation_rate_formula`. |
| [`FinalLocationGame.lean`](Papers/arxiv_2111_09205/FinalLocationGame.lean) | Section 3 (`cor:epsNash`, `cor:gameOfLocation`) | Unified `theorem_pursuer_strategy_all`, trajectory uniqueness/causality `IsClosedLoopPursuitSol.eqOn_Icc` & `pursuitStrategyOfDelta`, evader dominance `evader_dominance_apDisk`, `corollary_eps_nash_equilibrium_forall` & `corollary_eps_nash_equilibrium` (`GameTheory.IsEpsNashEquilibriumOn`), `corollary_game_of_final_location_value`, `targetDistanceField_eq_min_of_isClosed`, `corollary_game_of_distance_to_target`. |
| [`TargetGuarding.lean`](Papers/arxiv_2111_09205/TargetGuarding.lean) | Section 3 (Cor. 5, `corr:robust_strategy`, `corr:critical_speed`) & Appendix A | `EvaderWinsTargetGuarding`/`PursuerWinsTargetGuarding`, `corollary_generalized_target_guarding` (+ `apDisk_target_dist_pos_and_disjoint`), `corollary_uncertain_max_speed`, `IsCriticalSpeed`, `existsUnique_isCriticalSpeed`, `criticalSpeed_clearance_formula`, `corollary_critical_speed`, `target_guarding_wins_all_subsonic_of_voronoi`, `corollary_eight_proof_delta_counterexample`, dynamical `corollary_eight_proof_delta_evader_wins`, general Appendix A escape `twoGoal_straightUp_apDisk_intersects_targets_of_gt`. |
| [`MultiPursuer.lean`](Papers/arxiv_2111_09205/MultiPursuer.lean) | Section 3 (Cor. 6) | Speed-rescaled `decentralizedMultiPursuitStrategy` with independent per-pursuer `δ : ι → ℝ`, `multiPursuerApIntersection`, `multiPursuer_evader_dominance`, `corollary_multi_pursuer_capture` & `corollary_multi_pursuer_capture_decentralized`, `corollary_multi_pursuer_game_of_final_location`, `corollary_multi_pursuer_target_guarding` & `corollary_multi_pursuer_target_guarding_decentralized`, `erratum_multi_pursuer_value_min_not_max`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2111_09205'
lake exe axioms --module 'Papers.arxiv_2111_09205'
```

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2111.09205`)

All entries below concern the compiled LaTeX source of `arXiv:2111.09205` (`ms.tex`). Each entry states the compiled source location, the discrepancy, the formal Lean counterexample under the paper's standing assumptions, and the repaired theorem.

---

### 1. Corollary 1 capture neighborhood (`\delta_1` vs. `\delta - \delta_1`)

- **Source location**: `Sections/Main_result.tex`, Corollary 1 and proof (lines 172–178), `arXiv:2111.09205`.
- **Source statement**: With $\delta > 0$, $R_{\mathcal{C}} = R_{\mathcal{A}}(t_0) + \delta$, and $\delta_1 = R_{\mathcal{C}} - \sqrt{R_{\mathcal{C}}^2 - \delta^2} < \delta$, Corollary 1 states that capture occurs within a $\delta_1$-neighborhood of the initial Apollonius disk $\mathcal{A}(t_0)$.
- **Discrepancy**: The proof bounds the clearance inside $\partial\mathcal{C}$ at capture time $t_f$ by $d_{\min}(t_f) \ge \delta_1$. Since $\mathcal{C}$ and $\mathcal{A}(t_0)$ share the center $\mathbf{x}_{\mathcal{C}} = \mathbf{x}_{\mathcal{A}}(t_0)$ and have radii $R_{\mathcal{C}} = R_{\mathcal{A}}(t_0) + \delta$ and $R_{\mathcal{A}}(t_0)$, the inequality $d_{\min}(t_f) \ge \delta_1$ means
  $$\|\mathbf{x}_E(t_f) - \mathbf{x}_{\mathcal{C}}\| \le R_{\mathcal{C}} - \delta_1 = R_{\mathcal{A}}(t_0) + (\delta - \delta_1).$$
  Thus capture is guaranteed within the $(\delta - \delta_1)$-neighborhood of $\mathcal{A}(t_0)$, rather than the $\delta_1$-neighborhood. For small $\delta$, $\delta_1 \approx \delta^2 / (2 R_{\mathcal{C}})$ is strictly smaller than $\delta - \delta_1$.
- **Lean counterexample**: `Papers.arxiv_2111_09205.erratum_corollary_one_counterexample` in `Papers/arxiv_2111_09205/PursuitCorollaries.lean`. For $\nu = 1/2$, $\delta = 1/1000$, $\mathbf{x}_{E,0} = (1, 0)$, $\mathbf{x}_{P,0} = (0, 0)$, and $\mathbf{x}_E(t) = (1, t/2)$, every hypothesis of Theorem 1 holds, a closed-loop pursuit solution exists, and *every* closed-loop solution $(\mathbf{x}_P, t_{\text{capture}})$ has $\mathbf{x}_E(t_{\text{capture}})$ outside the closed $\delta_1$-thickening `Metric.cthickening (deltaOne ν xE₀ xP₀ δ) (apDisk ν xE₀ xP₀)` while lying inside the closed $(\delta - \delta_1)$-thickening.
- **Repaired theorems**: `corollary_capture_clearance` ($d_{\min}(t_f) \ge \delta_1$), `corollary_capture_neighborhood_repaired`, and `corollary_capture_neighborhood_of_pursuit` in `Papers/arxiv_2111_09205/PursuitCorollaries.lean`.

---

### 2. Corollary 6 multi-pursuer Game of Final Location Value (`max` vs. `min`)

- **Source location**: `Sections/Implications.tex`, Corollary 6 (Multi-pursuer Game, lines 81–83), `arXiv:2111.09205`.
- **Source statement**: Letting $\mathcal{I} = \bigcap_i \mathcal{A}_i(t_0)$ denote the intersection of the initial Apollonius disks, Corollary 6 states that "the Value of the Game of Final Location is similarly the maximum value of $\phi$ over $\mathcal{I}$."
- **Discrepancy**: In Definition 1 (`Implications.tex`, lines 5–12), the pursuer maximizes $\phi(\mathbf{x}_E(t_f))$ and the evader minimizes $\phi(\mathbf{x}_E(t_f))$, so in the single-pursuer game Corollary 4 (`Implications.tex`, lines 33–35) yields Value $\min_{\mathbf{x} \in \mathcal{A}(t_0)} \phi(\mathbf{x})$. In the multi-pursuer setting, the evader dominates every point of $\mathcal{I}$ (`multiPursuer_evader_dominance`) and can therefore hold the payoff at $\min_{\mathbf{x} \in \mathcal{I}} \phi(\mathbf{x})$, while decentralized Theorem 1 pursuit guarantees capture arbitrarily close to $\mathcal{I}$ (`corollary_multi_pursuer_capture`). Hence the Value of the multi-pursuer Game of Final Location is $\min_{\mathbf{x} \in \mathcal{I}} \phi(\mathbf{x})$, not $\max_{\mathbf{x} \in \mathcal{I}} \phi(\mathbf{x})$.
- **Lean counterexample**: `Papers.arxiv_2111_09205.erratum_multi_pursuer_value_min_not_max` in `Papers/arxiv_2111_09205/MultiPursuer.lean`. Taking two unit-speed pursuers at $(-2, 0)$ and $(2, 0)$, an evader at $(0, 0)$ with speed $\nu = 1/2$, and $\phi(x_0, x_1) = x_1$, both $(0, -1)$ and $(0, 1)$ lie in $\mathcal{I}$, giving $\min_{\mathcal{I}} \phi \le -1 < 1 \le \max_{\mathcal{I}} \phi$, equal Upper and Lower Values $\min_{\mathcal{I}} \phi$, and an evader strategy enforcing payoff $-1 < \max_{\mathcal{I}} \phi$.
- **Repaired theorem**: `corollary_multi_pursuer_game_of_final_location` in `Papers/arxiv_2111_09205/MultiPursuer.lean`.

---

### 3. Proof of Corollary 8 inflation bound $\delta$

- **Source location**: `Sections/Implications.tex`, Proof of Corollary 8 (Critical Speed, lines 107–110), `arXiv:2111.09205`.
- **Source statement**: With $\tilde{\nu} = \nu_{\text{crit}} - \Delta < \nu_{\text{crit}}$, the proof defines
  $$\delta = \left(\frac{\nu_{\text{crit}}}{(1 - \nu_{\text{crit}})^2} - \frac{\tilde{\nu}}{(1 - \tilde{\nu})^2}\right) \|\mathbf{r}(t_0)\| > 0$$
  and states that playing Theorem 1 with $\tilde{\nu}$ and $\delta$ guarantees a win for $\nu_{\text{true}} \le \nu_{\text{crit}} - \Delta$.
- **Discrepancy**: The statement of Corollary 8 itself holds because *sufficiently small* $\delta > 0$ keep $\mathcal{C}(\tilde{\nu}, \delta)$ inside $\mathcal{A}^\circ(t_0; \nu_{\text{crit}})$ and hence disjoint from $\mathcal{T}$. However, the explicit formula for $\delta$ in the proof is too large and does not keep $\mathcal{C}(\tilde{\nu}, \delta) \subseteq \mathcal{A}(t_0; \nu_{\text{crit}})$, allowing $\mathcal{C}(\tilde{\nu}, \delta)$ to intersect $\mathcal{T}$ and even allowing Theorem 1 pursuit played with $\delta_{\text{proof}}$ to lose dynamically. Indeed, since $\mathbf{x}_{\mathcal{A}}(\nu) - \mathbf{x}_{E,0} = \frac{\nu^2}{1 - \nu^2}(\mathbf{x}_{E,0} - \mathbf{x}_{P,0})$ and $R_{\mathcal{A}}(\nu) = \frac{\nu}{1 - \nu^2}\|\mathbf{r}(t_0)\|$, the exact radial clearance between $\mathcal{A}(t_0; \tilde{\nu})$ and $\partial\mathcal{A}(t_0; \nu_{\text{crit}})$ when $\mathbf{x}_{E,0} \neq \mathbf{x}_{P,0}$ is
  $$(R_{\mathcal{A}}(\nu_{\text{crit}}) - R_{\mathcal{A}}(\tilde{\nu})) - \|\mathbf{x}_{\mathcal{A}}(\nu_{\text{crit}}) - \mathbf{x}_{\mathcal{A}}(\tilde{\nu})\| = \frac{\nu_{\text{crit}} - \tilde{\nu}}{(1 + \tilde{\nu})(1 + \nu_{\text{crit}})} \|\mathbf{r}(t_0)\|.$$
- **Lean counterexamples**:
  1. `Papers.arxiv_2111_09205.corollary_eight_proof_delta_counterexample` in `Papers/arxiv_2111_09205/TargetGuarding.lean`: for $\mathbf{x}_{E,0} = (1, 0)$, $\mathbf{x}_{P,0} = (0, 0)$, $\mathcal{T} = \{(1, 3/4)\}$ ($\nu_{\text{crit}} = 3/5$), and $\tilde{\nu} = 1/2$, $\delta_{\text{proof}} = 7/4$ puts $(1, 3/4) \in \mathcal{C}^\circ(1/2, 7/4)$, whereas every $\delta \in (0, 1/24)$ wins for all $0 \le \nu_{\text{true}} \le 1/2$.
  2. `Papers.arxiv_2111_09205.corollary_eight_proof_delta_evader_wins` in `Papers/arxiv_2111_09205/TargetGuarding.lean`: for $\mathbf{x}_{E,0} = (0, 0)$, $\mathbf{x}_{P,0} = (-1, 0)$, $\mathcal{T} = \{(0, 20)\}$ ($\nu_{\text{crit}} = 20/\sqrt{401}$), and $\tilde{\nu} = 99/100 < \nu_{\text{crit}}$, Theorem 1 played with $\delta_{\text{proof}} > 630100$ against $\mathbf{x}_E(t) = (0, \frac{99}{100}t)$ loses dynamically (`EvaderWinsTargetGuarding` and `¬ PursuerWinsTargetGuarding`), whereas every $\delta$ below the repaired clearance bound wins for all $\nu_{\text{true}} \le \tilde{\nu}$.
- **Repaired theorems**: `criticalSpeed_clearance_formula` and `corollary_critical_speed` in `Papers/arxiv_2111_09205/TargetGuarding.lean`.

---

### 4. Appendix A separation-rate formula (missing $1 / r$ factor)

- **Source location**: `Sections/appendix.tex`, lines 89–97, `arXiv:2111.09205`.
- **Source statement**: Defining $r = \|\mathbf{r}\|$, lines 90–92 write $\dot{r} = \mathbf{r} \cdot (\mathbf{v}_E - \mathbf{v}_P)$ and lines 95–97 write $\dot{r} \approx r (\nu - 1 / \sqrt{\nu^2 + 1})$.
- **Discrepancy**: The inner product $\mathbf{r} \cdot (\mathbf{v}_E - \mathbf{v}_P)$ is $\frac{d}{dt}\bigl(\frac{1}{2} r^2\bigr) = r \dot{r}$ rather than $\dot{r}$, missing a factor of $1 / r$ (the unit vector $\hat{\mathbf{r}}$ rather than $\mathbf{r}$). For $\mathbf{r} \neq \mathbf{0}$, the exact derivative of $r = \|\mathbf{r}\|$ is $\dot{r} = \langle \hat{\mathbf{r}}, \mathbf{v}_E - \mathbf{v}_P \rangle$, giving $\dot{r}(0) = \nu - 1 / \sqrt{\nu^2 + 1}$. Since $r > 0$, the threshold $\nu > \sqrt{(\sqrt{5} - 1)/2} \approx 0.786$ for $\dot{r}(0) > 0$ is unchanged.
- **Lean counterexample**: `Papers.arxiv_2111_09205.erratum_appendix_separation_rate_formula` in `Papers/arxiv_2111_09205/TwoTargetExample.lean` (at $r_0 = 2$, $\nu = 4/5$).
- **Repaired theorems**: `hasDerivWithinAt_norm_separation`, `hasDerivAt_norm_separation`, `hasDerivWithinAt_half_norm_sq_separation`, and `twoGoal_separation_rate` in `Papers/arxiv_2111_09205/TwoTargetExample.lean`.
