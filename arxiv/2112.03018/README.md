# Formalization of *Min-max theorem for the game of Cops and Robber on geodesic spaces* (`arXiv:2112.03018`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Min-max theorem for the game of Cops and Robber on geodesic spaces*
- **Author(s)**: Bojan Mohar
- **Copyright**: Copyright © 2021 Bojan Mohar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.03018 (`arXiv:2112.03018v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled LaTeX source
`CR_geodesic_spaces_minmaxthm.tex` inside
`namespace Papers.arxiv_2112_03018`, exported through [`Papers/arxiv_2112_03018.lean`](Papers/arxiv_2112_03018/).

All definitions, intermediate lemmas, finite-game approximations, subdivision arguments, volatile
game bounds, the min-max theorem (`valC_eq_valR` and `valCAt_eq_valRAt_of_decreasing`), and the
worked examples (the closed unit `n`-ball $B^n$, the round `n`-sphere $S^n$, the
$\ell_p$-cylinder $B \times_p I$ for $1 < p$, and its generalization $B \times_p T$ to any
compact nonempty $\mathbb{R}$-tree or finite metric tree $T$) are proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

### Literature & Scope Notes

- **Literature citations in Section 3 (Examples 1 & 2)**: In passing remarks citing external works
  (`CR_geodesic_spaces_minmaxthm.tex`, lines 175 and 183), the preprint cites `[Croft64, IrMo22]`
  for exact strong cop number $c_1(B^n) = n$ and `[IrMo22, SaKu00]` for $c(S^n) = 2$ and
  $c_1(S^n) = n + 1$. We formalize all self-contained claims proved in the paper itself
  (`c(B^n) = 1`, `c_1(B^n) ≥ 2` via Besicovitch's strategy for $n \ge 2$, `c_1(B^0) = 1`,
  $\underline{\mathrm{Val}}_C(S^n, 1) = \overline{\mathrm{Val}}_R(S^n, 1) = \pi$,
  `RobberWins (RoundSphere n) 1`, and `c(S^n) ≥ 2`); the cited external sharp bounds from
  `[Croft64, IrMo22, SaKu00]` are not proved in the source paper and are outside the scope of this
  formalization.
- **Section 7 Lemma 10 and Corollary 11**: As detailed in [Formalization Notes](#formalization-notes), the
  literal cop-side inequality of Lemma 10
  and the diagonal-limit version of Corollary 11 do not hold without ruling out delayed capture at
  final steps (`lemma10_corollary11_erratum_unitInterval`). We prove the valid robber-side
  inequality of Lemma 10 via `IsApproxLimitRobber`, repair Corollary 11 using uniform
  finite-horizon optimal cop strategies (`exists_eps_optimal_pair_of_decreasing`), and prove
  Theorem 12 (`valCAt_eq_valRAt_of_decreasing`, `valC_eq_valR`) in full.

## Module Map

| Module | Source Correspondence (`CR_geodesic_spaces_minmaxthm.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2112_03018/Defs.lean) | Sections 2–5 (foundations) | `copDist`, `shift`, `partialSum`, `IsAgility`, `IsDecreasingAgility`, `RobberMoveStrategy`, `RobberStrategy`, `CopStrategy` |
| [`GeodesicTools.lean`](Papers/arxiv_2112_03018/GeodesicTools.lean) | Sections 2–4 (geodesic spaces) | `exists_dist_eq_of_le`, `exists_ball_shift`, `exists_ball_radius_shift`, `exists_step_split`, `exists_via_anchor`, `isGeodesicSpace_of_convex`, scoped `unitInterval`/`closedBall`/`WithLp` instances |
| [`Agility.lean`](Papers/arxiv_2112_03018/Agility.lean) | Sections 4–5 (agility subdivisions) | `agilityL1Dist`, `elemSubdiv`, `IsSubdivision`, `IsFiniteSubdivision`, `exists_finite_common_subdivision`, `exists_common_subdivision` (Lemma 4), `exists_decreasing_subdivision` |
| [`GameDefs.lean`](Papers/arxiv_2112_03018/GameDefs.lean) | Section 3 (game rules & cop numbers) | `geodesicStep`, `trajectory`, `CopsCatch`, `gameOutcome`, `valCAt`, `valRAt`, `valC`, `valR`, `valC_le_valR`, `copRelocStrategy`, `tendsto_valR_atTop_zero`, `copNumber`, `strongCopNumber`, `copsAlwaysCatch_unitInterval_one` |
| [`FiniteApprox.lean`](Papers/arxiv_2112_03018/FiniteApprox.lean) | Section 4 (finite games & continuity) | `bellmanVal`, `finiteVal`, `finiteValInter`, `finiteValPath`, `finiteVal_eq_finiteValInter` (Lemma 1), `finiteVal_anti`, `abs_finiteVal_sub_le_two_mul_dist` (Lemma 3), `optRobberStep`, `optCopStep`, `infVal`, `durationVal`, `stdVal`, `stdVal_eq_sSup_infVal` |
| [`Subdivision.lean`](Papers/arxiv_2112_03018/Subdivision.lean) | Section 5 (uniform approx & strategy subdiv) | `exists_finiteVal_approx_stdVal` (Lemma 6), `exists_finiteVal_approx_stdVal_of_ge_duration` (Corollary 7), `isClosed_stdVal_eq_zero`, `exists_forall_isEpsApprox`, `exists_trajectory_of_path`, `exists_robberStrategy_subdiv` (Lemma 8(a)), `valC_eq_sSup_decreasing` |
| [`Volatile.lean`](Papers/arxiv_2112_03018/Volatile.lean) | Section 6 (volatile games) | `pertSum`, `volatileValC` (Eq. 8), `volatileValR` (Eq. 9), `abs_volatileValC_sub_le_two_mul_dist`, `abs_volatileValR_sub_le_two_mul_dist`, `finiteVal_sub_two_mul_pertSum_le_volatileValC`, `volatileValR_le_finiteVal_add_two_mul_partialSum` (Lemma 9) |
| [`Minimax.lean`](Papers/arxiv_2112_03018/Minimax.lean) | Section 7 (min-max theorem & erratum) | `IsApproxLimitRobber`, `IsApproxLimitCop`, `IsApproxLimitStrategies`, `exists_approxLimit_robberMoveStrategy`, `infVal_sub_four_mul_lt_gameOutcomeFrom_of_isApproxLimitRobber`, `valCAt_eq_valRAt_of_decreasing`, `exists_eps_optimal_pair_of_decreasing`, `lemma10_corollary11_erratum_unitInterval`, `valC_eq_valR` (Theorem 12), `copsWin_iff_not_robberWins` |
| [`ExamplesBallSphere.lean`](Papers/arxiv_2112_03018/ExamplesBallSphere.lean) | Section 3 Examples 1 & 2 ($B^n$, $S^n$) | `ClosedUnitBall`, `ballRadialCopStrategy`, `valR_closedUnitBall_one`, `valC_closedUnitBall_one`, `copNumber_closedUnitBall`, `exists_robberStrategy_not_copsCatch_closedUnitBall`, `one_lt_strongCopNumber_closedUnitBall`, `RoundSphere` (`Metric.GeodesicSphere`), `RoundSphere.antipode`, `RoundSphere.instIsGeodesicSpaceRoundSphere`, `antipodalRobberStrategy`, `valC_roundSphere_one`, `valR_roundSphere_one`, `robberWins_roundSphere_one`, `one_lt_copNumber_roundSphere` |
| [`ExamplesCylinder.lean`](Papers/arxiv_2112_03018/ExamplesCylinder.lean) | Section 3 Example 3 ($B \times_p I$) | `cylinder_geodesic_compact_and_diam`, `valC_le_valC_withLpProd_of_nonempty`, `valC_le_valC_withLpProd`, `valRAt_withLpProd_le_iSup_infVal`, `valC_withLpProd_eq`, `valR_withLpProd_eq`, `valC_cylinder_eq`, `valR_cylinder_eq`, `copsWin_cylinder_iff`, `robberWins_cylinder_iff`, `copNumber_cylinder` |
| [`ExamplesTreeCylinder.lean`](Papers/arxiv_2112_03018/ExamplesTreeCylinder.lean) | Section 3 Example 3 ($B \times_p T$, metric tree) | `treeCylinder_geodesic_compact_nonempty`, `valRAt_withLpTree_le_iSup_infVal`, `valC_withLpTree_eq`, `valR_withLpTree_eq`, `valC_treeCylinder_eq`, `valR_treeCylinder_eq`, `copNumber_withLpTree`, `copNumber_treeCylinder`, `valC_metricGraphTree_eq`, `valR_metricGraphTree_eq`, `copNumber_withLpMetricTree`, `copNumber_metricGraphTree`, `factIsMetricTree_of_cycleSpace_eq_bot`, `copNumber_unitInterval_prod_twoEdgeTree` |

## Formalization Notes

Formalization notes for the compiled preprint
`CR_geodesic_spaces_minmaxthm.tex` (*Min-max theorem for the game
of Cops and Robber on geodesic spaces*, Bojan Mohar, `arXiv:2112.03018v1`).

### 1. Cop-Side Diagonal Limits in Lemma 10 and Corollary 11 (Section 7, lines 474–496)

- **Source location**: `CR_geodesic_spaces_minmaxthm.tex`, Section 7, Lemma 10
  (lines 474–487) and the subsequent unlabeled Corollary 11 (lines 493–496).
- **Statement discrepancy**:
  The preprint defines $\varepsilon$-approximate limits $(s_0, q_0)$ for a strictly decreasing
  agility $\tau$ by taking finite $\varepsilon_n$-nets $Y^n \subset X^{k+1}$ and recursively
  passing to convergent subsequences $(N_i^n)_{i \ge 1}$ of $(N_i)_{i \ge 1}$ of optimal finite-game
  strategies $(s_i, q_i)$ for $\Gamma(r, c, N_i, \tau^{N_i})$, claiming:
  1. $v_\tau(s, q_0) - 4\varepsilon < v_\tau(s_0, q_0) < v_\tau(s_0, q) + 4\varepsilon$ for
     arbitrary strategies $s, q$ (Lemma 10),
  2. $\overline{\mathrm{Val}}_R(\tau) - \varepsilon \le v_\tau(s_0, q_0) \le
     \underline{\mathrm{Val}}_C(\tau) + \varepsilon$ (Corollary 11).

  While the robber's lower bound (`infVal_sub_four_mul_lt_gameOutcomeFrom_of_isApproxLimitRobber`
  in [`Minimax.lean`](Papers/arxiv_2112_03018/Minimax.lean)) holds, the cop-side upper bound fails under the stated
  hypotheses. In a finite $N_i$-step game, an optimal cop strategy $q_i$ is only constrained by
  the terminal horizon $N_i$ and may remain stationary at all early steps $n < N_i - 1$ before
  capturing the robber at the final step $N_i - 1$. Along any fixed step $n$, once
  $N_i^n > n + 1$, every finite-horizon optimal choice $q_i$ on $Y^n$ can stay put, so the
  diagonal limit $q_0$ coincides with the stationary strategy `CopStrategy.stay` even when
  $\underline{\mathrm{Val}}_C(\tau) = \overline{\mathrm{Val}}_R(\tau) = 0$.
- **Verified counterexample (`lemma10_corollary11_erratum_unitInterval` in
  [`Minimax.lean`](Papers/arxiv_2112_03018/Minimax.lean))**:
  Take $X = [0, 1]$ (`unitInterval`), $k = 1$ cop, strictly decreasing standard agility
  $\tau(n) = 1 + 1/(n+1)$ (`unitIntervalErratumAgility`), initial position $(r_0, c_0) = (0, 1)$,
  horizon $N_i = i + 1$, and $\varepsilon = 1/8$. Then:
  - $\underline{\mathrm{Val}}_C([0,1], 1, \tau) = \overline{\mathrm{Val}}_R([0,1], 1, \tau) = 0$.
  - With the stationary cop strategy $q_0 = \text{stay}$ and optimal final-step capture strategies
    $q_i$ (staying put for $n < N_i - 1$ and capturing at step $N_i - 1$), both `(s₀_stay, q₀_stay)`
    and `(s₀_jump, q₀_stay)` (where `s₀_jump` moves to $1$ on step $0$ and stays thereafter)
    are valid $\varepsilon$-approximate limit pairs (`IsApproxLimitStrategies`).
  - Against one-step capture $q_{\mathrm{catch}}$, we have $v_\tau(s_{0,\mathrm{stay}}, q_0) = 1$,
    $v_\tau(s_{0,\mathrm{stay}}, q_{\mathrm{catch}}) = 0$, and
    $v_\tau(s_{0,\mathrm{jump}}, q_0) = 0$.
  - This violates both $v_\tau(s_{0,\mathrm{stay}}, q_0) <
    v_\tau(s_{0,\mathrm{stay}}, q_{\mathrm{catch}}) + 4\varepsilon$ ($1 < 1/2$) and
    $v_\tau(s_{0,\mathrm{stay}}, q_0) - 4\varepsilon < v_\tau(s_{0,\mathrm{jump}}, q_0)$
    ($1/2 < 0$) in Lemma 10, as well as $v_\tau(s_{0,\mathrm{stay}}, q_0) \le
    \underline{\mathrm{Val}}_C(\tau) + \varepsilon$ ($1 \le 1/8$) in Corollary 11.
- **Formalized repair**:
  Instead of passing to a diagonal limit $q_0$ of unboundedly long finite games, the cop side of
  Corollary 11 and Theorem 12 is proved in
  [`Minimax.lean`](Papers/arxiv_2112_03018/Minimax.lean) (`exists_copStrategy_lt_iSup_infVal_add_of_decreasing`,
  `exists_eps_optimal_pair_of_decreasing`, `valCAt_eq_valRAt_of_decreasing`, and `valC_eq_valR`)
  by fixing one uniform finite horizon $N_0$ (`exists_forall_isEpsApprox`) and playing optimal
  finite-horizon cop moves `optCopStep (N₀ - 1 - n)` for the first $N_0$ steps.

### 2. Recursive Reference in Eq. (3) (Section 4, line 239)

- **Source location**: `CR_geodesic_spaces_minmaxthm.tex`, Section 4, Eq. (3)
  (line 239) and Lemma 1 (lines 250–256).
- **Statement discrepancy**:
  Line 243 prints $\operatorname{Val}'(r, c, N, \tau^N) = \min\{d(r, c), \max_{r'} \min_{c'}
  \operatorname{Val}(r', c', N - 1, \tau_1^{N-1})\}$ with $\operatorname{Val}$ rather than $\operatorname{Val}'$ inside the right-hand side,
  while the text ("by induction on the number of steps") and proof of Lemma 1
  treat $\operatorname{Val}'$ as the recursive intermediate-minimum Bellman value.
- **Formalized treatment**:
  Both formulations are defined in [`FiniteApprox.lean`](Papers/arxiv_2112_03018/FiniteApprox.lean) (`finiteValInter` for
  the literal right-hand side with `finiteVal` and `finiteValPath` for the recursive right-hand
  side), and both are proved equal to `finiteVal` (`finiteVal_eq_finiteValInter` and
  `finiteVal_eq_finiteValPath`).

### 3. Initial-Position Quantifier Order in Lemma 6 and Uniformity in Corollary 7 (Section 5, lines 344–365)

- **Source location**: `CR_geodesic_spaces_minmaxthm.tex`, Section 5, Lemma 6
  (lines 344–354) and Corollary 7 (lines 356–365).
- **Statement discrepancy**:
  In Lemma 6, the phrase "for any initial position $(r, c)$" is repeated
  inside the scope of "there is an integer $N$ and an agility $\tau^N$". As the proof (lines
  351–354) makes clear, Lemma 6 proves the pointwise statement where
  $(N, \tau^N)$ depends on $(r, c)$, and uniformization across all $(r, c)$ is the subject of
  Corollary 7. Furthermore, in the proof of Corollary 7, taking a finite common subdivision (Lemma 4) of
  the approximating agilities on a finite $\varepsilon/4$-net requires all those finite
  agilities to share a single total duration $T^\star \ge T_0$.
- **Formalized treatment**:
  Lemma 6 is formalized in the intended pointwise order as
  `exists_finiteVal_approx_stdVal`, and Corollary 7 is proved uniformly
  as `exists_finiteVal_approx_stdVal_of_ge_duration` in [`Subdivision.lean`](Papers/arxiv_2112_03018/Subdivision.lean) by
  first selecting one common duration $T^\star$ exceeding both $T_0$ and the finite-net
  thresholds before applying `exists_finite_common_subdivision_finset`.
