# Online Ride-Hitching in UAV Travelling (`arXiv:2108.09606v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Online Ride-Hitching in UAV Travelling* by Songhua Li, Minming Li,
Lingjie Duan, and Victor C. S. Lee (`arXiv:2108.09606v1`).

All theorems, counterexamples, and non-vacuity witnesses compile with zero `sorry`s under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every sound compiled claim of
`main.tex` (`arXiv:2108.09606v1`) is formalized directly (or repaired with an explicit
counterexample and sharp statement), while Theorem 5 (Section 5.2) is publicly refuted under all
standing hypotheses together with an exact characterization of the parameter regime in which its
bound holds.

## Source & Attribution

- **Title**: *Online Ride-Hitching in UAV Travelling*
- **Author(s)**: Songhua Li, Minming Li, Lingjie Duan, Victor C. S. Lee
- **Copyright**: Copyright © 2021 Songhua Li, Minming Li, Lingjie Duan, Victor C. S. Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.09606v1 (`arXiv:2108.09606v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2108_09606.Defs` | Problem instance, rides, `PTF`, feasibility, Proposition 1, Definitions 1–2, Proposition 2, Table 2 derived quantities |
| `Papers.arxiv_2108_09606.Offline` | Subsequence pruning, Theorem 1 (sharp repair + witness), Algorithm 1 (`OptimalHitching`), Theorem 2 (optimality + `O(n²)` work) |
| `Papers.arxiv_2108_09606.LowerBounds` | Proposition 3 (repairs + witness), Lemma 1 & `Len(T)`, deterministic online model, Theorem 3 lower bound |
| `Papers.arxiv_2108_09606.Online` | Observation 1, Algorithm 2 (`MyopicHitching`), Lemma 2, Theorem 4 (repairs + counterexamples), `Δt`-`Adaptive` (unnumbered in `main.tex`), Theorem 5 refutations & sharp characterization, joint witness |
| `Papers.arxiv_2108_09606` | Root export module |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2108_09606` |
| :--- | :--- |
| Section 2 model (`main.tex:125-179`) | `Instance`, `Ride`, `ptf`, `IsFeasible`, `IsFeasibleFor`, `flyingDist`, `arrivalTime` |
| Proposition 1 (Section 2, `main.tex:181-189`) | `arrivalTime_eq_fromLast`, `powerAt_eq`, `eq9_literal_ne_arrivalTime` |
| Definition 1 (`Adjacent`, Section 3, `main.tex:201-205`) | `IsPriorAdjacent`, `IsFollowingAdjacent`, `IsAdjacent` |
| Definition 2 (`Sequentially-taken`, Section 3, `main.tex:206-208`) | `IsSequentiallyTaken`, `isPriorAdjacent_iff_isSequentiallyTaken_of_pairwise_lt` |
| Proposition 2 (Section 3, `main.tex:210-218`) | `timeCompat`, `powerCompat`, `stepCompat`, `compatible`, `isFeasible_append_singleton_iff` |
| Theorem 1 (Section 3, `main.tex:221-223`) | `exists_strictlyIncreasing_sublist_le`, `isMinimalOptimal_strictlyIncreasing`, `exists_optimal_strictlyIncreasing`, `optimal_not_strictlyIncreasing_counterexample` |
| Algorithm 1 (`OptimalHitching`, Section 3 & Appendix F, `main.tex:225-243, 560-584`) & Theorem 2 (Section 3, `main.tex:246-248`) | `optimalHitching`, `optimalHitching_isFeasibleFor`, `optimalHitching_optimal`, `optimalHitchingWork_le`, `optimalHitchingWork_isBigO` |
| Table 2 derived notations (Section 4, `main.tex:259-274`) | `Instance.rechargeUnitTime`, `Instance.moveUnitTime`, `Instance.initFlyTime`, `Instance.initFlyDist`, `Instance.noRideArrivalTime`, `Instance.minRechargeTime`, `Instance.minSavedLength`, `Instance.minSavedLengthAfter` |
| Proposition 3 (Section 4, `main.tex:281-285`) | `defaultPower_sufficient_after_Tra_add_Tf0`, `arrivalTime_ge_noRide_of_release_ge_Tra_add_Tf0`, `arrivalTime_ge_noRide_of_timeGap_ge_noRide`, `timeGap_gt_Tra_add_Tf0_improves_counterexample` |
| Lemma 1 (Section 4, `main.tex:287-289`) | `minSavedLength_le_of_no_waiting`, `minSavedLengthAfter_le_of_wait_le`, `arrivalTime_ge_of_wait_ge` |
| Theorem 3 (Section 4, `main.tex:292-298`) | `DeterministicOnlineAlg`, `FlexibleGapStream`, `generalLowerBound`, `general_lower_bound`, `no_det_online_alg_beats_generalLowerBound` |
| Observation 1 (Section 5.1, `main.tex:330-332`) | `FixedGapStream`, `fixedGap_release_le_iff_depart_le`, `fixedGap_release_lt_iff_depart_lt`, `fixedGapStream_depart_mono` |
| Algorithm 2 (`MyopicHitching`, Section 5.1 & Appendix H, `main.tex:303-329, 595-621`) & Lemma 2 (Section 5.1, `main.tex:333-335`) | `myopicHitching`, `myopicHitching_isFeasibleFor`, `myopicHitching_strictlyIncreasing_origin`, `myopicHitching_arrivalTime_le_noRide`, `myopicHitching_prefix_extension` |
| Theorem 4 (Section 5.1, `main.tex:340-348`) | `myopicHitching_competitiveRatio_tight`, `myopicHitching_competitiveRatio`, `myopicHitching_competitiveRatio_zero_power`, `myopicHitching_theorem4_counterexample_heterogeneous`, `myopicHitching_theorem4_counterexample_nonpos_denom` |
| `Δt`-`Adaptive` (unnumbered in `main.tex`, Section 5.2, `main.tex:350-361`) & Theorem 5 (Section 5.2, `main.tex:363-368`) | `adaptiveHitching`, `adaptive_theorem5_refuted`, `adaptive_theorem5_refuted_small_gap`, `adaptive_theorem5_refuted_zero_power`, `adaptive_theorem5_refuted_heterogeneous`, `adaptive_competitiveRatio_sharp`, `adaptive_competitiveRatio_of_large_gap` |

## Formalization Notes

All references below cite `main.tex` of `arXiv:2108.09606v1`.

1. **Section 3 arrival-time formula (Eq. (10), `main.tex:197`) and Algorithm 1 (Appendix F, `main.tex:574`)**:
   The printed expression for $\xi(V_{|U|})$ in `main.tex:197` writes
   $P_{|U|} + \frac{d_{|U|} - o_{|U|}}{v_{|U|}}$ inside the `max`, omitting the recharging-rate
   factor $\alpha$ that appears explicitly in $\widetilde{P}(V_{|U|}) = P(V_{|U|}) + \frac{\alpha(d_{|U|} - o_{|U|})}{v_{|U|}}$
   at `main.tex:328`. As witnessed by `Papers.arxiv_2108_09606.eq9_literal_ne_arrivalTime`, the
   expression without $\alpha$ disagrees with Proposition 1 (Eq. (9), `main.tex:185`) when
   $\alpha \neq 1$; including $\alpha$ restores exact equality (`arrivalTime_eq_fromLast`).
   Likewise, in the pseudocode of Algorithm 1 (`main.tex:574`), `N ← N ∪ {V_*(i)}` is a
   typographical slip for `N ← N ∪ {V_i}` as stated in the prose specification at `main.tex:237`.

2. **Theorem 1 (Section 3, `main.tex:221-223`)**:
   Stated literally for every optimal solution $U$, the conclusion can fail when an optimal
   solution has positive terminal energy surplus and includes a redundant ride whose origin exceeds
   the next ride's origin (`Papers.arxiv_2108_09606.optimal_not_strictlyIncreasing_counterexample`,
   where $[V_1, V_2]$ is optimal with $o_2 = 1 < 2 = o_1$ and $[V_2, V_1]$ is infeasible). As
   indicated by the alternative branch in Appendix B (`main.tex:451`), dropping any out-of-order
   predecessor never worsens arrival time (`exists_strictlyIncreasing_sublist_le`). Consequently,
   every minimum-cardinality optimal solution takes rides in strictly increasing origin order
   (`isMinimalOptimal_strictlyIncreasing`), and every offline instance admits a strictly
   origin-increasing optimal solution (`exists_optimal_strictlyIncreasing`), which suffices for
   Theorem 2.

3. **Proposition 3 (Section 4, `main.tex:281-285`)**:
   While the default trajectory accumulates sufficient power at $T_{ra} + T_{f0}$ to fly nonstop
   from $l_f$ to $A$ (`defaultPower_sufficient_after_Tra_add_Tf0`, and rides released at
   $r_i \ge T_{ra} + T_{f0}$ with $v_i \le v_0$ cannot improve on $\xi(\varnothing)$ from $l_f$,
   `arrivalTime_ge_noRide_of_release_ge_Tra_add_Tf0`), a ride announced early with
   $\Delta t_i > T_{ra} + T_{f0}$ and $v_i < v_0$ can still strictly improve on $\xi(\varnothing)$
   by allowing the UAV to fly partway before $T_{ra} + T_{f0}$
   (`timeGap_gt_Tra_add_Tf0_improves_counterexample`, with $\Delta t = 11 > 10 = T_{ra} + T_{f0}$
   and $\xi([V]) = 17.25 < 20 = \xi(\varnothing)$). The universal redundancy threshold is
   $\Delta t_i \ge \xi(\varnothing)$ (`arrivalTime_ge_noRide_of_timeGap_ge_noRide`). Theorem 3's
   lower-bound construction uses only $\Delta t_i \in [0, T_{ra} + T_{f0}]$ and therefore holds a
   fortiori on the larger range as well.

4. **Theorem 4 (Section 5.1, `main.tex:340-348`)**:
   Two boundary hypotheses are needed for the claimed competitive-ratio bound of `MyopicHitching`:
   (i) if ride velocities vary above $v = \min_i v_i$, a fast ride missed by `MyopicHitching` can
   give OPT a much smaller arrival time than the $v$-based denominator predicts
   (`myopicHitching_theorem4_counterexample_heterogeneous`, with $P_0 = 0$, $\Delta t = 0$,
   $v_1 = 1/10 < v_2 = 4/5 < v_0 = 1$, giving ratio $132/85 > 10/9$); and (ii) rounding $L_{\min}$
   up to $\lceil L_{\min}\rceil$ can make $(a - \lceil L_{\min}\rceil) T_{mu} - P_0 / \alpha \le 0$
   (`myopicHitching_theorem4_counterexample_nonpos_denom`). Under uniform (or upper-bounded) ride
   speed $v_i \le v < v_0$, the ceiling-free bound `theorem4TightBound` has a strictly positive
   denominator and holds unconditionally (`myopicHitching_competitiveRatio_tight`), implying the
   paper's exact formula whenever its denominator is positive (`myopicHitching_competitiveRatio`,
   `myopicHitching_competitiveRatio_zero_power`).

5. **Theorem 5 (Section 5.2, `main.tex:363-368`, and Appendix E, `main.tex:530-556`)**:
   In Appendix E, Case 1.1 (`main.tex:539`) assumes that OPT accepts at least $x \ge 2$ rides and
   incurs waiting time at least $\Delta t / 2$ using an unstated condition $\beta \ge 2\alpha$, and
   `main.tex:544` reverses the inequality $1 / \overline{v} \le 1 / v$ when replacing $\overline{v}$
   by $v = \min_i v_i$. In fact, whenever $(\beta - 2\alpha)\Delta t < 2 P_0$, a short hook ride
   $V_1$ released at $r_1 = 0$ with $o_1 > \Delta t v_0 / 2$ satisfies all three acceptance
   conditions of $\Delta t$-`Adaptive`, while a second ride $V_2$ released shortly afterward allows
   OPT to take a single ride ($x = 1$) with waiting time strictly less than $\Delta t / 2$. This
   negates Theorem 5 across Appendix E Case 1 (`Papers.arxiv_2108_09606.adaptive_theorem5_refuted`:
   $\Delta t / 2 > T_{f0}$, uniform velocity $v = 1/2 < 1 = v_0$, $\beta = 3\alpha > 2\alpha$,
   $P_0 = 40$, $\Delta t = 50$, ratio $259.97 / 155.01 > 260 / 158.75$), Case 2
   (`Papers.arxiv_2108_09606.adaptive_theorem5_refuted_small_gap`: $\Delta t / 2 \le T_{f0}$,
   uniform velocity $v = 1/2 < 1 = v_0$, $\beta = 4\alpha$, $P_0 = 60$, $\Delta t = 10$, ratio
   $8499 / 3700 > 85 / 38$), $P_0 = 0$ with $\beta < 2\alpha$
   (`Papers.arxiv_2108_09606.adaptive_theorem5_refuted_zero_power`: $P_0 = 0$, uniform velocity
   $v = 1/2 < 1 = v_0$, $\beta = 3\alpha / 2 < 2\alpha$), and heterogeneous speeds
   (`Papers.arxiv_2108_09606.adaptive_theorem5_refuted_heterogeneous`: $P_0 = 0$, $\beta = 2\alpha$,
   varying speeds $v_1 < v_2 < v_0$). Standing-hypothesis non-vacuity is verified by
   `Papers.arxiv_2108_09606.nontrivial_joint_witness`, and no downstream results depend on
   Theorem 5. Conversely, `Papers.arxiv_2108_09606.adaptive_competitiveRatio_sharp` proves that
   under $v_i \le v < v_0$ and $\Delta t \le T_{ra} + T_{f0}$, every nonempty feasible sequence
   waits at least $T_{\min}(\Delta t) = \max\{(1 - \alpha/\beta)(\Delta t - T_{f0}), 0\}$,
   yielding Theorem 5's exact bound precisely when $2 P_0 \le (\beta - 2\alpha)\Delta t$ (in
   particular when $P_0 = 0$ and $2\alpha \le \beta$,
   `Papers.arxiv_2108_09606.adaptive_competitiveRatio_of_large_gap`).
